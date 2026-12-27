// VLESS over WebSocket relay entry (TCP only), pure Node + ws.
// Fetches line config (uuid/path/upstream https proxy) from CONFIG_URL
// (a JSON document) at boot and every 5 minutes, so upstream rotation
// needs no redeploy. Dial: TLS to upstream proxy + HTTP CONNECT.
//
// 2026-12-11 self-heal revision. Twice today the Render instance wedged
// (root page 200, every WS dial timing out) and only a redeploy
// recovered it. Fixes, mechanism first:
//  - dial socket now handles 'close' before the CONNECT response
//    completes; previously the callback was dropped and the client
//    connection hung forever.
//  - config fetch has a request timeout and a body cap; previously one
//    hung fetch stopped all future refreshes (the retry timer is only
//    re-armed inside callbacks), pinning stale lines forever.
//  - backpressure both directions; previously a slow consumer buffered
//    unboundedly in memory.
//  - VLESS header buffer is capped.
// Self-heal backstop: consecutive dial failures (timeout / network
// error / premature close) with no success between them exit the
// process so the platform restarts it. A proxy refusal proves the
// upstream edge is reachable (exit-side problem), so it resets the
// counter instead of counting toward a restart. A minimum-uptime gate
// prevents restart storms; a fresh process re-arms the gate, so the
// worst case is one self-heal restart per gate window. Idle time
// never counts: only dial outcomes move the counter.
//
// 2026-12-11 race revision. The UR edge CONNECT latency tail
// (5.0-5.6s episodes, four waves today) exceeds the phone client's
// ~5s dial tolerance while the exit itself stays healthy, so a
// single-shot dial loses on tail draws. Two hedges, both env-gated:
//  - hedged dialing: parallel dial attempts staggered by
//    DIAL_HEDGE_MS (Happy-Eyeballs / hedged-requests pattern); the
//    first CONNECT success wins and the losers are cancelled. The
//    logical dial fails only when every attempt fails, and the
//    self-heal counter moves once per logical dial, so watchdog
//    semantics are unchanged.
//  - warm pool: a small pool of pre-established TLS connections to
//    each line's UR edge, so a dial starts at CONNECT instead of
//    paying TCP+TLS handshake RTT first. Warm sockets are age-capped
//    and evicted on close/error; a dead warm socket just fails its
//    attempt and the race falls back to fresh dials.
//
// 2026-12-12 degrade revision. Twice tonight the Hostly instance
// degraded without wedging outright: dials took 5-6s and succeeded
// ~1 in 3, so every success reset the consecutive-failure counter
// and the process sat degraded for ~50 minutes until a manual
// restart. The consecutive counter cannot see "slow but sometimes
// works". Added a sliding-window degrade trigger beside it:
//  - severe: 8-min window, >=10 dials, success rate <=10%.
//  - degraded: 20-min window, >=15 dials spanning >=15 min,
//    success rate <=30%, and >=75% of dials slow (>=3s) or failed.
// Refusals never enter the window (edge reachable = relay healthy,
// exit-side problem; restarting cannot help). Thresholds are
// deliberately conservative: an exit-side latency wave (40-50%
// success at 4-6s) stays above the rate gate, so a wave does not
// restart the fleet; only a sustained near-dead dial path does.
// SELFHEAL_DEGRADE=0 restores the pre-revision watchdog exactly.
const http = require('http');
const https = require('https');
const net = require('net');
const crypto = require('crypto');
const tls = require('tls');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const CONFIG_URL = process.env.CONFIG_URL || '';
// Mirror token gate (2026-12-12): sent as x-config-token when fetching
// the line config. Unset = no header (transition-compatible with the
// mirror's tolerant mode). The header is only sent to the CONFIG_URL
// host, never across a redirect to a different host.
const CONFIG_TOKEN = process.env.CONFIG_TOKEN || '';
let CONFIG_HOST = '';
try { CONFIG_HOST = new URL(CONFIG_URL).host; } catch {}
const envNum = (v, d) => { const n = Number(v); return v !== undefined && Number.isFinite(n) && n >= 0 ? n : d; };
// Idle self-probe (2026-12-12): synthetic dials keep the self-heal
// watchdog fed when subscription routing starves this relay of real
// traffic (Hostly sat at 0/3 for rounds with too few dials to reach
// the window thresholds). SELFPROBE_MS=0 disables.
const SELFPROBE_MS = envNum(process.env.SELFPROBE_MS, 60 * 1000);
const SELFPROBE_TARGET = process.env.SELFPROBE_TARGET || 'www.gstatic.com:443';
const DIAL_TIMEOUT_MS = envNum(process.env.DIAL_TIMEOUT_MS, 45000);
const SELFHEAL_FAIL_THRESHOLD = envNum(process.env.SELFHEAL_FAIL_THRESHOLD, 5);
const SELFHEAL_MIN_UPTIME_MS = envNum(process.env.SELFHEAL_MIN_UPTIME_MS, 5 * 60 * 1000);
const SELFHEAL_DEGRADE = envNum(process.env.SELFHEAL_DEGRADE, 1) !== 0;
const DEGRADE_W1_MS = envNum(process.env.DEGRADE_W1_MS, 8 * 60 * 1000);
const DEGRADE_W1_MIN = envNum(process.env.DEGRADE_W1_MIN, 10);
const DEGRADE_W1_RATE = envNum(process.env.DEGRADE_W1_RATE, 0.10);
const DEGRADE_W2_MS = envNum(process.env.DEGRADE_W2_MS, 20 * 60 * 1000);
const DEGRADE_W2_MIN = envNum(process.env.DEGRADE_W2_MIN, 15);
const DEGRADE_W2_RATE = envNum(process.env.DEGRADE_W2_RATE, 0.30);
const DEGRADE_W2_SPAN_MS = envNum(process.env.DEGRADE_W2_SPAN_MS, 15 * 60 * 1000);
const DEGRADE_SLOW_MS = envNum(process.env.DEGRADE_SLOW_MS, 3000);
const DEGRADE_SLOW_SHARE = envNum(process.env.DEGRADE_SLOW_SHARE, 0.75);
const DIAL_RACE = envNum(process.env.DIAL_RACE, 1) !== 0;
const DIAL_RACE_MAX = Math.max(1, envNum(process.env.DIAL_RACE_MAX, 3));
const DIAL_HEDGE_MS = envNum(process.env.DIAL_HEDGE_MS, 500);
const WARM_POOL = envNum(process.env.WARM_POOL, 1) !== 0;
const WARM_POOL_SIZE = Math.max(0, envNum(process.env.WARM_POOL_SIZE, 2));
const WARM_MAX_AGE_MS = envNum(process.env.WARM_MAX_AGE_MS, 60 * 1000);
const STARTED_AT = Date.now();

let LINES = {}; // path -> {uuidBuf, ur_host, ur_port, auth_token}
const lastAuthToken = {}; // path -> last known Proxy-Authorization token, kept when a config refresh drops the field (e.g. patrol-sync rewriting only host/port)

function uuidBytes(u) {
  const hex = String(u).replace(/-/g, '');
  if (!/^[0-9a-f]{32}$/i.test(hex)) return null;
  return Buffer.from(hex, 'hex');
}

// --- self-heal watchdog -------------------------------------------------
// === DEGRADE-WATCHDOG-BEGIN ===
// Pure sliding-window degrade detector, clock injected via record(t,...)
// so staging tests can replay synthetic dial sequences deterministically.
// record returns 'severe' | 'degraded' | null. Refusals are never
// recorded by the caller (edge reachable = relay healthy).
function createDegradeWatchdog(o) {
  const events = []; // {t, ok, ms}, pruned to the longest window + margin
  const keepMs = Math.max(o.w1Ms, o.w2Ms) + 5 * 60 * 1000;
  function stats(t, winMs) {
    const from = t - winMs;
    let n = 0, ok = 0, slowOrFail = 0, oldest = Infinity;
    for (const e of events) {
      if (e.t < from) continue;
      n += 1;
      if (e.ok) ok += 1;
      if (!e.ok || e.ms >= o.slowMs) slowOrFail += 1;
      if (e.t < oldest) oldest = e.t;
    }
    return {
      n, ok,
      rate: n ? ok / n : 1,
      slowShare: n ? slowOrFail / n : 0,
      span: n ? t - oldest : 0,
    };
  }
  function evaluate(t) {
    const s1 = stats(t, o.w1Ms);
    if (s1.n >= o.w1Min && s1.rate <= o.w1Rate) return 'severe';
    const s2 = stats(t, o.w2Ms);
    if (s2.n >= o.w2Min && s2.span >= o.w2SpanMs &&
        s2.rate <= o.w2Rate && s2.slowShare >= o.slowShare) return 'degraded';
    return null;
  }
  function record(t, ok, ms) {
    events.push({ t, ok: !!ok, ms: Number.isFinite(ms) ? ms : 0 });
    const cutoff = t - keepMs;
    let drop = 0;
    while (drop < events.length && events[drop].t < cutoff) drop += 1;
    if (drop) events.splice(0, drop);
    if (events.length > 2000) events.splice(0, events.length - 2000);
    return evaluate(t);
  }
  return { record, evaluate, stats, _events: events };
}
// === DEGRADE-WATCHDOG-END ===

let consecutiveDialFailures = 0;
let selfHealExiting = false;
const degradeWd = SELFHEAL_DEGRADE ? createDegradeWatchdog({
  w1Ms: DEGRADE_W1_MS, w1Min: DEGRADE_W1_MIN, w1Rate: DEGRADE_W1_RATE,
  w2Ms: DEGRADE_W2_MS, w2Min: DEGRADE_W2_MIN, w2Rate: DEGRADE_W2_RATE,
  w2SpanMs: DEGRADE_W2_SPAN_MS, slowMs: DEGRADE_SLOW_MS, slowShare: DEGRADE_SLOW_SHARE,
}) : null;

function trySelfHeal(reason) {
  if (selfHealExiting) return;
  const uptimeMs = Date.now() - STARTED_AT;
  if (uptimeMs < SELFHEAL_MIN_UPTIME_MS) {
    console.error(`self-heal: ${reason} but uptime ${Math.round(uptimeMs / 1000)}s < gate ${Math.round(SELFHEAL_MIN_UPTIME_MS / 1000)}s, holding`);
    return;
  }
  selfHealExiting = true;
  console.error(`self-heal: ${reason}, exiting for platform restart`);
  // Give the log line a moment to flush, then exit nonzero so the
  // platform (Render/Hostly/supervisord) restarts the process.
  setTimeout(() => process.exit(1), 250);
}

function recordDialOutcome(ok, ms) {
  if (!degradeWd || selfHealExiting) return;
  const verdict = degradeWd.record(Date.now(), ok, ms);
  if (verdict) trySelfHeal(`dial path ${verdict} (sliding-window trigger)`);
}

function noteDialSuccess(ms) {
  consecutiveDialFailures = 0;
  recordDialOutcome(true, ms);
}

function noteDialReachable() {
  // Upstream edge answered (even with a refusal): the relay itself is
  // healthy, the problem is exit-side. Restarting would not help.
  consecutiveDialFailures = 0;
}

function noteDialFailure(kind, ms) {
  consecutiveDialFailures += 1;
  console.error(`dial failure (${kind}), consecutive: ${consecutiveDialFailures}/${SELFHEAL_FAIL_THRESHOLD}`);
  recordDialOutcome(false, ms);
  if (consecutiveDialFailures >= SELFHEAL_FAIL_THRESHOLD) {
    trySelfHeal(`${consecutiveDialFailures} consecutive dial failures`);
  }
}

// --- config fetch -------------------------------------------------------
let fetchFailures = 0;
let fetchTimer = null;

function scheduleFetch(delayMs) {
  if (fetchTimer) clearTimeout(fetchTimer);
  fetchTimer = setTimeout(fetchConfig, delayMs);
}

function fetchFailed(reason) {
  // Keep serving the last good LINES; retry soon, then back off to
  // the regular 5-minute cycle (2026-12-11: a bare JSON.parse on a
  // non-200/redirect body left a fresh instance with zero lines).
  fetchFailures += 1;
  console.error('config fetch failed:', reason,
    `(consecutive failures: ${fetchFailures})`);
  scheduleFetch(fetchFailures < 3 ? 30 * 1000 : 5 * 60 * 1000);
}

function fetchConfig(url, redirectsLeft) {
  if (!CONFIG_URL) return;
  const target = url || CONFIG_URL;
  const hops = redirectsLeft === undefined ? 3 : redirectsLeft;
  const mod = target.startsWith('http://') ? http : https;
  let settled = false;
  const fail = (reason) => { if (!settled) { settled = true; fetchFailed(reason); } };
  const headers = { 'User-Agent': 'relay-entry' };
  if (CONFIG_TOKEN) {
    let targetHost = '';
    try { targetHost = new URL(target).host; } catch {}
    if (targetHost && targetHost === CONFIG_HOST) {
      headers['x-config-token'] = CONFIG_TOKEN;
    }
  }
  const req = mod.get(target, { headers }, (res) => {
    const status = res.statusCode || 0;
    if (status >= 300 && status < 400 && res.headers.location) {
      res.resume();
      if (hops <= 0) return fail(`too many redirects (last status ${status})`);
      let nextUrl;
      try { nextUrl = new URL(res.headers.location, target).href; }
      catch { return fail(`bad redirect location (status ${status})`); }
      settled = true;
      return fetchConfig(nextUrl, hops - 1);
    }
    let body = '';
    res.on('data', (d) => {
      body += d;
      if (body.length > 1024 * 1024) { req.destroy(); fail('config body too large'); }
    });
    res.on('end', () => {
      if (settled) return;
      if (status !== 200) {
        return fail(`status ${status} body: ${body.slice(0, 80)}`);
      }
      try {
        const cfg = JSON.parse(body);
        const next = {};
        for (const [id, l] of Object.entries(cfg.lines || {})) {
          const ub = uuidBytes(l.uuid);
          if (ub && l.path && l.ur_host && l.ur_port) {
            if (l.auth_token) lastAuthToken[l.path] = l.auth_token;
            next[l.path] = { uuidBuf: ub, ur_host: l.ur_host, ur_port: l.ur_port, id, auth_token: l.auth_token || lastAuthToken[l.path] || '' };
          }
        }
        if (Object.keys(next).length) {
          settled = true;
          LINES = next;
          fetchFailures = 0;
          console.log('config loaded:', Object.keys(next).join(','));
          warmSyncPools();
          scheduleFetch(5 * 60 * 1000);
        } else {
          fail(`status ${status} but no usable lines, body: ${body.slice(0, 80)}`);
        }
      } catch (e) {
        fail(`parse error (status ${status}) body: ${body.slice(0, 80)}`);
      }
    });
  });
  req.setTimeout(15000, () => { req.destroy(); fail('request timeout'); });
  req.on('error', (e) => fail(`network error: ${e.message}`));
}
fetchConfig();

const server = http.createServer((req, res) => {
  // Absolute-form proxy requests (GET http://target/path) go through
  // the same upstream dial as CONNECT; everything else is the Notes page.
  if (/^https?:\/\//i.test(String(req.url || ''))) return handleAbsoluteFormProxy(req, res);
  res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
  res.end('<!doctype html><title>Notes</title><h1>Notes</h1><p>Personal notes service. Nothing to see here.</p><!-- relay-entry 2026-12-12 degrade+token+probe -->');
});

const wss = new WebSocketServer({ noServer: true });

// WS heartbeat: some hosts (Eurobase) kill connections idle >60s.
// Ping every 25s; terminate peers that miss a pong.
const heartbeat = setInterval(() => {
  wss.clients.forEach((ws) => {
    if (ws.isAlive === false) { ws.terminate(); return; }
    ws.isAlive = false;
    try { ws.ping(); } catch {}
  });
}, 25000);
wss.on('close', () => clearInterval(heartbeat));

server.on('upgrade', (req, socket, head) => {
  let pathname;
  try { pathname = new URL(req.url, 'http://x').pathname; } catch { socket.destroy(); return; }
  if (!LINES[pathname]) { socket.destroy(); return; }
  req._line = LINES[pathname];
  wss.handleUpgrade(req, socket, head, (ws) => wss.emit('connection', ws, req));
});

// --- plain HTTP CONNECT proxy -------------------------------------------
// 2026-12-27: expose the residential exit as a plain HTTPS proxy, so a
// client that only speaks proxy settings (host/port, optional user/pass)
// can use it without VLESS. A client pointing an HTTPS proxy at this
// entry's public host sends CONNECT target:443; we dial the same UR
// edge with the same auth as the VLESS path and splice the sockets.
// Absolute-form plain-HTTP requests (GET http://target/path) are
// forwarded the same way. NO AUTHENTICATION on this endpoint: the
// random tunnel hostname is the only guard. Anyone who learns the
// public hostname can use this line, so the hostname must never be
// shared or published.
function pickProxyLine() {
  const lines = Object.values(LINES);
  return lines.length ? lines[0] : null;
}

function pipeSockets(a, b) {
  // Bidirectional splice with cleanup: an error/close on either side
  // destroys the other. pipe() applies backpressure both ways.
  const onErr = () => { try { a.destroy(); } catch {} try { b.destroy(); } catch {} };
  a.on('error', onErr);
  b.on('error', onErr);
  a.on('close', () => { try { b.destroy(); } catch {} });
  b.on('close', () => { try { a.destroy(); } catch {} });
  a.pipe(b);
  b.pipe(a);
}

function parseHostPort(u) {
  const s = String(u || '').trim();
  let m = /^\[([^\]]+)\]:(\d+)$/.exec(s);
  if (m) return { host: m[1], port: Number(m[2]) };
  m = /^([^:]+):(\d+)$/.exec(s);
  if (m) return { host: m[1], port: Number(m[2]) };
  return null;
}

server.on('connect', (req, clientSocket, head) => {
  // req.url is "host:port" for CONNECT.
  const target = parseHostPort(req.url);
  if (!target) { try { clientSocket.end('HTTP/1.1 400 Bad Request\r\n\r\n'); } catch {} return; }
  const line = pickProxyLine();
  if (!line) { try { clientSocket.end('HTTP/1.1 502 Bad Gateway\r\n\r\n'); } catch {} return; }
  console.log('proxy CONNECT', line.id, '->', target.host + ':' + target.port);
  dialViaProxy(line, target.host, target.port, (err, upstream, rest) => {
    if (err || !upstream) {
      console.log('proxy CONNECT failed', line.id, err && err.kind);
      try { clientSocket.end('HTTP/1.1 502 Bad Gateway\r\n\r\n'); } catch {}
      return;
    }
    console.log('proxy CONNECT ok', line.id);
    upstream.setTimeout(0);
    try {
      clientSocket.write('HTTP/1.1 200 Connection Established\r\n\r\n');
      if (rest && rest.length) clientSocket.write(rest);
      if (head && head.length) upstream.write(head);
    } catch { upstream.destroy(); try { clientSocket.destroy(); } catch {} return; }
    pipeSockets(clientSocket, upstream);
  });
});

// Absolute-form plain-HTTP proxy request: GET http://target/path.
// Rewrites to origin form, forwards through the same upstream dial,
// and streams the upstream's raw response bytes straight back to the
// client socket (they already are a complete HTTP response, so res is
// left untouched). Connection: close to the upstream keeps the splice
// simple: the client socket ends when the response completes.
function handleAbsoluteFormProxy(req, res) {
  let target;
  try { target = new URL(req.url); } catch { res.writeHead(400); res.end(); return; }
  if (target.protocol !== 'http:') {
    res.writeHead(400, { 'Content-Type': 'text/plain' });
    res.end('only http:// absolute-form is supported; use CONNECT for https:// targets');
    return;
  }
  const host = target.hostname;
  const port = Number(target.port) || 80;
  const line = pickProxyLine();
  if (!line) { res.writeHead(502); res.end(); return; }
  console.log('proxy', req.method, line.id, '->', host + ':' + port + target.pathname);
  dialViaProxy(line, host, port, (err, upstream, rest) => {
    if (err || !upstream) {
      try { res.writeHead(502); res.end(); } catch {}
      return;
    }
    upstream.setTimeout(0);
    const headers = { ...req.headers };
    delete headers['proxy-connection'];
    delete headers['proxy-authorization'];
    headers['host'] = target.host;
    headers['connection'] = 'close';
    const path = (target.pathname || '/') + (target.search || '');
    let head = `${req.method} ${path} HTTP/1.1\r\n`;
    for (const [k, v] of Object.entries(headers)) {
      if (Array.isArray(v)) { for (const x of v) head += `${k}: ${x}\r\n`; }
      else if (v !== undefined) head += `${k}: ${v}\r\n`;
    }
    head += '\r\n';
    const clientSocket = req.socket;
    try { upstream.write(head); } catch { upstream.destroy(); try { res.writeHead(502); res.end(); } catch {} return; }
    req.on('error', () => upstream.destroy());
    req.pipe(upstream);
    if (rest && rest.length) { try { clientSocket.write(rest); } catch {} }
    upstream.on('data', (d) => { try { clientSocket.write(d); } catch {} });
    upstream.on('end', () => { try { clientSocket.end(); } catch {} });
    upstream.on('error', () => { try { clientSocket.destroy(); } catch {} });
    clientSocket.on('error', () => upstream.destroy());
  });
}

// --- SOCKS5 proxy (multiplexed on the same port) ------------------------
// 2026-12-27: the public host has only ONE bought public port, so
// SOCKS5 shares the HTTP server's port. The front door (bottom of
// file) peeks the first byte of each new TCP connection: 0x05 is a
// SOCKS5 greeting (HTTP methods start with ASCII letters, a TLS
// ClientHello with 0x16); anything else goes to the HTTP server with
// the byte pushed back via unshift(), so its parser sees the whole
// stream. Username/password auth (method 0x02) is REQUIRED;
// credentials come from SOCKS_USER / SOCKS_PASS env vars, read at
// startup. If either is unset, every login fails closed. After auth,
// CONNECT is dialed through the same UR edge with the same auth as
// the VLESS and CONNECT paths; BIND and UDP ASSOCIATE are refused
// (0x07). No credential is ever logged.
const SOCKS_USER = process.env.SOCKS_USER || '';
const SOCKS_PASS = process.env.SOCKS_PASS || '';

function socksCredsOk(user, pass) {
  if (!SOCKS_USER || !SOCKS_PASS) return false;
  const u = Buffer.from(user, 'utf8');
  const p = Buffer.from(pass, 'utf8');
  const eu = Buffer.from(SOCKS_USER, 'utf8');
  const ep = Buffer.from(SOCKS_PASS, 'utf8');
  if (u.length !== eu.length || p.length !== ep.length) return false;
  return crypto.timingSafeEqual(u, eu) && crypto.timingSafeEqual(p, ep);
}

// Buffered reader over a socket: read(n, cb) delivers exactly n bytes
// (or null on close/error); unread() returns bytes buffered past the
// last completed read (forwarded upstream after a successful CONNECT).
// detach() removes the reader's listeners (call before splicing the
// socket to another stream, so bytes are not consumed twice).
function makeSockReader(socket, firstChunk) {
  let buf = firstChunk && firstChunk.length ? Buffer.from(firstChunk) : Buffer.alloc(0);
  let waiters = [];
  let closed = false;
  const pump = () => {
    while (waiters.length && buf.length >= waiters[0].n) {
      const w = waiters.shift();
      const out = buf.subarray(0, w.n);
      buf = buf.subarray(w.n);
      w.cb(out);
    }
  };
  const failAll = () => {
    const ws = waiters; waiters = [];
    for (const w of ws) w.cb(null);
  };
  const onData = (d) => { buf = Buffer.concat([buf, d]); pump(); };
  const onGone = () => { closed = true; failAll(); };
  socket.on('data', onData);
  socket.on('error', onGone);
  socket.on('close', onGone);
  return {
    read(n, cb) {
      if (closed) return cb(null);
      waiters.push({ n, cb });
      pump();
    },
    unread() { return buf; },
    detach() {
      socket.removeListener('data', onData);
      socket.removeListener('error', onGone);
      socket.removeListener('close', onGone);
    },
  };
}

// Read a SOCKS5 address field by ATYP. cb(host) with the host string,
// cb(null) on unknown ATYP, cb(undefined) if the socket died.
function readSocksAddress(reader, atyp, cb) {
  if (atyp === 0x01) {
    reader.read(4, (b) => {
      if (!b) return cb(undefined);
      cb([...b].join('.'));
    });
  } else if (atyp === 0x03) {
    reader.read(1, (lb) => {
      if (!lb) return cb(undefined);
      reader.read(lb[0], (db) => {
        if (!db) return cb(undefined);
        cb(db.toString('utf8'));
      });
    });
  } else if (atyp === 0x04) {
    reader.read(16, (b) => {
      if (!b) return cb(undefined);
      const parts = [];
      for (let i = 0; i < 8; i++) parts.push(b.readUInt16BE(i * 2).toString(16));
      cb(parts.join(':'));
    });
  } else {
    cb(null);
  }
}

function handleSocks5(socket, firstChunk) {
  const reader = makeSockReader(socket, firstChunk);
  let dead = false;
  const hsTimer = setTimeout(() => { dead = true; try { socket.destroy(); } catch {} }, 15000);
  const fail = () => { if (dead) return; dead = true; clearTimeout(hsTimer); try { socket.destroy(); } catch {} };
  const reply = (bytes) => { try { socket.write(Buffer.from(bytes)); } catch {} };
  // Reply then close gracefully (lets the bytes flush first).
  const replyEnd = (bytes) => {
    if (dead) return;
    dead = true;
    clearTimeout(hsTimer);
    try {
      socket.write(Buffer.from(bytes), () => { try { socket.end(); } catch {} });
    } catch { try { socket.destroy(); } catch {} }
  };
  const errReply = (code) => [0x05, code, 0x00, 0x01, 0, 0, 0, 0, 0, 0];

  // 1. greeting: VER, NMETHODS, METHODS[]
  reader.read(2, (head) => {
    if (!head || dead) return fail();
    if (head[0] !== 0x05) return fail();
    const nMethods = head[1];
    reader.read(nMethods, (methods) => {
      if (!methods || dead) return fail();
      if (![...methods].includes(0x02)) return replyEnd([0x05, 0xFF]);
      reply([0x05, 0x02]);
      // 2. username/password subnegotiation (RFC 1929):
      // VER(0x01), ULEN, UNAME, PLEN, PASSWD
      reader.read(2, (uh) => {
        if (!uh || dead) return fail();
        if (uh[0] !== 0x01) return fail();
        reader.read(uh[1], (uname) => {
          if (!uname || dead) return fail();
          reader.read(1, (ph) => {
            if (!ph || dead) return fail();
            reader.read(ph[0], (passwd) => {
              if (!passwd || dead) return fail();
              if (!socksCredsOk(uname.toString('utf8'), passwd.toString('utf8'))) {
                return replyEnd([0x01, 0x01]);
              }
              reply([0x01, 0x00]);
              // 3. request: VER, CMD, RSV, ATYP, DST.ADDR, DST.PORT
              reader.read(4, (rh) => {
                if (!rh || dead) return fail();
                if (rh[0] !== 0x05) return fail();
                const cmd = rh[1];
                const atyp = rh[3];
                if (cmd !== 0x01) {
                  // BIND (0x02), UDP ASSOCIATE (0x03) and anything else:
                  // command not supported. Consume the address field
                  // first so the reply is well-formed, then close.
                  return readSocksAddress(reader, atyp, () => replyEnd(errReply(0x07)));
                }
                readSocksAddress(reader, atyp, (host) => {
                  if (host === null) return replyEnd(errReply(0x08));
                  if (host === undefined) return fail();
                  reader.read(2, (pb) => {
                    if (!pb || dead) return fail();
                    const port = pb.readUInt16BE(0);
                    const line = pickProxyLine();
                    if (!line) return replyEnd(errReply(0x01));
                    console.log('socks5 CONNECT', line.id, '->', host + ':' + port);
                    clearTimeout(hsTimer);
                    dialViaProxy(line, host, port, (err, upstream, rest) => {
                      if (dead || socket.destroyed) { if (upstream) upstream.destroy(); return; }
                      if (err || !upstream) {
                        const code = err && err.kind === 'refused' ? 0x05
                          : err && err.kind === 'timeout' ? 0x04 : 0x01;
                        console.log('socks5 CONNECT failed', line.id, err && err.kind);
                        return replyEnd(errReply(code));
                      }
                      console.log('socks5 CONNECT ok', line.id);
                      upstream.setTimeout(0);
                      reader.detach();
                      reply([0x05, 0x00, 0x00, 0x01, 0, 0, 0, 0, 0, 0]);
                      const leftover = reader.unread();
                      try {
                        if (leftover && leftover.length) upstream.write(leftover);
                        if (rest && rest.length) socket.write(rest);
                      } catch { upstream.destroy(); try { socket.destroy(); } catch {} return; }
                      pipeSockets(socket, upstream);
                    });
                  });
                });
              });
            });
          });
        });
      });
    });
  });
}

// --- warm pool ----------------------------------------------------------
// Pre-established TLS sockets to each line's UR edge, keyed by
// line id + host:port so a config rotation drops stale pools.
const warmPools = new Map(); // key -> [{sock, bornAt}]
const warmKey = (line) => `${line.id}|${line.ur_host}:${line.ur_port}`;

function warmEvict(key, entry) {
  const pool = warmPools.get(key);
  if (!pool) return;
  const i = pool.indexOf(entry);
  if (i !== -1) pool.splice(i, 1);
}

function warmRefill(line) {
  if (!WARM_POOL || WARM_POOL_SIZE === 0) return;
  const key = warmKey(line);
  let pool = warmPools.get(key);
  if (!pool) { pool = []; warmPools.set(key, pool); }
  while (pool.length < WARM_POOL_SIZE) {
    const entry = { sock: null, bornAt: Date.now() };
    pool.push(entry); // reserve the slot before connecting
    const sock = tls.connect({ host: line.ur_host, port: line.ur_port, servername: line.ur_host, autoSelectFamily: true }, () => {
      entry.sock = sock;
      entry.bornAt = Date.now();
    });
    entry.sock = sock;
    sock.on('error', () => { warmEvict(key, entry); sock.destroy(); });
    sock.on('close', () => warmEvict(key, entry));
    // A warm socket that never finishes its handshake must not pin a slot.
    sock.setTimeout(15000, () => { warmEvict(key, entry); sock.destroy(); });
  }
}

function warmAcquire(line) {
  if (!WARM_POOL || WARM_POOL_SIZE === 0) return null;
  const key = warmKey(line);
  const pool = warmPools.get(key);
  if (!pool) { warmRefill(line); return null; }
  const now = Date.now();
  for (let i = pool.length - 1; i >= 0; i--) {
    const e = pool[i];
    const s = e.sock;
    if (!s || s.destroyed || s.readableEnded || now - e.bornAt > WARM_MAX_AGE_MS) {
      pool.splice(i, 1);
      if (s) s.destroy();
      continue;
    }
    if (s.connecting) continue; // handshake still in flight
    pool.splice(i, 1);
    s.removeAllListeners('error');
    s.removeAllListeners('close');
    s.setTimeout(0);
    warmRefill(line);
    return s;
  }
  warmRefill(line);
  return null;
}

// Drop pools whose line vanished or rotated, refill the rest.
function warmSyncPools() {
  if (!WARM_POOL) return;
  const live = new Set(Object.values(LINES).map(warmKey));
  for (const [key, pool] of warmPools) {
    if (!live.has(key)) {
      for (const e of pool) if (e.sock) e.sock.destroy();
      warmPools.delete(key);
    }
  }
  for (const line of Object.values(LINES)) warmRefill(line);
}
const warmSweeper = setInterval(warmSyncPools, 20000);
if (warmSweeper.unref) warmSweeper.unref();

// --- dialing ------------------------------------------------------------
// One dial attempt: TLS (warm socket if offered) + CONNECT. cb fires
// exactly once with (null, sock, rest) on success or (err) where
// err.kind is 'refused' | 'error' | 'close' | 'timeout'. cancel()
// destroys the attempt socket; a cancelled attempt never calls back.
function dialAttempt(line, host, port, cb) {
  let sock = warmAcquire(line);
  let done = false;
  let cancelled = false;
  const finish = (err, rest) => {
    if (done) return;
    done = true;
    if (err) { sock.destroy(); cb(err); return; }
    sock.removeAllListeners('data');
    cb(null, sock, rest);
  };
  const fail = (kind, msg) => { const e = new Error(msg); e.kind = kind; finish(e); };
  const sendConnect = () => {
    if (!cancelled && !done) {
      // 2026-12-26: the UR edge requires CONNECT authentication; without it dials fail (407, or ~31s refuse from sandbox/Render IPs). The token is the live proxy's auth_token, sent as Basic base64(token + ':') — the same as curl --proxy-user "token:". Raw token after Basic does NOT work (407).
      const auth = line.auth_token ? `Proxy-Authorization: Basic ${Buffer.from(line.auth_token + ':', 'utf8').toString('base64')}\r\n` : '';
      sock.write(`CONNECT ${host}:${port} HTTP/1.1\r\nHost: ${host}:${port}\r\n${auth}Proxy-Connection: keep-alive\r\n\r\n`);
    }
  };
  if (sock) {
    sendConnect();
  } else {
    sock = tls.connect({ host: line.ur_host, port: line.ur_port, servername: line.ur_host, autoSelectFamily: true }, sendConnect);
  }
  let resp = Buffer.alloc(0);
  sock.on('data', (d) => {
    if (done || cancelled) return;
    resp = Buffer.concat([resp, d]);
    const idx = resp.indexOf('\r\n\r\n');
    if (idx === -1) { if (resp.length > 8192) fail('error', 'bad proxy resp'); return; }
    const head = resp.subarray(0, idx).toString('latin1');
    if (!/^HTTP\/1\.[01] 200/.test(head)) {
      console.log('proxy refused:', head.split('\r\n')[0]);
      fail('refused', 'proxy refused');
      return;
    }
    finish(null, resp.subarray(idx + 4));
  });
  sock.on('error', (e) => { if (!done && !cancelled) { console.log('dial error:', e.message); fail('error', e.message); } });
  sock.on('close', () => { if (!done && !cancelled) { console.log('dial closed before CONNECT response from', line.ur_host); fail('close', 'proxy closed'); } });
  sock.setTimeout(DIAL_TIMEOUT_MS, () => { if (!done && !cancelled) { console.log('dial timeout to', line.ur_host); fail('timeout', 'proxy timeout'); } });
  return {
    cancel() {
      if (done) return;
      cancelled = true;
      done = true;
      sock.destroy();
    },
  };
}

// Logical dial: hedged attempts staggered by DIAL_HEDGE_MS, first
// success wins. Self-heal accounting is per logical dial: success
// resets, any refusal (edge reachable) resets without counting, and
// only an all-attempts failure counts once toward the threshold.
const lastRealDialAt = new Map(); // line.id -> ms, real (non-probe) dials only

function dialViaProxy(line, host, port, cb, isProbe) {
  const dialT0 = Date.now();
  const maxAttempts = DIAL_RACE ? DIAL_RACE_MAX : 1;
  const attempts = [];
  let launched = 0;
  let settled = 0;
  let reachable = false;
  let lastKind = 'error';
  let finished = false;
  let hedgeTimer = null;

  const finishAll = (err, sock, rest) => {
    if (finished) return;
    finished = true;
    if (hedgeTimer) clearTimeout(hedgeTimer);
    for (const a of attempts) a.cancel();
    if (!isProbe) lastRealDialAt.set(line.id, Date.now());
    if (!err) {
      noteDialSuccess(Date.now() - dialT0);
      cb(null, sock, rest);
      return;
    }
    if (reachable) noteDialReachable();
    else noteDialFailure(lastKind, Date.now() - dialT0);
    cb(err);
  };

  const launch = () => {
    if (finished || launched >= maxAttempts) return;
    launched += 1;
    const attempt = dialAttempt(line, host, port, (err, sock, rest) => {
      settled += 1;
      if (finished) { if (sock) sock.destroy(); return; }
      if (!err) { finishAll(null, sock, rest); return; }
      if (err.kind === 'refused') reachable = true;
      else lastKind = err.kind || 'error';
      if (settled >= maxAttempts) {
        const e = new Error(reachable ? 'proxy refused' : 'proxy dial failed');
        e.kind = reachable ? 'refused' : lastKind;
        finishAll(e);
      } else if (launched < maxAttempts) {
        // A failed attempt frees its slot immediately; the stagger
        // only paces attempts while earlier ones are still pending.
        if (hedgeTimer) clearTimeout(hedgeTimer);
        launch();
      }
    });
    attempts.push(attempt);
    if (launched < maxAttempts) {
      hedgeTimer = setTimeout(launch, DIAL_HEDGE_MS);
    }
  };
  launch();
}

wss.on('connection', (ws, req) => {
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });
  const line = req._line;
  let buf = Buffer.alloc(0);
  let remote = null;
  let headerDone = false;
  let resumeTimer = null;

  function fail() { try { ws.close(); } catch {} if (remote) remote.destroy(); }

  ws.on('message', (data) => {
    const chunk = Buffer.isBuffer(data) ? data : Buffer.from(data);
    if (headerDone) {
      if (remote && remote.writable) {
        if (!remote.write(chunk) && ws._socket) {
          // Upstream is slower than the client: pause reads until drain.
          try { ws._socket.pause(); } catch {}
          remote.once('drain', () => { try { ws._socket.resume(); } catch {} });
        }
      }
      return;
    }
    buf = Buffer.concat([buf, chunk]);
    if (buf.length > 65536) return fail(); // header never completes: drop
    if (buf.length < 18) return;
    if (buf[0] !== 0) return fail();
    if (!buf.subarray(1, 17).equals(line.uuidBuf)) return fail();
    const addonLen = buf[17];
    const base = 18 + addonLen;
    if (buf.length < base + 4) return;
    const cmd = buf[base];
    if (cmd !== 1) return fail(); // TCP only
    const port = buf.readUInt16BE(base + 1);
    const addrType = buf[base + 3];
    let host, headerEnd;
    if (addrType === 1) {
      if (buf.length < base + 8) return;
      host = [...buf.subarray(base + 4, base + 8)].join('.');
      headerEnd = base + 8;
    } else if (addrType === 2) {
      if (buf.length < base + 5) return;
      const len = buf[base + 4];
      if (buf.length < base + 5 + len) return;
      host = buf.subarray(base + 5, base + 5 + len).toString('utf8');
      headerEnd = base + 5 + len;
    } else if (addrType === 3) {
      if (buf.length < base + 20) return;
      const parts = [];
      for (let i = 0; i < 8; i++) parts.push(buf.readUInt16BE(base + 4 + i * 2).toString(16));
      host = parts.join(':');
      headerEnd = base + 20;
    } else return fail();

    headerDone = true;
    const rest = buf.subarray(headerEnd);
    console.log('vless conn', line.id, '->', host + ':' + port);
    dialViaProxy(line, host, port, (err, sock, proxyRest) => {
      if (err) return fail();
      console.log('dial ok', line.id);
      remote = sock;
      remote.setTimeout(0);
      ws.send(Buffer.from([0, 0]));
      if (proxyRest && proxyRest.length && ws.readyState === ws.OPEN) ws.send(proxyRest);
      if (rest.length) remote.write(rest);
      remote.on('data', (d) => {
        if (ws.readyState !== ws.OPEN) return;
        ws.send(d);
        if (ws.bufferedAmount > 1024 * 1024) {
          // Client is slower than upstream: pause until it catches up.
          remote.pause();
          if (!resumeTimer) {
            resumeTimer = setInterval(() => {
              if (ws.readyState !== ws.OPEN || ws.bufferedAmount < 256 * 1024) {
                clearInterval(resumeTimer);
                resumeTimer = null;
                if (remote && !remote.destroyed) remote.resume();
              }
            }, 200);
          }
        }
      });
      remote.on('error', fail);
      remote.on('close', () => { try { ws.close(); } catch {} });
    });
  });

  ws.on('close', () => { if (resumeTimer) clearInterval(resumeTimer); if (remote) remote.destroy(); });
  ws.on('error', fail);
});

// --- idle self-probe ----------------------------------------------------
// Synthetic dials through the exact production path (dialViaProxy:
// same hedged attempts, same timing, same watchdog accounting via
// noteDial*). A probe success destroys its socket immediately; no
// user-visible traffic is produced and the VLESS path is untouched.
// Purpose: when subscription routing bypasses this relay, real dials
// dry up and the degrade watchdog starves below its sample thresholds
// (Hostly 2026-12-12: chain 0/3 for rounds, window never reached
// >=15 dials). Probes guarantee the window always has samples.
const probeInFlight = new Set();
function selfProbeOnce() {
  if (selfHealExiting || SELFPROBE_MS === 0) return;
  const lines = Object.values(LINES);
  if (!lines.length) return;
  const sep = SELFPROBE_TARGET.lastIndexOf(':');
  const host = SELFPROBE_TARGET.slice(0, sep);
  const port = Number(SELFPROBE_TARGET.slice(sep + 1)) || 443;
  for (const line of lines) {
    if (probeInFlight.has(line.id)) continue;
    // Idle gate: real traffic already feeds the watchdog; probes only
    // fill sample gaps on lines with no recent real dial.
    const lastReal = lastRealDialAt.get(line.id) || 0;
    if (Date.now() - lastReal < SELFPROBE_MS) continue;
    probeInFlight.add(line.id);
    const t0 = Date.now();
    dialViaProxy(line, host, port, (err, sock) => {
      probeInFlight.delete(line.id);
      if (!err && sock) {
        console.log(`selfprobe ok ${line.id} ${Date.now() - t0}ms`);
        sock.destroy();
      } else {
        console.log(`selfprobe fail ${line.id} kind=${err && err.kind} ${Date.now() - t0}ms`);
      }
    }, true);
  }
}
if (SELFPROBE_MS > 0) {
  const probeTimer = setInterval(selfProbeOnce, SELFPROBE_MS);
  if (probeTimer.unref) probeTimer.unref();
  // First probe shortly after boot so the window starts filling
  // before the uptime gate opens.
  setTimeout(selfProbeOnce, Math.min(SELFPROBE_MS, 5000));
}

// --- first-byte multiplexing ----------------------------------------------
// One public port serves HTTP (Notes / absolute-form proxy), WebSocket
// VLESS, HTTP CONNECT proxy, and SOCKS5. A new TCP connection's first
// byte decides: 0x05 is a SOCKS5 greeting (HTTP methods start with
// ASCII letters, a TLS ClientHello with 0x16); anything else goes to
// the HTTP server with the byte pushed back via unshift(), so its
// parser sees the complete stream.
const front = net.createServer((socket) => {
  socket.once('data', (chunk) => {
    if (chunk.length > 0 && chunk[0] === 0x05) {
      handleSocks5(socket, chunk);
    } else {
      socket.unshift(chunk);
      server.emit('connection', socket);
    }
  });
  socket.on('error', () => { try { socket.destroy(); } catch {} });
});
front.listen(PORT, '0.0.0.0', () => console.log('listening on', PORT));
