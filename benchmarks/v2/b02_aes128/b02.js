// Bun/JS B2: Full FIPS 197 AES-128 From Scratch (GF(2^8) inv + NIST Appendix C.1)
const RCON = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36];

function assert(cond, msg = "assertion failed") {
  if (!cond) throw new Error(msg);
}

function bytesEq(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function gfMul(a, b) {
  let p = 0;
  let x = a & 0xFF;
  let y = b & 0xFF;
  for (let i = 0; i < 8; i++) {
    if (y & 1) p ^= x;
    const hi = x & 0x80;
    x = (x << 1) & 0xFF;
    if (hi) x ^= 0x1B;
    y >>= 1;
  }
  return p;
}

function gfInv(a) {
  a &= 0xFF;
  if (a === 0) return 0;
  let res = 1;
  let base = a;
  let exp = 254;
  while (exp > 0) {
    if (exp & 1) res = gfMul(res, base);
    base = gfMul(base, base);
    exp >>= 1;
  }
  return res;
}

function rotl8(x, n) {
  return ((x << n) | (x >>> (8 - n))) & 0xFF;
}

function sbox(x) {
  const b = gfInv(x);
  return (b ^ rotl8(b, 1) ^ rotl8(b, 2) ^ rotl8(b, 3) ^ rotl8(b, 4) ^ 0x63) & 0xFF;
}

function shiftRows(s) {
  return Uint8Array.from([
    s[0], s[5], s[10], s[15],
    s[4], s[9], s[14], s[3],
    s[8], s[13], s[2], s[7],
    s[12], s[1], s[6], s[11],
  ]);
}

function mixColumns(s) {
  const out = new Uint8Array(16);
  for (let c = 0; c < 4; c++) {
    const i = 4 * c;
    const a0 = s[i], a1 = s[i + 1], a2 = s[i + 2], a3 = s[i + 3];
    out[i]     = gfMul(2, a0) ^ gfMul(3, a1) ^ a2 ^ a3;
    out[i + 1] = a0 ^ gfMul(2, a1) ^ gfMul(3, a2) ^ a3;
    out[i + 2] = a0 ^ a1 ^ gfMul(2, a2) ^ gfMul(3, a3);
    out[i + 3] = gfMul(3, a0) ^ a1 ^ a2 ^ gfMul(2, a3);
  }
  return out;
}

function addRoundKey(s, rks, rnd) {
  const off = 16 * rnd;
  const out = new Uint8Array(16);
  for (let i = 0; i < 16; i++) out[i] = s[i] ^ rks[off + i];
  return out;
}

function expandKey(key) {
  const w = new Uint8Array(176);
  w.set(key, 0);
  for (let i = 4; i < 44; i++) {
    const off = 4 * i;
    let t0 = w[off - 4], t1 = w[off - 3], t2 = w[off - 2], t3 = w[off - 1];
    if (i % 4 === 0) {
      const n0 = sbox(t1) ^ RCON[(i >> 2) - 1];
      const n1 = sbox(t2);
      const n2 = sbox(t3);
      const n3 = sbox(t0);
      t0 = n0; t1 = n1; t2 = n2; t3 = n3;
    }
    w[off]     = w[off - 16] ^ t0;
    w[off + 1] = w[off - 15] ^ t1;
    w[off + 2] = w[off - 14] ^ t2;
    w[off + 3] = w[off - 13] ^ t3;
  }
  return w;
}

function aes128Encrypt(pt, key) {
  const rks = expandKey(key);
  let st = addRoundKey(pt, rks, 0);
  for (let rnd = 1; rnd < 10; rnd++) {
    for (let i = 0; i < 16; i++) st[i] = sbox(st[i]);
    st = addRoundKey(mixColumns(shiftRows(st)), rks, rnd);
  }
  for (let i = 0; i < 16; i++) st[i] = sbox(st[i]);
  return addRoundKey(shiftRows(st), rks, 10);
}

const N = process.argv[2] ? parseInt(process.argv[2], 10) : 5;
const pt = Uint8Array.from([0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]);
const key = Uint8Array.from([0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f]);
const expected = Uint8Array.from([0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a]);

let state = pt;
for (let i = 0; i < N; i++) {
  state = aes128Encrypt(state, key);
  if (i === 0) assert(bytesEq(state, expected));
}
assert(state.length === 16 && !bytesEq(state, pt));
