// Bun/JS B1: Classical Ciphers (Caesar + Vigenere + 4-Round Feistel from scratch)
const PT = [0, 19, 19, 0, 2, 10, 0, 19, 3, 0, 22, 13, 15, 17, 14, 14, 5, 14, 21, 4, 13, 1, 4, 13, 2, 7, 12, 0, 17, 10];
const K_VIG = [11, 4, 12, 14, 13];
const KS = [0x01020304, 0x11121314, 0x21222324, 0x31323334];

function assert(cond, msg = "assertion failed") {
  if (!cond) throw new Error(msg);
}

function arrEq(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function caesarEnc(pt, k) {
  return pt.map((c) => (c + k) % 26);
}

function caesarDec(ct, k) {
  const s = 26 - (k % 26);
  return ct.map((c) => (c + s) % 26);
}

function vigenereEnc(pt, key) {
  const m = key.length;
  return pt.map((c, i) => (c + key[i % m]) % 26);
}

function vigenereDec(ct, key) {
  const m = key.length;
  return ct.map((c, i) => (c + 26 - (key[i % m] % 26)) % 26);
}

function rotl32(x, n) {
  return ((x << n) | (x >>> (32 - n))) >>> 0;
}

function fRound(x, k) {
  let v = (x ^ k) >>> 0;
  v = (((v + rotl32(v, 7)) >>> 0) ^ rotl32(v, 13)) >>> 0;
  v = Math.imul(v, 0x045D9F3B) >>> 0;
  return (v ^ (v >>> 16)) >>> 0;
}

function feistelEnc(l, r, keys) {
  for (const k of keys) {
    const nr = (l ^ fRound(r, k)) >>> 0;
    l = r;
    r = nr;
  }
  return [l, r];
}

function feistelDec(l, r, keys) {
  for (let i = keys.length - 1; i >= 0; i--) {
    const nl = (r ^ fRound(l, keys[i])) >>> 0;
    r = l;
    l = nl;
  }
  return [l, r];
}

const N = process.argv[2] ? parseInt(process.argv[2], 10) : 50;
let l = 0x01234567;
let r = 0x89ABCDEF;

for (let i = 0; i < N; i++) {
  const k = (3 + i) % 26;
  const ct = caesarEnc(PT, k);
  assert(arrEq(caesarDec(ct, k), PT));
  const kv = [(K_VIG[0] + i) % 26, K_VIG[1], K_VIG[2], K_VIG[3], K_VIG[4]];
  const vct = vigenereEnc(PT, kv);
  assert(arrEq(vigenereDec(vct, kv), PT));
  const [cl, cr] = feistelEnc(l, r, KS);
  const [dl, dr] = feistelDec(cl, cr, KS);
  assert(dl === l && dr === r);
  if (i === 0) {
    assert(ct[0] === 3 && ct[1] === 22 && ct[29] === 13);
    assert(vct[0] === 11 && vct[1] === 23 && vct[2] === 5);
    assert(cl === 0xCE79DD78 && cr === 0x52F73CB3);
  }
  l = (cl ^ ct[i % 30] ^ vct[i % 30]) >>> 0;
  r = cr;
}
assert(((l | r) >>> 0) !== 0);
