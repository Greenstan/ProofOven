// Bun/JS B4: Math (CRT, egcd, mod_inv, is_prime) + P-256 ECC + Shamir (3,5) SS
import { randomBytes } from "node:crypto";

const P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFFn;
const P256_A = P256_P - 3n;
const P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296n;
const P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5n;
const SHAMIR_P = (1n << 61n) - 1n;

function assert(cond, msg = "assertion failed") {
  if (!cond) throw new Error(msg);
}

function modNorm(a, m) {
  const r = a % m;
  return r < 0n ? r + m : r;
}

function egcd(a, b) {
  let oldR = a, r = b;
  let oldS = 1n, s = 0n;
  let oldT = 0n, t = 1n;
  while (r !== 0n) {
    const q = oldR / r;
    [oldR, r] = [r, oldR - q * r];
    [oldS, s] = [s, oldS - q * s];
    [oldT, t] = [t, oldT - q * t];
  }
  return [oldR, oldS, oldT];
}

function modInv(a, m) {
  const [g, x] = egcd(modNorm(a, m), m);
  assert(g === 1n);
  return modNorm(x, m);
}

function crt(pairs) {
  let M = 1n;
  for (const [, m] of pairs) M *= m;
  let total = 0n;
  for (const [r, m] of pairs) {
    const Mi = M / m;
    total = (total + r * Mi * modInv(Mi, m)) % M;
  }
  return modNorm(total, M);
}

function modPow(base, exp, mod) {
  let res = 1n;
  let b = modNorm(base, mod);
  let e = exp;
  while (e > 0n) {
    if (e & 1n) res = (res * b) % mod;
    b = (b * b) % mod;
    e >>= 1n;
  }
  return res;
}

function isPrime(n) {
  if (n < 2n) return false;
  for (const p of [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n]) {
    if (n === p) return true;
    if (n % p === 0n) return false;
  }
  let d = n - 1n;
  let s = 0;
  while ((d & 1n) === 0n) {
    d >>= 1n;
    s++;
  }
  for (const a of [2n, 325n, 9375n, 28178n, 450775n, 9780504n, 1795265022n]) {
    if (a % n === 0n) continue;
    let x = modPow(a, d, n);
    if (x === 1n || x === n - 1n) continue;
    let composite = true;
    for (let r = 0; r < s - 1; r++) {
      x = (x * x) % n;
      if (x === n - 1n) {
        composite = false;
        break;
      }
    }
    if (composite) return false;
  }
  return true;
}

function ecAdd(p1, p2) {
  if (p1 === null) return p2;
  if (p2 === null) return p1;
  const [x1, y1] = p1;
  const [x2, y2] = p2;
  if (x1 === x2 && modNorm(y1 + y2, P256_P) === 0n) return null;
  let lam;
  if (x1 === x2 && y1 === y2) {
    lam = modNorm((3n * x1 * x1 + P256_A) * modInv(2n * y1, P256_P), P256_P);
  } else {
    lam = modNorm((y2 - y1) * modInv(x2 - x1, P256_P), P256_P);
  }
  const x3 = modNorm(lam * lam - x1 - x2, P256_P);
  const y3 = modNorm(lam * (x1 - x3) - y1, P256_P);
  return [x3, y3];
}

function ecMul(k, pt) {
  let acc = null;
  let base = pt;
  let e = k;
  while (e > 0n) {
    if (e & 1n) acc = ecAdd(acc, base);
    base = ecAdd(base, base);
    e >>= 1n;
  }
  return acc;
}

function randBelowP() {
  const buf = randomBytes(8);
  const v = buf.readBigUInt64BE(0);
  return v % SHAMIR_P;
}

function shamirSplit(secret, t, n) {
  const coeffs = [modNorm(secret, SHAMIR_P)];
  for (let i = 1; i < t; i++) coeffs.push(randBelowP());
  const out = [];
  for (let x = 1n; x <= BigInt(n); x++) {
    let y = 0n;
    let xp = 1n;
    for (const c of coeffs) {
      y = (y + c * xp) % SHAMIR_P;
      xp = (xp * x) % SHAMIR_P;
    }
    out.push([x, y]);
  }
  return out;
}

function shamirReconstruct(shares) {
  let acc = 0n;
  for (let i = 0; i < shares.length; i++) {
    const [xi, yi] = shares[i];
    let num = 1n;
    let den = 1n;
    for (let j = 0; j < shares.length; j++) {
      if (i !== j) {
        const [xj] = shares[j];
        num = modNorm(num * (-xj), SHAMIR_P);
        den = modNorm(den * (xi - xj), SHAMIR_P);
      }
    }
    acc = modNorm(acc + yi * num * modInv(den, SHAMIR_P), SHAMIR_P);
  }
  return acc;
}

const N = process.argv[2] ? parseInt(process.argv[2], 10) : 10;
const G = [P256_GX, P256_GY];

for (let i = 1; i <= N; i++) {
  const bi = BigInt(i);
  const x = crt([[2n, 3n], [3n, 5n], [2n, 7n], [bi % 11n, 11n]]);
  assert(x % 3n === 2n && x % 5n === 3n && x % 7n === 2n && x % 11n === bi % 11n);
  const [g, s, t] = egcd(240n + bi, 46n);
  assert((240n + bi) * s + 46n * t === g);
  assert((17n * modInv(17n, 3120n)) % 3120n === 1n);
  assert(isPrime(65537n));
  const a = 1000n + bi;
  const b = 2000n + bi;
  const lhs = ecAdd(ecMul(a, G), ecMul(b, G));
  const rhs = ecMul(a + b, G);
  assert(lhs !== null && rhs !== null && lhs[0] === rhs[0] && lhs[1] === rhs[1]);
  const shares = shamirSplit(424242n + bi, 3, 5);
  assert(shamirReconstruct([shares[0], shares[2], shares[4]]) === 424242n + bi);
}
