// Bun/JS B3: Modern AEAD + Hash Batch (node:crypto AES-128-GCM + RFC 8439 ChaCha20-Poly1305 + SHA-256)
import { createCipheriv, createDecipheriv, createHash } from "node:crypto";

function assert(cond, msg = "assertion failed") {
  if (!cond) throw new Error(msg);
}

function rotl32(v, n) {
  return ((v << n) | (v >>> (32 - n))) >>> 0;
}

function quarterRound(s, a, b, c, d) {
  s[a] = (s[a] + s[b]) >>> 0; s[d] = rotl32(s[d] ^ s[a], 16);
  s[c] = (s[c] + s[d]) >>> 0; s[b] = rotl32(s[b] ^ s[c], 12);
  s[a] = (s[a] + s[b]) >>> 0; s[d] = rotl32(s[d] ^ s[a], 8);
  s[c] = (s[c] + s[d]) >>> 0; s[b] = rotl32(s[b] ^ s[c], 7);
}

function chacha20Block(key, counter, nonce) {
  const init = new Uint32Array(16);
  init[0] = 0x61707865; init[1] = 0x3320646e; init[2] = 0x79622d32; init[3] = 0x6b206574;
  for (let i = 0; i < 8; i++) init[4 + i] = key.readUInt32LE(i * 4);
  init[12] = counter >>> 0;
  init[13] = nonce.readUInt32LE(0);
  init[14] = nonce.readUInt32LE(4);
  init[15] = nonce.readUInt32LE(8);

  const st = new Uint32Array(init);
  for (let i = 0; i < 10; i++) {
    quarterRound(st, 0, 4, 8, 12);  quarterRound(st, 1, 5, 9, 13);
    quarterRound(st, 2, 6, 10, 14); quarterRound(st, 3, 7, 11, 15);
    quarterRound(st, 0, 5, 10, 15); quarterRound(st, 1, 6, 11, 12);
    quarterRound(st, 2, 7, 8, 13);  quarterRound(st, 3, 4, 9, 14);
  }
  const out = Buffer.allocUnsafe(64);
  for (let i = 0; i < 16; i++) out.writeUInt32LE((st[i] + init[i]) >>> 0, i * 4);
  return out;
}

function chacha20Xor(key, nonce, counter, data) {
  const out = Buffer.allocUnsafe(data.length);
  for (let off = 0; off < data.length; off += 64) {
    const ks = chacha20Block(key, counter + (off >> 6), nonce);
    const n = Math.min(64, data.length - off);
    for (let i = 0; i < n; i++) out[off + i] = data[off + i] ^ ks[i];
  }
  return out;
}

const POLY_P = (1n << 130n) - 5n;

function bytesToLeBigInt(buf, start, len) {
  let v = 0n;
  for (let i = len - 1; i >= 0; i--) v = (v << 8n) | BigInt(buf[start + i]);
  return v;
}

function poly1305Tag(otk, aad, ct) {
  const rBuf = Buffer.from(otk.subarray(0, 16));
  rBuf[3] &= 15; rBuf[7] &= 15; rBuf[11] &= 15; rBuf[15] &= 15;
  rBuf[4] &= 252; rBuf[8] &= 252; rBuf[12] &= 252;
  const r = bytesToLeBigInt(rBuf, 0, 16);
  const s = bytesToLeBigInt(otk, 16, 16);

  const aadPad = (16 - (aad.length % 16)) % 16;
  const ctPad = (16 - (ct.length % 16)) % 16;
  const macData = Buffer.alloc(aad.length + aadPad + ct.length + ctPad + 16);
  aad.copy(macData, 0);
  ct.copy(macData, aad.length + aadPad);
  macData.writeBigUInt64LE(BigInt(aad.length), macData.length - 16);
  macData.writeBigUInt64LE(BigInt(ct.length), macData.length - 8);

  let acc = 0n;
  for (let off = 0; off < macData.length; off += 16) {
    const len = Math.min(16, macData.length - off);
    const n = bytesToLeBigInt(macData, off, len) + (1n << BigInt(len * 8));
    acc = ((acc + n) * r) % POLY_P;
  }
  acc += s;
  const tag = Buffer.allocUnsafe(16);
  for (let i = 0; i < 16; i++) {
    tag[i] = Number((acc >> BigInt(8 * i)) & 0xffn);
  }
  return tag;
}

function chacha20Poly1305Encrypt(key, nonce, aad, pt) {
  const otk = chacha20Block(key, 0, nonce).subarray(0, 32);
  const ct = chacha20Xor(key, nonce, 1, pt);
  const tag = poly1305Tag(otk, aad, ct);
  return [ct, tag];
}

function chacha20Poly1305Decrypt(key, nonce, aad, ct, tag) {
  const otk = chacha20Block(key, 0, nonce).subarray(0, 32);
  const expected = poly1305Tag(otk, aad, ct);
  assert(expected.equals(tag), "ChaCha20-Poly1305 tag mismatch");
  return chacha20Xor(key, nonce, 1, ct);
}

const N = process.argv[2] ? parseInt(process.argv[2], 10) : 100;
const k16 = Buffer.from("000102030405060708090a0b0c0d0e0f", "hex");
const k32 = Buffer.from("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f", "hex");
const aad = Buffer.from("feedfacedeadbeeffeedfacedeadbeef", "hex");
const pt = Buffer.from("00112233445566778899aabbccddeeff".repeat(4), "hex");
const nPrefix = Buffer.from("00010203040506070000", "hex");

const katTag1 = Buffer.from("07b902da2090657e7aef6e124de6cea0", "hex");
const katTag2 = Buffer.from("41f6c9c5122aaee8725027d41c9595fc", "hex");
const katHash = Buffer.from("7e1198bd8c1256a9dab54a128d3809224a234e9a1c8b70c61c9418e766a992ad", "hex");

const nonce = Buffer.alloc(12);
nPrefix.copy(nonce, 0);

for (let i = 0; i < N; i++) {
  nonce[10] = (i >> 8) & 0xff;
  nonce[11] = i & 0xff;

  const enc1 = createCipheriv("aes-128-gcm", k16, nonce);
  enc1.setAAD(aad);
  const ct1 = Buffer.concat([enc1.update(pt), enc1.final()]);
  const tag1 = enc1.getAuthTag();
  const dec1 = createDecipheriv("aes-128-gcm", k16, nonce);
  dec1.setAAD(aad);
  dec1.setAuthTag(tag1);
  const pt1 = Buffer.concat([dec1.update(ct1), dec1.final()]);
  assert(pt1.equals(pt));

  const [ct2, tag2] = chacha20Poly1305Encrypt(k32, nonce, aad, pt);
  const pt2 = chacha20Poly1305Decrypt(k32, nonce, aad, ct2, tag2);
  assert(pt2.equals(pt));

  const h = createHash("sha256").update(ct1).update(tag1).update(ct2).update(tag2).digest();
  assert(h.length === 32);
  if (i === 0) {
    assert(tag1.equals(katTag1) && tag2.equals(katTag2) && h.equals(katHash));
  }
}
