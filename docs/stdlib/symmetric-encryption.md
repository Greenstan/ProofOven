# Symmetric Encryption (`AES128`, `ChaCha20`, `OTP`, Planned AEAD/Lightweight)

Block ciphers, stream ciphers, information-theoretic One-Time Pad, and planned authenticated / lightweight symmetric primitives.

---

## 1. `AES128` (NIST FIPS 197 Block Primitive)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(block primitive — MUST be combined with a safe mode + MAC/AEAD; never use raw ECB)* |
| **Required Assumptions** | AES-128 Pseudorandom Permutation (`PRP`) |
| **Concrete Security** | 128 b classical (best known biclique ~126.1 b) · 64 b quantum (Grover key search) |
| **Standards & Industry Use** | NIST FIPS 197; TLS 1.3, IPsec, Disk Encryption, AES-NI hardware acceleration worldwide |
| **Known Attacks & Pitfalls** | Raw ECB mode leaks repeated plaintext blocks (`BRK-ECB`); unauthenticated CTR/CBC is malleable and vulnerable to bit-flipping / padding oracles; reduced-round (<= 4r) vulnerable to integral/Square & differential trails |
| **ProofOven Detection** | `oven attack --pillar sym` catches ECB repetition (`BRK-ECB`), unauthenticated modes (`W_KEY_OR_AUTH_BROKEN`), and certifies reduced-round active S-box lower bounds (`--certify-lrat`) |
| **Recommended Replacement** | Pair with `HMAC_SHA256` (Encrypt-then-MAC) or use AEAD (`AES-GCM` / `ChaCha20-Poly1305`); use 256-bit keys (`ChaCha20` / `AES-256`) for 128-bit post-quantum symmetric margin |

#### API & Signatures

- `AES128.encrypt(pt: Byte[16], key: Byte[16]) -> Byte[16]`
- `AES128.decrypt(ct: Byte[16], key: Byte[16]) -> Byte[16]`

| Parameter | Type | Constraints / Notes |
| :--- | :--- | :--- |
| `pt` / `ct` | `Byte[16]` (or 16-byte `hex"..."`) | Single 128-bit AES block (must be exactly 16 bytes; plaintext/ciphertext comes **first**) |
| `key` | `Byte[16]` (or 16-byte `hex"..."`) | 128-bit AES key (must be exactly 16 bytes; comes **second**) |
| **Returns** | `Byte[16]` | 16-byte ciphertext or plaintext block |

#### Runnable Examples (Single Block & CTR Mode + Encrypt-then-MAC)

```oven
import std.crypto.{AES128, HMAC_SHA256}
import std.bytes.{to_bytes_be, xor_bytes}

test "NIST FIPS 197 AES-128 Appendix B (single block)":
  pt  = hex"3243f6a8 885a308d 313198a2 e0370734"
  key = hex"2b7e1516 28aed2a6 abf71588 09cf4f3c"
  ct  = AES128.encrypt(pt, key)
  assert(ct == hex"3925841d 02dc09fb dc118597 196a0b32")
  assert(AES128.decrypt(ct, key) == pt)

// Safe multi-block usage: AES-128-CTR + HMAC-SHA256 (Encrypt-then-MAC)
fn aes_ctr_block(key: Byte[16], nonce12: Byte[12], ctr: Nat, blk: Byte[16]) -> Byte[16]:
  counter_blk = nonce12 || to_bytes_be(ctr, 4)
  keystream   = AES128.encrypt(counter_blk, key)
  xor_bytes(blk, keystream)

test "AES-128-CTR + HMAC-SHA256 authenticated block":
  enc_k = hex"2b7e1516 28aed2a6 abf71588 09cf4f3c"
  mac_k = hex"00010203 04050607 08090a0b 0c0d0e0f 10111213 14151617 18191a1b 1c1d1e1f"
  nonce = hex"f0f1f2f3 f4f5f6f7 f8f9fafb"
  pt    = hex"6bc1bee2 2e409f96 e93d7e11 7393172a"

  ct  = aes_ctr_block(enc_k, nonce, 1, pt)
  tag = HMAC_SHA256(mac_k, nonce || ct)
  assert(HMAC_SHA256(mac_k, nonce || ct) == tag)
  assert(aes_ctr_block(enc_k, nonce, 1, ct) == pt)
```

#### Further Reading

- [NIST FIPS 197 — Advanced Encryption Standard (AES)](https://csrc.nist.gov/pubs/fips/197/final)
- [Boneh & Shoup — Ch. 4: Block Ciphers (A Graduate Course in Applied Cryptography)](https://toc.cryptobook.us/)
- [Bogdanov, Khovratovich & Rechberger — Biclique Cryptanalysis of the Full AES (ASIACRYPT 2011 / ePrint 2011/449)](https://eprint.iacr.org/2011/449)

---

## 2. `ChaCha20` (RFC 8439 Stream Cipher)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(confidentiality only — pair with `HMAC_SHA256` or Poly1305 for integrity/CCA security)* |
| **Required Assumptions** | ChaCha20 ARX Pseudorandom Function (`PRF`) |
| **Concrete Security** | 256 b classical · 128 b quantum (Grover key search) |
| **Standards & Industry Use** | RFC 8439; TLS 1.3 (`TLS_CHACHA20_POLY1305_SHA256`), WireGuard, OpenSSH, Android/mobile software crypto |
| **Known Attacks & Pitfalls** | **Nonce reuse** (`(key, nonce)` pair reused) immediately leaks `pt1 xor pt2` (catastrophic); unauthenticated ciphertext allows bit-flipping; 96-bit random nonces hit birthday collision after `2^48` messages (use counter or XChaCha20) |
| **ProofOven Detection** | `oven attack --pillar proto` flags repeated nonces (`E_NONCE_REUSE`) and missing authentication (`W_KEY_OR_AUTH_BROKEN`); `--pillar bv` supports reduced-round ARX trail search |
| **Recommended Replacement** | Pair with `HMAC_SHA256` (Encrypt-then-MAC) or Poly1305 AEAD (`ChaCha20-Poly1305`) |

#### API & Signatures

- `ChaCha20.encrypt(key: Byte[32], nonce: Byte[12], counter: Nat, data: Byte[*] | Str) -> Byte[*]`
- `ChaCha20.decrypt(key: Byte[32], nonce: Byte[12], counter: Nat, data: Byte[*]) -> Byte[*]`

| Parameter | Type | Constraints / Notes |
| :--- | :--- | :--- |
| `key` | `Byte[32]` | Exactly 32 bytes (256-bit key) |
| `nonce` | `Byte[12]` | Exactly 12 bytes (96-bit IETF nonce); **must be unique per message under a given `key`** |
| `counter` | `Nat` (`u32`) | Initial 32-bit block counter (RFC 8439 uses `1` when block `0` derives a Poly1305 key; allows random-access seeking into 64-byte blocks) |
| `data` | `Byte[*]` or `Str` | Arbitrary-length plaintext or ciphertext (`Str` is UTF-8 encoded automatically) |
| **Returns** | `Byte[*]` | Encrypted or decrypted bytes of identical length to `data` |

#### Runnable Examples (String, Raw Bytes, & Seeking by Counter)

```oven
import std.crypto.ChaCha20
import std.text.Utf8

test "ChaCha20 string, binary, and counter-seeking usage":
  key   = hex"0001020304050607 08090a0b0c0d0e0f 1011121314151617 18191a1b1c1d1e1f"
  nonce = hex"00000000 0000004a 00000000"

  // 1. Encrypt a UTF-8 string directly and decode back
  ct_str = ChaCha20.encrypt(key, nonce, 1, "ProofOven stream test")
  assert(Utf8.decode(ChaCha20.decrypt(key, nonce, 1, ct_str)) == "ProofOven stream test")

  // 2. Encrypt arbitrary binary bytes
  raw = hex"deadbeef cafebabe 01234567 89abcdef"
  ct_bin = ChaCha20.encrypt(key, nonce, 1, raw)
  assert(ChaCha20.decrypt(key, nonce, 1, ct_bin) == raw)

  // 3. Different initial counter produces an independent 64-byte keystream block
  ct_blk2 = ChaCha20.encrypt(key, nonce, 2, raw)
  assert(ct_blk2 != ct_bin)
```

#### Further Reading

- [IETF RFC 8439 — ChaCha20 and Poly1305 for IETF Protocols](https://datatracker.ietf.org/doc/html/rfc8439)
- [D. J. Bernstein — ChaCha, a Variant of Salsa20 (2008)](https://cr.yp.to/chacha.html)

---

## 3. `OTP` (One-Time Pad)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(information-theoretic confidentiality ONLY if key is truly uniform, `len(k) >= len(m)`, and NEVER reused)* |
| **Required Assumptions** | None — Information-Theoretic (`IT`, unbounded adversary `runtime = inf`, `eps = 0`) |
| **Concrete Security** | Infinite classical & quantum confidentiality (`eps = 0`) for single-use uniform keys; **0 b** if key is reused (two-time pad) or non-uniform |
| **Standards & Industry Use** | Shannon (1949), Katz-Lindell §2.2; QKD key consumption (BB84), formal IT security teaching & MVP benchmark |
| **Known Attacks & Pitfalls** | **Two-time pad** (`c1 xor c2 = m1 xor m2`) completely breaks confidentiality; provides **zero integrity** (arbitrary ciphertext bit-flipping without an IT Wegman-Carter MAC) |
| **ProofOven Detection** | `oven attack --pillar proto` catches key/nonce reuse (`E_NONCE_REUSE`) and missing authentication (`W_KEY_OR_AUTH_BROKEN`); `oven bake` certifies `eps = 0` IT security in Lean 4 |
| **Recommended Replacement** | For practical multi-message encryption, use `ChaCha20` + `HMAC_SHA256` or `AES-GCM` |

#### API & Signatures

- Byte-slice XOR: `xor_bytes(pt, key)` (from `std.bytes`) or elementwise `pt xor key` on equal-length `Bits(n)` / `Byte[n]`
- Key sampling: `key <-$ uniform(Bits(n))` (draw a fresh uniform key of length `>= len(pt)` for **every** message)

#### Runnable Examples (Fixed Key, Random Sampling & Two-Time Pad Pitfall)

```oven
import std.bytes.xor_bytes
import std.dist.uniform

fn otp_enc(pt: Byte[*], key: Byte[*]) -> Byte[*]:
  assert(len(pt) == len(key), "OTP key length must equal message length")
  xor_bytes(pt, key)

test "One-Time Pad round-trip and two-time pad leak":
  m1  = hex"00112233 44556677 8899aabb ccddeeff"
  m2  = hex"11223344 55667788 99aabbcc ddeeff00"
  key = hex"ffeeddcc bbaa9988 77665544 33221100"

  c1 = otp_enc(m1, key)
  assert(otp_enc(c1, key) == m1)

  // Pitfall: reusing `key` leaks m1 xor m2 directly without knowing `key`!
  c2 = otp_enc(m2, key)
  assert(xor_bytes(c1, c2) == xor_bytes(m1, m2))
```

#### Further Reading

- [C. E. Shannon — Communication Theory of Secrecy Systems (Bell System Technical Journal, 1949)](https://ieeexplore.ieee.org/document/6769090)
- [Boneh & Shoup — Ch. 2: Encryption & Shannon's Theorem](https://toc.cryptobook.us/)
- [Katz & Lindell — Introduction to Modern Cryptography (Perfectly Secret Encryption)](https://www.cs.umd.edu/~jkatz/imc.html)

---

## 4. Planned Symmetric Primitives (`AES-GCM`, `SPECK`, `Ascon`)

### 4.1 `AES-GCM` *(Planned)*

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(planned stdlib AEAD)* |
| **Required Assumptions** | AES `PRP` + Information-Theoretic `GHASH` universal hash over `GF(2^128)` |
| **Concrete Security** | 128 b (AES-128-GCM) / 256 b (AES-256-GCM) classical · 64 b / 128 b quantum; 128 b GHASH tag |
| **Standards & Industry Use** | NIST SP 800-38D; TLS 1.3, IPsec, QUIC, cloud KMS |
| **Known Attacks & Pitfalls** | **Nonce reuse is catastrophic** (recovers GHASH authentication key `H` -> arbitrary forgeries + keystream XOR leak); short tags weaken authenticity |
| **ProofOven Detection** | `oven attack --pillar proto` flags nonce reuse (`E_NONCE_REUSE`); `oven bake` checks IND-CPA + INT-CTXT -> IND-CCA |
| **Recommended Replacement** | Until built-in `AES-GCM` lands, combine `ChaCha20` or `AES128` (CTR) with `HMAC_SHA256` (Encrypt-then-MAC) |

#### API & Signatures *(Planned)*

- `AES_GCM.seal(key, nonce, aad, pt) -> (ct, tag)`
- `AES_GCM.open(key, nonce, aad, ct, tag) -> Option(pt)`

#### Runnable Example *(Encrypt-then-MAC interim pattern)*

```oven
import std.crypto.{ChaCha20, HMAC_SHA256}

fn etm_seal(enc_key: Byte[32], mac_key: Byte[32], nonce: Byte[12], pt: Str) -> (Byte[*], Byte[32]):
  ct  = ChaCha20.encrypt(enc_key, nonce, 1, pt)
  tag = HMAC_SHA256(mac_key, ct)
  return (ct, tag)
```

#### Further Reading

- [NIST SP 800-38D — Recommendation for Galois/Counter Mode (GCM) and GMAC](https://csrc.nist.gov/pubs/sp/800/38/d/final)
- [Antoine Joux — Authentication Failures in NIST Version of GCM (Forbidden Attack)](https://csrc.nist.gov/csrc/media/projects/block-cipher-techniques/documents/bcm/comments/800-38-series-drafts/gcm/joux_comments.pdf)

### 4.2 `SPECK` *(Planned)*

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(128-bit key/block variants; planned ARX trail benchmark)* |
| **Required Assumptions** | SPECK ARX `PRP` |
| **Concrete Security** | 128 b classical / 64 b quantum for `SPECK-128/128`; 32/64-bit block variants are `LEGACY (DEPRECATED)` / benchmark-only |
| **Standards & Industry Use** | Beaulieu et al. (2013); primary academic ARX differential/linear trail benchmark |
| **Known Attacks & Pitfalls** | Small-block variants (`SPECK-32/64`, `SPECK-64/128`) suffer birthday collisions and reduced-round differential trails |
| **ProofOven Detection** | `oven attack --pillar bv` uses `proofoven-solver` `QF_BV` bit-blasting + Lipmaa-Moriai `xdp+` for differential trails |
| **Recommended Replacement** | Use `ChaCha20` or `AES128` (with MAC/AEAD) or `Ascon` for production lightweight encryption |

#### API & Signatures *(Planned)*

- `SPECK.encrypt_round(x: Word(32), y: Word(32), k: Word(32)) -> (Word(32), Word(32))`

#### Runnable Example *(User-defined SPECK round in `.oven`)*

```oven
fn speck64_round(x: Int, y: Int, k: Int) -> (Int, Int):
  m = 4294967296
  x1 = (((x >> 8) | ((x << 24) % m)) + y) % m
  x2 = x1 xor k
  y1 = (((y << 3) % m) | (y >> 29)) xor x2
  return (x2, y1)
```

#### Further Reading

- [Beaulieu et al. — The SIMON and SPECK Families of Lightweight Block Ciphers (ePrint 2013/404)](https://eprint.iacr.org/2013/404)
- [Lipmaa & Moriai — Efficient Algorithms for Computing Differential Properties of Addition (FSE 2001)](https://link.springer.com/chapter/10.1007/3-540-45473-X_28)

### 4.3 `Ascon-AEAD128` *(Planned)*

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(planned NIST lightweight AEAD)* |
| **Required Assumptions** | `Ascon-p` 320-bit permutation indifferentiability |
| **Concrete Security** | 128 b classical · ~64 b quantum (Grover key search) |
| **Standards & Industry Use** | NIST SP 800-232 (Lightweight Cryptography Standard); IoT & embedded constrained devices |
| **Known Attacks & Pitfalls** | Nonce reuse breaks confidentiality and allows state recovery in duplex sponge AEAD |
| **ProofOven Detection** | `oven attack --pillar sym` checks nonce reuse (`E_NONCE_REUSE`) and reduced-round permutation trails |
| **Recommended Replacement** | Use `ChaCha20` + `HMAC_SHA256` until built-in `Ascon` lands |

#### API & Signatures *(Planned)*

- `Ascon.seal(key: Byte[16], nonce: Byte[16], aad: Byte[*], pt: Byte[*]) -> (Byte[*], Byte[16])`
- `Ascon.open(key: Byte[16], nonce: Byte[16], aad: Byte[*], ct: Byte[*], tag: Byte[16]) -> Option(Byte[*])`

#### Runnable Example *(Sbox/diffusion prototype)*

```oven
fn ascon_sbox_bit(x0: Int, x1: Int, x2: Int, x3: Int, x4: Int) -> Int:
  (x0 xor x4) xor ((x1 xor 1) & x2)
```

#### Further Reading

- [NIST SP 800-232 — Ascon-Based Lightweight Cryptography Standards for Constrained Devices](https://csrc.nist.gov/pubs/sp/800/232/final)
- [Dobraunig, Eichlseder, Mendel & Schläffer — Ascon v1.2 Specification](https://ascon.iaik.tugraz.at/)
