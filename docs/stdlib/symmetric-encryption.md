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

- `AES128.encrypt(key: Byte[16], block: Byte[16]) -> Byte[16]`
- `AES128.decrypt(key: Byte[16], block: Byte[16]) -> Byte[16]`

#### Runnable Example

```oven
import std.crypto.AES128

test "NIST FIPS 197 AES-128 Appendix B":
  key = hex"2b7e1516 28aed2a6 abf71588 09cf4f3c"
  pt  = hex"3243f6a8 885a308d 313198a2 e0370734"
  ct  = AES128.encrypt(key, pt)
  assert(ct == hex"3925841d 02dc09fb dc118597 196a0b32")
  assert(AES128.decrypt(key, ct) == pt)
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

- `ChaCha20.encrypt(key: Byte[32], nonce: Byte[12], counter: Nat, pt: Byte[*] | Str) -> Byte[*]`
- `ChaCha20.decrypt(key: Byte[32], nonce: Byte[12], counter: Nat, ct: Byte[*]) -> Byte[*]`

#### Runnable Example

```oven
import std.crypto.ChaCha20

test "ChaCha20 round-trip":
  key   = hex"0001020304050607 08090a0b0c0d0e0f 1011121314151617 18191a1b1c1d1e1f"
  nonce = hex"00000000 0000004a 00000000"
  ct = ChaCha20.encrypt(key, nonce, 1, "ProofOven stream test")
  pt = ChaCha20.decrypt(key, nonce, 1, ct)
  assert(len(pt) == len(ct))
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

- Direct XOR construction over equal-length `Bits(n)` / `Byte[n]` (`ct = pt xor key`, `pt = ct xor key`)

#### Runnable Example

```oven
import std.dist.uniform

fn otp_enc(pt: Byte[16], key: Byte[16]) -> Byte[16]:
  pt xor key

fn otp_dec(ct: Byte[16], key: Byte[16]) -> Byte[16]:
  ct xor key

test "One-Time Pad round-trip":
  pt  = hex"00112233 44556677 8899aabb ccddeeff"
  key = hex"ffeeddcc bbaa9988 77665544 33221100"
  assert(otp_dec(otp_enc(pt, key), key) == pt)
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
