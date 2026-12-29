# Symmetric Encryption (`AES128`, `AES_GCM`, `ChaCha20`, `ChaCha20_Poly1305`, `AES_CFB`/`OFB`/`CTR`, `SPECK`, `Ascon`, `OTP` & Tracing)

Block ciphers, authenticated encryption (AEAD), NIST confidentiality modes, stream ciphers, information-theoretic One-Time Pad, step-by-step subcomponent tracing, and concrete `#![forbid(unsafe_code)]` lightweight symmetric primitives (`SPECK` and NIST SP 800-232 `Ascon`).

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

- `AES128.encrypt(key: Byte[16], pt: Byte[16]) -> Byte[16]`
- `AES128.decrypt(key: Byte[16], ct: Byte[16]) -> Byte[16]`

> **Deprecation release (Phase 11 Step 8b):** the canonical order is key-first. Because `key` and
> `pt`/`ct` are both `Byte[16]`, positional calls are rejected during the deprecation release with
> `E_AMBIGUOUS_ARG_ORDER`; use explicit named arguments (`key = ...`, `pt = ...` / `ct = ...`).
> Key-first positional calls become legal one release later. Run
> `python3 scripts/codemod_step8b.py --rule arg-order-8b` to migrate existing call sites.

| Parameter | Type | Constraints / Notes |
| :--- | :--- | :--- |
| `key` | `Byte[16]` (or 16-byte `hex"..."`) | 128-bit AES key (must be exactly 16 bytes; comes **first**) |
| `pt` / `ct` | `Byte[16]` (or 16-byte `hex"..."`) | Single 128-bit AES block (must be exactly 16 bytes; comes **second**) |
| **Returns** | `Byte[16]` | 16-byte ciphertext or plaintext block |

#### Runnable Examples (Single Block & CTR Mode + Encrypt-then-MAC)

```oven
import std.crypto.AES128
import std.bytes.{to_bytes_be, xor_bytes}

test "NIST FIPS 197 AES-128 Appendix B (single block)":
  pt  = hex"3243f6a8 885a308d 313198a2 e0370734"
  key = hex"2b7e1516 28aed2a6 abf71588 09cf4f3c"
  ct  = AES128.encrypt(pt = pt, key = key)
  assert(ct == hex"3925841d 02dc09fb dc118597 196a0b32")
  assert(AES128.decrypt(ct = ct, key = key) == pt)

// Safe multi-block usage: AES-128-CTR + HMAC-SHA256 (Encrypt-then-MAC)
fn aes_ctr_block(key: Byte[16], nonce12: Byte[12], ctr: Nat, blk: Byte[16]) -> Byte[16]:
  counter_blk = nonce12 || to_bytes_be(ctr, 4)
  keystream   = AES128.encrypt(pt = counter_blk, key = key)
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
| **ProofOven Detection** | Static `oven check` reports `E_TYPE_NONCE_REUSE` for one-time key/nonce reuse through helpers, scheme methods, aliases, slices, and comprehensions/lambdas (interprocedural `OneTimeMask`/`UniqueNonce` summaries); `oven attack` / `oven bake` re-executes the flagged function or game on fresh random message pairs and emits a verified `BRK-25` witness when `c1 xor c2 == m1 xor m2` (or `c1 - c2 == m1 - m2 mod n`); the prover/Lean certificate certifies `eps = 0` IT security for sound OTP games |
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

## 4. `AES_GCM` (NIST SP 800-38D Authenticated Encryption)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(AEAD — provides confidentiality + integrity + AAD authentication when nonces are unique)* |
| **Required Assumptions** | AES-128 `PRP` + Information-Theoretic `GHASH` universal hash over `GF(2^128)` |
| **Concrete Security** | 128 b classical · 64 b quantum (Grover key search); 128 b GHASH authentication tag |
| **Standards & Industry Use** | NIST SP 800-38D; TLS 1.3, IPsec, QUIC, WireGuard/cloud KMS, hardware AES-NI + PCLMULQDQ |
| **Known Attacks & Pitfalls** | **Nonce reuse is catastrophic** (recovers GHASH authentication key `H` -> arbitrary forgeries + keystream XOR leak); always use a unique 96-bit (12-byte) nonce per message under a given key; verify tag in constant time before releasing plaintext (GHASH table lookups are not constant-time; metadata records `constant_time = false`) |
| **ProofOven Detection** | `oven attack --pillar proto` flags nonce reuse (`E_NONCE_REUSE`); `oven bake` models IND-CPA + INT-CTXT -> IND-CCA |
| **Recommended Replacement** | N/A — modern NIST AEAD standard (use `ChaCha20_Poly1305` for 256-bit key / 128-bit PQ symmetric margin or constant-time software) |

#### API & Signatures

- `AES_GCM.encrypt(key: Byte[16], nonce: Byte[*], aad: Byte[*] | Str, pt: Byte[*] | Str) -> (Byte[*], Byte[16])`
- `AES_GCM.decrypt(key: Byte[16], nonce: Byte[*], aad: Byte[*] | Str, ct: Byte[*], tag: Byte[16]) -> Byte[*]`

| Parameter | Type | Constraints / Notes |
| :--- | :--- | :--- |
| `key` | `Byte[16]` | Exactly 16 bytes (AES-128 key) |
| `nonce` | `Byte[*]` | 12-byte (96-bit) IV recommended per NIST SP 800-38D; **must be unique per `(key, msg)`** |
| `aad` | `Byte[*] \| Str` | Additional Authenticated Data (authenticated in GHASH, not encrypted; pass `""` or `hex""` if empty) |
| `pt` / `ct` | `Byte[*] \| Str` | Arbitrary-length plaintext or ciphertext |
| `tag` | `Byte[16]` | 16-byte (128-bit) GMAC authentication tag; verified in constant time (aborts with error on mismatch) |
| **Returns** | `(Byte[*], Byte[16])` / `Byte[*]` | `encrypt` returns `(ct, tag)`; `decrypt` returns `pt` or errors on tag mismatch |

#### Runnable Example (AEAD Seal, Open & AAD Binding)

```oven
import std.crypto.AES_GCM
import std.text.Utf8

test "NIST SP 800-38D AES-128-GCM round-trip":
  key   = hex"feffe9928665731c6d6a8f9467308308"
  nonce = hex"cafebabefacedbaddecaf888"
  aad   = "header:v1"
  pt    = "authenticated secret payload"

  (ct, tag) = AES_GCM.encrypt(key, nonce, aad, pt)
  assert(len(tag) == 16)
  dec = AES_GCM.decrypt(key, nonce, aad, ct, tag)
  assert(Utf8.decode(dec) == pt)
```

#### Further Reading

- [NIST SP 800-38D — Recommendation for Galois/Counter Mode (GCM) and GMAC](https://csrc.nist.gov/pubs/sp/800/38/d/final)
- [Antoine Joux — Authentication Failures in NIST Version of GCM (Forbidden Attack)](https://csrc.nist.gov/csrc/media/projects/block-cipher-techniques/documents/bcm/comments/800-38-series-drafts/gcm/joux_comments.pdf)

---

## 5. `ChaCha20_Poly1305` (RFC 8439 §2.8.2 Authenticated Encryption)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(AEAD — 256-bit key, constant-time Poly1305 tag verification)* |
| **Required Assumptions** | ChaCha20 `PRF` + Information-Theoretic Poly1305 one-time authenticator over `GF(2^130 - 5)` |
| **Concrete Security** | 256 b classical · 128 b quantum (Grover key search); 128 b Poly1305 authentication tag |
| **Standards & Industry Use** | IETF RFC 8439 §2.8.2; TLS 1.3 (`TLS_CHACHA20_POLY1305_SHA256`), WireGuard, OpenSSH, Signal |
| **Known Attacks & Pitfalls** | **Nonce reuse is catastrophic** (reuses one-time Poly1305 key `r`, allowing universal tag forgery + `pt1 xor pt2` recovery); 96-bit random nonces hit birthday collision at `2^48` messages (use a monotonic counter) |
| **ProofOven Detection** | `oven attack --pillar proto` flags nonce reuse (`E_NONCE_REUSE`); constant-time tag comparison is enforced internally |
| **Recommended Replacement** | N/A — recommended default AEAD for software implementations and 128-bit post-quantum symmetric margin |

#### API & Signatures

- `ChaCha20_Poly1305.encrypt(key: Byte[32], nonce: Byte[12], aad: Byte[*] | Str, pt: Byte[*] | Str) -> (Byte[*], Byte[16])`
- `ChaCha20_Poly1305.decrypt(key: Byte[32], nonce: Byte[12], aad: Byte[*] | Str, ct: Byte[*], tag: Byte[16]) -> Byte[*]`

| Parameter | Type | Constraints / Notes |
| :--- | :--- | :--- |
| `key` | `Byte[32]` | Exactly 32 bytes (256-bit key) |
| `nonce` | `Byte[12]` | Exactly 12 bytes (96-bit IETF nonce); **must be unique per message under `key`** |
| `aad` | `Byte[*] \| Str` | Additional Authenticated Data (authenticated, not encrypted) |
| `pt` / `ct` | `Byte[*] \| Str` | Arbitrary-length plaintext or ciphertext |
| `tag` | `Byte[16]` | 16-byte Poly1305 tag; verified in constant time (errors on mismatch) |
| **Returns** | `(Byte[*], Byte[16])` / `Byte[*]` | `encrypt` returns `(ct, tag)`; `decrypt` returns `pt` |

#### Runnable Example (RFC 8439 §2.8.2 AEAD Round-Trip)

```oven
import std.crypto.ChaCha20_Poly1305
import std.text.Utf8

test "RFC 8439 ChaCha20-Poly1305 AEAD seal and open":
  key   = hex"808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
  nonce = hex"070000004041424344454647"
  aad   = hex"50515253c0c1c2c3c4c5c6c7"
  pt    = "Ladies and Gentlemen of the class of '99"

  (ct, tag) = ChaCha20_Poly1305.encrypt(key, nonce, aad, pt)
  assert(len(tag) == 16)
  dec = ChaCha20_Poly1305.decrypt(key, nonce, aad, ct, tag)
  assert(Utf8.decode(dec) == pt)
```

#### Further Reading

- [IETF RFC 8439 — Section 2.8: AEAD_CHACHA20_POLY1305](https://datatracker.ietf.org/doc/html/rfc8439#section-2.8)
- [D. J. Bernstein — The Poly1305-AES Message-Authentication Code (FSE 2005)](https://cr.yp.to/mac.html)

---

## 6. NIST SP 800-38A Confidentiality Modes (`AES_CFB`, `AES_OFB`, `AES_CTR`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(confidentiality ONLY — malleable without a MAC; MUST pair with `HMAC_SHA256` / `AES_CMAC` or use AEAD)* |
| **Required Assumptions** | AES-128 `PRP` + unpredictable IV (`CFB`/`OFB`) or unique counter block (`CTR`) |
| **Concrete Security** | 128 b classical · 64 b quantum (Grover key search) for IND-CPA; **0 b IND-CCA** without authentication |
| **Standards & Industry Use** | NIST SP 800-38A (`CFB-128`, `OFB-128`, `CTR-128`); legacy transport/storage protocols, streaming encryption |
| **Known Attacks & Pitfalls** | **No integrity protection** — flipping bits in ciphertext flips corresponding plaintext bits (`OFB`/`CTR`) or corrupts the next block (`CFB`); **IV/counter reuse** in `OFB`/`CTR` immediately leaks `pt1 xor pt2`; predictable IVs break IND-CPA in `CFB` |
| **ProofOven Detection** | `oven lint` / `oven attack` emits **`W_AN_ENC_WITHOUT_MAC`** when used without a MAC/AEAD and flags repeated IVs/nonces (`E_NONCE_REUSE`) |
| **Recommended Replacement** | Prefer `AES_GCM` or `ChaCha20_Poly1305` for authenticated encryption, or combine `AES_CTR` with `HMAC_SHA256` / `AES_CMAC` (Encrypt-then-MAC) |

#### API & Signatures

- `AES_CFB.encrypt(key: Byte[16], iv: Byte[16], data: Byte[*] | Str) -> Byte[*]`
- `AES_CFB.decrypt(key: Byte[16], iv: Byte[16], data: Byte[*]) -> Byte[*]`
- `AES_OFB.encrypt(key: Byte[16], iv: Byte[16], data: Byte[*] | Str) -> Byte[*]`
- `AES_OFB.decrypt(key: Byte[16], iv: Byte[16], data: Byte[*]) -> Byte[*]`
- `AES_CTR.encrypt(key: Byte[16], iv: Byte[16], data: Byte[*] | Str) -> Byte[*]`
- `AES_CTR.decrypt(key: Byte[16], iv: Byte[16], data: Byte[*]) -> Byte[*]`

> **Deprecation release (Phase 11 Step 8b):** key-first positional order is canonical, but because
> `key`, `iv`, and `data` are all byte strings, positional calls are rejected with
> `E_AMBIGUOUS_ARG_ORDER` during the deprecation release. Pass named arguments
> (`key = ...`, `iv = ...`, `data = ...`, or the aliases `pt = ...` / `ct = ...` for `data`); key-first
> positional calls become legal one release later.

| Parameter | Type | Constraints / Notes |
| :--- | :--- | :--- |
| `key` | `Byte[16]` | Exactly 16 bytes (AES-128 key; comes **first**) |
| `iv` | `Byte[16]` | 16-byte initialization vector (`CFB`/`OFB`) or initial 128-bit counter block (`CTR`; comes **second**) |
| `data` | `Byte[*] \| Str` | Arbitrary-length plaintext or ciphertext (comes **third**; named alias `pt`/`ct` accepted for encryption/decryption) |
| **Returns** | `Byte[*]` | Encrypted or decrypted bytes of identical length to `data` |

#### Runnable Example (CFB, OFB & CTR + Encrypt-then-MAC)

```oven
import std.crypto.{AES_CFB, AES_OFB, AES_CTR, AES_CMAC}
import std.text.Utf8

test "NIST SP 800-38A AES-128 CFB, OFB, and CTR round-trips":
  key = hex"2b7e151628aed2a6abf7158809cf4f3c"
  iv  = hex"000102030405060708090a0b0c0d0e0f"
  msg = "Confidentiality-only mode -- pair with MAC!"

  c_cfb = AES_CFB.encrypt(data = msg, key = key, iv = iv)
  assert(Utf8.decode(AES_CFB.decrypt(data = c_cfb, key = key, iv = iv)) == msg)

  c_ofb = AES_OFB.encrypt(data = msg, key = key, iv = iv)
  assert(Utf8.decode(AES_OFB.decrypt(data = c_ofb, key = key, iv = iv)) == msg)

  c_ctr = AES_CTR.encrypt(data = msg, key = key, iv = iv)
  assert(Utf8.decode(AES_CTR.decrypt(data = c_ctr, key = key, iv = iv)) == msg)

  // Always authenticate confidentiality-only ciphertexts (e.g., Encrypt-then-MAC)
  mac_k = hex"f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"
  tag   = AES_CMAC.mac(key = mac_k, msg = iv || c_ctr)
  assert(AES_CMAC.verify(key = mac_k, msg = iv || c_ctr, tag = tag))
```

#### Further Reading

- [NIST SP 800-38A — Recommendation for Block Cipher Modes of Operation](https://csrc.nist.gov/pubs/sp/800/38/a/final)
- [Bellare & Namprempre — Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm (ASIACRYPT 2000)](https://eprint.iacr.org/2000/025)

---

## 7. Step-by-Step Subcomponent Tracing (`AES128_trace`, `ChaCha20_trace`)

ProofOven supports opt-in, zero-overhead subcomponent tracing for symmetric primitives — both programmatically via `*_trace` helpers and from the CLI via `oven trace --into-primitives` (which emits per-round trace events such as `primitive.aes128.round` without penalizing normal `AES128` / `ChaCha20` execution).

#### API & Signatures

- `AES128_trace(key: Byte[16], pt: Byte[16]) -> Map`
  - Returns a map with:
    - `"ciphertext"`: `Byte[16]` (matches `AES128.encrypt(key = key, pt = pt)` bit-for-bit)
    - `"initial_state"`: `Byte[16]` (state after initial `AddRoundKey` with `round_keys[0]`)
    - `"round_keys"`: `Byte[16][11]` (expanded FIPS 197 key schedule `K_0..K_10`)
    - `"rounds"`: list of 10 round maps (`1..=10`), each containing `"round"`, `"after_sub_bytes"`, `"after_shift_rows"`, `"after_mix_columns"`, and `"after_add_round_key"`
- `ChaCha20_trace(key: Byte[32], nonce: Byte[12], counter: Nat) -> Map`
  - Returns a map with:
    - `"keystream"`: `Byte[64]` (64-byte RFC 8439 keystream block matching `ChaCha20.encrypt(key, nonce, counter, zeros64)`)
    - `"initial_state"`: `Int[16]` (initial 4x4 matrix of 32-bit little-endian words)
    - `"double_rounds"`: `Int[16][10]` (16-word state snapshot after each of the 10 column+diagonal double rounds)

#### Runnable Example (Inspecting AES-128 & ChaCha20 Round States)

```oven
import std.crypto.{AES128, AES128_trace, ChaCha20_trace}

test "Step-by-step AES128_trace and ChaCha20_trace":
  // 1. FIPS 197 Appendix B traced block
  pt  = hex"3243f6a8 885a308d 313198a2 e0370734"
  key = hex"2b7e1516 28aed2a6 abf71588 09cf4f3c"
  t_aes = AES128_trace(pt = pt, key = key)
  assert(t_aes.ciphertext == AES128.encrypt(pt = pt, key = key))
  assert(len(t_aes.round_keys) == 11)
  assert(len(t_aes.rounds) == 10)
  assert(t_aes.rounds[9].after_add_round_key == t_aes.ciphertext)

  // 2. RFC 8439 ChaCha20 10-double-round trace
  k32 = hex"0001020304050607 08090a0b0c0d0e0f 1011121314151617 18191a1b1c1d1e1f"
  n12 = hex"00000009 0000004a 00000000"
  t_cc = ChaCha20_trace(k32, n12, 1)
  assert(len(t_cc.keystream) == 64)
  assert(len(t_cc.initial_state) == 16)
  assert(len(t_cc.double_rounds) == 10)
```

---

## 8. Lightweight Symmetric Primitives (`SPECK`, `Ascon`)

Both `SPECK` and `Ascon` ship as concrete, pure-Rust `#![forbid(unsafe_code)]`, `wasm32`-compatible implementations under `std.crypto.{SPECK, Ascon}`.

### 8.1 `SPECK` (ARX Lightweight Block Cipher Family)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(concrete `#![forbid(unsafe_code)]` for `SPECK-128/128`; `SPECK-32/64` & `SPECK-64/128` are benchmark/educational small-block variants)* |
| **Required Assumptions** | SPECK ARX `PRP` |
| **Concrete Security** | 128 b classical / 64 b quantum for `SPECK-128/128`; 32/64-bit block variants are `LEGACY (DEPRECATED)` / ARX trail benchmark-only |
| **Standards & Industry Use** | Beaulieu et al. (2013); canonical academic ARX differential/linear trail cryptanalysis benchmark |
| **Known Attacks & Pitfalls** | Small-block variants (`SPECK-32/64`, `SPECK-64/128`) suffer birthday collisions and reduced-round differential trails; as a raw block cipher, always pair `SPECK-128/128` with a safe mode + MAC/AEAD |
| **ProofOven Detection** | `oven attack --pillar bv` uses `proofoven-solver` `QF_BV` bit-blasting + Lipmaa-Moriai `xdp+` for ARX differential trail search |
| **Recommended Replacement** | Use `Ascon`, `ChaCha20_Poly1305`, or `AES_GCM` for production lightweight authenticated encryption |

#### API & Signatures

- `SPECK.encrypt(key: Byte[16], pt: Byte[16]) -> Byte[16]` / `SPECK.decrypt(key: Byte[16], ct: Byte[16]) -> Byte[16]` *(default `SPECK-128/128`; positional calls require named arguments during the Step 8b deprecation release)*
- `SPECK.encrypt_32_64(key: Byte[8], pt: Byte[4]) -> Byte[4]` / `SPECK.decrypt_32_64(key: Byte[8], ct: Byte[4]) -> Byte[4]` *(22 rounds, 32-bit block / 64-bit key)*
- `SPECK.encrypt_64_128(key: Byte[16], pt: Byte[8]) -> Byte[8]` / `SPECK.decrypt_64_128(key: Byte[16], ct: Byte[8]) -> Byte[8]` *(27 rounds, 64-bit block / 128-bit key)*
- `SPECK.encrypt_128_128(key: Byte[16], pt: Byte[16]) -> Byte[16]` / `SPECK.decrypt_128_128(key: Byte[16], ct: Byte[16]) -> Byte[16]` *(32 rounds, 128-bit block / 128-bit key)*

#### Runnable Example (SPECK-128/128, SPECK-64/128 & SPECK-32/64 Round-Trips)

```oven
import std.crypto.SPECK

test "SPECK-128/128, SPECK-64/128, and SPECK-32/64 round-trips":
  // 1. Default SPECK-128/128 (16-byte key, 16-byte block)
  k128 = hex"0f0e0d0c0b0a0908 0706050403020100"
  p128 = hex"6c61766975716520 7469206564616d20"
  c128 = SPECK.encrypt(key = k128, pt = p128)
  assert(c128 == SPECK.encrypt_128_128(key = k128, pt = p128))
  assert(SPECK.decrypt(key = k128, ct = c128) == p128)

  // 2. SPECK-64/128 (16-byte key, 8-byte block)
  p64 = hex"3b726574 7475432d"
  c64 = SPECK.encrypt_64_128(key = k128, pt = p64)
  assert(SPECK.decrypt_64_128(key = k128, ct = c64) == p64)

  // 3. SPECK-32/64 (8-byte key, 4-byte block)
  k64 = hex"19181110 09080100"
  p32 = hex"6574694c"
  c32 = SPECK.encrypt_32_64(key = k64, pt = p32)
  assert(SPECK.decrypt_32_64(key = k64, ct = c32) == p32)
```

#### Further Reading

- [Beaulieu et al. — The SIMON and SPECK Families of Lightweight Block Ciphers (ePrint 2013/404)](https://eprint.iacr.org/2013/404)
- [Lipmaa & Moriai — Efficient Algorithms for Computing Differential Properties of Addition (FSE 2001)](https://link.springer.com/chapter/10.1007/3-540-45473-X_28)

### 8.2 `Ascon` (NIST SP 800-232 `Ascon-AEAD128` & `Ascon-Hash256`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(concrete `#![forbid(unsafe_code)]` NIST SP 800-232 lightweight AEAD + 256-bit sponge hash)* |
| **Required Assumptions** | `Ascon-p` 320-bit permutation indifferentiability |
| **Concrete Security** | 128 b classical · ~64 b quantum (Grover key search) for AEAD; 128 b collision / 256 b preimage for `Ascon.hash` |
| **Standards & Industry Use** | NIST SP 800-232 (Lightweight Cryptography Standard); IoT, embedded microcontrollers, constrained AEAD + hashing |
| **Known Attacks & Pitfalls** | Nonce reuse breaks confidentiality and allows state recovery in duplex sponge AEAD; constant-time tag verification rejects forged tags/AAD with `None` |
| **ProofOven Detection** | `oven attack --pillar sym` checks nonce reuse (`E_NONCE_REUSE`) and reduced-round permutation trails |
| **Recommended Replacement** | N/A — NIST-standardized lightweight AEAD & hash (use `ChaCha20_Poly1305` when 256-bit keys / 128-bit PQ symmetric margin are needed) |

#### API & Signatures

- `Ascon.encrypt(key: Byte[16], nonce: Byte[16], aad: Byte[*] | Str, pt: Byte[*] | Str) -> (Byte[*], Byte[16])` — authenticates `aad` and encrypts `pt`, returning `(ct, tag)`
- `Ascon.decrypt(key: Byte[16], nonce: Byte[16], aad: Byte[*] | Str, ct: Byte[*], tag: Byte[16]) -> Byte[*] | None` — verifies the 16-byte tag in constant time; returns plaintext bytes on success or `None` on mismatch/tampering
- `Ascon.hash(msg: Byte[*] | Str) -> Byte[32]` — computes a 32-byte (256-bit) Ascon-Hash256 sponge digest

#### Runnable Example (`Ascon-AEAD128` Seal/Open, Tamper Rejection & `Ascon.hash`)

```oven
import std.crypto.Ascon
import std.text.Utf8

test "NIST SP 800-232 Ascon-AEAD128 and Ascon-Hash256":
  key   = hex"0001020304050607 08090a0b0c0d0e0f"
  nonce = hex"1011121314151617 18191a1b1c1d1e1f"
  aad   = "iot-frame:01"
  msg   = "lightweight authenticated sensor reading"

  (ct, tag) = Ascon.encrypt(key, nonce, aad, msg)
  assert(len(tag) == 16)

  pt = Ascon.decrypt(key, nonce, aad, ct, tag)
  assert(Utf8.decode(pt) == msg)

  // Tampered AAD or tag returns None
  assert(Ascon.decrypt(key, nonce, "iot-frame:99", ct, tag) == None)

  // 256-bit Ascon sponge digest
  digest = Ascon.hash(msg)
  assert(len(digest) == 32)
```

#### Further Reading

- [NIST SP 800-232 — Ascon-Based Lightweight Cryptography Standards for Constrained Devices](https://csrc.nist.gov/pubs/sp/800/232/final)
- [Dobraunig, Eichlseder, Mendel & Schläffer — Ascon v1.2 Specification](https://ascon.iaik.tugraz.at/)
