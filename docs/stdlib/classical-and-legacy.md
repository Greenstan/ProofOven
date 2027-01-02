# Classical & Legacy Schemes (`std.classical.*` & `std.legacy.*`)

ProofOven includes educational classical ciphers (`std.classical.*`) and historical broken/deprecated schemes (`std.legacy.*`) **solely for pedagogy, historical auditing, and automated cryptanalysis testing (`oven attack`)**.

### Built-In Compiler Guardrails (`oven attack` vs `oven bake`)

- **`oven attack` requires no claim:** Running `oven attack` against `.oven` cipher functions executes the user's code directly inside `proofoven-eval` (with zero function-name triggers) and emits independently verified key-recovery or distinguisher witnesses (`🔥 BURNT`, `reexecuted_verified: true`).
- **`oven bake` is claim-gated:** Files that declare no security claims, theorems, protocols with security clauses, `zk_tx` contracts, or explicit `claim: S is N` scheme notion claims return `○ NO CLAIMS` (`W_BAKE_NO_CLAIMS`) rather than vacuous `PROOFED`/`BAKED` or claimless `BURNT`. Any attack found without a covering claim reports `W_UNCLAIMED_ATTACK_FOUND`.
- **Property-dependent legacy hash burning:** Importing or invoking a `TOY (EDUCATIONAL)` or `BROKEN` primitive triggers **`W_BROKEN_PRIMITIVE`** (upgraded to an error under `--strict`). Under `oven bake`, legacy hashes (`MD5`, `SHA1`, `CRC32`) escalate to **`E_BROKEN_PRIMITIVE`** (`🔥 BURNT`) when used in a security-critical role (such as commitments, signatures, MACs, or theorems `assuming CRHF`/`ROM`/`PRF`), whereas non-critical usage (such as public AAD) emits **`W_BROKEN_PRIMITIVE`** unless `--strict` is set.
- **Legacy deprecated primitives:** Importing or invoking a `LEGACY (DEPRECATED)` scheme triggers **`W_LEGACY_PRIMITIVE`** with a concrete migration recipe (escalating to `E_LEGACY_PRIMITIVE_WEAK` / `⚠ BURNT (WEAK)` inside claimed protocols under `oven bake`).

---

## 1. Classical Educational Ciphers (`std.classical.*`)

### 1.1 `Caesar` (`std.classical.Caesar`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `TOY (EDUCATIONAL)` |
| **Required Assumptions** | None — trivially broken |
| **Concrete Security** | `0 b — broken` (keyspace size 26, `< 5` bits) |
| **Standards & Industry Use** | Historical / Katz-Lindell §1.1 classroom example ONLY — NEVER use in software |
| **Known Attacks & Pitfalls** | 26-key exhaustive search and English unigram frequency analysis recover the key in `< 1 ms` |
| **ProofOven Detection** | `oven attack --pillar sym` emits **`BRK-19`** (`🔥 BURNT`) with recovered shift `k`; `oven check` emits **`W_BROKEN_PRIMITIVE`** in protocols |
| **Recommended Replacement** | `ChaCha20` + `HMAC_SHA256` or `AES128` (in an authenticated mode) |

#### API & Signatures

- `std.classical.Caesar.encrypt(pt, shift)` / `std.classical.Caesar.decrypt(ct, shift)`
- Custom inline form: `caesar_enc(pt: Z_26[*], k: Z_26) -> Z_26[*]` / `caesar_dec(ct: Z_26[*], k: Z_26) -> Z_26[*]`

#### Runnable Example

```oven
import std.text.Alpha26

fn caesar_enc(pt: Z_26[*], k: Z_26) -> Z_26[*]:
  [ (c + k) % 26 | c in pt ]

fn caesar_dec(ct: Z_26[*], k: Z_26) -> Z_26[*]:
  [ (c - k + 26) % 26 | c in ct ]

test "Caesar educational round-trip (broken by BRK-19)":
  ct = caesar_enc(Alpha26("HELLO"), 3)
  assert(Alpha26.decode(ct) == "KHOOR")
  assert(Alpha26.decode(caesar_dec(ct, 3)) == "HELLO")
```

#### Further Reading

- [Katz & Lindell — Ch. 1: Classical Cryptography and Their Cryptanalysis](https://www.cs.umd.edu/~jkatz/imc.html)
- [Wikipedia — Frequency Analysis & Shift Ciphers](https://en.wikipedia.org/wiki/Frequency_analysis)

### 1.2 `Vigenere`, `Affine`, `Substitution`, `Hill` & `OTP` (`std.classical.*`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `TOY (EDUCATIONAL)` |
| **Required Assumptions** | None — trivially broken (`OTP` is IT-secure ONLY for single-use uniform keys, never reuse!) |
| **Concrete Security** | `0 b — broken` (`Vigenere`, `Affine`, `Substitution`, `Hill`) |
| **Standards & Industry Use** | Historical / Katz-Lindell §1.2 classroom examples ONLY — NEVER use in software |
| **Known Attacks & Pitfalls** | Kasiski/Friedman + chi-squared breaks `Vigenere`; known-plaintext linear algebra breaks `Affine` and `Hill`; frequency/hill-climbing breaks `Substitution` |
| **ProofOven Detection** | `oven attack --pillar sym` emits **`BRK-20`** for repeating-key Vigenere (1-query language-agnostic CPA distinguisher/key recovery in `proofoven-eval`, plus offline IoC/chi-squared recovery); `oven check` emits **`W_BROKEN_PRIMITIVE`** |
| **Recommended Replacement** | `ChaCha20` + `HMAC_SHA256` or `AES128` (in an authenticated mode) |

#### API & Signatures

- `std.classical.Vigenere.{encrypt, decrypt}`
- `std.classical.Affine.{encrypt, decrypt}`
- `std.classical.Substitution.{encrypt, decrypt}`
- `std.classical.Hill.{encrypt, decrypt}`
- `std.classical.OTP.{encrypt, decrypt}`

#### Runnable Example

```oven
import std.text.Alpha26

fn vigenere_enc(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  [ (pt[i] + key[i % len(key)]) % 26 | i in 0..len(pt) ]

test "Vigenere educational vector (broken by BRK-20)":
  ct = vigenere_enc(Alpha26("ATTACK"), Alpha26("KEY"))
  assert(Alpha26.decode(ct) == "KXRYGI")
```

#### Further Reading

- [Wikipedia — Kasiski Examination & Index of Coincidence](https://en.wikipedia.org/wiki/Kasiski_examination)
- [Katz & Lindell — Ch. 1.3: Cryptanalysis of Vigenère and Substitution Ciphers](https://www.cs.umd.edu/~jkatz/imc.html)

### 1.3 `RailFence` (`std.classical.RailFence`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `TOY (EDUCATIONAL)` |
| **Required Assumptions** | None — trivially broken transposition cipher |
| **Concrete Security** | `0 b — broken` (keyspace is bounded by message length `rails <= len(pt)`, preserving exact character frequencies) |
| **Standards & Industry Use** | Historical / classroom transposition example ONLY — NEVER use in software |
| **Known Attacks & Pitfalls** | Exhaustive rail-count search (`2..len(pt)`) + bigram/anagram scoring breaks `RailFence` in `< 1 ms`; unigram letter frequencies are completely unchanged |
| **ProofOven Detection** | `oven check` emits **`W_BROKEN_PRIMITIVE`** when used in protocols |
| **Recommended Replacement** | `ChaCha20_Poly1305` or `AES_GCM` |

#### API & Signatures

- `std.classical.RailFence.encrypt(pt: Str | Byte[*], rails: Nat) -> Str | Byte[*]`
- `std.classical.RailFence.decrypt(ct: Str | Byte[*], rails: Nat) -> Str | Byte[*]`

#### Runnable Example

```oven
import std.classical.RailFence

test "RailFence educational transposition round-trip":
  ct = RailFence.encrypt("WEAREDISCOVEREDRUNATONCE", 3)
  assert(ct == "WECRUOERDSOEERNTNEAIVDAC")
  assert(RailFence.decrypt(ct, 3) == "WEAREDISCOVEREDRUNATONCE")
```

#### Further Reading

- [Wikipedia — Rail Fence Cipher](https://en.wikipedia.org/wiki/Rail_fence_cipher)

---

## 2. Broken Historical Primitives (`std.legacy.*`)

### 2.1 `DES` (56-bit Data Encryption Standard)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `BROKEN` |
| **Required Assumptions** | None — keyspace exhaustively searchable; 64-bit block vulnerable to birthday attacks |
| **Concrete Security** | `0 b — broken` (56-bit key cracked in hours on commodity FPGAs; 64-bit Sweet32 birthday at `2^32` blocks; reduced-round DC/LC trails) |
| **Standards & Industry Use** | Withdrawn FIPS 46-3 (superseded by AES in 2001); retained ONLY for reduced-round differential/linear cryptanalysis benchmarks |
| **Known Attacks & Pitfalls** | Exhaustive 56-bit brute force (EFF Deep Crack / COPACOBANA), Biham-Shamir differential cryptanalysis, Matsui linear cryptanalysis (`2^43` known plaintexts), Sweet32 |
| **ProofOven Detection** | `oven check` / `oven bake` emits **`W_BROKEN_PRIMITIVE`**; `oven attack --pillar sym` finds differential/linear trails |
| **Recommended Replacement** | `AES128` (with AEAD/MAC) or `ChaCha20` + `HMAC_SHA256` |

#### API & Signatures

- `std.legacy.DES.encrypt(key_56, block_64)` *(benchmark & cryptanalysis use only)*

#### Runnable Example *(Feistel structure demo)*

```oven
fn feistel_step(l: Int, r: Int, f_val: Int) -> (Int, Int):
  (r, l xor f_val)

test "Feistel involution sanity":
  (l1, r1) = feistel_step(0x1234, 0x5678, 0xabcd)
  (r0, l0) = feistel_step(r1, l1, 0xabcd)
  assert(l0 == 0x1234 and r0 == 0x5678)
```

#### Further Reading

- [Biham & Shamir — Differential Cryptanalysis of DES-like Cryptosystems (CRYPTO 1990)](https://link.springer.com/chapter/10.1007/3-540-38424-3_1)
- [Mitsuru Matsui — Linear Cryptanalysis Method for DES Cipher (EUROCRYPT 1993)](https://link.springer.com/chapter/10.1007/3-540-48285-7_33)
- [NIST SP 800-131A Rev. 2 — Transitioning the Use of Cryptographic Algorithms and Key Lengths](https://csrc.nist.gov/pubs/sp/800/131/a/r2/final)

### 2.2 `MD5`, `SHA1` & `CRC32`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `BROKEN` |
| **Required Assumptions** | None — practical chosen-prefix collisions demonstrated (`MD5`/`SHA1`); `CRC32` is a linear non-cryptographic checksum |
| **Concrete Security** | `0 b — broken` for collision resistance (`MD5`: seconds; `SHA1`: `< 2^63` SHAttered/Shambles; `CRC32`: trivial linear forgery) |
| **Standards & Industry Use** | Deprecated by NIST SP 800-131A, IETF RFC 6151 / RFC 9155; forbidden for signatures, certificates, and integrity |
| **Known Attacks & Pitfalls** | Wang et al. modular differential collisions (`MD5`), Flame malware rogue CA attack, SHAttered PDF collision (`SHA1`), linear forgery (`CRC32`), length-extension attacks |
| **ProofOven Detection** | `oven check` / `oven lint` emits **`W_BROKEN_PRIMITIVE`**; `oven bake` escalates to **`E_BROKEN_PRIMITIVE`** (`🔥 BURNT`) in security-critical roles (commitments, signatures, MACs, or `assuming CRHF`/`ROM`/`PRF`) and keeps **`W_BROKEN_PRIMITIVE`** for non-critical roles like public AAD unless `--strict` is set |
| **Recommended Replacement** | `SHA256`, `SHA3_256`, or `BLAKE3` (and `HMAC_SHA256` for MACs) |

#### API & Signatures

- `std.legacy.MD5(msg)` / `std.legacy.SHA1(msg)` / `std.legacy.CRC32(msg)` *(all emit `W_BROKEN_PRIMITIVE`)*

#### Runnable Example *(Policy detector blocking MD5)*

```oven
attack_model NoBrokenHash on all:
  code = "E_ATK_BROKEN_HASH"
  severity = "error"
  forbid = ["MD5", "SHA1"]
  repair_hint = "Replace MD5/SHA1 with SHA256, SHA3_256, or BLAKE3."
```

#### Further Reading

- [SHAttered — The First Practical SHA-1 Collision (Stevens et al., CRYPTO 2017)](https://shattered.io/)
- [Leurent & Peyrin — SHA-1 is a Shambles: First Chosen-Prefix Collision on SHA-1 (ePrint 2020/014)](https://eprint.iacr.org/2020/014)
- [IETF RFC 6151 — Updated Security Considerations for MD5](https://datatracker.ietf.org/doc/html/rfc6151)
- [IETF RFC 9155 — Deprecating MD5 and SHA-1 Signature Hashes in TLS](https://datatracker.ietf.org/doc/html/rfc9155)

### 2.3 `ECB` Mode, `RC4` & `TextbookRSA`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `BROKEN` |
| **Required Assumptions** | None — fail IND-CPA (`ECB`, `TextbookRSA`) or suffer severe keystream biases (`RC4`) |
| **Concrete Security** | `0 b — broken` (deterministic encryption leaks plaintext equality immediately; RC4 biases recover plaintext cookies/passwords) |
| **Standards & Industry Use** | Forbidden in TLS 1.3 (RFC 7465 bans RC4), NIST SP 800-38A warns against ECB; `TextbookRSA` is purely pedagogical |
| **Known Attacks & Pitfalls** | `ECB`: identical plaintext blocks produce identical ciphertext blocks (ECB Penguin); `RC4`: Fluhrer-Mantin-Shamir, Mantin/AlFardan biases; `TextbookRSA`: deterministic, multiplicative malleability, Hastad `e = 3` broadcast cube-root attack |
| **ProofOven Detection** | `oven attack --pillar sym` emits **`BRK-ECB`** (`🔥 BURNT`); `--pillar nt` runs Hastad/Coppersmith on textbook RSA; `oven check` emits **`W_BROKEN_PRIMITIVE`** |
| **Recommended Replacement** | `ChaCha20` + `HMAC_SHA256` / `AES-GCM` for symmetric; `MLKEM` (or `RSA-OAEP` >= 3072 b) for public-key |

#### API & Signatures

- `std.legacy.AES_ECB.{encrypt, decrypt}`
- `std.legacy.RC4.{encrypt, decrypt}`
- `std.legacy.TextbookRSA.{encrypt, decrypt}` *(all trigger `W_BROKEN_PRIMITIVE`)*

#### Runnable Example *(ECB block-leak demonstration)*

```oven
import std.crypto.AES128

fn ecb_encrypt_two_blocks(key: Byte[16], b1: Byte[16], b2: Byte[16]) -> (Byte[16], Byte[16]):
  // BROKEN: identical blocks produce identical ciphertexts (caught by BRK-ECB)
  (AES128.encrypt(key = key, pt = b1), AES128.encrypt(key = key, pt = b2))

test "ECB leaks equal plaintext blocks":
  k = hex"00010203 04050607 08090a0b 0c0d0e0f"
  b = hex"11111111 11111111 11111111 11111111"
  (c1, c2) = ecb_encrypt_two_blocks(k, b, b)
  assert(c1 == c2)
```

#### Further Reading

- [IETF RFC 7465 — Prohibiting RC4 Cipher Suites](https://datatracker.ietf.org/doc/html/rfc7465)
- [NIST SP 800-38A — Recommendation for Block Cipher Modes of Operation](https://csrc.nist.gov/pubs/sp/800/38/a/final)
- [Dan Boneh — Twenty Years of Attacks on the RSA Cryptosystem (Textbook RSA & Håstad)](https://crypto.stanford.edu/~dabo/papers/RSA-survey.pdf)

### 2.4 `DoubleDES` (`std.legacy.DoubleDES`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `BROKEN` |
| **Required Assumptions** | None — Meet-in-the-Middle (MitM) reduces 112-bit keyspace to ~57-bit effective work |
| **Concrete Security** | `~57 b` effective classical security (Meet-in-the-Middle: `2^57` DES ops + `2^56` table entries, NOT 112-bit); 64-bit block Sweet32 birthday at `2^32` blocks |
| **Standards & Industry Use** | Never standardized (classic counterexample motivating Triple-DES / AES; Katz-Lindell & Boneh-Shoup pedagogy) |
| **Known Attacks & Pitfalls** | **Meet-in-the-Middle (Diffie & Hellman, 1977):** given 2 known `(pt, ct)` pairs, precompute `E_{k1}(pt)` for all `2^56` keys `k1` and match against `D_{k2}(ct)` in `~2^57` work instead of `2^112` |
| **ProofOven Detection** | `oven check` / `oven bake` emits **`W_BROKEN_PRIMITIVE`** |
| **Recommended Replacement** | `AES_GCM` or `ChaCha20_Poly1305` |

#### API & Signatures

- `std.legacy.DoubleDES.encrypt(block: Byte[8], k1: Byte[8], k2: Byte[8]) -> Byte[8]`
- `std.legacy.DoubleDES.decrypt(block: Byte[8], k1: Byte[8], k2: Byte[8]) -> Byte[8]`

#### Runnable Example

```oven
import std.legacy.DoubleDES

test "DoubleDES educational round-trip (~57-bit MitM broken)":
  pt = hex"0123456789abcdef"
  k1 = hex"133457799bbcdff1"
  k2 = hex"0e329232ea6d0d73"
  ct = DoubleDES.encrypt(pt, k1, k2)
  assert(DoubleDES.decrypt(ct, k1, k2) == pt)
```

#### Further Reading

- [Diffie & Hellman — Exhaustive Cryptanalysis of the NBS Data Encryption Standard (IEEE Computer, 1977)](https://ieeexplore.ieee.org/document/1646525)
- [Boneh & Shoup — Ch. 4: Double Encryption & Meet-in-the-Middle](https://toc.cryptobook.us/)

### 2.5 `CBC_MAC` (`std.legacy.CBC_MAC`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `BROKEN` *(for variable-length messages; only PRF-secure on strictly fixed-length messages)* |
| **Required Assumptions** | AES-128 `PRP` — **fails EUF-CMA immediately if messages of differing lengths are authenticated under the same key** |
| **Concrete Security** | `0 b — broken` for variable-length messages (1-query existential forgery without knowing `key`) |
| **Standards & Industry Use** | Historical ISO/IEC 9797-1 MAC Algorithm 1; superseded by **CMAC (NIST SP 800-38B)** and **HMAC** |
| **Known Attacks & Pitfalls** | **Variable-length forgery:** given `t1 = CBC_MAC(k, m1)` and `t2 = CBC_MAC(k, m2)` (each 1 block), the 2-block message `m1 \|\| (m2 xor t1)` has the exact same tag `t2` without knowing `k`! |
| **ProofOven Detection** | `oven lint` / `oven check` emits **`W_CBCMAC_VARLEN`** (and `W_BROKEN_PRIMITIVE`) when `CBC_MAC` is used; recommends `std.crypto.AES_CMAC` |
| **Recommended Replacement** | `std.crypto.AES_CMAC` (NIST SP 800-38B) or `HMAC_SHA256` |

#### API & Signatures

- `std.legacy.CBC_MAC.mac(key: Byte[16], msg: Byte[*]) -> Byte[16]` *(requires non-empty `msg` with length a multiple of 16 bytes; raw zero-IV AES-128 CBC-MAC)*

#### Runnable Example (Demonstrating Variable-Length Forgery)

```oven
import std.legacy.CBC_MAC
import std.bytes.xor_bytes

test "Raw CBC_MAC variable-length forgery (caught by W_CBCMAC_VARLEN)":
  key = hex"2b7e151628aed2a6abf7158809cf4f3c"
  m1  = hex"00112233445566778899aabbccddeeff"
  m2  = hex"ffeeddccbbaa99887766554433221100"

  t1 = CBC_MAC.mac(key, m1)
  t2 = CBC_MAC.mac(key, m2)

  // Existential forgery without knowing `key`: MAC(m1 || (m2 xor t1)) == t2
  forged_msg = m1 || xor_bytes(m2, t1)
  assert(CBC_MAC.mac(key, forged_msg) == t2)
```

#### Further Reading

- [Bellare, Kilian & Rogaway — The Security of the Cipher Block Chaining Message Authentication Code (CRYPTO 1994 / JCSS 2000)](https://cseweb.ucsd.edu/~mihir/papers/cbc.html)
- [NIST SP 800-38B — CMAC (Safe Replacement for Raw CBC-MAC)](https://csrc.nist.gov/pubs/sp/800/38/b/final)

---

## 3. Legacy Deprecated & Broken Primitives (`std.legacy.*`: `TripleDES`, `AES_CBC_NoMAC`, `TextbookRSA`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `LEGACY (DEPRECATED)` / `BROKEN` |
| **Required Assumptions** | Deprecated 64-bit block cipher (`TripleDES`), unauthenticated CBC mode (`AES_CBC_NoMAC`), or textbook RSA without padding (`TextbookRSA`) |
| **Concrete Security** | `TripleDES`: <= 112 b key / **32 b block birthday (Sweet32)** · `AES_CBC_NoMAC`: confidentiality only, `0 b` integrity under padding/bit-flipping oracles · `TextbookRSA`: deterministic, `0 b` IND-CPA / malleable / `0 b` quantum |
| **Standards & Industry Use** | 3DES disallowed by NIST SP 800-131A Rev 2 (after 2023) and removed from TLS 1.3; raw CBC and textbook RSA are historical/pedagogical only |
| **Known Attacks & Pitfalls** | Sweet32 (`2^32` 64-bit blocks), CBC padding/bit-flipping oracles (Vaudenay/POODLE/Lucky13), Bleichenbacher/ROBOT on padded RSA, Håstad broadcast / Coppersmith on textbook RSA |
| **ProofOven Detection** | `oven check` / `oven lint` emits **`W_LEGACY_PRIMITIVE`** / **`W_BROKEN_PRIMITIVE`**; `oven attack --pillar proto` flags unauthenticated decryption (`W_KEY_OR_AUTH_BROKEN`) and `--pillar nt` runs Hastad/Coppersmith on textbook RSA |
| **Recommended Replacement** | Migrate to `ChaCha20` + `HMAC_SHA256` / `AES-GCM` (symmetric) and `MLKEM` / `RSA-OAEP` (public-key) |

> **Not implemented:** names such as `CBC-PKCS7` / `CBC_PKCS7` and `RSA-PKCS1v15` are not exported runtime primitives in this release. The actual `std.legacy` exports are `TripleDES`, `AES_CBC_NoMAC`, and `TextbookRSA` (plus the broken historical kernels listed above). Use `AES_GCM`/`AES_CTR` and `RSA_OAEP`/`RSA_PSS` instead.

#### API & Signatures

- `std.legacy.TripleDES.{encrypt, decrypt}` — 64-bit block 3-key Triple DES
- `std.legacy.AES_CBC_NoMAC.{encrypt, decrypt}` — AES-128 CBC without authentication (requires block-aligned input; no PKCS#7 helper is exported)
- `std.legacy.TextbookRSA.{encrypt, decrypt}` — unpadded `x^e mod n` / `c^d mod n`

#### Runnable Example *(Safe Encrypt-then-MAC replacement)*

```oven
import std.crypto.ChaCha20

fn safe_encrypt_then_mac(ek: Byte[32], mk: Byte[32], nonce: Byte[12], msg: Str) -> (Byte[*], Byte[32]):
  ct  = ChaCha20.encrypt(ek, nonce, 1, msg)
  tag = HMAC_SHA256(mk, ct)
  return (ct, tag)

test "Safe Encrypt-then-MAC verifies before decrypt":
  ek = hex"0001020304050607 08090a0b0c0d0e0f 1011121314151617 18191a1b1c1d1e1f"
  mk = hex"ffeeddccbbaa9988 7766554433221100 0011223344556677 8899aabbccddeeff"
  n  = hex"00000000 00000001 00000000"
  (ct, tag) = safe_encrypt_then_mac(ek, mk, n, "authenticated")
  assert(HMAC_SHA256(mk, ct) == tag)
```

#### Further Reading

- [Sweet32 — Birthday Attacks on 64-Bit Block Ciphers in TLS and OpenVPN (Bhargavan & Leurent, CCS 2016)](https://sweet32.info/)
- [Serge Vaudenay — Security Flaws Induced by CBC Padding (EUROCRYPT 2002)](https://link.springer.com/chapter/10.1007/3-540-46035-7_35)
- [Daniel Bleichenbacher — Chosen Ciphertext Attacks Against Protocols Based on RSA PKCS #1 (CRYPTO 1998)](https://link.springer.com/chapter/10.1007/BFb0055716)
- [NIST SP 800-131A Rev. 2 — Deprecation of 3DES and Legacy Modes](https://csrc.nist.gov/pubs/sp/800/131/a/r2/final)
