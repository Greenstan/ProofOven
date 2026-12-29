# Hashing, MACs & Random Oracles (`SHA256`, `SHA3_256`, `BLAKE3`, `HMAC_SHA256`, `std.oracle.ROM`)

> **Canonical spellings (STD-30):** the global prelude names `SHA256`, `SHA3_256`, `HMAC_SHA256`, `BLAKE3`, and `Poseidon2` are canonical. The duplicated `std.hash.*` and `std.crypto.*` hash members are one-release deprecated aliases (warn with `W_DEPRECATED_ATTR`).

Cryptographic hash functions, keyed message authentication codes, parallel Merkle trees, algebraic ZK hashes, and idealized Random Oracles.

---

## 1. `SHA256`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | Collision Resistance (`CRHF`), Preimage Resistance, or Random Oracle (`ROM`) |
| **Concrete Security** | 128 b collision / 256 b preimage (classical) · ~85 b BHT / 128 b CNS collision, 128 b Grover preimage (quantum) |
| **Standards & Industry Use** | NIST FIPS 180-4; TLS 1.3, X.509, Bitcoin, Git, NIST SP 800-57 |
| **Known Attacks & Pitfalls** | Vulnerable to **length-extension attacks** if used naively as `SHA256(key \|\| msg)` for a MAC; truncated outputs lower birthday collision bound |
| **ProofOven Detection** | `oven attack --pillar proto` / `oven lint` flags raw `H(k \|\| m)` MACs (`W_KEY_OR_AUTH_BROKEN`) and missing domain separation (`E_ADEQ_DOMAIN_SEP_COLLISION`) |
| **Recommended Replacement** | Use `HMAC_SHA256` for MACs, or `SHA3_256` / `BLAKE3` when length-extension immunity is desired |

#### API & Signatures

- `SHA256(a, b, ...) -> Byte[32]` — variadic; accepts 1 or more arguments (`Str`, `Byte[*]`, `hex"..."`, `Int`, `Tuple`, `List`)

| Parameter | Type | Notes |
| :--- | :--- | :--- |
| `args...` | `Str \| Byte[*] \| Int \| Tuple \| List` | Single input hashes raw bytes directly (matching FIPS 180-4); multiple arguments are concatenated in order — wrap structured tuples with `transcript_encode([...])` to prevent ambiguity |
| **Returns** | `Byte[32]` | 32-byte digest (format with `Hex.encode(digest)`) |

#### Runnable Examples (String, Raw Bytes & Domain-Separated Hashing)

```oven
import std.bytes.transcript_encode
import std.text.Hex

test "FIPS 180-4 SHA-256 and domain-separated usage":
  // 1. Standard single string input
  digest = SHA256("abc")
  assert(Hex.encode(digest) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")

  // 2. Binary hex bytes
  assert(len(SHA256(hex"deadbeef")) == 32)

  // 3. Domain-separated multi-field hash (immune to ("ab","c") vs ("a","bc") collision)
  h1 = SHA256(transcript_encode(["app/v1", "ab", "c"]))
  h2 = SHA256(transcript_encode(["app/v1", "a", "bc"]))
  assert(h1 != h2)
```

#### Further Reading

- [NIST FIPS 180-4 — Secure Hash Standard (SHS)](https://csrc.nist.gov/pubs/fips/180-4/upd1/final)
- [Boneh & Shoup — Ch. 8: Collision Resistant Hashing](https://toc.cryptobook.us/)

### 1.1 Step-by-Step Compression Trace (`SHA256_trace`)

For pedagogical inspection, KAT debugging, and differential/compression analysis, `SHA256_trace(msg)` records every FIPS 180-4 padded 64-byte block, expanded message schedule `W[0..64]`, and all 64 `(a, b, c, d, e, f, g, h)` working-register states per block. Its `"digest"` matches `SHA256(msg)` bit-for-bit, while normal `SHA256(...)` calls incur **zero tracing overhead** (use `oven trace --into-primitives` on the CLI to stream `primitive.sha256.round` events during protocol runs).

#### API & Signatures

- `SHA256_trace(msg: Byte[*] | Str) -> Map` *(available in `std.crypto.SHA256_trace` and globally)*
  - `"digest"`: `Byte[32]` — final SHA-256 digest (identical to `SHA256(msg)`)
  - `"padded_blocks"`: `Byte[64][*]` — FIPS 180-4 `0x80 || 0x00* || bit_len_be64` padded 512-bit blocks
  - `"schedule"`: `Int[64][*]` — expanded 32-bit message schedule words `W[0..64]` for each block
  - `"rounds"`: `Int[8][64][*]` — 64 working-state snapshots `[a, b, c, d, e, f, g, h]` per block
  - `"initial_h"`: `Int[8]` — FIPS 180-4 initial hash values `H_0..H_7`

#### Runnable Example (`SHA256_trace` Verification)

```oven
import std.crypto.SHA256_trace

test "SHA256_trace matches SHA256 bit-for-bit":
  t = SHA256_trace("abc")
  assert(t.digest == SHA256("abc"))
  assert(len(t.padded_blocks) == 1)
  assert(len(t.schedule[0]) == 64)
  assert(len(t.rounds[0]) == 64)
  assert(len(t.initial_h) == 8)
```

---

## 2. `SHA3_256`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | Keccak-f[1600] sponge indifferentiability (`CRHF` / `ROM` / `QROM`) |
| **Concrete Security** | 128 b collision / 256 b preimage (classical) · ~85–128 b collision / 128 b preimage (quantum); capacity `c = 512` bits |
| **Standards & Industry Use** | NIST FIPS 202; post-quantum FIPS 203 (ML-KEM), FIPS 204 (ML-DSA), FIPS 205 (SLH-DSA), Ethereum |
| **Known Attacks & Pitfalls** | Immune to length-extension attacks; still requires explicit domain separation across protocol contexts |
| **ProofOven Detection** | `oven bake` checks domain-separation hygiene (`E_ADEQ_DOMAIN_SEP_COLLISION`) and sponge capacity bounds |
| **Recommended Replacement** | N/A — modern NIST standard (use `BLAKE3` if maximum CPU/tree speed is needed) |

#### API & Signatures

- `SHA3_256(msg: Byte[*] | Str) -> Byte[32]`

#### Runnable Example

```oven
import std.text.Hex

test "FIPS 202 SHA3-256 vector":
  digest = SHA3_256("abc")
  assert(Hex.encode(digest) == "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532")
```

#### Further Reading

- [NIST FIPS 202 — SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions](https://csrc.nist.gov/pubs/fips/202/final)
- [Bertoni, Daemen, Peeters & Van Assche — The Keccak Sponge Function Family](https://keccak.team/keccak.html)

---

## 3. `BLAKE3`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | BLAKE3 ARX compression & Merkle tree-mode indifferentiability (`CRHF` / `ROM`) |
| **Concrete Security** | 128 b collision / 256 b preimage (classical) · ~85–128 b collision / 128 b preimage (quantum) |
| **Standards & Industry Use** | BLAKE3 specification (O'Connor et al.); Bao verified streaming, Rust ecosystem, ProofOven IR & lockfile provenance |
| **Known Attacks & Pitfalls** | 7-round ChaCha-like compression has conservative safety margin; still requires explicit domain separation when reused across sub-protocols |
| **ProofOven Detection** | `oven bake` enforces domain-tag uniqueness (`E_ADEQ_DOMAIN_SEP_COLLISION`) |
| **Recommended Replacement** | N/A — recommended default for high-throughput hashing; use `SHA256` or `SHA3_256` when NIST FIPS compliance is mandated |

#### API & Signatures

- `BLAKE3(msg: Byte[*] | Str) -> Byte[32]`

#### Runnable Example

```oven

test "BLAKE3 digest length and determinism":
  d1 = BLAKE3("ProofOven")
  d2 = BLAKE3("ProofOven")
  assert(len(d1) == 32)
  assert(d1 == d2)
```

#### Further Reading

- [O'Connor, Aumasson, Neves & Wilcox-O'Hearn — BLAKE3 Cryptographic Specification](https://github.com/BLAKE3-team/BLAKE3-specs)
- [BLAKE3 Reference Implementation (Rust & C)](https://github.com/BLAKE3-team/BLAKE3)

---

## 4. `HMAC_SHA256`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | SHA-256 compression function PRF / NMAC assumption |
| **Concrete Security** | 256 b key / 128 b tag forgery resistance (classical) · 128 b quantum (Grover key search) |
| **Standards & Industry Use** | RFC 2104, RFC 4231, FIPS 198-1; TLS 1.3, HKDF (RFC 5869), JWT, IPsec |
| **Known Attacks & Pitfalls** | Non-constant-time tag comparison leaks MAC bytes via timing; truncating tags below 128 bits weakens forgery resistance; MAC-then-Encrypt is fragile compared to Encrypt-then-MAC |
| **ProofOven Detection** | `oven check` flags secret-dependent tag branches (`E_TYPE_SECRET_BRANCH`); `oven attack` checks unauthenticated ciphertexts (`W_KEY_OR_AUTH_BROKEN`) |
| **Recommended Replacement** | N/A — standard MAC; for combined encryption + authentication prefer AEAD (`AES-GCM` / `ChaCha20-Poly1305`) |

#### API & Signatures

- `HMAC_SHA256(key: Byte[*] | Str, msg: Byte[*] | Str) -> Byte[32]`

| Parameter | Type | Notes |
| :--- | :--- | :--- |
| `key` | `Byte[*]` or `Str` | Secret MAC key (any length; keys `> 64` bytes are pre-hashed per RFC 2104; use `>= 32` random bytes in practice) |
| `msg` | `Byte[*]` or `Str` | Message bytes to authenticate |
| **Returns** | `Byte[32]` | 32-byte authentication tag |

#### Runnable Examples (RFC 4231 KAT & Verify-Before-Decrypt Pattern)

```oven
import std.crypto.ChaCha20
import std.text.Hex

test "RFC 4231 Test Case 2":
  tag = HMAC_SHA256("Jefe", "what do ya want for nothing?")
  assert(Hex.encode(tag) == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")

// Authenticate both nonce and ciphertext (Encrypt-then-MAC)
fn seal_etm(ek: Byte[32], mk: Byte[32], nonce: Byte[12], msg: Str) -> (Byte[*], Byte[32]):
  ct  = ChaCha20.encrypt(ek, nonce, 1, msg)
  tag = HMAC_SHA256(mk, nonce || ct)
  return (ct, tag)
```

#### Further Reading

- [IETF RFC 2104 — HMAC: Keyed-Hashing for Message Authentication](https://datatracker.ietf.org/doc/html/rfc2104)
- [IETF RFC 4231 — Identifiers and Test Vectors for HMAC-SHA-224/256/384/512](https://datatracker.ietf.org/doc/html/rfc4231)
- [Bellare — New Proofs for NMAC and HMAC (ePrint 2006/043)](https://eprint.iacr.org/2006/043)

---

## 5. `AES_CMAC` (NIST SP 800-38B Cipher-Based MAC)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(block-cipher MAC — safe for arbitrary-length messages, unlike raw `CBC_MAC`)* |
| **Required Assumptions** | AES-128 Pseudorandom Permutation (`PRP`) |
| **Concrete Security** | 128 b classical (birthday forgery bound at `2^64` blocks under one key) · 64 b quantum (Grover key search) |
| **Standards & Industry Use** | NIST SP 800-38B, IETF RFC 4493; Bluetooth LE, IPsec, Zigbee, automotive/IoT HSMs, key derivation (NIST SP 800-108) |
| **Known Attacks & Pitfalls** | Reusing a key across `>= 2^64` blocks enables birthday collisions; non-constant-time tag comparison leaks MAC bytes (`AES_CMAC.verify` uses constant-time comparison internally); never substitute raw `std.legacy.CBC_MAC` on variable-length inputs (`W_CBCMAC_VARLEN`) |
| **ProofOven Detection** | `oven lint` recommends `AES_CMAC` whenever variable-length `CBC_MAC` triggers **`W_CBCMAC_VARLEN`** |
| **Recommended Replacement** | N/A — NIST standard block-cipher MAC (or use `HMAC_SHA256` for 256-bit key / 128-bit PQ margin) |

#### API & Signatures

- `AES_CMAC.mac(key: Byte[16], msg: Byte[*] | Str) -> Byte[16]`
- `AES_CMAC.verify(key: Byte[16], msg: Byte[*] | Str, tag: Byte[16]) -> Bool`

> **Deprecation release (Phase 11 Step 8b):** positional calls to `AES_CMAC.mac`/`verify` are
> rejected with `E_AMBIGUOUS_ARG_ORDER`; use named arguments (`key = ...`, `msg = ...`, `tag = ...`).

| Parameter | Type | Constraints / Notes |
| :--- | :--- | :--- |
| `key` | `Byte[16]` | Exactly 16 bytes (AES-128 key) |
| `msg` | `Byte[*] \| Str` | Arbitrary-length message (including empty `""` or non-block-aligned lengths; internally derives subkeys `K1`, `K2`) |
| `tag` | `Byte[16]` | 16-byte authentication tag checked in constant time by `verify` |
| **Returns** | `Byte[16]` / `Bool` | 16-byte CMAC tag (`mac`) or constant-time verification boolean (`verify`) |

#### Runnable Example (RFC 4493 AES-128-CMAC Test Vector)

```oven
import std.crypto.AES_CMAC

test "RFC 4493 AES-128-CMAC empty and non-empty vectors":
  key = hex"2b7e151628aed2a6abf7158809cf4f3c"

  // RFC 4493 Example 1: empty message
  tag0 = AES_CMAC.mac(key = key, msg = hex"")
  assert(tag0 == hex"bb1d6929e95937287fa37d129b756746")
  assert(AES_CMAC.verify(key = key, msg = hex"", tag = tag0))

  // RFC 4493 Example 2: 16-byte message
  msg16 = hex"6bc1bee22e409f96e93d7e117393172a"
  tag16 = AES_CMAC.mac(key = key, msg = msg16)
  assert(tag16 == hex"070a16b46b4d4144f79bdd9dd04a287c")
  assert(AES_CMAC.verify(key = key, msg = msg16, tag = tag16))
```

#### Further Reading

- [NIST SP 800-38B — Recommendation for Block Cipher Modes of Operation: The CMAC Mode for Authentication](https://csrc.nist.gov/pubs/sp/800/38/b/final)
- [IETF RFC 4493 — The AES-CMAC Algorithm](https://datatracker.ietf.org/doc/html/rfc4493)

---

## 6. `merkle_root`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | Collision Resistance (`CRHF`) of underlying `BLAKE3` hash |
| **Concrete Security** | 128 b collision / second-preimage resistance (classical) · ~85–128 b quantum |
| **Standards & Industry Use** | Certificate Transparency, ZK rollups, hash-based PQ signatures (SLH-DSA / XMSS), verifiable logs |
| **Known Attacks & Pitfalls** | Second-preimage leaf/internal-node confusion if domain separation prefixes (`0x00` leaf vs `0x01` internal) are omitted; odd-leaf duplication malleability |
| **ProofOven Detection** | `oven bake` checks domain-separation hygiene; `--device auto\|cpu\|gpu` runs Tier-A parallel Merkle hashing (`W_GPU_FALLBACK_CPU` if no GPU) |
| **Recommended Replacement** | N/A — canonical parallel Merkle tree root helper |

#### API & Signatures

- `merkle_root(leaves: (Byte[*] | Str)[*], device = "auto" | "cpu" | "gpu") -> Byte[32]`

| Parameter | Type | Default / Notes |
| :--- | :--- | :--- |
| `leaves` | `(Byte[*] \| Str)[*]` | Non-empty list of leaves (strings, `hex"..."`, or byte arrays) |
| `device` *(named, optional)* | `"auto" \| "cpu" \| "gpu"` | Overrides the CLI `--device` flag for this call (falls back to bit-exact CPU with `W_GPU_FALLBACK_CPU` if no GPU is present) |
| **Returns** | `Byte[32]` | 32-byte `BLAKE3` binary Merkle tree root |

#### Runnable Examples (Strings, Binary Leaves & Explicit Device Placement)

```oven
import std.crypto.merkle_root

test "Parallel BLAKE3 Merkle root (strings and hex leaves)":
  r1 = merkle_root(["leaf0", "leaf1", "leaf2", "leaf3"])
  r2 = merkle_root(["leaf0", "leaf1", "leaf2", "leaf4"])
  assert(len(r1) == 32)
  assert(r1 != r2)

  // Binary leaves with explicit CPU placement
  r_hex = merkle_root([hex"0102", hex"0304", hex"0506"], device = "cpu")
  assert(len(r_hex) == 32)
```

#### Further Reading

- [R. C. Merkle — A Digital Signature Based on a Conventional Encryption Function (CRYPTO 1987)](https://link.springer.com/chapter/10.1007/3-540-48184-2_32)
- [IETF RFC 6962 — Certificate Transparency (Domain-Separated Merkle Tree Hashing)](https://datatracker.ietf.org/doc/html/rfc6962)

---

## 7. `ROM` (`RandomOracle`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` |
| **Required Assumptions** | Idealized Random Oracle Model (`ROM`); NOT sound against superposition quantum queries (requires `QROM`) |
| **Concrete Security** | Idealized `q_H^2 / 2^(lambda + 1)` collision bound, `q_H / 2^lambda` guessing bound |
| **Standards & Industry Use** | Security proofs for Fiat-Shamir, RSA-OAEP, RSA-PSS, Fujisaki-Okamoto transform, ECDH-PSI |
| **Known Attacks & Pitfalls** | Using `ROM` under a quantum (`QPT`) threat model; inspecting `RO.query_list` classically under `QROM`; reusing the same domain tag across independent oracle calls |
| **ProofOven Detection** | Adequacy Gate 3 enforces **`E_ADEQ_QUANTUM_RO_MISMATCH`**, **`E_ADEQ_QROM_CLASSICAL_INSPECT`**, and **`E_ADEQ_DOMAIN_SEP_COLLISION`** |
| **Recommended Replacement** | Instantiate with `SHA256`, `SHA3_256`, or `BLAKE3` via `using H = ...` for execution; use `QROM` + `qrom_o2h` for post-quantum proofs |

#### API & Signatures

- `oracles H: ROM("domain/tag")` — protocol-level lazy/eager programmable Random Oracle (unique domain tag enforced by Adequacy Gate 3)
- `RandomOracle("domain/tag")` — runtime deterministic lazy oracle table keyed by domain tag
- `stub H_ideal : Bits(*) -> Bits(256) as RandomOracle` — swappable ideal stub overridable via `using H = SHA256` or `--using H=SHA256`

#### Runnable Examples (Runtime `RandomOracle` vs. Swappable `stub`)

```oven
import std.crypto.RandomOracle

test "Domain-separated RandomOracle consistency":
  H_a = RandomOracle("proto/phase_a")
  H_b = RandomOracle("proto/phase_b")
  assert(H_a("msg") == H_a("msg"))   // Consistent across repeated queries
  assert(H_a("msg") != H_b("msg"))   // Independent across domain tags

// Protocol-level swappable stub: override with `--using H=SHA256` on the CLI
stub H_ideal : Bits(*) -> Bits(256) as RandomOracle

fn derive_tag(x: Str) -> Byte[32]:
  H_ideal(x)
```

#### Further Reading

- [Bellare & Rogaway — Random Oracles Are Practical: A Paradigm for Designing Efficient Protocols (CCS 1993)](https://cseweb.ucsd.edu/~mihir/papers/ro.html)
- [Boneh et al. — Random Oracles in a Quantum World (ASIACRYPT 2011 / ePrint 2010/428)](https://eprint.iacr.org/2010/428)
- [Ambainis, Hamburg & Unruh — Quantum Security Proofs Using Semi-Classical Oracles (O2H, ePrint 2018/904)](https://eprint.iacr.org/2018/904)

---

## 8. `Poseidon2` (Concrete Goldilocks Algebraic Permutation & Sponge)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(concrete Goldilocks ZK algebraic permutation & sponge)* |
| **Required Assumptions** | Algebraic sponge / resistance to Grobner-basis, interpolation, and CICO attacks over Goldilocks field |
| **Concrete Security** | 128 b classical (`p = 2^64 - 2^32 + 1`, `t = 8`, rate `r = 4`, capacity `c = 4`, S-box `d = 7`, `R_F = 8` full external rounds, `R_P = 22` partial internal rounds) · ~64–85 b quantum collision |
| **Standards & Industry Use** | Grassi et al. (2023); Plonky3, SP1, Halo2, zkEVMs, shielded `zk_tx` circuits |
| **Known Attacks & Pitfalls** | Insufficient full or partial rounds enable algebraic Grobner-basis / interpolation breaks; NOT a drop-in replacement for SHA-2/3 outside ZK circuits |
| **ProofOven Detection** | `oven attack --pillar zk` checks circuit constraints (`E_ZK_UNCONSTRAINED_WITNESS`); `@pack/groebner` supports algebraic round-reduced audits |
| **Recommended Replacement** | Use `Poseidon2` inside arithmetic ZK circuits (`zk_tx`); use `SHA3_256` or `BLAKE3` for general hashing |

#### API & Signatures

Canonical in the global prelude (`Poseidon2`); `std.hash.Poseidon2` and `std.crypto.Poseidon2` are deprecated one-release aliases:

- `Poseidon2(inputs...) -> Int` / `Poseidon2.hash(inputs...) -> Int` — concrete Goldilocks sponge hash (`t = 8`, rate `4`, capacity `4`, domain-separated by input length)
- `Poseidon2.permute(state: Int[8]) -> Int[8]` — forward 8-element Goldilocks algebraic permutation ($R_F = 8$ external rounds with $M_E = \mathrm{circ}(2 M_4, M_4)$, $R_P = 22$ internal rounds with $M_I = \mathrm{diag}(\mu) + J$, S-box $x^7$)
- `Poseidon2.permute_inv(state: Int[8]) -> Int[8]` — exact inverse permutation (using $7^{-1} \bmod (p - 1)$ and Sherman-Morrison inverse linear layer)
- `Poseidon2.prime -> Int` — Goldilocks prime constant $p = 2^{64} - 2^{32} + 1 = \text{0xffffffff00000001}$

#### Runnable Example (Sponge Hash & Exact Permutation Invertibility)

```oven

fn note_commitment(val: Int, nonce: Int) -> Int:
  Poseidon2.hash(val, nonce)

test "Poseidon2 concrete Goldilocks hash and permutation round-trip":
  assert(Poseidon2.prime == 18446744069414584321)
  assert(note_commitment(100, 7) == Poseidon2(100, 7))
  assert(note_commitment(100, 7) != note_commitment(100, 8))

  st = [1, 2, 3, 4, 5, 6, 7, 8]
  out = Poseidon2.permute(st)
  assert(out != st)
  assert(Poseidon2.permute_inv(out) == st)
```

#### Further Reading

- [Grassi, Khovratovich & Schofnegger — Poseidon2: A Faster Version of the Poseidon Hash Function (ePrint 2023/323)](https://eprint.iacr.org/2023/323)
- [Plonky3 — Reference Poseidon2 Implementation](https://github.com/Plonky3/Plonky3)
