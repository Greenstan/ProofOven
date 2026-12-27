# Bytes, Codecs & Sandboxed I/O (`std.bytes`, `std.text`, `std.io`)

Deterministic byte manipulation, array reshaping, canonical transcript framing, text/hex codecs, and sandboxed test-vector I/O.

---

## 1. Byte Serialization, Shapes & Transcript Framing (`std.bytes`, `hex"..."`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | None (deterministic bijective/injective encodings) |
| **Concrete Security** | Eliminates concatenation-ambiguity and integer-width truncation bugs (`Byte` is strictly 8-bit) |
| **Standards & Industry Use** | RFC/NIST big-endian & little-endian serialization, PKCS#7 / ISO `10*` padding, domain-separated Fiat-Shamir transcripts |
| **Known Attacks & Pitfalls** | Naive `H(a \|\| b)` without length prefixes causes hash-concatenation collisions; PKCS#7 padding oracles in unauthenticated CBC mode (`std.legacy`) |
| **ProofOven Detection** | `oven lint` / `oven bake` flags domain-tag collisions (`E_ADEQ_DOMAIN_SEP_COLLISION`) and weak Fiat-Shamir transcripts (`E_FS_WEAK_TRANSCRIPT`) |
| **Recommended Replacement** | Always use `transcript_encode(domain_tag, items)` when hashing structured tuples into an oracle or Fiat-Shamir challenge |

#### API & Signatures

- `hex"..."` / `HEX"..."` — inline byte-array literal ignoring spaces and `_` separators
- `Byte(x)` — width-aware 8-bit byte (`<<`, `>>`, `<<<`, `>>>`, `xor`, `&`, `|`, `~` stay in `0..256`)
- `chunks(xs, n)`, `reshape(xs, rows, cols)`, `flatten(xss)` — reshape flat byte arrays to/from 2D cipher states
- `rotl(xs, k)`, `rotr(xs, k)` — cyclic left/right rotation on lists, byte arrays, or `Byte`
- `to_bytes_be(x, len)` / `to_bytes_le(x, len)` · `from_bytes_be(bs)` / `from_bytes_le(bs)`
- `to_bits(bs)` / `from_bits(bits)` · `xor_bytes(a, b)`
- `pad_pkcs7(bs, block_len)` / `unpad_pkcs7(bs, block_len)` · `pad_10star(bs, block_len)`
- `transcript_encode(domain_tag: Str, items: Any[*]) -> Byte[*]` — injective length-prefixed transcript framing

#### Runnable Example

```oven
import std.bytes.{chunks, flatten, rotl, to_bytes_be, from_bytes_be, transcript_encode}

test "Bytes, shapes, rotations, and transcript framing":
  raw = hex"00010203 04050607 08090a0b 0c0d0e0f"
  grid = chunks(raw, 4)
  assert(len(grid) == 4)
  assert(flatten(grid) == raw)
  assert(rotl([1, 2, 3, 4], 1) == [2, 3, 4, 1])

  be = to_bytes_be(0x1234, 2)
  assert(from_bytes_be(be) == 0x1234)

  t1 = transcript_encode("demo/tx", [be, raw])
  t2 = transcript_encode("demo/tx", [be, raw])
  assert(t1 == t2)
```

#### Further Reading

- [Merlin — Composable Proof Transcripts (STARK/Bulletproofs Domain-Separated Framing)](https://merlin.cool/)
- [IETF RFC 5652 — PKCS#7 / CMS Padding](https://datatracker.ietf.org/doc/html/rfc5652)

---

## 2. Classical & Binary Text Codecs (`std.text`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(encoding utility; NOT encryption)* |
| **Required Assumptions** | None (bijective encoding/decoding on normalized inputs) |
| **Concrete Security** | `0 b` confidentiality — codecs provide representation only, never secrecy |
| **Standards & Industry Use** | `Hex` (RFC 4648 base16), `Utf8` (RFC 3629), `Alpha26` (classical cryptography textbooks & KATs) |
| **Known Attacks & Pitfalls** | Confusing encoding (`Hex`/`Utf8`) with encryption; `Alpha26` strips/normalizes non-A..Z characters when using lossy mode |
| **ProofOven Detection** | `oven check` enforces explicit `Z_26[*]` vs `Byte[*]` types so raw strings are never silently mixed with keys |
| **Recommended Replacement** | Pair `Utf8` / `Hex` with `AES128` / `ChaCha20` + MAC/AEAD for confidentiality |

#### API & Signatures

- `Alpha26(s: Str) -> Z_26[*]` / `Alpha26.decode(xs: Z_26[*]) -> Str`
- `Hex(s: Str) -> Byte[*]` / `Hex.encode(bs: Byte[*]) -> Str`
- `Utf8(s: Str) -> Byte[*]` / `Utf8.decode(bs: Byte[*]) -> Str`

#### Runnable Example

```oven
import std.text.{Alpha26, Hex, Utf8}

test "std.text round-trips":
  assert(Alpha26.decode(Alpha26("PROOFOVEN")) == "PROOFOVEN")
  assert(Hex.encode(Hex("deadbeef")) == "deadbeef")
  assert(Utf8.decode(Utf8("hello crypto")) == "hello crypto")
```

#### Further Reading

- [IETF RFC 4648 — The Base16, Base32, and Base64 Data Encodings](https://datatracker.ietf.org/doc/html/rfc4648)
- [IETF RFC 3629 — UTF-8 Transformation Format](https://datatracker.ietf.org/doc/html/rfc3629)

---

## 3. Sandboxed External Test-Vector I/O (`std.io`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(sandboxed harness-only I/O; forbidden in proofs)* |
| **Required Assumptions** | Workspace path sandbox enforced by runtime (`ProofOven.kitchen` `allow_io_dirs`) |
| **Concrete Security** | N/A — strictly isolated to execution/KAT/benchmark drivers; zero impact on Lean 4 proof soundness |
| **Standards & Industry Use** | Loading NIST ACVP, IETF RFC, and Wycheproof JSON/CSV test vectors; exporting sweep telemetry |
| **Known Attacks & Pitfalls** | Path traversal outside workspace root is rejected; invoking `std.io.*` inside a `protocol`, `functionality`, `game`, or proved `fn` would break mathematical purity |
| **ProofOven Detection** | `oven check` and `oven bake` statically reject any `std.io` call inside proof-targeted code with **`E_PROOF_IMPURE_IO`** |
| **Recommended Replacement** | Keep `std.io.*` strictly inside `test`, `bench`, `scenario`, or top-level driver scripts |

#### API & Signatures

- `io.read_json(path: Str) -> Value`
- `io.read_csv(path: Str) -> Value[*]`
- `io.read_text(path: Str) -> Str`
- `io.write_json(path: Str, val: Value) -> Unit`

#### Runnable Example

```oven
import std.io

test "Load workspace JSON vector":
  // Allowed inside test/scenario/bench; rejected in proofs with E_PROOF_IMPURE_IO
  cfg = io.read_text("ProofOven.kitchen")
  assert(len(cfg) > 0)
```

#### Further Reading

- [NIST ACVP — Automated Cryptographic Validation Protocol Test Vectors](https://pages.nist.gov/ACVP/)
- [Project Wycheproof — Cryptographic Edge-Case Test Vectors](https://github.com/C2SP/wycheproof)
