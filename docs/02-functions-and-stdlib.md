# 02 — Functions & Standard Library

ProofOven treats cryptographic functions, closures, math utilities, elliptic curves, distributions, and linear algebra as **first-class standalone primitives**. You never need to wrap a cipher, mathematical algorithm, or statistical experiment inside a `protocol` block just to run or test it.

---

## 1. Functions & Arrow Closures (`=>`)

Named functions use `fn`, while anonymous functions—both multi-argument and curried—use the `=>` arrow syntax:

```oven
fn rotl32(x: Word(32), n: Nat) -> Word(32):
  x <<< n

// Single-argument and multi-argument arrow functions
double = (x) => x * 2
mask   = (x, k) => x xor k

// Curried arrow functions (returns a specialized function)
make_caesar = (k) => (pt) => [ (c + k) % 26 | c in pt ]
rot13       = make_caesar(13)

// Block-bodied closure
feistel_round = (F) => (l, r, rk) => {
  new_l = r
  new_r = l xor F(r, rk)
  return (new_l, new_r)
}

// Higher-order function accepting a closure as round function F
fn feistel_encrypt(rounds: Nat, F, block: (Bits(64), Bits(64)), keys: Bits(64)[*]) -> (Bits(64), Bits(64)):
  (l, r) = block
  for i in 0..rounds:
    (l, r) = (r, l xor F(r, keys[i]))
  return (l, r)
```

### Pipe Chains (`|>`)

Functions, closures, and `xor(k)` compose cleanly with the left-to-right pipe operator `|>`:

```oven
fn double(x: Int) -> Int: x * 2
fn mix(x: Int, a: Int, b: Int) -> Int: x * a + b

// `5 |> double |> mix(3, 4) |> xor(0x0f)` == `((double(5) * 3 + 4) xor 0x0f)`
val = 5 |> double |> mix(3, 4) |> xor(0x0f)

// Round pipeline on a 4x4 cipher state
st = st.map(sbox) |> shift_rows |> mix_cols |> xor(rks[r])
```

Functions may also carry optional effect rows (`! Prob`, `! Abort`, `! Quantum`) and cost annotations (`@ Cost { time: O(n) }`), though both are inferred automatically when omitted.

---

## 2. Direct Invocation (`oven eval` & `oven repl`)

Any `fn`, closure, or `protocol` can be called directly from the command line or interactively in the REPL without writing a `scenario`:

```bash
# Evaluate an expression against a file
oven eval tests/phase01/algorithms/caesar.oven \
  'Alpha26.decode(caesar_enc(Alpha26("ATTACKATDAWN"), 7))'

# Sample random values inline with `<-$`
oven eval tests/phase01/algorithms/aes128.oven \
  'aes128_encrypt(Hex("00112233445566778899aabbccddeeff"), <-$ uniform(Bits(128)))' \
  --seed 0x42

# Launch interactive REPL
oven repl tests/phase01/algorithms/math_crt_ec.oven
```

Inside `oven repl`:

```text
oven> make_shift = (k) => (s) => Alpha26.decode([ (c + k) % 26 | c in Alpha26(s) ])
oven> make_shift(3)("HELLO")
"KHOOR"
oven> k <-$ uniform(Bits(128))
oven> :time aes128_encrypt(pt, k)
oven> :bigo feistel_encrypt
oven> :bake
```

---

## 3. Standalone Cryptographic & Mathematical Standard Library

All standard library modules can be imported and executed directly in plain functions, scripts, `test` blocks, or `oven repl`—with zero `protocol` wrapper.

### 3.1 `std.math` — Number Theory, Finite Fields `GF(2^k)` & Modular Rings `Z(n)`

Provides exact arbitrary-precision integers, number-theoretic routines, binary extension fields, and modular rings:

| Function / Constructor | Signature / Meaning |
| :--- | :--- |
| `field F = GF(2^k, poly)` | Binary extension field `GF(2^k)` with integer (`0x11B`) or polynomial (`X^8 + X^4 + X^3 + X + 1`) modulus; supports `+`, `-`, `*`, `/`, `^`, `^-1` |
| `field R = Z(n)` | Modular ring `Z / nZ` (or prime field when `n` is prime); supports `+`, `-`, `*`, `/`, `^`, `^-1` |
| `egcd(a, b)` | Extended Euclidean algorithm returning `(g, s, t)` with `a * s + b * t == g` |
| `gcd(a, b)`, `lcm(a, b)` | Greatest common divisor and least common multiple |
| `mod_inv(a, n)` | Multiplicative inverse of `a` modulo `n` (aborts / returns `None` if `gcd(a, n) != 1`) |
| `mod_pow(base, exp, n)` | Fast square-and-multiply modular exponentiation |
| `crt(remainders, moduli)` | Chinese Remainder Theorem solver for pairwise-coprime moduli |
| `is_prime(n)` | Deterministic / Baillie-PSW primality test |
| `next_prime(n)`, `rand_prime(bits)` | Prime search and uniform prime generation |
| `jacobi(a, n)`, `legendre(a, p)` | Jacobi and Legendre quadratic-residuosity symbols |

```oven
import std.math.{crt, egcd, mod_inv, mod_pow, is_prime}

// Binary extension field & modular ring arithmetic
field F  = GF(2^8, X^8 + X^4 + X^3 + X + 1)
field Zp = Z(65537)

fn field_demo() -> Bool:
  a = F(0x57)
  b = F(0x83)
  ok_gf = (a * b == F(0xc1)) and (a * a^-1 == F(1))
  x = Zp(12345)
  ok_zp = (x * x^-1 == Zp(1)) and (x^65536 == Zp(1))
  return ok_gf and ok_zp

fn rsa_crt_sign(m: Int, d: Int, p: Int, q: Int) -> Int:
  dp = d % (p - 1)
  dq = d % (q - 1)
  sp = mod_pow(m % p, dp, p)
  sq = mod_pow(m % q, dq, q)
  return crt([sp, sq], [p, q])
```

### 3.2 `std.ec` — Elliptic Curves & Pairings

Built-in constant-time curve and pairing backends (backed by `curve25519-dalek`, `p256`, and `arkworks`):

- **`std.ec.P256`** / **`std.ec.P384`** — NIST prime-order curves (`P256.G`, `P256.Scalar`, `P256.Point`, scalar mul `P * s`, point add `P + Q`, `P256.hash_to_curve`)
- **`std.ec.Ristretto255`** — Prime-order cofactor-free group over Curve25519
- **`std.ec.BLS12_381`** — Type-III bilinear pairing (`G1`, `G2`, `GT`, `BLS12_381.pair(P, Q)`)
- **`std.ec.BN254`**, **`std.ec.Pasta`** — SNARK-friendly pairing & cycle curves

```oven
import std.ec.{P256, Ristretto255, BLS12_381}

fn dh_shared_secret() -> Bool:
  a <-$ P256.Scalar
  b <-$ P256.Scalar
  A = P256.G * a
  B = P256.G * b
  return (B * a) == (A * b)

fn bls_pairing_check(sk: BLS12_381.Scalar, msg: Bits(*)) -> Bool:
  pk  = BLS12_381.G2_gen * sk
  H_m = BLS12_381.hash_to_g1(msg)
  sig = H_m * sk
  return BLS12_381.pair(sig, BLS12_381.G2_gen) == BLS12_381.pair(H_m, pk)
```

### 3.3 `std.bytes` — Byte Literals, Width-Aware `Byte`, Shapes & Serialization

Deterministic byte conversions, array-shaping helpers, and domain-separated transcript encoding:

- **`hex"..."` / `HEX"..."` literals** — inline byte arrays ignoring whitespace and `_` separators (`hex"00112233 4455_6677"`)
- **Width-aware `Byte(x)`** — 8-bit values whose `<<`, `>>`, `<<<`, `>>>`, `xor`, `&`, `|`, `~` stay automatically in `0..256` without `& 0xFF`
- **`chunks(xs, n)` / `reshape(xs, rows, cols)` / `flatten(xss)`** — pack flat byte arrays into states/matrices and flatten back
- **`rotl(x, k)` / `rotr(x, k)`** — cyclic left/right rotation on lists, byte arrays, or width-aware `Byte` values
- **Elementwise `xor` & `.map(f)` / `map2d(mat, f)` / `map_deep(xs, f)`**:
  - `a xor b` and `a |> xor(b)` apply elementwise across 1D lists, byte arrays, and 2D matrices/states.
  - `xs.map(f)` maps `f` over 1D lists. On a 2D state `st`, `.map(f)` **auto-broadcasts** scalar-parameter functions across every element (`st.map(sbox)`), while applying array-parameter functions per row/column (`st.map(mix_col)`).
  - `map2d(mat, f)` maps explicitly over every cell of a 2D matrix; `map_deep(xs, f)` maps recursively over nested arrays of arbitrary depth.
- `to_bytes_be(x, len)` / `to_bytes_le(x, len)` — Big-endian and little-endian fixed-width byte encoding
- `from_bytes_be(bs)` / `from_bytes_le(bs)` — Parse byte slices into integers or words
- `xor_bytes(a, b)` — Elementwise XOR on equal-length byte arrays
- `pad_pkcs7(bs, block_len)` / `unpad_pkcs7(bs, block_len)` — PKCS#7 padding
- `transcript_encode(domain_tag, items)` — Length-prefixed canonical Fiat-Shamir / protocol transcript framing

### 3.4 `std.text` — Classical & Binary Codecs (`Alpha26`, `Utf8`, `Hex`)

Clean round-trip codecs for classical ciphers, KATs, and human-readable debugging:

- **`Alpha26("HELLO")`** → `Z_26[*]` (`[7, 4, 11, 11, 14]`); **`Alpha26.decode(xs)`** → `"HELLO"`
- **`Hex("00112233")`** → `Byte[*]` / `Bits(32)`; **`Hex.encode(bs)`** → `"00112233"`
- **`Utf8("hello")`** → `Byte[*]`; **`Utf8.decode(bs)`** → `"hello"`

### 3.5 `std.dist` — Executable Probability Distributions & Statistics

Run exact or Monte Carlo statistical checks directly inside `.oven` scripts and tests:

| Operation | Meaning |
| :--- | :--- |
| `uniform(D)` | Uniform distribution over a range, finite set, field, or `Bits(n)` |
| `bernoulli(p)` | Coin flip returning `true` with probability `p` |
| `cbd(eta)` | Centered Binomial Distribution (ML-KEM / ML-DSA noise) |
| `discrete_gauss(sigma, center)` | Discrete Gaussian distribution for lattice schemes (Falcon / GPV) |
| `Pr[event \| trials = N]` | Empirical or exact probability estimation of a boolean event |
| `tvd(dist_a, dist_b)` | Total Variation Distance `(1/2) * sum |p(x) - q(x)|` |
| `entropy(samples)` | Shannon entropy `H(X)` in bits |
| `hist(samples, bins)` | Frequency histogram (rendered as terminal bar chart or exported via `plot`) |

```oven
import std.dist.{uniform, cbd, discrete_gauss, tvd, entropy, hist}

fn check_noise_stats():
  samples = [ cbd(2) | _ in 0..4096 ]
  h = entropy(samples)
  assert(h > 1.8 and h < 2.2, "CBD(2) entropy out of expected range")

  u1 = [ <-$ uniform(0..16) | _ in 0..10000 ]
  u2 = [ <-$ uniform(0..16) | _ in 0..10000 ]
  assert(tvd(u1, u2) < 0.05, "empirical uniform TVD should be small")
```

### 3.6 `std.linalg` & `std.poly` — Matrices over Fields, Polynomials & NTT

- **`std.linalg`**: `Matrix(F, rows_data)` (or `Matrix(F, rows, cols)`), matrix-matrix & matrix-vector multiplication `A * B` / `M * v` over any `GF(2^k, poly)` or `Z(n)` field/ring, transpose `transpose(A)` (or `A.T`), determinant `det(A)`, `rref(A)` (reduced row-echelon form over any finite field), `solve_linear(A, b)`, `inner(u, v)`
- **`std.poly`**: `Poly(F)`, `poly_eval(p, x)`, `poly_add`/`poly_mul`/`poly_div_rem`, `lagrange_interp(points)` (used directly in Shamir Secret Sharing and Reed-Solomon), `ntt(a, omega)` / `intt(a, omega)`

#### Ergonomic End-to-End Example: Algebraic AES-128 Encryption

Combining `field F = GF(2^8, ...)`, `Matrix(F, ...)`, width-aware `Byte` + `<<<`, `chunks`/`flatten`/`rotl`, auto-broadcasting `.map(sbox)`, `|>`, `|> xor(...)`, and `hex"..."` expresses full NIST FIPS 197 AES-128 encryption in ~26 lines without hardcoded S-box tables:

```oven
field F = GF(2^8, X^8 + X^4 + X^3 + X + 1)
const MDS = Matrix(F, [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]])

fn sbox(x: Byte) -> Byte:
  fx = F(x)
  b = Byte(if fx == F(0) then F(0) else fx^-1)
  b xor (b <<< 1) xor (b <<< 2) xor (b <<< 3) xor (b <<< 4) xor 0x63

fn shift_rows(s: Byte[4][4]) -> Byte[4][4]:
  [ [ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4 ]

fn mix_col(col: Byte[4]) -> Byte[4]:
  MDS * col

fn mix_cols(st: Byte[4][4]) -> Byte[4][4]:
  st.map(mix_col)

fn expand_key(key: Byte[16]) -> Byte[4][4][11]:
  w = chunks(key, 4)
  for i in 4..44:
    t = w[i - 1]
    if i % 4 == 0:
      t = rotl(t, 1).map(sbox)
      t[0] xor= Byte(F(2)^(i / 4 - 1))
    w[i] = w[i - 4] xor t
  chunks(w, 4)

fn aes128_encrypt(pt: Byte[16], key: Byte[16]) -> Byte[16]:
  rks = expand_key(key)
  st = chunks(pt, 4) |> xor(rks[0])
  for r in 1..10:
    st = st.map(sbox) |> shift_rows |> mix_cols |> xor(rks[r])
  st.map(sbox) |> shift_rows |> xor(rks[10]) |> flatten
```

```oven
import std.poly.{poly_eval, lagrange_interp}

fn shamir_split(secret: F_p, t: Nat, n: Nat) -> (F_p, F_p)[*]:
  coeffs = [secret] || [ <-$ uniform(F_p) | _ in 1..t ]
  return [ (i, poly_eval(coeffs, i)) | i in 1..=n ]

fn shamir_reconstruct(shares: (F_p, F_p)[*]) -> F_p:
  poly = lagrange_interp(shares)
  return poly_eval(poly, 0)
```

### 3.7 `std.io` — Sandboxed Test & Script I/O

For loading NIST/RFC JSON/CSV test vectors or writing experiment results during `oven roast`, `oven test`, `oven eval`, and `oven bench`:

- `io.read_json(path)`, `io.read_csv(path)`, `io.read_text(path)`, `io.write_json(path, val)`
- Restricted to the workspace directory (path traversal outside the project root is blocked).
- **Soundness Boundary (`E_PROOF_IMPURE_IO`):** Calling `std.io.*` inside a `protocol`, `functionality`, `game`, or `fn` that is targeted by `oven bake` is rejected statically with diagnostic `E_PROOF_IMPURE_IO`. External I/O is strictly confined to execution/test harnesses, keeping Lean 4 proof terms pure and deterministic.

### 3.8 `std.crypto` — Symmetric, Hashing, Secret Sharing & Post-Quantum KEM

Built-in, self-contained cryptographic primitives ready for direct execution in `.oven` scripts, KATs, and protocols (no external FFI required):

| Primitive | API & Standard |
| :--- | :--- |
| **`AES128`** | `AES128.encrypt(key, block)` / `AES128.decrypt(key, block)` — NIST FIPS 197 128-bit block cipher |
| **`ChaCha20`** | `ChaCha20.encrypt(key, nonce, counter, pt)` / `ChaCha20.decrypt(key, nonce, counter, ct)` — RFC 8439 stream cipher (32-byte key, 12-byte nonce, 32-bit counter) |
| **`SHA256`** | `SHA256(msg)` — FIPS 180-4 256-bit cryptographic hash returning 32 `Byte`s |
| **`SHA3_256`** | `SHA3_256(msg)` — NIST FIPS 202 Keccak-sponge 256-bit hash returning 32 `Byte`s |
| **`BLAKE3`** | `BLAKE3(msg)` — Fast tree-mode 256-bit cryptographic hash returning 32 `Byte`s |
| **`HMAC_SHA256`** | `HMAC_SHA256(key, msg)` — RFC 2104 / RFC 4231 keyed-hash MAC returning 32 `Byte`s |
| **`Shamir`** | `Shamir.split(secret, threshold, n)` / `Shamir.reconstruct(shares)` — $(t, n)$-threshold Shamir Secret Sharing over a prime field |
| **`MLKEM`** | `MLKEM.keygen(512 \| 768 \| 1024)` -> `(pk, sk)`, `MLKEM.encaps(pk)` -> `(ct, ss)`, `MLKEM.decaps(sk, ct)` -> `ss` — NIST FIPS 203 Module-Lattice-Based KEM with implicit rejection on tampered ciphertexts |
| **`ntt` / `intt`** | `ntt(v)` / `intt(v_hat)` — Forward and inverse Number Theoretic Transform over $\mathbb{Z}_{3329}$ (ML-KEM modulus $q = 3329$, power-of-two lengths dividing $3328$) |
| **`merkle_root`** | `merkle_root(leaves)` — Parallel `BLAKE3` binary Merkle tree root returning 32 `Byte`s |
| **`batch_ec_mul`** | `batch_ec_mul(P256 \| Ristretto255, scalars)` — Data-parallel fixed-base elliptic-curve scalar multiplication `[s * G | s in scalars]` |

#### Tier-A Batch & Device-Accelerated Kernels (`--device auto|cpu|gpu`)

`ntt`, `intt`, `merkle_root`, and `batch_ec_mul` execute across multi-threaded CPU (`rayon`) and optional GPU compute backends controlled via `--device auto|cpu|gpu` (or `@device(gpu)`). When `--device gpu` is requested on a host without a compatible GPU adapter, ProofOven emits warning **`W_GPU_FALLBACK_CPU`** and falls back transparently to the bit-exact CPU kernel.

```oven
import std.ec.P256

// 1. Forward & inverse NTT over Z_3329
v = [17, 42, 100, 3328, 0, 512, 1024, 2048]
assert(intt(ntt(v)) == v)

// 2. Parallel BLAKE3 Merkle root
root = merkle_root(["leaf0", "leaf1", "leaf2", "leaf3"])

// 3. Batch scalar multiplication on P256 (or Ristretto255)
pts = batch_ec_mul(P256, [3, 7, 42, 1337])
assert(pts[0] == 3 * P256.G)
```

```oven
import std.crypto.{AES128, ChaCha20, SHA256, SHA3_256, BLAKE3, HMAC_SHA256, Shamir, MLKEM}

// 1. Symmetric encryption & modern hashing / MACs
key = hex"000102030405060708090a0b0c0d0e0f 101112131415161718191a1b1c1d1e1f"
nonce = hex"00000000 0000004a 00000000"
ct = ChaCha20.encrypt(key, nonce, 1, "ProofOven Phase 3a")
pt = ChaCha20.decrypt(key, nonce, 1, ct)

h_sha256 = SHA256("abc")
h_sha3   = SHA3_256("abc")
h_blake3 = BLAKE3("abc")
mac_tag  = HMAC_SHA256("Jefe", "what do ya want for nothing?")

// 2. Threshold secret sharing
shares = Shamir.split(42, 3, 5)
assert(Shamir.reconstruct(shares[0..3]) == 42)

// 3. Post-Quantum ML-KEM (FIPS 203) at 512 / 768 / 1024-bit parameter sets
kp = MLKEM.keygen(768)
pk = kp[0]
sk = kp[1]
enc = MLKEM.encaps(pk)
ct_kem = enc[0]
ss_enc = enc[1]
ss_dec = MLKEM.decaps(sk, ct_kem)
assert(ss_enc == ss_dec)
```

Next: [03 — Protocols & Scenarios](03-protocols-and-scenarios.md).
