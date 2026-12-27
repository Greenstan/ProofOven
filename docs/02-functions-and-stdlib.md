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

### 3.1 `std.math` — Number Theory & Modular Arithmetic

Provides exact arbitrary-precision integers and number-theoretic routines:

| Function | Signature / Meaning |
| :--- | :--- |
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

### 3.3 `std.bytes` — Serialization & Canonical Transcripts

Deterministic byte conversions and domain-separated transcript encoding:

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

### 3.6 `std.linalg` & `std.poly` — Matrices, Polynomials & NTT

- **`std.linalg`**: `Matrix(F, rows, cols)`, matrix multiply `A * B`, transpose `transpose(A)`, `det(A)`, `rref(A)` (reduced row-echelon form over any finite field), `solve_linear(A, b)`, `inner(u, v)`
- **`std.poly`**: `Poly(F)`, `poly_eval(p, x)`, `poly_add`/`poly_mul`/`poly_div_rem`, `lagrange_interp(points)` (used directly in Shamir Secret Sharing and Reed-Solomon), `ntt(a, omega)` / `intt(a, omega)`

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

Next: [03 — Protocols & Scenarios](03-protocols-and-scenarios.md).
