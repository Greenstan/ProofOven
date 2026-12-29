# Math & Algebra (`std.math`, `GF(2^n)`, `Z(n)`, `std.linalg`, `std.poly`, `Set`)

ProofOven provides exact arbitrary-precision integer number theory, finite extension fields, modular rings, field linear algebra, polynomial/NTT routines, and native finite-set algebra — all executable standalone without any `protocol` wrapper.

---

## 1. Number Theory (`std.math`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | None (exact deterministic mathematical primitives) |
| **Concrete Security** | Exact arbitrary-precision arithmetic (`BigInt`); security depends on caller's protocol parameters |
| **Standards & Industry Use** | Number-theoretic foundations for RSA, DH/ECDH, CRT optimization, primality testing (FIPS 186-5 / Baillie-PSW) |
| **Known Attacks & Pitfalls** | Timing side-channels if secret exponents/moduli branch on secret bits; small moduli fail factoring/DLOG bounds |
| **ProofOven Detection** | `oven check` flags secret-dependent branches (`E_TYPE_SECRET_BRANCH`); `oven attack --pillar nt` catches small RSA/CRT/HNP bugs |
| **Recommended Replacement** | N/A — use directly; for constant-time group ops prefer `std.ec.*` or `std.crypto.MLKEM` |

#### API & Signatures

- `gcd(a: Int, b: Int) -> Int` · `lcm(a: Int, b: Int) -> Int`
- `egcd(a: Int, b: Int) -> (g, s, t)` — Bézout triple with `a * s + b * t == g`
- `mod_inv(a: Int, n: Int) -> Int` — modular multiplicative inverse `a^-1 mod n` (requires `gcd(a, n) == 1`)
- `mod_pow(base: Int, exp: Int, n: Int) -> Int` — fast square-and-multiply `base^exp mod n` (supports negative `exp` when `gcd(base, n) == 1`)
- `crt(remainders: Int[*], moduli: Int[*]) -> Int` — Chinese Remainder Theorem solver (requires pairwise coprime `moduli` and `len(remainders) == len(moduli)`)
- `is_prime(n: Int) -> Bool` : Baillie-PSW primality test (`STD-02`: strong base-2 Miller-Rabin combined with a Lucas probable-prime check over arbitrary-precision `BigInt`), rejecting strong pseudoprimes to bases 2..37/2..41 (such as `318665857834031151167461`), Carmichael numbers, and perfect squares
- `totient(n: Int) -> Int` : Euler's totient function $\varphi(n)$ for $n \ge 1$
- `is_primitive_root(g: Int, p: Int) -> Bool` : returns `true` iff `g` generates $\mathbb{Z}_p^*$ ($p \ge 2$)
- `find_generator(p: Int) -> Int` : returns the smallest primitive root modulo prime $p \ge 2$
- `min(a, b, ...)` / `min(xs)`, `max(a, b, ...)` / `max(xs)` : exact arbitrary-precision `BigInt` comparison (`STD-03`) with no 53-bit IEEE-754 `f64` truncation (falls back to float comparison when float operands are supplied)
- `sum(xs)`, `prod(xs)`, `zip(a, b)`, `len(xs)`, `abs(x)`
- `int(b)` / `bits(x, n)` — explicit unsigned big-endian conversions between `Bits(n)`/`Bytes` and `Int` (`Bits(n)` and `Int` are distinct types; only fitting `Int` literals may be compared directly with `Bits(n)`)

#### Runnable Examples (CRT, Extended GCD, Totient & Primitive Roots)

```oven
import std.math.{crt, egcd, gcd, lcm, mod_inv, mod_pow, is_prime, totient, is_primitive_root, find_generator}

test "std.math number theory patterns":
  // 1. Solve x = 2 (mod 3), x = 3 (mod 5), x = 2 (mod 7)
  x = crt([2, 3, 2], [3, 5, 7])
  assert(x == 23)
  assert(x % 3 == 2 and x % 5 == 3 and x % 7 == 2)

  // 2. Extended Euclidean algorithm: g = gcd(a, b) = a*s + b*t
  (g, s, t) = egcd(240, 46)
  assert(g == 2 and 240 * s + 46 * t == g)
  assert(lcm(12, 18) == 36)

  // 3. RSA-style exponentiation and inverse
  inv = mod_inv(17, 3120)
  assert((17 * inv) % 3120 == 1)
  assert(is_prime(65537))
  assert(mod_pow(2, 16, 65537) == 65536)

  // 4. Euler's totient and multiplicative group generators
  assert(totient(36) == 12)
  gen = find_generator(23)
  assert(gen == 5)
  assert(is_primitive_root(gen, 23))
  assert(not is_primitive_root(2, 23))
```

#### Further Reading

- [Victor Shoup — A Computational Introduction to Number Theory and Algebra (Free Book)](https://shoup.net/ntb/)
- [NIST FIPS 186-5 — Appendix B: Primality Testing](https://csrc.nist.gov/pubs/fips/186-5/final)

---

## 2. Binary Extension Fields `GF(2^n)` & Modular Rings `Z(n)`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | None (exact algebraic structures) |
| **Concrete Security** | Exact field/ring semantics; cryptographic hardness depends on irreducible polynomial / prime size |
| **Standards & Industry Use** | `GF(2^8, 0x11B)` in AES (FIPS 197); `GF(2^128)` in GHASH (SP 800-38D); `Z(3329)` in ML-KEM (FIPS 203) |
| **Known Attacks & Pitfalls** | Using a reducible polynomial in `GF(2^n, poly)` breaks invertibility; calling `x^-1` on `0` or non-unit in composite `Z(n)` aborts |
| **ProofOven Detection** | `oven check` validates field operations; `oven test` catches non-invertible elements |
| **Recommended Replacement** | N/A — canonical ProofOven algebraic constructors |

#### API & Signatures

- `field F = GF(2^k, poly)` — creates binary extension field with integer (`0x11B`) or polynomial (`X^8 + X^4 + X^3 + X + 1`) modulus; supports `+`, `-`, `*`, `/`, `^`, `^-1`. The modulus degree must match `k` (so `GF(8, 0x11B)` is rejected rather than silently truncated) and the polynomial must be irreducible over `GF(2)` (`STD-11`).
- `field R = Z(n)` — creates modular ring `Z / nZ` (prime field when `n` is prime); supports `+`, `-`, `*`, `/`, `^`, `^-1`
- `gf_mul(a: Int, b: Int, poly: Int) -> Int` — low-level carry-less multiplication modulo `poly`

#### Runnable Example

```oven
field F  = GF(2^8, X^8 + X^4 + X^3 + X + 1)
field Zp = Z(65537)

test "GF(2^8) and Z(n) arithmetic":
  a = F(0x57)
  b = F(0x83)
  assert(a * b == F(0xc1))
  assert(a * a^-1 == F(1))

  x = Zp(12345)
  assert(x * x^-1 == Zp(1))
  assert(x^65536 == Zp(1))
```

#### Further Reading

- [NIST FIPS 197 — Section 4: Mathematical Preliminaries for GF(2⁸)](https://csrc.nist.gov/pubs/fips/197/final)
- [Lidl & Niederreiter — Introduction to Finite Fields and Their Applications](https://www.cambridge.org/core/books/introduction-to-finite-fields-and-their-applications/0A0E4C3E01B5B9A5D9E11F21C491F2B7)

---

## 3. Finite-Field Linear Algebra (`std.linalg`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | None (exact algebraic linear algebra over `GF(2^n)` or `Z(n)`) |
| **Concrete Security** | Exact matrix operations; branch number and MDS properties govern diffusion in SPN ciphers |
| **Standards & Industry Use** | AES `MixColumns` MDS matrix (FIPS 197), Poseidon2 MDS layers, linear-code parity-check matrices, Gaussian elimination |
| **Known Attacks & Pitfalls** | Singular matrices fail `inv(A)`; weak non-MDS diffusion matrices yield low active S-box counts |
| **ProofOven Detection** | `oven attack --pillar sym` finds low-weight trails if diffusion matrix has weak branch number |
| **Recommended Replacement** | N/A — canonical linear algebra module |

#### API & Signatures

- `Matrix(F, rows_data)` : constructs a typed matrix over field/ring `F`
- `reversed(range)` : lazy reversed range iteration (also reverses lists, bytes, and strings) for use in `for` loops and comprehensions
- `A * B`, `M * v`, `mat_mul(A, B, p?)` : matrix-matrix and matrix-vector multiplication over `F` or modulo `p`
- `transpose(A)` (or `A.T`) : matrix transpose
- `det(A, p?)` : exact determinant over `F` or modulo `p`
- `inv(A, p?)` : exact matrix inverse over `F` or modulo `p`; when passed a function value (`inv(f)` or `inv(f, wrt = "name")`), returns its inverse function (Tier A lookup or Tier B finite-domain tabulation)
- `rref(A, p?)` : reduced row-echelon form over `F` or modulo `p`
- **Modulus validation (`STD-07`):** Passing a modulus `p <= 0` to `poly_eval`, `det`, `inv`, `rref`, `mat_mul`, or `lagrange_interp` returns a clean runtime error (`modulus must be positive`) instead of panicking.

#### `inv` / `^-1` Dispatch Table

| Call | Argument kind | Semantics |
| :--- | :--- | :--- |
| `inv(A, p?)` | matrix (or 2D list) | exact matrix inverse over `F` or modulo `p` |
| `inv(f)` / `inv(f, wrt = "name")` | function value | function inverse (scheme `encrypt`/`decrypt`, `@inverse` pair, or finite-domain tabulation) |
| `x^-1` | field / group / `Z(n)` element | algebraic inverse |
| `A^-1` | matrix | exact matrix inverse |
| `f^-1` | function value / `sbox` | function inverse (same as `inv(f)`) |
| `mod_inv(a, p)` | integer | modular multiplicative inverse `a^-1 mod p` |

#### Runnable Example

```oven
import std.linalg.{Matrix, transpose, det, inv, rref}

field F = GF(2^8, 0x11B)
const MDS = Matrix(F, [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]])

test "AES MixColumns MDS matrix & modular matrix inverse":
  col = [Byte(0xdb), Byte(0x13), Byte(0x53), Byte(0x45)]
  out = MDS * col
  assert(out == [Byte(0x8e), Byte(0x4d), Byte(0xa1), Byte(0xbc)])
  A = [[2, 1], [5, 3]]
  assert(det(A, 97) == 1)
  inv_a = inv(A, 97)
  assert(mat_mul(A, inv_a, 97) == [[1, 0], [0, 1]])
```

#### Further Reading

- [Daemen & Rijmen — The Design of Rijndael (AES MDS Diffusion Layer)](https://link.springer.com/book/10.1007/978-3-662-60769-5)

For exact integer lattice bases, LLL/BKZ reduction, HNF canonicalization, SVP/CVP solvers, cryptographic lattice builders (`q_ary_perp`, `ntru`, `hnp`), and Klein/GPV discrete Gaussian sampling, see [Lattices & Reduction (`Lattice`)](lattices.md).

---

## 4. Polynomials & NTT (`std.poly`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | None (exact polynomial & NTT arithmetic over finite fields/rings) |
| **Concrete Security** | Exact algebraic transforms; `ntt`/`intt` over `Z_3329` match FIPS 203 ML-KEM ring arithmetic bit-for-bit |
| **Standards & Industry Use** | Shamir Secret Sharing (`lagrange_interp`), Reed-Solomon/FRI codes, NIST FIPS 203 ML-KEM (`ntt`/`intt` over `Z_3329`) |
| **Known Attacks & Pitfalls** | Duplicate x-coordinates in `lagrange_interp` cause division by zero; wrong transform length not dividing `q - 1` fails NTT root-of-unity preconditions |
| **ProofOven Detection** | `oven test` and `oven roast --device auto\|cpu\|gpu` verify bit-exact `intt(ntt(v)) == v` (emits `W_GPU_FALLBACK_CPU` if GPU unavailable) |
| **Recommended Replacement** | N/A — canonical polynomial & NTT module |

#### API & Signatures

- `poly_eval(coeffs: Int[*], x: Int, p?: Int) -> Int` : evaluates `coeffs[0] + coeffs[1]*x + coeffs[2]*x^2 + ... (mod p)` (constant term **first**; `p` defaults to 256-bit field prime). Rejects `p <= 0` with a clean error (`modulus must be positive`, `STD-07`)
- `lagrange_interp(points: (Int, Int)[*]) -> Int[*]` : **1-arg form:** returns interpolated polynomial coefficients `[c_0, c_1, ...]`
- `lagrange_interp(points: (Int, Int)[*], x: Int, p?: Int) -> Int` : **2- or 3-arg form:** evaluates the unique interpolating polynomial directly at `x` (modulo optional prime `p`; rejects `p <= 0` with `modulus must be positive`, `STD-07`)
- `ntt(v: Int[*], device = "auto" | "cpu" | "gpu") -> Int[*]` — forward Number Theoretic Transform over `Z_3329`
- `intt(v_hat: Int[*], device = "auto" | "cpu" | "gpu") -> Int[*]` — inverse NTT over `Z_3329`
- `NTT_trace(poly: Int[*]) -> Map` — step-by-step Cooley-Tukey DIT NTT trace over `Z_3329` for power-of-2 length in `{2, 4, 8, 16, 32, 64, 128, 256}`; returns `{"result": Int[*], "bit_reversed": Int[*], "stages": Int[*][*]}` where `"result"` matches `ntt(poly)` bit-for-bit

| Function | Arguments | Return Value |
| :--- | :--- | :--- |
| `poly_eval(coeffs, x, p?)` | `coeffs` (low-degree first `[c_0, c_1, ...]`), point `x`, optional prime `p` | `P(x) mod p` |
| `lagrange_interp(pts)` | List of distinct `(x_i, y_i)` pairs | Interpolated coefficient list `[c_0, c_1, ...]` |
| `lagrange_interp(pts, x, p?)` | `(x_i, y_i)` pairs, evaluation point `x`, optional prime `p` | Single scalar `P(x) mod p` |
| `ntt(v, device = ...)` / `intt(...)` | Integer list reduced mod `3329`; optional named `device` | Transformed list of equal length |
| `NTT_trace(poly)` | Power-of-2 integer list (`len` in `2..=256`) reduced mod `3329` | Map with `"result"`, `"bit_reversed"`, and per-stage `"stages"` butterfly snapshots |

#### Runnable Examples (`poly_eval`, All `lagrange_interp` Forms, NTT & `NTT_trace`)

```oven
import std.poly.{poly_eval, lagrange_interp, ntt, intt, NTT_trace}

test "Polynomial evaluation, Lagrange interpolation forms, NTT, and NTT_trace":
  // 1. P(x) = 5 + 3x + 2x^2 (mod 97): P(4) = 5 + 12 + 32 = 49
  assert(poly_eval([5, 3, 2], 4, 97) == 49)

  // 2. Evaluate interpolated polynomial directly at x = 0 (mod 97)
  pts = [(1, 10), (2, 19), (3, 32)]
  assert(lagrange_interp(pts, 0, 97) == 5)

  // 3. Recover full coefficient list (1-arg form over default prime)
  coeffs = lagrange_interp([(0, 7), (1, 10), (2, 13)])
  assert(coeffs[0] == 7 and coeffs[1] == 3)

  // 4. FIPS 203 Z_3329 NTT / inverse NTT round-trip + step-by-step butterfly trace
  v = [17, 42, 100, 3328, 0, 512, 1024, 2048]
  assert(intt(ntt(v)) == v)
  tr = NTT_trace(v)
  assert(tr.result == ntt(v))
  assert(len(tr.stages) == 3)   // log2(8) = 3 Cooley-Tukey butterfly stages
```

#### Further Reading

- [NIST FIPS 203 — Section 4.3: The Number-Theoretic Transform (ML-KEM)](https://csrc.nist.gov/pubs/fips/203/final)
- [Satriawan et al. — A Complete Beginner Guide to the Number Theoretic Transform (ePrint 2024/585)](https://eprint.iacr.org/2024/585)

---

## 5. Finite Set Operations (`Set(T)`: `-`, `<=`, `xor`, `inter`, `union`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` |
| **Required Assumptions** | None (exact mathematical finite-set algebra) |
| **Concrete Security** | Exact deterministic set semantics; cardinality `\|S\|` and membership `x in S` lower directly to Lean 4 finite sets |
| **Standards & Industry Use** | Ideal functionalities (`F_PSI`, `F_PSI_CA`, `F_PSI_SUM`), nullifier sets in `zk_tx`, corruption sets in MPC |
| **Known Attacks & Pitfalls** | Leaking exact set differences `A - B` or symmetric differences `A xor B` violates PSI-CA leakage contracts unless explicitly declared in `leakage:` |
| **ProofOven Detection** | `oven bake` checks leakage fidelity via Adequacy Gate 4 & `Owl` info-flow (`E_INFOFLOW_SECRET_LEAK`) |
| **Recommended Replacement** | N/A — native ProofOven set algebra |

#### API & Signatures

- `empty_set`, `{ a, b, c }`, `{ expr | x in xs if cond }`, `set(xs)` — set literals, comprehensions, and deduplicating constructor
- `A inter B` — intersection
- `A union B` — union
- `A - B` / `diff(A, B)` / `set_diff(A, B)` — set difference (elements in `A` not in `B`)
- `A xor B` / `sym_diff(A, B)` — symmetric set difference `(A - B) union (B - A)`
- `A <= B` / `is_subset(A, B)` — subset test (`true` iff every element of `A` is in `B`)
- `A >= B` / `is_superset(A, B)` — superset test (`true` iff every element of `B` is in `A`)
- `x in A` — membership test
- `|A|` / `len(A)` — cardinality (`Nat`)

#### Runnable Example

```oven
test "Native set algebra":
  A = { 1, 2, 3, 4 }
  B = { 3, 4, 5 }
  assert((A inter B) == { 3, 4 })
  assert((A union B) == { 1, 2, 3, 4, 5 })
  assert((A - B) == { 1, 2 } and set_diff(A, B) == { 1, 2 })
  assert((A xor B) == { 1, 2, 5 } and (A xor B) == { 1, 2, 5 })
  assert((A inter B) <= A and (A inter B <= A))
  assert(A >= (A inter B) and (A >= A inter B))
  assert(|A inter B| == 2)
```

#### Further Reading

- [Lean 4 Documentation — Finite Sets and Algebraic Structures](https://lean-lang.org/documentation/)
