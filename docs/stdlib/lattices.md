# Lattices & Reduction (`std.lattice.Lattice`)

ProofOven ships first-class exact integer lattices (`std.lattice.Lattice`) backed by the pure-Rust `#![forbid(unsafe_code)]` `proofoven-lattice` engine. Bases are stored as arbitrary-precision `BigInt` row matrices, so basis transformations, Hermite Normal Form (HNF) canonicalization, LLL/BKZ reduction, enumeration, and Klein/GPV sampling run identically across the native CLI and the browser WebAssembly runtime.

---

## 1. `std.lattice.Lattice` (Exact Integer Lattices, LLL/BKZ & Geometry)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(variable-time analysis & sampling utility)* |
| **Required Assumptions** | None (exact integer lattice algebra; cryptographic hardness of SVP/CVP/SIS/LWE depends on dimension and parameters) |
| **Concrete Security** | Arbitrary-precision exact `BigInt` bases; concrete hardness of target lattices is evaluated with `oven estimate --quantum` (Core-SVP / BKZ) |
| **Standards & Industry Use** | Lattice cryptanalysis, PQC parameter auditing (FIPS 203/204), basis reduction (`LLL`, `BKZ`), exact HNF canonicalization, and SVP/CVP geometry |
| **Known Attacks & Pitfalls** | Lattice reduction (`lll`, `bkz`), Schnorr-Euchner enumeration (`svp`, `cvp_exact`), and Klein/GPV sampling are **variable-time** algorithms. Calling them on secret-tainted data inside a `@constant_time` function leaks secret timing and is rejected statically. Large block sizes or high dimensions can hit deterministic swap/node budgets (`W_LATTICE_BUDGET_HIT`). |
| **ProofOven Detection** | `oven check` rejects secret-tainted `Lattice` reduction/enumeration inside `@constant_time` with `E_TYPE_SECRET_VARTIME_OP`. Runtime checks emit `E_LATTICE_RANK_DEFICIENT`, `E_LATTICE_DIM_MISMATCH`, and `W_LATTICE_BUDGET_HIT`. |
| **Recommended Replacement** | Use directly for lattice cryptanalysis, trapdoor experiments, and algebraic modeling. For constant-time deployed key exchange, use `std.crypto.MLKEM`. |

## 2. Cryptographic Lattice Builders & Discrete Gaussian Sampling

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(cryptographic construction & cryptanalysis builders)* |
| **Required Assumptions** | Depends on construction: SIS (`q_ary_perp`), LWE (`q_ary_image`, `kannan`), NTRU (`ntru`), Subset-Sum (`knapsack`), HNP (`hnp`), and smoothing-parameter Gaussian preimage sampling (`sample_gaussian`) |
| **Concrete Security** | Exact integer embeddings for arbitrary moduli `q >= 2` (prime or composite); Klein/GPV `sample_gaussian` uses deterministic `ChaCha20Rng` (or `--seed os`) |
| **Standards & Industry Use** | Ajtai/Micciancio q-ary lattices ($\Lambda_q^\perp(A)$, $\Lambda_q(A)$), HPS98 NTRU public lattices, CJLOSS (1992) knapsack attacks, Kannan CVP-to-SVP embeddings, ECDSA/DSA Hidden Number Problem (HNP) lattices, and GPV (2008) trapdoor preimage sampling |
| **Known Attacks & Pitfalls** | Calling `sample_gaussian` with `sigma` below the smoothing parameter $\eta_\epsilon(\Lambda)$ leaks information about the trapdoor basis geometry. Do not run `sample_gaussian`, `lll`, or `bkz` inside `@constant_time` on secret values (`E_TYPE_SECRET_VARTIME_OP`). |
| **ProofOven Detection** | `E_TYPE_SECRET_VARTIME_OP` guards `@constant_time` functions; `E_LATTICE_DIM_MISMATCH` catches center/target dimension errors; `E_LATTICE_RANK_DEFICIENT` rejects singular or empty inputs. |
| **Recommended Replacement** | Use directly for prototyping lattice schemes, trapdoor sampling, and custom `.oven` cryptanalysis scripts. |

---

## API & Signatures

Import `Lattice` via `import std.lattice.Lattice` (or import static builders directly via `import std.lattice.{q_ary_perp, ntru, ...}`).

### Constructors & Static Builders

| Constructor | Parameters & Defaults | Returns / Notes |
| :--- | :--- | :--- |
| `Lattice(rows)` | `rows` (or named `basis`): 2D integer `List` or `Matrix` | Full-row-rank `Lattice`. Rejects empty, jagged, or rank-deficient inputs with `E_LATTICE_RANK_DEFICIENT`. |
| `Lattice.from_generating_set(rows)` | `rows` (or named `generators`): 2D integer `List` or `Matrix` | Canonical HNF `Lattice` spanning `rows` (linearly dependent rows are reduced away). Rejects all-zero input with `E_LATTICE_RANK_DEFICIENT`. |
| `Lattice.q_ary_perp(A, q)` | `A`: `k x n` integer matrix, `q >= 2` | Canonical full-rank `n x n` HNF basis of $\Lambda_q^\perp(A) = \{ x \in \mathbb{Z}^n : A x \equiv 0 \pmod{q} \}$ with `.modulus == q`. |
| `Lattice.q_ary_image(A, q)` | `A`: `m x n` integer matrix, `q >= 2` | Canonical full-rank `m x m` HNF basis of $\Lambda_q(A) = \{ y \in \mathbb{Z}^m : \exists s \in \mathbb{Z}^n,\, y \equiv A s \pmod{q} \}$ with `.modulus == q`. |
| `Lattice.ntru(h, q)` | `h`: length-`N` integer coefficient list, `q >= 2` | `2N x 2N` HPS98 NTRU public lattice `[[I_N, H_circ], [0, q*I_N]]` over $\mathbb{Z}[x]/(x^N - 1)$ with `.modulus == q`. |
| `Lattice.knapsack(weights, target_sum)` | `weights`: integer list, `target_sum: Int` | `(n+1) x (n+1)` CJLOSS (1992) subset-sum lattice. |
| `Lattice.kannan(basis, target, weight?)` | `basis` (or `lattice`): `Lattice` or integer matrix, `target: Int[*]`, `weight: Int = 1` | `(m+1) x (n+1)` Kannan CVP-to-SVP embedding `[[B, 0], [target, weight]]`. Checks `E_LATTICE_DIM_MISMATCH` and `E_LATTICE_RANK_DEFICIENT`. |
| `Lattice.hnp(q, samples)` | `q > 1`, `samples`: list of `(t, u)` or `(t, u, leaked_bits)` tuples (`leaked_bits` defaults to `1`) | `(d+2) x (d+2)` Hidden Number Problem Kannan lattice with `.modulus == q`. |

### Operators & Read-Only Properties

| Syntax | Type | Semantics |
| :--- | :--- | :--- |
| `L1 == L2` / `L1 != L2` | `Bool` | Basis-independent lattice equality via canonical Hermite Normal Form (`L1` and `L2` span the same discrete subgroup of $\mathbb{Z}^n$). |
| `v in L` | `Bool` | Exact lattice membership test via HNF (`true` iff integer vector `v` lies in $\mathcal{L}(B)$; `false` if `len(v) != L.dim`). |
| `L.basis` | `Matrix` | `L.rank x L.dim` exact integer basis matrix (index rows with `L.basis[i]`). |
| `L.rank` | `Int` | Number of linearly independent basis rows `m`. |
| `L.dim` | `Int` | Ambient space dimension `n` (`m <= n`). |
| `L.modulus` | `Int \| Unit` | Modulus `q` for `q_ary_perp`, `q_ary_image`, `ntru`, and `hnp` lattices; `Unit` otherwise. |

### Instance Methods (17)

| Method | Parameters & Defaults | Returns | Notes & Diagnostics |
| :--- | :--- | :--- | :--- |
| `L.lll(delta?, max_swaps?)` | `delta = 0.99` in `(0.25, 1.0]`, `max_swaps = 200_000` | `Lattice` | LLL-reduced basis preserving `.modulus`. Emits `W_LATTICE_BUDGET_HIT` if swap cap is reached. |
| `L.lll_with_transform(delta?, max_swaps?)` | `delta = 0.99`, `max_swaps = 200_000` | `(Lattice, Matrix)` | Returns `(L_red, U)` with unimodular `U` satisfying `U * L.basis == L_red.basis`. Emits `W_LATTICE_BUDGET_HIT` on budget hit. |
| `L.bkz(block_size?, max_tours?, max_nodes?)` | `block_size = 20` (`>= 2`), `max_tours = 8`, `max_nodes = 50_000` (`15_000` on `wasm32`) | `Lattice` | BKZ-reduced basis preserving `.modulus`. Emits `W_LATTICE_BUDGET_HIT` on tour/node cap. |
| `L.bkz_with_transform(block_size?, max_tours?, max_nodes?)` | `block_size = 20`, `max_tours = 8`, `max_nodes = 50_000` (`15_000` on `wasm32`) | `(Lattice, Matrix)` | Returns `(L_red, U)` with unimodular `U` satisfying `U * L.basis == L_red.basis`. Emits `W_LATTICE_BUDGET_HIT` on cap. |
| `L.hnf()` | none | `Lattice` | Canonical Hermite Normal Form basis for the same lattice. |
| `L.cvp(target)` | `target: Int[*]` | `Int[*]` | Babai nearest-plane approximate CVP vector in `L`. Emits `E_LATTICE_DIM_MISMATCH` if `len(target) != L.dim`. |
| `L.cvp_exact(target, max_nodes?)` | `target: Int[*]`, `max_nodes = 50_000` (`15_000` on `wasm32`) | `Int[*]` | Exact Schnorr-Euchner enumeration CVP vector in `L`. Emits `E_LATTICE_DIM_MISMATCH` and `W_LATTICE_BUDGET_HIT`. |
| `L.svp(max_nodes?)` | `max_nodes = 50_000` (`15_000` on `wasm32`) | `Int[*]` | Exact Schnorr-Euchner enumeration shortest nonzero vector in `L`. Emits `W_LATTICE_BUDGET_HIT` and `E_LATTICE_RANK_DEFICIENT`. |
| `L.sample_gaussian(center, sigma)` | `center: Int[*]`, `sigma: Float > 0` | `Int[*]` | Klein (2000) / GPV (2008) discrete Gaussian sample $v \in L$ centered at `center` with width `sigma`. Emits `E_LATTICE_DIM_MISMATCH`. |
| `L.det_sq()` | none | `Int` | Exact squared covolume $\det(B B^T) \in \mathbb{Z}_{>0}$. |
| `L.covolume()` | none | `Float` | Lattice determinant (covolume) $\sqrt{\det(B B^T)}$. |
| `L.gso()` | none | `(Matrix, Matrix, Float[*])` | Gram-Schmidt orthogonalization `(mu, B_star, norm_sq)`. |
| `L.dual()` | none | `(Lattice, Int)` | Exact integer-scaled dual `(L_dual_scaled, denom)` where the true dual basis is `(1 / denom) * L_dual_scaled.basis`. Emits `E_LATTICE_RANK_DEFICIENT`. |
| `L.gh()` | none | `Float` | Gaussian Heuristic estimate for $\lambda_1(L)$. |
| `L.rhf()` | none | `Float` | Root Hermite Factor $\delta_0 = (\|b_0\| / \det(L)^{1/m})^{1/m}$. |
| `L.orthogonality_defect()` | none | `Float` | Hadamard orthogonality defect $\prod_i \|b_i\| / \det(L)$. |
| `L.is_lll_reduced(delta?)` | `delta = 0.99` in `(0.25, 1.0]` | `Bool` | Returns `true` iff `L.basis` satisfies size-reduction and the Lovasz condition for `delta`. |

---

## Runnable Examples

### Example 1: LLL, Unimodular Transform & Basis-Independent HNF Equality

```oven
import std.lattice.Lattice

test "LLL reduction, unimodular transform, and HNF equality":
  L = Lattice([
    [1, 1, 1],
    [-1, 0, 2],
    [3, 5, 6]
  ])

  (L_red, U) = L.lll_with_transform(delta = 0.99)
  assert(L_red.is_lll_reduced(0.99))
  assert(L == L_red)
  assert(L == L.hnf())
  assert(U * L.basis == L_red.basis)
  assert(L_red.det_sq() == L.det_sq())

  v = L_red.basis[0]
  assert(v in L)
  assert(not ([1, 0, 0] in L))
```

### Example 2: q-ary SIS Short Vector (`Lattice.q_ary_perp`)

```oven
import std.lattice.Lattice

fn norm_sq(v: Int[*]) -> Int:
  sum([ x * x | x in v ])

test "q-ary SIS short vector via LLL":
  q = 97
  A = [
    [12, 35, 71, 4, 53],
    [29, 14, 63, 88, 17]
  ]

  L = Lattice.q_ary_perp(A, q)
  assert(L.rank == 5 and L.dim == 5 and L.modulus == q)

  L_red = L.lll()
  x = L_red.basis[0]
  assert(x in L)
  assert(norm_sq(x) > 0)

  // Verify A * x == 0 (mod q)
  for r in 0..len(A):
    acc = 0
    for c in 0..len(x):
      acc += A[r][c] * x[c]
    assert(acc % q == 0)
```

### Example 3: Toy NTRU Key Recovery (`Lattice.ntru` + `bkz(20)`)

```oven
import std.lattice.Lattice

fn norm_sq(v: Int[*]) -> Int:
  sum([ x * x | x in v ])

test "Toy NTRU key recovery with BKZ-20":
  // N = 7, q = 127 public key h = f^-1 * g mod (x^7 - 1, 127)
  // Secret f = [1, 1, 0, -1, 0, 1, 0], g = [0, 1, -1, 0, 1, 0, 0] (norm_sq = 7)
  q = 127
  h = [2, 55, 98, 51, 116, 107, 16]

  L = Lattice.ntru(h, q)
  assert(L.rank == 14 and L.dim == 14 and L.modulus == q)

  L_red = L.bkz(20)
  assert(L == L_red)

  v = L_red.basis[0]
  assert(v in L)
  assert(norm_sq(v) == 7)

  // Recovered (f', g') satisfies f' * h == g' (mod x^7 - 1, q)
  f_rec = v[0..7]
  g_rec = v[7..14]
  for j in 0..7:
    acc = 0
    for i in 0..7:
      acc += f_rec[i] * h[(j + 7 - i) % 7]
    assert((acc - g_rec[j]) % q == 0)
```

### Example 4: Klein/GPV Discrete Gaussian Trapdoor Sampling

```oven
import std.lattice.Lattice

test "Klein/GPV discrete Gaussian sampling over a reduced q-ary trapdoor":
  q = 97
  A = [
    [12, 35, 71, 4],
    [29, 14, 63, 88]
  ]

  L = Lattice.q_ary_perp(A, q)
  T = L.lll()
  center = [10, -5, 18, 7]
  sigma = 20.0

  v = T.sample_gaussian(center, sigma)
  assert(v in L)
  assert(len(v) == L.dim)

  // Every sampled vector satisfies the q-ary parity check A * v == 0 (mod q)
  for r in 0..len(A):
    acc = 0
    for c in 0..len(v):
      acc += A[r][c] * v[c]
    assert(acc % q == 0)
```

#### Further Reading

- [Lenstra, Lenstra & Lovasz: Factoring Polynomials with Rational Coefficients (LLL, Math. Ann. 1982)](https://link.springer.com/article/10.1007/BF01457454)
- [Schnorr & Euchner: Lattice Basis Reduction: Improved Practical Algorithms and Solving Subset Sum Problems (Math. Program. 1994)](https://link.springer.com/article/10.1007/BF01581144)
- [Gama & Nguyen: Predicting Lattice Reduction (EUROCRYPT 2008)](https://link.springer.com/chapter/10.1007/978-3-540-78967-3_3)
- [Oded Regev: On Lattices, Learning with Errors, Random Linear Codes, and Cryptography (STOC 2005 / JACM 2009)](https://cims.nyu.edu/~regev/papers/qcrypto.pdf)
- [Gentry, Peikert & Vaikuntanathan: Trapdoors for Hard Lattices and New Cryptographic Constructions (GPV, STOC 2008 / ePrint 2007/432)](https://eprint.iacr.org/2007/432)
- [Micciancio & Goldwasser: Complexity of Lattice Problems: A Cryptographic Perspective (Springer 2002)](https://link.springer.com/book/10.1007/978-1-4615-0897-7)
