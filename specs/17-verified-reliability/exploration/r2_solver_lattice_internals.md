# Round-2 Deep Exploration #4: Solver (`QF_BV`, `QF_LRA`, `QF_UFLIA`, `CDCL`/`LRAT`, `MILP`, `QF_FF`) & Lattice/Cryptanalysis Internals

- **Scope:**
  - `compiler/crates/proofoven-solver/src/{bv,uf_lia,sat,lrat,bundled,qf_ff,lib}.rs`
  - `compiler/crates/proofoven-lattice/src/{structure,constructions,hnp,lll,bkz,enum_svp,sampling,boneh_durfee,rsa_audit,dlog,lib}.rs`
  - `compiler/crates/proofoven-eval/src/stdlib/{lattice,dist}.rs`
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs` (lattice & RSA/ECDSA/LWE attack integration)
- **Binary & Oracles:** Prebuilt `compiler/target/release/oven` (`oven 0.5.1`, `--format plain`) + independent Python 3 mathematical verification. Zero `cargo build`/`cargo test`/`lake build` invocations; zero edits outside this report.
- **Deduplication:** Cross-checked against `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01`..`S17-A-12`, `DEEP-SLV-01`..`15`, `DEEP-LAT-01`..`15`, `DEEP-EVAL-01`..`21`, `DEEP-AUX-01`..`16`). All 9 findings below (`R2-SLV-01`..`R2-SLV-09`) are newly discovered and distinct from Round 1.

---

## 1. Summary Table of New Findings (`R2-SLV-01` .. `R2-SLV-09`)

| ID | Class (§6 Rubric) | Severity | One-Line Summary | Verification |
|---|---|---|---|---|
| `R2-SLV-01` | `SOUND-FN`, `INCOMPLETE-SILENT` | **CRITICAL** | `boneh_durfee_factor` only accepts homogeneous degree-1 vectors `a*u + b*x`, mathematically reducing the entire Boneh–Durfee attack ($d < N^{0.292}$) to Wiener's 2D bound ($d < N^{0.25}$) and missing all $N^{0.25} \le d < N^{0.292}$ keys. | **Confirmed (CLI)** |
| `R2-SLV-02` | `SOUND-FN`, `INCOMPLETE-SILENT` | **CRITICAL** | `solve_milp_fallback` skips branching on continuous vars with `span < 1e-4` and checks only one box corner, returning **false `MilpStatus::Infeasible`** on the trivially feasible bounded LP $\min(x+y)$ s.t. $x+y=1,\; 0 \le x,y \le 1$. | `(read-only)` |
| `R2-SLV-03` | `SOUND-FN`, `INCOMPLETE-SILENT` | **HIGH** | `audit_lwe` embeds unscaled secret coordinates `[A^T \| I_n]`, causing `oven attack` to report `NO ATTACK FOUND` (`rc=0`) even on a trivial 4-dim **noiseless** ($e = 0$) uniform-secret LWE instance. | **Confirmed (CLI)** |
| `R2-SLV-04` | `SOUND-FN`, `FAIL-OPEN`, `HARDCODED` | **HIGH** | ROCA (CVE-2017-15361) fingerprint is nested inside `t.n.bits() <= 256` (never runs on any 512–4096-bit RSA key!) AND caps its subgroup loop at `500_000 < ord_M(65537) = 637_560`, silently missing 21.58% of genuine ROCA keys even below 256 bits. | **Confirmed (CLI)** |
| `R2-SLV-05` | `SOUND-FN`, `HARDCODED`, `ROBUSTNESS` | **HIGH** | Hardcoded 8-iteration `f64` peeling loops (`for _ in 0..8`, max 424 bits) break `babai_nearest_plane`, `cvp_enum`, and `sample_discrete_gaussian_lattice` on 512-bit+ targets/centers on $I_2$ (errors of $2^{70}$–$2^{1023}$; `-22,557σ` Gaussian shift; zero warning at 1500 bits for `cvp_exact`). | **Confirmed (CLI)** |
| `R2-SLV-06` | `INCOMPLETE-SILENT`, `UNCERTAINTY-HIDDEN` | **HIGH** | `solve_uflia` asserts only equalities from the LRA model into `CongruenceClosure` and omits arrangement disequalities (`cc.add_ne`), causing EUF congruence merges between distinct LRA variables to silently fail `model.verify()` and return `Unknown` on trivial SAT and UNSAT `QF_UFLIA` formulas. | `(read-only)` |
| `R2-SLV-07` | `ROBUSTNESS`, `INCOMPLETE-SILENT` | **MED** | `Lattice.knapsack` bypasses the `Lattice` full-rank invariant on **every** balanced subset-sum ($\sum w_i = 2S$, e.g. `Lattice.knapsack([1, 2, 3, 4], 5)` -> `rank: 5, det_sq: 0, hnf_rank: 4`) and `[0, 0], 0`, failing downstream `L.dual()`. | **Confirmed (CLI)** |
| `R2-SLV-08` | `SOUND-FN`, `ROBUSTNESS` | **MED** | `babai_rounding` back-substitutes using 53-bit truncated `gso.mu_mant` and breaks early when `max_abs_x < 1e12`; catastrophic cancellation yields a **$2^{140}$ error** on an exact lattice vector (`B = [[1,0,0],[2^200,1,0],[2^200+2^140,0,1]]`, `target = [0,1,-1]`). | `(read-only)` |
| `R2-SLV-09` | `INCOMPLETE-SILENT`, `ROBUSTNESS` | **MED** | Boundary/input validation defects: `coppersmith_small_root`/`coppersmith_factor_roots` miss exact root `x = 0` when `x_bound == 0`; `CadicalLratTracer` mis-indexes original clause IDs if CaDiCaL skips tautologies; `LinExpr::sub` preserves zero coeffs from `pub coeffs` causing div-by-zero panic in `solve_lra`; `BvExpr::eval` lacks `lo >= 64` guard. | `(read-only)` |

---

## 2. Detailed Findings (§6 Rubric)

---

### `R2-SLV-01` — `boneh_durfee_factor` is mathematically incapable of breaking any key in the Boneh–Durfee regime ($N^{0.25} \le d < N^{0.292}$)
- **Class:** `SOUND-FN`, `INCOMPLETE-SILENT` · **Severity:** `CRITICAL` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-lattice/src/boneh_durfee.rs:34-48, 314-332, 373-402`
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:2204-2260`
  ```rust
  // compiler/crates/proofoven-lattice/src/boneh_durfee.rs:314-332
  let mut shifts: Vec<UPoly> = Vec::new();
  for k in 0..=m {
      let mult = pow_f(e, m - k);
      for i in 0..=(m - k) {
          shifts.push(shift_poly(&a_coeff, k, i, 0, &mult));
      }
  }
  if t > 0 {
      for j in 1..=t {
          let start = (m / t) * j;
          for k in start..=m {
              let mult = pow_f(e, m - k);
              shifts.push(shift_poly(&a_coeff, k, 0, j, &mult));
          }
      }
  }
  // ... lines 387-397:
  for (mkey, coeff) in &up {
      match *mkey {
          (1, 0, 0) => a_coeff = Some(coeff.clone()),
          (0, 1, 0) => b_coeff = Some(coeff.clone()),
          _ => {
              linear_ok = false;
              break;
          }
      }
  }
  ```
- **Observed vs. Expected (with Mathematical Proof):**
  - `boneh_durfee_factor` advertises *"Boneh–Durfee small-private-exponent RSA attack (`d < N^0.292`) via the Herrmann–May bivariate modular polynomial construction"*, and `targeted.rs:2204-2235` runs 10 attempts up to `(delta=0.292, m=4, t=2)` before reporting `✓ no break found within Wiener / Coppersmith / small-factor / CRT model`.
  - **Algebraic proof of impossibility for $\delta \ge 0.25$:**
    1. Every shift polynomial constructed by `shift_poly(A, k, i, j, mult)` is $(u + Ax)^k x^i y^j \cdot e^{m-k}$, which is **strictly homogeneous of total degree $k + i + j$** in $(u, x, y)$ (the $y$-shifts never apply the relation $xy = u - 1$).
    2. For `(m=4, t=2)`, the shift degrees partition orthogonally: degree 0 has 1 shift `(0,0,0)`; degree 1 has **only 2 shifts** `{(0,1,0), (1,0,0)}`; all remaining 15 shifts have degree $\ge 2$.
    3. Lines 387–397 discard every reduced lattice row containing any monomial other than `u = (1,0,0)` and `x = (0,1,0)`. Because monomials of distinct homogeneous degrees are linearly independent, any vector passing `linear_ok` **must** be an integer combination of **only** the 2 degree-1 shifts $e^{m-1}(u + Ax)$ and $e^m x$ — all 15 higher-degree shifts (`m > 1`, `t > 0`) are 100% mathematically dead weight.
    4. In the 2D sublattice $\operatorname{span}((U, AX), (0, eX))$ of determinant $e X U \approx N^{1 + 2\delta + 1/2}$, the unique vanishing vector $(k U, (k(p+q) - 1) X)$ has norm $\sim N^{2\delta + 1/2}$, which is shorter than the Minkowski bound $\sqrt{e X U} \sim N^{\delta + 3/4}$ **if and only if** $2\delta + \tfrac{1}{2} < \delta + \tfrac{3}{4} \iff \delta < 0.25$ (Wiener's bound, already solved by `wiener_continued_fraction_check`).
  - Therefore, `boneh_durfee_factor` can **never** break any RSA key in the Boneh–Durfee regime $0.25 \le \delta < 0.292$.
- **Minimal Repro & Verbatim Output:**
  - Target JSON (`rsa_key`, 256-bit $N$, 68-bit $d$, $\delta = \log_2(d)/\log_2(N) = 0.2619 \in (0.25, 0.292)$):
    ```bash
    compiler/target/release/oven --format plain attack --target t_bd_0265.json
    ```
  - Output (`rc=4`, missed completely after spending 2.6 s reducing dead-weight high-degree lattices):
    ```text
    == ProofOven Targeted Cryptanalysis [WEAK KEY / POLICY WARNING [2598ms]] ==
    Result  WEAK KEY / POLICY WARNING
    Target  boneh_durfee_delta_0265  (rsa_key)
      ⚠ [W_KEY_RSA_SMALL] RSA modulus is 256 bits, below policy minimum 2048 bits
      … RSA CRT key consistency — no private/CRT components supplied (public-only audit)
      ✓ no break found within Wiener / Coppersmith / small-factor / CRT model
    Epistemic Horizon Receipt
      Status : NO ATTACK FOUND WITHIN MODEL
    ```
  - Control (`delta = 0.22`, same 256-bit $N$): `rc=5`, breaks in 13 ms and fires **both** `[BRK-RSA-WIENER]` and `[BRK-RSA-BONEH-DURFEE]` (confirming `boneh_durfee_factor` only solves Wiener instances $\delta < 0.25$).
- **Family Search:** Checked `coppersmith_small_root`, `coppersmith_factor_roots` (`rsa_audit.rs:296-456`) — both correctly extract univariate higher-degree polynomials and solve them (verified live up to 1024-bit RSA, $e \in \{3, 7, 11\}$). Only `boneh_durfee.rs` restricts extraction to homogeneous degree-1 vectors.
- **Proposed General Fix:** In `boneh_durfee.rs`, rewrite shifts in bivariate $(x, y)$ (substituting $u = xy + 1$ or working directly in $(x, y)$ with Herrmann–May unravelled linearization), extract the two shortest algebraically independent reduced polynomials $g_1(x, y), g_2(x, y)$, compute their exact univariate resultant $\operatorname{Res}_x(g_1, g_2) \in \mathbb{Z}[y]$ (or Gröbner basis / Sylvester matrix), find integer roots $y_0 = -(p+q)$, and verify $p \cdot q = N$. Until implemented, do not advertise `d < N^0.292` coverage in the horizon receipt.

---

### `R2-SLV-02` — `solve_milp_fallback` returns false `MilpStatus::Infeasible` on trivially feasible bounded continuous LPs
- **Class:** `SOUND-FN`, `INCOMPLETE-SILENT` · **Severity:** `CRITICAL` · **Status:** `(read-only)`
- **Location:** `compiler/crates/proofoven-solver/src/bundled.rs:808-845`
  ```rust
  // compiler/crates/proofoven-solver/src/bundled.rs:808-843
  for j in 0..n {
      let span = ub[j] - lb[j];
      if span > 1e-7 {
          if !is_int[j] && span < 1e-4 {
              continue;
          }
          ...
          branch_var = Some(j);
      }
  }
  let Some(v) = branch_var else {
      // Candidate point (all variables fixed): pick objective-optimal endpoint within tiny interval.
      let mut pt = vec![0.0; n];
      for j in 0..n {
          pt[j] = if is_int[j] { lb[j].round() } else if obj[j] >= 0.0 { lb[j] } else { ub[j] };
          ...
      }
      let feasible = le_rows.iter().all(|(row, rhs)| {
          let lhs: f64 = row.iter().map(|&(j, a)| a * pt[j]).sum();
          lhs <= *rhs + 1e-6
      });
      if feasible && val_obj < best_obj - 1e-9 { ... }
      continue;
  };
  ```
- **Observed vs. Expected:**
  - `solve_milp_fallback` is the active MILP/LP backend whenever `--no-default-features` or `wasm32` (`proofoven-wasm`) is built (`bundled.rs:914-929`).
  - When branching bisects a continuous variable box until `span = ub[j] - lb[j] < 1e-4` (here $2^{-14} = 6.1035 \times 10^{-5} < 10^{-4}$), line 811 stops subdividing (`continue`) and treats the box as a leaf.
  - At the leaf, lines 825–833 evaluate **only a single corner** (`lb[j]` whenever `obj[j] >= 0.0`, else `ub[j]`), and test feasibility against tolerance `1e-6` — **100× tighter than the `1e-4` leaf box width**!
  - **Concrete counterexample (trivially feasible bounded LP):**
    - Variables: `x, y` continuous, `0.0 <= x <= 1.0`, `0.0 <= y <= 1.0`, `sense = Minimize`, objective `x + y` (or even `0 * x + 0 * y`).
    - Constraint: `x + y == 1.0` (normalized to `x + y <= 1.0` and `-x - y <= -1.0`).
    - **Independent mathematical ground truth:** Optimal value is `1.0`, attained by every point $(x, 1-x)$ for $x \in [0, 1]$ (e.g. $x = 0.5, y = 0.5$).
    - **Exact trace of `solve_milp_fallback` (verified by exact Python simulation):** After 14 bisections, every leaf box has `ub[x] - lb[x] = 2^{-14} = 6.1035e-5 < 1e-4` and FBBT tightens `[lb[y], ub[y]] = [1 - ub[x], 1 - lb[x]]`. Thus `lb[x] + lb[y] = 1 - 2^{-14} = 0.99993896 < 1.0 - 1e-6`. Every single one of the `16,384` leaves (total `32,767` nodes, `hit_budget = false`) fails `feasible`! At line 900, `best_vals` is `None` and `!hit_budget`, so `solve_milp_fallback` returns **`MilpStatus::Infeasible`**!
  - **Security impact:** In MILP-based cryptanalysis (e.g. `symmetric_trails.rs`), a false `Infeasible` from the solver is interpreted as a **lower bound / non-existence proof** (no differential/linear trail exists), turning a soundness-FN in the MILP solver into a **false security claim** (`SOUND-FP`) on WASM / pure-Rust builds.
  - **Distinct from `DEEP-SLV-14`:** `DEEP-SLV-14` reported silent clamping of unbounded variables to `[-1e6, 1e6]` (returning spurious `Optimal`). Here, a strictly bounded `[0, 1]` feasible continuous LP returns **false `Infeasible`**.
- **Family Search:** Checked `solve_milp_highs` (`bundled.rs:514-608`, delegates LP relaxation to HiGHS simplex) and `solve_lra` (`uf_lia.rs:592-830`, exact rational simplex). Only `solve_milp_fallback` relies on interval bisection + single-corner testing for continuous variables.
- **Proposed General Fix:** Solve continuous relaxations at nodes (or leaves) with `uf_lia::solve_lra` (exact rational simplex, already in the same crate!) or return `MilpStatus::Unknown` whenever continuous variables remain unfixed (`span > 1e-9`) and the box is not proven infeasible by FBBT/LP relaxation. Never return `MilpStatus::Infeasible` after discarding a leaf whose corner check failed inside a non-degenerate continuous box.

---

### `R2-SLV-03` — `audit_lwe` embeds unscaled secret coordinates, failing even on a trivial 4-dim noiseless ($e = 0$) uniform-secret LWE instance
- **Class:** `SOUND-FN`, `INCOMPLETE-SILENT` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:4240-4315`
  ```rust
  // compiler/crates/proofoven-cryptanalysis/src/targeted.rs:4240-4271
  // Rows: [A_col_j | e_j] for j in 0..n, plus [q * e_i | 0] for i in 0..m.
  let mut basis: Vec<Vec<BigInt>> = Vec::with_capacity(dim);
  for j in 0..n {
      let mut row = vec![BigInt::zero(); dim];
      for i in 0..m {
          row[i] = mod_norm(&t.a[i][j], &t.q);
      }
      row[m + j] = BigInt::one();
      basis.push(row);
  }
  ...
  // Babai CVP: target (b, 0)
  let mut target_vec = vec![BigInt::zero(); dim];
  for i in 0..m { target_vec[i] = mod_norm(&t.b[i], &t.q); }
  let closest = babai_cvp(&reduced, &target_vec);
  ```
- **Observed vs. Expected:**
  - In standard Regev LWE ($b \equiv A s + e \pmod q$), the secret $s \in \mathbb{Z}_q^n$ is uniformly random ($\|s\| \approx q\sqrt{n/12}$), while only the error $e$ is short ($\|e\| \ll q$).
  - `audit_lwe` appends an unscaled identity block `I_n` (`row[m + j] = 1`) and queries CVP against `(b, 0)` (and Kannan embedding with `m_embed = (1 << (error_bound.bits() + 3)) * (m + n + 1)`). Consequently, the true lattice vector $(As \bmod q, s)$ lies at Euclidean distance $\sqrt{\|e\|^2 + \|s\|^2} \approx \|s\| \approx q/2$ from `(b, 0)` — orders of magnitude larger than the lattice covering radius and `m_embed`!
  - Even when **$e = 0$ (completely noiseless linear system $As \equiv b \pmod q$ solvable in microseconds by Gaussian elimination or standard $\Lambda_q(A)$ CVP)**, `audit_lwe` fails completely and reports `NO ATTACK FOUND WITHIN MODEL` (`rc=0`).
- **Minimal Repro & Verbatim Output:**
  - Target JSON (`small_lwe`, $q = 65537$, $n = 4$, $m = 8$, uniform $s = [12345, 23456, 34567, 45678]$, $b = As \bmod q$, `error_bound = "0x0"`):
    ```bash
    compiler/target/release/oven --format plain attack --target t_lwe_noiseless.json
    ```
  - Output (`rc=0`):
    ```text
    == ProofOven Targeted Cryptanalysis [NO ATTACK FOUND WITHIN MODEL [4ms]] ==
    Result  NO ATTACK FOUND WITHIN MODEL
    Target  noiseless_uniform_lwe_4x8  (small_lwe)
      ✓ no secret vector found within LLL/BKZ + babai/embedding budget
    Epistemic Horizon Receipt
      Status : NO ATTACK FOUND WITHIN MODEL
      Bounds : noiseless_uniform_lwe_4x8: LWE A is 8x4, q = 17 bits; error_bound = 0
    ```
  - Control (same $A, q$, small secret $s = [1, -1, 1, 0]$, `error_bound = "0x1"`): `rc=5`, `[BRK-LWE-LATTICE]` recovered in 2 ms.
- **Family Search:** `proofoven-lattice/src/constructions.rs::q_ary_image` builds the exact $m \times m$ $\Lambda_q(A)$ lattice without secret-coordinate penalty, yet `audit_lwe` does not use it (nor Gaussian elimination for `error_bound == 0`).
- **Proposed General Fix:** First attempt exact linear solve over $\mathbb{Z}_q$ when `error_bound == 0` (or via $n$-row subsets). For general LWE without small-secret restriction (`secret_bound.is_none()`), run CVP/Kannan embedding on the $m$-dimensional q-ary image lattice $\Lambda_q(A)$ (via `q_ary_image`) to recover $v = As \bmod q$ at distance $\|e\|$ from $b$, then solve $As \equiv v \pmod q$ for $s$. Reserve the $(m+n)$-dim Bai–Galbraith `[A^T | w_s * I_n]` embedding for small-secret LWE with weight $w_s \approx \text{error\_bound} / \text{secret\_bound}$.

---

### `R2-SLV-04` — ROCA (CVE-2017-15361) fingerprint is dead code for all RSA keys `> 256` bits and misses 21.58% of genuine ROCA keys even below 256 bits
- **Class:** `SOUND-FN`, `FAIL-OPEN`, `HARDCODED` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-cryptanalysis/src/targeted.rs:2344-2482`
  - `compiler/crates/proofoven-lattice/src/rsa_audit.rs:909-934`
  ```rust
  // compiler/crates/proofoven-cryptanalysis/src/targeted.rs:2344-2353, 2463-2482
  let factoring_cap_bits = 256u64;
  if t.n.bits() > factoring_cap_bits {
      bounds.push(format!("RSA Pollard p-1/p+1/rho/ECM factoring skipped: ..."));
  } else if witnesses.is_empty() {
      ...
      // ROCA/Infineon RSALib fingerprint (warning only; no factor).
      if budget.charge(1000) {
          searched.push("RSA ROCA/Infineon RSALib residue fingerprint".to_string());
          if roca_fingerprint(&t.n) { ... }
      }
  }
  ```
  ```rust
  // compiler/crates/proofoven-lattice/src/rsa_audit.rs:913-933
  let primes = [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
  ...
  for _ in 0..500_000u64 {
      if cur == target { return true; }
      cur = (&cur * &g) % &m;
      if cur == BigInt::one() { return false; }
  }
  false
  ```
- **Observed vs. Expected:**
  1. **Dead code for all real RSA key sizes:** `roca_fingerprint(&t.n)` is mistakenly nested inside the `else` branch of `if t.n.bits() > 256`. Real ROCA-vulnerable Infineon keys are 512, 1024, 2048, 3072, and 4096 bits, and computing $n \bmod M$ takes $< 10\;\mu\text{s}$ regardless of $n$'s bit length. Consequently, **100% of 512–4096-bit ROCA keys pass `oven attack` with `rc=0` and zero warnings**.
  2. **21.58% false-negative rate even at $\le 256$ bits:** For $M = \prod_{p \le 47} p = 614{,}889{,}782{,}588{,}491{,}410$, the exact multiplicative order of $g = 65537 \pmod M$ is:
     $$\operatorname{ord}_M(65537) = \operatorname{lcm}(1, 2, 4, 6, 2, 6, 8, 9, 22, 28, 30, 3, 40, 42, 46) = \mathbf{637{,}560}.$$
     Because line 924 hardcodes a loop cap of `500_000`, every genuine ROCA modulus $n \equiv 65537^a \pmod M$ with $a \in [500{,}000,\; 637{,}559]$ (`137,560 / 637,560 = 21.58%`) silently returns `false`.
- **Minimal Repro & Verbatim Output:**
  - 2049-bit genuine ROCA key ($n \equiv 65537^{100000} \pmod M$, $p, q$ far apart):
    ```bash
    compiler/target/release/oven --format plain attack --target roca_2048_a100k_CONTROL.json
    ```
    Output (`rc=0`, completely skipped!):
    ```text
    == ProofOven Targeted Cryptanalysis [NO ATTACK FOUND WITHIN MODEL [134ms]] ==
    Target  roca_2048_a100k_CONTROL  (rsa_key)
      ✓ 2049-bit modulus >= 2048 bits
      ✓ no break found within Wiener / Coppersmith / small-factor / CRT model
    ```
  - 247-bit genuine ROCA key with $a = 550{,}000 \in [500{,}000, 637{,}560)$:
    ```bash
    compiler/target/release/oven --format plain attack --target roca_250_a550k_MISSED.json
    ```
    Output (`rc=4`, missed `W_KEY_ROCA_FINGERPRINT`):
    ```text
    Target  roca_250_a550k_MISSED  (rsa_key)
      ⚠ [W_KEY_RSA_SMALL] RSA modulus is 247 bits, below policy minimum 2048 bits
      ✓ no break found within Wiener / Coppersmith / small-factor / CRT model
    ```
  - Control (247-bit ROCA key with $a = 100{,}000 < 500{,}000$):
    ```text
      ⚠ [W_KEY_ROCA_FINGERPRINT] RSA modulus for `roca_250_a100k_HIT` matches the ROCA/Infineon RSALib subgroup fingerprint (heuristic, not a proof)
    ```
- **Family Search:** Checked `targeted.rs` for other fast checks accidentally gated by `factoring_cap_bits = 256`; only `roca_fingerprint` is misplaced there (Pollard/Williams/Rho/ECM are legitimately gated).
- **Proposed General Fix:** Move `roca_fingerprint(&t.n)` out of the `t.n.bits() <= 256` block so it runs on all RSA key sizes, and replace the 500,000-iteration loop modulo $M$ with the exact Nemec et al. (CCS 2017) per-prime DLOG / CRT compatibility test across small primes $p \in \{3, \dots, 167\}$ (exact, zero false negatives, $< 500$ ops instead of 500,000).

---

### `R2-SLV-05` — 8-iteration `f64` peeling cap breaks `babai_nearest_plane`, `cvp_enum`, and `sample_discrete_gaussian_lattice` on 512-bit+ targets/centers
- **Class:** `SOUND-FN`, `HARDCODED`, `ROBUSTNESS` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-lattice/src/lll.rs:555-575` (`babai_nearest_plane`)
  - `compiler/crates/proofoven-lattice/src/enum_svp.rs:259, 384-386` (`cvp_enum`)
  - `compiler/crates/proofoven-lattice/src/sampling.rs:106-148` (`sample_discrete_gaussian_lattice`)
  ```rust
  // compiler/crates/proofoven-lattice/src/lll.rs:555-568
  // Refine up to 8 times so even 2048-bit projections round to the exact nearest integer
  for _ in 0..8 {
      if w_int.iter().all(|x| x.is_zero()) { break; }
      let (w_f, w_exp) = vec_to_scaled_f64(&w_int);
      ...
      let q = round_scaled_f64_to_bigint(dot / gso.norm_mant[i], w_exp - gso.norm_exp[i]);
      if q.is_zero() { break; }
      sub_scaled_row(&mut w_int, &reduced_basis[i], &q);
  }
  ```
- **Observed vs. Expected:**
  - Each `f64` iteration peels at most 53 mantissa bits off the projection of `w_int` / `c_int` onto `b*_i`. Thus 8 iterations peel at most **$8 \times 53 = 424$ bits** — contradicting the comment *"so even 2048-bit projections round to the exact nearest integer"*!
  - On any target/center exceeding 424 bits relative to `||b*_i||` (even on the **orthonormal identity lattice $I_2 = \mathbb{Z}^2$**):
    1. **`L.cvp(target)` (`babai_nearest_plane`)** stops prematurely with an unpeeled residual of `bits - 424` bits ($\sim 2^{70}$ on a 511-bit exact lattice point, $\sim 2^{1023}$ on a 1500-bit point!).
    2. **`L.cvp_exact(target)` (`cvp_enum`)** seeds from the broken `babai_nearest_plane` residual `r_target`, computes `y[i] ~ 2^70` (or `2^1023`), and clamps `[lo_f, hi_f]` to `[-1e12, 1e12]` (`enum_svp.rs:384-386`). At 511 bits it exhausts 50,000 nodes with error $\sim 2^{70}$; at 1500 bits `lo == hi == 1e12`, so it explores 1 node and returns an error of **$-1.1235 \times 10^{308}$ with `budget_hit = false` (ZERO warnings!)**.
    3. **`L.sample_gaussian(center, sigma)` (`sample_discrete_gaussian_lattice`)** passes the unpeeled `c_int` to `d_i`: at 511 bits, `f64` drops the low 17 bits of `d_i`, shifting the center by **`-45,115` ($-22{,}557\sigma$ at $\sigma = 2.0$!)**; at 1500 bits, `d_i` overflows to `+inf`, causing `sample_discrete_gaussian_z` (`sampling.rs:36`) to silently return `0`, shifting the sample by **$-9.745 \times 10^{306}$ ($\approx -2^{1020}$)**!
  - **Distinct from `DEEP-LAT-08`/`09`/`10`:** Those findings targeted `sigma/||b*|| < 0.013` hangs, `rel_norm_sq` overflow in DFS, and `ScaledGso` collapsing skewed rows. This defect triggers on the **unit orthonormal lattice $I_2$** at normal $\sigma = 2.0$ solely from the hardcoded `for _ in 0..8` 424-bit ceiling.
- **Minimal Repro & Verbatim Output:**
  ```oven
  // t_512bit_all3.oven (c = sum_{k=0..9} 2^(510 - 55*k) + 12345, a 511-bit exact integer)
  L = Lattice([[1, 0], [0, 1]])
  c = 1340780792994259747260405608714346257121690878091071056758034039511157977976438509467754471819096537803883467827160114084695032197074506430137470471473465
  v_cvp = L.cvp([c, 0])
  v_exact = L.cvp_exact([c, 0])
  v_gauss = L.sample_gaussian([c, 0], 2.0)
  print("in_lattice:", [c, 0] in L)
  print("cvp_err:", v_cvp[0] - c)
  print("cvp_exact_err:", v_exact[0] - c)
  print("gauss_err:", v_gauss[0] - c)
  ```
  Command: `compiler/target/release/oven --format plain roast --seed 42 t_512bit_all3.oven`
  ```text
  Warnings
    ⚠ W_LATTICE_BUDGET_HIT: cvp_exact hit node budget (50000); result may not be globally closest
  Output
  in_lattice: true
  cvp_err: -1180591620717411348537
  cvp_exact_err: -1180591619717411348537
  gauss_err: -45115
  ```
  At 1500 bits (`c = sum_{k=0..11} 2^(1500 - 60*k) + 12345`), `L.cvp_exact([c, 0])` exits `rc=0` with **zero warnings** (`budget_hit = false`) and `cvp_exact_error = -1123558209...e308` ($\approx -2^{1023}$), while `L.sample_gaussian([c, 0], 2.0)` returns `huge_center_diff = -9745314011...e306` ($\approx -2^{1020}$).
- **Family Search:** Same fixed iteration cap pattern in `lll.rs:556` (`for _ in 0..8`), `sampling.rs:106` (`for _ in 0..8`), `lll.rs:602` (`for _iter in 0..16`), and `lll.rs:407` (`for _pass in 0..64` -> fails above ~3400 bits). Also `enum_svp.rs:384-386` clamps `lo_f/hi_f` to `±1e12` without setting `budget_hit = true`.
- **Proposed General Fix:** Replace fixed `for _ in 0..8` loops with a convergence loop bounded by `(w_bits / 40).max(8) + 8` (terminating when `q == 0` or `diff_exp <= 40` and strictly checking progress), and set `budget_hit = true` whenever `lo_f`/`hi_f` clamping in `enum_svp.rs` or `bkz.rs` truncates the enumeration interval.

---

### `R2-SLV-06` — `solve_uflia` omits arrangement disequalities between distinct LRA value groups, returning `Unknown` on trivial SAT and UNSAT `QF_UFLIA` formulas
- **Class:** `INCOMPLETE-SILENT`, `UNCERTAINTY-HIDDEN` · **Severity:** `HIGH` · **Status:** `(read-only)`
- **Location:** `compiler/crates/proofoven-solver/src/uf_lia.rs:1276-1305`
  ```rust
  // compiler/crates/proofoven-solver/src/uf_lia.rs:1285-1303
  let mut cc = base_cc.clone();
  let mut model_merges: Vec<(usize, usize)> = Vec::new();
  for group in val_groups.values() {
      if group.len() >= 2 {
          let head = group[0];
          for &other in &group[1..] {
              if cc.find(head) != cc.find(other) {
                  cc.add_eq(head, other);
                  model_merges.push((head, other));
              }
          }
      }
  }
  match cc.propagate_and_check() {
      Ok(()) => {
          let model = cc.build_model(&lra_model, &int_var_set);
          if model.verify(arith, uf, int_vars) {
              return UfliaResult::Sat(model);
          }
          hit_budget = true;
      }
  ```
- **Observed vs. Expected:**
  - Nelson–Oppen combination over shared variables requires sharing a complete **arrangement** — both equalities ($t_i = t_j$ for identical values) AND disequalities ($t_i \neq t_j$ for distinct values).
  - Step 3b only adds equalities from `val_groups` (`cc.add_eq`) and **never adds disequalities (`cc.add_ne`) between representatives of distinct `val_groups`**.
  - Whenever EUF congruence deduces an equality between two arithmetic variables assigned distinct values by `lra_model`, `cc.propagate_and_check()` misses the conflict (`Ok(())`), `cc.build_model` overwrites `class_val[r]` with the second variable's value while keeping both distinct values in `full_arith`, `model.verify()` returns `false`, and line 1299 sets `hit_budget = true` and **drops the entire search branch without splitting**!
  - **Concrete counterexamples (both trivial, 4 variables):**
    1. **SAT formula returning `Unknown`:** `arith = [y == 1, z == 2, 0 <= x <= 1, w == 0]`, `uf = [f(x) == y, f(w) == z]`, `int_vars = [w, x, y, z]`.
       - True answer: **SAT** (`x = 1, w = 0, y = 1, z = 2, f(1) = 1, f(0) = 2`).
       - Exact trace: `solve_lra` returns `{w: 0, x: 0, y: 1, z: 2}`. Step 3b merges `x == w` -> congruence merges `f(x) == f(w)` -> merges `y == z`. No `Const` or `diseqs` conflict exists, so `propagate_and_check()` returns `Ok(())`. `build_model` sets `uf_table[("f", [0])] = 2` while `arith["y"] = 1`. `model.verify()` returns `false` (`2 != 1`) -> `hit_budget = true` -> stack empty -> returns **`UfliaResult::Unknown`**!
    2. **UNSAT formula returning `Unknown`:** `arith = [y == 1, z == 2, x == 0, w == 0]`, `uf = [f(x) == y, f(w) == z]`.
       - True answer: **UNSAT** ($x = w \implies f(x) = f(w) \implies y = z \implies 1 = 2$).
       - Exact trace: Identical failure -> returns **`UfliaResult::Unknown`** instead of `UfliaResult::Unsat`.
  - **Distinct from `DEEP-SLV-06`:** `DEEP-SLV-06` reported the `Err(_)` conflict-splitting bug (lines 1304–1335) dropping disjuncts on multi-merge conflicts (causing false `Unsat`). This defect is in the `Ok(())` path (lines 1285–1303), where missing arrangement disequalities prevent EUF conflicts from entering the conflict handler at all.
- **Family Search:** Checked `CongruenceClosure::propagate_and_check` (`uf_lia.rs:1018-1064`) — checks distinct `InternedNode::Const` in the same class, but not distinct `lra_model` variable values.
- **Proposed General Fix:** Before calling `cc.propagate_and_check()`, assert `cc.add_ne(rep_i, rep_j)` for every pair of distinct value groups in `val_groups` (or check inside `propagate_and_check` whether any equivalence class contains two shared terms with distinct `lra_model` values), and combine with the fix for `DEEP-SLV-06` (splitting over the full minimal conflicting subset of `model_merges`, not just one pair).

---

### `R2-SLV-07` — `Lattice.knapsack([0, 0], 0)` bypasses the `Lattice` full-rank invariant
- **Class:** `ROBUSTNESS`, `INCOMPLETE-SILENT` · **Severity:** `MED` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-eval/src/stdlib/lattice.rs:423-444`
  - `compiler/crates/proofoven-lattice/src/constructions.rs:124-146`
  ```rust
  // compiler/crates/proofoven-eval/src/stdlib/lattice.rs:437-443
  let basis = proofoven_lattice::knapsack_lattice(&weights, &target_sum)?;
  Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
      basis,
      None,
      ReductionState::None,
  ))))
  ```
- **Observed vs. Expected:**
  - Every `Value::Lattice` is documented and assumed to hold a full-rank basis (`Lattice(rows)` rejects rank-deficient inputs with `E_LATTICE_RANK_DEFICIENT` at `lattice.rs:334-340`).
  - When all weights and `target_sum` are `0` (e.g. `Lattice.knapsack([0, 0], 0)`), the $(n+1) \times (n+1)$ CJLOSS matrix has an all-zero final column (`[[2, 0, 0], [0, 2, 0], [-1, -1, 0]]`), whose rank is $n = 2 < n + 1 = 3$ and determinant is $0$.
  - `Lattice.knapsack` skips `is_full_rank`, creating a corrupted `Value::Lattice` with `L.rank == 3`, `L.det_sq() == 0`, `L.hnf().rank == 2`, which then fails `L.dual()` with `E_LATTICE_RANK_DEFICIENT`.
- **Minimal Repro & Verbatim Output:**
  ```oven
  L = Lattice.knapsack([0, 0], 0)
  print("rank:", L.rank, "det_sq:", L.det_sq(), "hnf_rank:", L.hnf().rank)
  ```
  Command: `compiler/target/release/oven --format plain roast t1_knapsack_zero.oven`
  ```text
  knapsack_zero_rank: 3
  knapsack_zero_det_sq: 0
  knapsack_zero_basis: [[2, 0, 0], [0, 2, 0], [-1, -1, 0]]
  knapsack_zero_hnf_rank: 2
  ```
  And calling `L.dual()` fails with `error: E_LATTICE_RANK_DEFICIENT: Lattice.dual: lattice is rank-deficient`.
- **Family Search:** Checked all other static constructors in `lattice.rs`: `Lattice` checks `is_full_rank`; `from_generating_set` takes `hnf` and rejects empty; `q_ary_perp` and `q_ary_image` return full-rank $q$-ary HNF (`q >= 2`); `ntru` has $\det = q^N > 0$; `kannan` checks `weight != 0` and `is_full_rank` for raw rows; `hnp` has diagonal blocks `q*scale, 2, 2q` with $\det > 0$. Only `knapsack_lattice` can produce a rank-deficient matrix (specifically when `weights` are all 0 and `target_sum == 0`, or more generally when `sum w_i / 2 == target_sum` with `w_i = 0` — wait: check `det(knapsack) = 2^n * (-N_scale * target_sum) - sum_i (-1)*2^{n-1}*(N_scale * w_i) = N_scale * 2^{n-1} * (sum w_i - 2 * target_sum)`!!).
  - **NOTE (Broader Family Discovery — Confirmed Live):** Computing the exact determinant of the CJLOSS matrix:
    $$\det(B_{\text{knapsack}}) = N_{\text{scale}} \cdot 2^{n-1} \cdot \left(\sum_{i=0}^{n-1} w_i - 2 \cdot \text{target\_sum}\right).$$
    So `knapsack_lattice` is **singular ($\det = 0$, rank-deficient!) for EVERY balanced subset-sum / partition instance where $\text{target\_sum} = \frac{1}{2}\sum w_i$**! Confirmed live via `oven roast` on `L = Lattice.knapsack([1, 2, 3, 4], 5)` ($\sum w_i = 10 = 2 \cdot 5$):
    ```text
    balanced_knap_rank: 5 det_sq: 0 hnf_rank: 4
    ```
- **Proposed General Fix:** In `knapsack_lattice`, reject degenerate all-zero inputs or use the standard non-singular CJLOSS/Lagarias–Odlyzko embedding (or add an extra row/check `is_full_rank` and pass through `from_generating_set`/document the rank-$n$ sublattice when $\sum w_i = 2 S$).

---

### `R2-SLV-08` — `babai_rounding` suffers catastrophic cancellation in `f64`, returning a $2^{140}$ error on an exact lattice vector
- **Class:** `SOUND-FN`, `ROBUSTNESS` · **Severity:** `MED` · **Status:** `(read-only)`
- **Location:** `compiler/crates/proofoven-lattice/src/lll.rs:640-672`
  ```rust
  // compiler/crates/proofoven-lattice/src/lll.rs:641-670
  let mut x_scaled = vec![0.0f64; n];
  for j in (0..n).rev() {
      if gso.is_zero[j] { continue; }
      let mut val = scale_f64_pow2(y_mant[j], y_exp[j] - s);
      for i in (j + 1)..n {
          if x_scaled[i] != 0.0 && gso.mu_mant[i][j] != 0.0 {
              val -= scale_f64_pow2(x_scaled[i] * gso.mu_mant[i][j], gso.mu_exp[i][j]);
          }
      }
      x_scaled[j] = val;
  }
  ...
  if !any_nonzero || max_abs_x < 1e12 {
      // Once all coordinates fit accurately in f64 (< 1e12), one rounding step is exact.
      break;
  }
  ```
- **Observed vs. Expected:**
  - `babai_rounding` solves $x_j + \sum_{i > j} x_i \mu_{i,j} = y_j$ in `f64` using `gso.mu_mant`, which drops bits beyond the top 53 bits of each basis row (`vec_to_scaled_f64`), and assumes that if `max_abs_x < 1e12` then one iteration is exact.
  - **Concrete counterexample:**
    - Basis $B = \begin{pmatrix} 1 & 0 & 0 \\ 2^{200} & 1 & 0 \\ 2^{200} + 2^{140} & 0 & 1 \end{pmatrix}$, target $t = (0, 1, -1)$.
    - **Independent math:** $t = 2^{140} b_0 + 1 \cdot b_1 - 1 \cdot b_2 \in \mathcal{L}(B)$ (exact distance **0**).
    - **Trace:** `y = [0, 1, -1]`, `s = 0`, `x_scaled[2] = -1.0`, `x_scaled[1] = 1.0`. Because $200 - 140 = 60 > 53$, `f64(2^200 + 2^140) == f64(2^200)`, so `gso.mu_mant[2][0] == gso.mu_mant[1][0]` and `x_scaled[0] = 0.0 - 2^200 + 2^200 = 0.0`! Now `max_abs_x = 1.0 < 1e12`, so line 667 **breaks after iteration 1**, returning $b_1 - b_2 = (-2^{140}, 1, -1)$ — an error of **$2^{140}$** on an exact lattice vector!
- **Family Search:** Checked `babai_nearest_plane` (`lll.rs:546-579`): subtracts exact `BigInt` rows after each `i` sequentially so it avoids this cross-row cancellation (though it hits `R2-SLV-05` above 424 bits).
- **Proposed General Fix:** Check the actual exact `BigInt` residual norm (or re-run one refinement step when `!any_nonzero` is false) rather than assuming `max_abs_x < 1e12` implies exactness, because cancellation among large `x_i * mu[i][j]` terms destroys precision even when the resulting `x_j` is small.

---

### `R2-SLV-09` — Boundary & input validation defects across `rsa_audit.rs`, `bundled.rs`, `uf_lia.rs`, and `bv.rs`
- **Class:** `INCOMPLETE-SILENT`, `ROBUSTNESS` · **Severity:** `MED` · **Status:** `(read-only)`
- **Locations & Concrete Counterexamples:**
  1. **`coppersmith_small_root` / `coppersmith_factor_roots` (`compiler/crates/proofoven-lattice/src/rsa_audit.rs:300, 354, 392, 444`):**
     - Accepts `x_bound == 0` (`if x_bound.is_negative()`), fills `x_pows = [1, 0, 0, ...]`, then rejects every reduced row at `if x_pows[k].is_zero() { valid = false; break; }`. Silently returns `vec![]` even when $x_0 = 0$ is an exact root ($f(0) \equiv 0 \pmod n$).
  2. **`CadicalLratTracer::add_original_clause` (`compiler/crates/proofoven-solver/src/bundled.rs:103-113`):**
     - Assigns original clause IDs sequentially (`self.next_orig_id += 1`) assuming CaDiCaL calls `add_original_clause` 1-for-1 in input order. If CaDiCaL elides a tautological clause (e.g. `[1, -1]`) before tracing, all subsequent original IDs shift by 1, causing CaDiCaL's LRAT proof to fail `verify_lrat` and silently fall back to the slower pure-Rust CDCL solver (soundness-safe due to `verify_lrat`, but breaks CaDiCaL LRAT tracing on tautology-containing CNFs).
  3. **`LinExpr::sub` (`compiler/crates/proofoven-solver/src/uf_lia.rs:395-415, 656`):**
     - `LinExpr.coeffs` is `pub BTreeMap<String, Rat>`. `LinExpr::add` clones `self.coeffs` without stripping pre-existing zero entries; if a caller constructs `LinExpr { coeffs: { "x": Rat::zero() }, ... }`, `solve_lra` at line 656 computes `&rhs_const / coeff` and **panics** (`Division by zero Rat`).
  4. **`BvExpr::eval` (`compiler/crates/proofoven-solver/src/bv.rs:125-130`):**
     - `BvExpr::Extract { expr, hi, lo }` executes `(expr.eval(env) >> *lo) & slice_mask` without guarding `*lo >= 64` (panics in debug / shifts mod 64 in release if invoked directly outside `solve_bv`, which guards `hi < bits.len() <= 64` in `blast_expr`).
- **Proposed General Fix:** Handle `x_bound == 0` directly by testing `x = 0` in `coppersmith_*`; match original clauses or strip tautologies before CaDiCaL tracing (recording original ID mapping); filter zero coefficients in `LinExpr::add`/`solve_lra`; guard `*lo >= 64` in `BvExpr::eval`.

---

## 3. Coverage Log & Clean Invariants Verified

The following modules, operators, and invariants were audited and independently verified (via `oven roast`, `oven attack`, or mathematical proof) and **held up cleanly**:

| Module / Component | Audited Scope | Verification & Result |
|---|---|---|
| `proofoven-solver/src/bv.rs` | All implemented `BvExpr` (`Var`, `Const`, `Not`, `And`, `Or`, `Xor`, `Add`, `Sub`, `ShlConst`, `ShrConst`, `RotLConst`, `RotRConst`, `Concat`, `Extract`) and `BvConstraint` (`Eq`, `Ne`, `Ult`, `Ule`, `And`, `Or`, `Not`), Tseitin polarity, width checks (`1..=64`), shift $\ge w$, model decoding & verification (`solve_bv_with_config`). | **Clean** (except minor `eval` `lo >= 64` guard in `R2-SLV-09`). Note: `bvmul`, `bvudiv`/`bvurem`, `bvsdiv`/`bvsrem`/`bvsmod`, `bvashr`, `bvslt`/`bvsle`, `zero_extend`/`sign_extend`, `ite`, variable shifts are not implemented in `BvExpr`. |
| `proofoven-solver/src/uf_lia.rs` (`solve_lra`, `Rat`, `DeltaRat`) | `BigInt`-backed `Rat` normalization (`gcd`, `den > 0`), `DeltaRat` strict-inequality ordering, Dutertre–de Moura `pivotAndUpdate` with Bland's rule, `max_steps` returning `LraResult::Unknown`, concrete `delta0` infinitesimal elimination, independent model check. | **Clean** (`solve_lra` core is exact & sound; only `LinExpr` `pub coeffs` zero-coeff edge in `R2-SLV-09` and `solve_uflia` in `R2-SLV-06`). |
| `proofoven-solver/src/sat.rs` & `lrat.rs` | 1-UIP conflict analysis, backtracking level, 2-watched literals on unit/binary/long clauses, level-0 transitive hint cone ordering, RUP verification, `max_conflicts`/`max_decisions` returning `Unknown`, model re-evaluation (`formula.eval`). (No clause deletion implemented, so reason clauses cannot be corrupted.) | **Clean** beyond already-logged `DEEP-SLV-15` (literal `0` / `i32::MIN` / certcheck dup-lit divergence). |
| `proofoven-solver/src/qf_ff.rs` (`groebner_basis`, `univariate_roots`, `sparse_rref_fp`) | `Monomial` grevlex `Ord`, Buchberger S-poly + Hilbert Nullstellensatz `1 in G`, Cantor–Zassenhaus splitting over `F_p` (incl. `p = 2`), Markowitz sparse RREF & witness verification. | **Clean** beyond already-logged `DEEP-SLV-02/03/04/07/08/12/13`. |
| `proofoven-lattice/src/structure.rs` (`hnf`, `hnf_mod_det`, `hnf_mod_q`, `dual_scaled`, `contains`) | Tested live via `oven roast` against independent Python reference HNF on 15 random 2D–4D matrices (0/15 mismatches), 3×3 75-bit negative matrix, 2×4 rectangular matrix, rank-deficient generating set with negatives/zero rows, and exact dual verification ($D \cdot B^T = 156 I_2$). | **Clean** (exact canonical row HNF & exact Bareiss Gauss–Jordan dual). |
| `proofoven-lattice/src/constructions.rs` (`q_ary_perp`, `q_ary_image`, `ntru_lattice`, `kannan_embedding`, `hnp_lattice`) | Live `oven roast` + Python checks: composite modulus $q=12$ rank-deficient $A$ (`q_ary_perp` exact kernel & index 6, `q_ary_image` exact det 24), HPS98 NTRU cyclic convolution direction verified algebraically (`basis[i][n+j] = h[(j-i) mod N]`), HNP lattice with duplicate samples. | **Clean** except `knapsack_lattice` rank-deficiency (`R2-SLV-07`). |
| `proofoven-lattice/src/hnp.rs` & `targeted.rs` (`audit_ecdsa_hnp`) | Live `oven attack --target` on $q = 2^{63} + 29$ (near power-of-2 boundary), 8-bit MSB leak (`leaked_value = 0`) and 8-bit LSB leak (non-zero `leaked_value`), both recovering exact 64-bit `sk` in 17–34 ms. | **Clean** on standard MSB/LSB HNP (verified live). |
| `proofoven-lattice/src/rsa_audit.rs` (`coppersmith_small_root`, `coppersmith_factor_roots`, `wiener`, `franklin_reiter`) | Live `oven attack --target` on 256-bit and 1024-bit RSA: Wiener ($\delta = 0.22$), stereotyped $e \in \{3, 7, 11\}$ (up to 260-bit unknown on 1024-bit $N$), partial-$p$ MSB (up to 220-bit unknown of 512-bit $p$). | **Clean** on tested regimes (except `x_bound == 0` in `R2-SLV-09`, `roca_fingerprint` in `R2-SLV-04`, and `boneh_durfee_factor` in `R2-SLV-01`). |
| `proofoven-eval/src/stdlib/dist.rs` (`cbd`) & `sampling.rs` (1D Klein at small center) | Live `oven roast --seed` empirical distribution tests against exact binomial $B(2\eta, \tfrac{1}{2}) - \eta$ ($N = 20{,}000$ each): `cbd(2)` $\chi^2 = 1.705$ (df=4, TVD $= 0.00440$), `cbd(3)` $\chi^2 = 4.030$ (df=6, TVD $= 0.00567$); 1D `Lattice([[1]]).sample_gaussian([0], 1.0)` ($N = 10{,}000$) $\chi^2 = 10.586$ (df=5, TVD $= 0.00997$). Also verified `sample_u32_below` / `sample_u128_below` rejection limits are unbiased. | **Clean** (unbiased `cbd`, unbiased 1D Klein at small centers; huge centers broken per `R2-SLV-05`, skewed/small-$\sigma$ already in `DEEP-LAT-08`). |
