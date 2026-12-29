# Round-5 Core Convergence Exploration #5: Core Solver, Lattice & Estimator Monotonicity & Differential Fuzzer

- **Scope:** Core solver, lattice, and security-estimation correctness & monotonicity (`compiler/crates/proofoven-solver/`, `compiler/crates/proofoven-lattice/`, `compiler/crates/proofoven-estimators/`, `compiler/crates/proofoven-prover/src/{estimator,bound_algebra,keyspace}.rs`, and their CLI entrypoints `compiler/crates/proofoven-cli/src/{estimate,bake}.rs`).
- **Binary & Oracles:** Prebuilt `compiler/target/release/oven` (`oven 0.5.1`, commit `488acf9`, invoked exclusively via `--format plain`) cross-checked against independent Python 3 exact-rational (`fractions.Fraction`) and brute-force finite-field ($\mathbb{F}_p$) oracles. Zero `cargo build`, `cargo test`, or `lake build` invocations; zero repo edits outside this file.
- **Deduplication:** Filtered strictly against `specs/17-verified-reliability/reports/gate-G-A.md` §4 and Rounds 1–4 reports (`deep_lattice_estimators.md`, `deep_solver_zk.md`, `r2_solver_lattice_internals.md`, `r4_threat_names_resolve.md`). All 4 findings below (`R5-EST-01`..`R5-EST-04`) are genuinely new and distinct.
- **Convergence Verdict:** **CONVERGED** (`0 CRITICAL`, `1 HIGH`, `3 MED`, `0 LOW`). Across 700+ randomized monotonicity, differential, lattice-invariant, and finite-field constraint fuzz cases, no new `CRITICAL` bugs surfaced beyond Rounds 1–4; core LLL/BKZ/HNF/Babai/CVP/SVP/Dual/q-ary lattice algebra, estimator monotonicity across valid domains, and core `QF_FF`/AC4 algebraic solving over $\mathbb{F}_p$ ($p \in \{5, 7, 11, 13\}$) held up cleanly.

---

## 1. Summary Table of Genuinely New Findings (`R5-EST-01` .. `R5-EST-04`)

| ID | Class (§6 Rubric) | Severity | One-Line Summary | Status |
| --- | --- | :---: | --- | --- |
| `R5-EST-01` | `SOUND-FP`, `INCOMPLETE-SILENT` | **HIGH** | Idiomatic `return true` at the end of `@circuit fn ... -> Bool:` increments `non_poly_stmts` in `extract_circuit_polys`, silently disabling Pillar 6.4b AC4 and turning under-constrained nonlinear circuits from `rc=5` (`UNDER-CONSTRAINED`) into `rc=0` (`NO WITNESS`). | **Confirmed (CLI)** |
| `R5-EST-02` | `DRIFT`, `SOUND-FP` | **MED** | `SecurityMetric::MwWorkfactor` diverges by `+16.4 b` classical / `+13.2 b` quantum between `oven estimate --scheme` (`ml-kem-512`: `134.1 b ✓ MEETS TARGET`, `rc=0`) and `.oven` `refine` (`MLWE(512)` with `metric = mw-workfactor`: `117.7 b ⚠ BELOW TARGET`, `rc=4`), while `--family --metric mw-workfactor` prints `(mw-workfactor)` over `br-fixed` numbers. | **Confirmed (CLI)** |
| `R5-EST-03` | `INCOMPLETE-SILENT`, `FAIL-OPEN` | **MED** | `oven estimate --family` renders empty 0-row tables for all classical families (`rsa`, `ddh`, `symmetric`) despite reporting 5–9 curve points, and unconditionally exits `0` even on `[⚠ BURNT (WEAK)]` (e.g. `--family rsa --quantum`: `0.0 b .. 0.0 b`). | **Confirmed (CLI)** |
| `R5-EST-04` | `SOUND-FP`, `INCOMPLETE-SILENT` | **MED** | `sd::lee_brickell_attack` violates **quantum ≤ classical** whenever $c < 2 \log_2 r$ (`SD(1024, 512, 1)`: `C = 10.0 b < Q = 14.0 b`); `estimator.rs` `StatTerm::Raw` scores `worst_provable` / `meets_target` using classical `bits` even in quantum mode (`bits * 0.5`). | `(read-only)` |

---

## 2. Detailed Findings (§6 Format)

---

### `R5-EST-01` — Idiomatic `return true` in `@circuit fn ... -> Bool:` silently disables Pillar 6.4b AC4, missing under-constrained nonlinear circuits
- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** `HIGH` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:6370-6405, 6490-6495`
  ```rust
  // compiler/crates/proofoven-cli/src/bake.rs:6370-6405
  fn extract_circuit_polys(
      stmts: &[Spanned<Stmt>],
      prime: &BigInt,
      polys: &mut Vec<FpPoly>,
  ) -> usize {
      let mut non_poly_stmts = 0usize;
      for stmt in stmts {
          match &stmt.node {
              Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Expr(cond) => { ... }
              Stmt::Assign { pattern: Pattern::Ident(var), value, .. } => { ... }
              _ => {
                  non_poly_stmts += 1;
              }
          }
      }
      non_poly_stmts
  }
  // bake.rs:6493-6495
  if polys.is_empty() || non_poly_stmts > 0 {
      continue;
  }
  ```
- **Observed vs. Expected:**
  - Standard `@circuit fn ... -> Bool:` functions in ProofOven end with `return true` (and `oven check` accepts both with and without `return true`).
  - Because `extract_circuit_polys` has no arm for `Stmt::Return`, any `@circuit fn` ending in `return true` increments `non_poly_stmts += 1` and silently skips `run_ac4_zk_audit` (`continue;`).
  - Since `UnderConstrainedCircuitDetector` only solves linear/quadratic-square/boolean gadgets and misses general multi-root polynomial systems, **7 of 7** randomized under-constrained quadratic `@circuit fn ... -> Bool:` circuits with `return true` passed `oven attack --pillar zk` with **`rc=0` (`NO WITNESS / NO ATTACK FOUND WITHIN MODEL`)**.
  - **Distinct from `DEEP-SLV-12`:** `DEEP-SLV-12` reported `salt == salt`, `and`-conjunction, `Pow > 8`, and local variable reassignment; it did not report `Stmt::Return` (`return true`), which silently disables AC4 on idiomatic `@circuit fn ... -> Bool:` functions.
- **Minimal Repro & Verbatim Output:**
  ```oven
  level L1

  @circuit
  fn UnderConstrainedQuad(pub_x: Field, priv_w: Field, priv_z: Field) -> Bool:
    assert((priv_w - 1) * (priv_w - 2) == 0)
    assert(priv_z == priv_w + pub_x)
    return true
  ```
  - **Python ground truth over $\mathbb{F}_{65537}$ at `pub_x = 3`:** 2 distinct satisfying witnesses: `(priv_w = 1, priv_z = 4)` and `(priv_w = 2, priv_z = 5)` (under-constrained for every `pub_x ∈ F_65537`).
  - **Command:** `compiler/target/release/oven --format plain attack <circuit_ret_bypass.oven> --pillar zk`
  - **Output (`rc=0`):**
    ```text
    == ProofOven Attack [NO WITNESS [156ms]] ==
    Target  /tmp/po-r5-est/circuit_ret_bypass.oven  (pillar: zk)
    Digest  826360b66dc4cf45
    Result  NO ATTACK FOUND WITHIN MODEL
    ```
  - **Control (identical file with `return true` removed):**
    - Command: `compiler/target/release/oven --format plain attack <circuit_ret_ctrl.oven> --pillar zk`
    - Output (`rc=5`):
      ```text
      == ProofOven Attack [FINDINGS DETECTED [141ms]] ==
      Pillar 6.4b Linear-First AC4 F_p Verifier (1 circuit(s))
        ✗ `UnderConstrainedQuad` (F_65537, 2 constraint(s)) — AC4 linear-first certified UNDER-CONSTRAINED over F_65537 (free_vars=[priv_w, priv_z]) with concretely verified dual witnesses w1 != w2
          w1: {"priv_w": "1", "priv_z": "4"}
          w2: {"priv_w": "2", "priv_z": "5"}
      ```
- **Proposed General Fix:** Handle `Stmt::Return(Some(Expr::Bool(true)))` (and `Stmt::Return(None)` / `return a == b`) explicitly in `extract_circuit_polys` without incrementing `non_poly_stmts`, and emit an explicit `AC4-SKIPPED` diagnostic whenever `non_poly_stmts > 0` prevents AC4 from running on a `@circuit` declaration.

---

### `R5-EST-02` — `SecurityMetric::MwWorkfactor` diverges by `+16.4 b` / `+13.2 b` between `--scheme`, `.oven` `refine`, and `--family`
- **Class:** `DRIFT`, `SOUND-FP` · **Severity:** `MED` · **Status:** **Confirmed (CLI)**
- **Location:**
  - `compiler/crates/proofoven-prover/src/estimator.rs:789-794, 850-855` (`estimate_mlwe_core_svp` and `estimate_lwe_params_core_svp` hardcode `proofoven_estimators::SecurityMetric::BrFixed`)
  - `compiler/crates/proofoven-estimators/src/lwe.rs:60-69` (`svp_costs` adds `+16.4 b` BDGL16/ChaLoy21 overhead under `MwWorkfactor`)
  - `compiler/crates/proofoven-estimators/src/lib.rs:234-388` & `compiler/crates/proofoven-cli/src/estimate.rs:658-659, 689-696` (`security_curve_for_family` hardcodes `SecurityMetric::BrFixed` while `cmd_estimate_family` prints `(mw-workfactor)`)
- **Observed vs. Expected:**
  - Running `oven estimate --scheme ml-kem-512 --metric mw-workfactor` adds BDGL16 concrete gate overhead (`+16.4 b` classical, `0.257*beta + 16.4` quantum), reporting **`134.1 b classical / 120.0 b quantum ✓ MEETS TARGET` (`rc=0`)** (and `ml-dsa-44` jumps from `123.2 b ⚠ BELOW TARGET` to `139.6 b ✓ MEETS TARGET`, `rc=0`).
  - Evaluating the identical `MLWE(512)` theorem inside an `.oven` file with `refine ... profile: metric = mw-workfactor` ignores `profile.metric` inside `estimate_mlwe_core_svp`, reporting **`117.7 b classical / 106.8 b quantum ⚠ BELOW TARGET` (`rc=4`)** — flipping the pass/fail verdict on the exact same parameter set and metric!
  - Same `+16.4 b` classical / `+11.4 b`–`+13.2 b` quantum drift occurs for `ML-KEM-768` (`197.4 / 175.7` vs `181.0 / 164.3`) and `ML-KEM-1024` (`269.9 / 239.5` vs `253.5 / 230.0`).
  - Meanwhile, `oven estimate --family ml-kem --metric mw-workfactor` prints `Target: 128.0 b (mw-workfactor)` in the banner while silently computing `br-fixed` points (`44.7 b .. 327.3 b`, identical to `--metric br-fixed`).
- **Minimal Repro & Verbatim Output:**
  - **CLI `--scheme` (`rc=0`):**
    `compiler/target/release/oven --format plain estimate --scheme ml-kem-512 --metric mw-workfactor`
    ```text
    == ProofOven PQC & Classical Security Estimator [✓ MEETS TARGET] ==
    Scheme     ML-KEM-512  (family: LWE/MLWE)
    Security   134.1 b classical / 120.0 b quantum  ·  Target: 128.0 b (mw-workfactor)
    Bottleneck Dual  ·  Status: ✓ MEETS TARGET
    ```
  - **`.oven` `refine` (`rc=4`):**
    ```oven
    level L2
    game G0:
      x <-$ Bits(128)
      return x
    game G1:
      x <-$ Bits(128)
      return x
    theorem t_mlwe_mw
      assuming MLWE(512)
      claim: G0 ~= G1
      bound: Adv(MLWE(512))
    proof:
      G0 ~> G1 by egg | loss: 0
    refine t_mlwe_mw:
      target: classical 128 bits
      profile: metric = mw-workfactor
    ```
    Command: `compiler/target/release/oven --format plain estimate <mlwe_mw.oven>`
    ```text
    t_mlwe_mw  ⚠ BELOW TARGET  ·  Regime: Computational  ·  Metric: mw-workfactor
      Provable: 117.7 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: MLWE(512)
     MLWE(512)   CoreSVP(n=256,k=2,q=3329,eta=3.0,beta=403)   117.7 / 106.8     0.0 b            117.7 / 106.8       ⚠ WEAK
    ```
  - **CLI `--family` (`rc=0`):**
    `compiler/target/release/oven --format plain estimate --family ml-kem --metric mw-workfactor`
    ```text
    Family     ML-KEM  (17 curve points)
    Range      44.7 b .. 327.3 b classical  ·  Target: 128.0 b (mw-workfactor)
    ```
  - **Control (`--metric br-fixed`):** `oven estimate --scheme ml-kem-512 --metric br-fixed` and `.oven` `refine` (`metric = br-fixed`) agree exactly (`117.7 / 106.8 b`, `rc=4`).
- **Proposed General Fix:** Thread `SecurityMetric` consistently through `estimate_mlwe_core_svp`, `estimate_lwe_params_core_svp`, and `security_curve_for_family` (and document clearly whether `MwWorkfactor` modifies base attack costs or only reduction tightness loss so CLI `--scheme`, `--family`, and `.oven` `refine` produce identical numbers for identical `(scheme, metric)` pairs).

---

### `R5-EST-03` — `oven estimate --family` renders 0-row tables for classical families (`rsa`, `ddh`, `symmetric`) and exits `0` on `[⚠ BURNT (WEAK)]`
- **Class:** `INCOMPLETE-SILENT`, `FAIL-OPEN` · **Severity:** `MED` · **Status:** **Confirmed (CLI)**
- **Location:** `compiler/crates/proofoven-cli/src/estimate.rs:658-666, 681, 703-715, 742`
  ```rust
  // compiler/crates/proofoven-cli/src/estimate.rs:658-665, 742
  let classical_pts = security_curve_for_family(family, false);
  let quantum_pts = security_curve_for_family(family, true);
  let any_meets = primary_pts.iter().any(|&(_, bits)| bits + 1e-6 >= target_bits);
  let verdict = if any_meets { OvenVerdict::Baked } else { OvenVerdict::BurntWeak };
  ...
  0 // <-- always returns exit code 0!
  ```
- **Observed vs. Expected:**
  1. `cmd_estimate_family` builds `primary_pts` via `security_curve_for_plot_family`, which supports `rsa` (5 points), `ddh` (9 points), and `symmetric` (9 points), so the header reports `(5 curve points)` / `(9 curve points)` and `--export-svg` exports the curve. However, lines 658–659 populate the rendered table using `security_curve_for_family` directly (which only handles PQC families and returns `Vec::new()` for `rsa`, `ddh`, `symmetric`), yielding an **empty 0-row table** for all 3 classical families.
  2. When no point on the curve meets the target (e.g. `--family rsa --quantum` (`0.0 b .. 0.0 b`), `--family ddh --quantum` (`0.0 b .. 0.0 b`), `--family mceliece --quantum` (`26.1 b .. 101.1 b`), `--family lpn --quantum` (`34.0 b .. 118.6 b`)), the banner displays `[⚠ BURNT (WEAK)]`, yet both the process exit code and JSON `"exit_code"` are hardcoded to **`0`** (diverging from `cmd_estimate_scheme`, which returns `rc=4`).
- **Minimal Repro & Verbatim Output:**
  - Command: `compiler/target/release/oven --format plain estimate --family rsa --quantum; echo "EXIT=$?"`
  - Output (`rc=0`):
    ```text
    == ProofOven Family Security Curve Estimator [⚠ BURNT (WEAK)] ==
    Family     RSA  (5 curve points)
    Range      0.0 b .. 0.0 b quantum  ·  Target: 128.0 b (br-fixed)
    ----------------------------------------------------------------------------
    -----------------------------------------------------------
     RSA Modulus Bits   Classical Bits   Quantum Bits   Target 
    ===========================================================
    -----------------------------------------------------------
    EXIT=0
    ```
  - Control: `oven estimate --family ml-kem` displays all 17 rows; `oven estimate --scheme rsa-2048 --quantum` returns `rc=4`.
- **Proposed General Fix:** Call `security_curve_for_plot_family(family, false/true)` for `classical_pts`/`quantum_pts` in `cmd_estimate_family`, and return `verdict.exit_code(false)` (`4` on `BurntWeak`) matching `cmd_estimate_scheme`.

---

### `R5-EST-04` — `sd::lee_brickell_attack` violates `quantum <= classical` on small-weight codes, and `estimator.rs` `StatTerm::Raw` ignores `is_quantum` `(read-only)`
- **Class:** `SOUND-FP`, `INCOMPLETE-SILENT` · **Severity:** `MED` · **Status:** `(read-only)`
- **Location:**
  - `compiler/crates/proofoven-estimators/src/sd.rs:94-95`
  - `compiler/crates/proofoven-prover/src/estimator.rs:1298-1318`
  ```rust
  // compiler/crates/proofoven-estimators/src/sd.rs:93-95
  let work_per_iter = log2_binom(params.k, p).max(poly_factor);
  let c = log2_iter + work_per_iter;
  let q = 0.5 * log2_iter + 0.5 * work_per_iter + poly_factor;
  ```
  ```rust
  // compiler/crates/proofoven-prover/src/estimator.rs:1298-1318
  crate::bound_algebra::StatTerm::Raw(r) => {
      if let Some(val) = eval_numeric_str(r) {
          if val > 0.0 && val < 1.0 {
              let bits = -(val * coeff_exact.to_f64()).log2();
              let bits = bits.max(0.0);
              if bits < worst_provable {
                  worst_provable = bits;
                  ...
              }
              components.push(AssumptionBitSecurity {
                  ...
                  provable_quantum_bits: Some(round1(bits * 0.5)),
                  meets_target: bits + 1e-6 >= target_bits,
  ```
- **Observed vs. Expected (Mathematical & Code Proof):**
  1. **Quantum > Classical in `sd::lee_brickell_attack`:** When `log2_iter + work_per_iter < 2 * poly_factor`, adding an un-halved `+ poly_factor` on top of `0.5 * work_per_iter` makes `q > c`! Verified in Python against exact `sd.rs:75-103`:
     - `SdParams { n: 256, k: 128, w: 1 }` ($r = 128$, `poly_factor = 7.0`, `log2_iter = 1.0`, `work_per_iter = 7.0`): **`C = 8.00 b < Q = 11.00 b`** (`Q > C` by `+3.0 b`).
     - `SdParams { n: 1024, k: 512, w: 1 }` ($r = 512$, `poly_factor = 9.0`, `log2_iter = 1.0`, `work_per_iter = 9.0`): **`C = 10.00 b < Q = 14.00 b`** (`Q > C` by `+4.0 b`).
     - `SdParams { n: 2048, k: 1024, w: 1 }`: **`C = 11.00 b < Q = 15.50 b`** (`Q > C` by `+4.5 b`).
     - Even for `w = 2`, `SdParams { n: 1024, k: 512, w: 2 }` gives `C = 10.00 b < Q = 14.00 b` (at `p = 1`).
     (Note: standard CLI presets like `mceliece-348864` have `log2_iter > 100`, so `Q < C` on presets; the bug triggers via the Rust `proofoven_estimators::sd::estimate_sd` API on small-weight codes.)
  2. **Classical-only scoring in `StatTerm::Raw`:** `estimator.rs:1303-1317` computes `provable_quantum_bits = Some(round1(bits * 0.5))` but uses classical `bits` (ignoring `is_quantum`) for both `worst_provable` and `meets_target`. (Currently difficult to trigger via CLI because `bound_algebra.rs` folds pure decimal/fractional constants into `exact_constant` prior to `StatTerm::Raw`, making this a latent defect if any numeric `Raw` term reaches `exact_stat_terms`.)
- **Proposed General Fix:** In `sd.rs:95`, clamp `let q = (0.5 * log2_iter + 0.5 * work_per_iter + poly_factor).min(c);` (or compute `q = 0.5 * log2_iter + (0.5 * log2_binom(params.k, p)).max(poly_factor)` so Gaussian-elimination `poly_factor` is not double-counted). In `estimator.rs:1303-1317`, use `let active_bits = if is_quantum { bits * 0.5 } else { bits };` for both `worst_provable` and `meets_target`.

---

## 3. Randomized Fuzz Scoreboard & Convergence Verdict

| Fuzz Suite | Scope & Cases Executed | Oracle | New Failures | Assessment |
| --- | --- | --- | :---: | --- |
| **1A. Estimator `--scheme` Sweep** | `164` runs (`41` schemes × `{br-fixed, mw-workfactor}` × `{classical, --quantum}`), `10` monotone tier chains | `quantum <= classical`, tier monotonicity, `min(attacks)` equality | **0** monotonicity / `Q > C` failures | **Clean** |
| **1B. Estimator `--family` Sweep** | `22` runs (`11` families × `{classical, --quantum}`) + `--metric mw-workfactor` | Curve monotonicity, `Q <= C`, row rendering, exit code | **2** (`R5-EST-02`, `R5-EST-03`) | Table/exit/metric CLI bugs only; all curve points monotone & `Q <= C` |
| **1C. Estimator `.oven` `refine` Monotonicity** | `548` randomized pairs (`MLWE`, `LWE`, `SIS`/`MSIS`, `NTRU`, `RSA`, `DDH`/`DLOG`/`ECDLP`, `PRF`/`PRP`/`CRHF`, `q_H`/`q_d`/`q_t`/`delta`, statistical terms, `15` keyspace `Bits(k)` pairs, `10` `PrimeOrderGroup(order_bits)` pairs, `40` catalogued assumptions C→Q) + `1,240` `Q <= C` checks | Weakening security never increases bit-security; `Q <= C` | **0** violations on valid domains (expected fail-closed `0.0 b` on `Adv^2` and out-of-range LWE `sigma`) | **Clean** |
| **1D. CLI `--scheme` vs `.oven` `refine` Parity** | `80` pairs (`20` schemes × `{br-fixed, mw-workfactor}` × `{classical, quantum}`) | `|cli - oven| <= 0.25 b` | **8** (`ML-KEM` `mw-workfactor`, `R5-EST-02`) | `br-fixed`: **40/40** exact parity; `mw-workfactor` ML-KEM drifted `+16.4 b` |
| **2A. Lattice Core Property Fuzzer** | `60` random integer bases (`dims 2..8`, square, non-square `m < n`, ill-conditioned, negative/sparse, 32–60-bit, knapsack-like): `lll(0.75)`, `lll_with_transform(0.99)`, `hnf()`, `cvp()`, `cvp_exact()` (45), `svp()` (45), `dual()` (36), `det_sq()`, `is_lll_reduced()` | Exact Python `fractions.Fraction` GSO, Lovász/size-reduction, unimodularity `|det(U)|=1`, `U*B=R`, HNF echelon/pivots/off-diag, exact lattice membership, `B*D^T = den*I` | **0** | **100% Clean** |
| **2B. Lattice Deep Edge-Case Fuzzer** | `20` huge 80–160-bit bases (`lll_with_transform`, `hnf`), `15` `bkz_with_transform(4, 4)` (`dims 4..7`), `10` non-square `m < n` `dual()`/`cvp()`/`cvp_exact()`/`hnf()` with off-span targets, `20` prime/composite `q_ary_image`/`q_ary_perp`, `6` rank-deficient & `from_generating_set` cases | Exact Python `Fraction` oracle | **0** | **100% Clean** |
| **3A. ZK `zk_tx` Randomized $\mathbb{F}_p$ Fuzzer** | `50` random linear & quadratic systems + `40` rich-syntax (cubic, subtraction, unary minus, negative/`>= p` coeffs, LHS==RHS split, 2–3 priv vars) over $\mathbb{F}_p$ ($p \in \{5, 7, 11, 13\}$) | Exact Python brute-force solution count over $\mathbb{F}_p^m$ at `pub_i = (i+3) mod p` + dual-witness re-verification | **0** wrong verdicts, **0** crashes, **0** bad witnesses | **90/90 Clean** (beyond known `DEEP-SLV-02/03`) |
| **3B. ZK `@circuit fn` Randomized Fuzzer** | `35` random linear & quadratic `@circuit fn` systems over $\mathbb{F}_{65537}$ (`28` without `return`, `7` with idiomatic `return true`) | Analytical $\mathbb{F}_{65537}$ solution counts | **7/7** `return true` circuits silently skipped AC4 (`R5-EST-01`); **28/28** others exact | Caught `R5-EST-01` (`HIGH`) |
| **4. Static Formula Audit** | `sd.rs`, `mq.rs`, `lpn.rs`, `lwe.rs`, `estimator.rs` | Exact formula edge-case analysis | **1** (`R5-EST-04`, `(read-only)`) | `lee_brickell` `Q > C` + `StatTerm::Raw` `is_quantum` |

### Final Convergence Verdict
**CONVERGED** (`0 CRITICAL`, `1 HIGH`, `3 MED`, `0 LOW` genuinely new findings). No new critical soundness defects were found across core lattice reduction/HNF/CVP/SVP/Dual/q-ary implementations, estimator monotonicity across valid domains, or core `QF_FF`/AC4 finite-field polynomial solving after deduplicating Rounds 1–4.
