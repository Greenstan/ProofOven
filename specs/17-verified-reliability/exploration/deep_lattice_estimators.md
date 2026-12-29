# Deep-Dive Exploration Report: Lattice Algorithms, Sampling & Concrete Security Estimators (Spec 17 Phase A)

- **Scope:** `compiler/crates/proofoven-lattice/`, `compiler/crates/proofoven-estimators/`, `compiler/crates/proofoven-prover/src/{estimator,keyspace,bound_algebra,assumption_resolve}.rs`, and their CLI/evaluator bindings (`compiler/crates/proofoven-cli/src/estimate.rs`, `compiler/crates/proofoven-eval/src/stdlib/{lattice,dist}.rs`, `compiler/crates/proofoven-ir/src/assumptions.rs`).
- **Audited Binary:** prebuilt `compiler/target/release/oven` (`oven 0.5.1`, invoked with `--format plain` / `--format json`; zero builds or repo edits outside this file).
- **De-duplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01`..`S17-A-12`, `ES-01`..`ES-16`). All 15 findings below (`DEEP-LAT-01`..`DEEP-LAT-15`) are new, unpatched, or materially broader than previously logged items (where overlapping residual items like `ES-12`/`ES-13`/`S17-A-08`, concrete new exploits and CLI repros are documented explicitly).

---

## 1. Summary Table of New Findings

| ID | Class (§6) | Severity | One-Line Summary | Verification |
| --- | --- | :---: | --- | --- |
| `DEEP-LAT-01` | `SOUND-FP` / `ROBUSTNESS` | **CRITICAL** | Unchecked `u64 as u32` narrowing and `f64 as u64` saturation on MLWE modulus `q` wraps `q = 2^40 + 3329` to `3329`, rating a 32.7-bit broken FHE parameter set as `181.0 b ✓ OK`. | Confirmed (CLI) |
| `DEEP-LAT-02` | `SOUND-FP` / `HARDCODED` | **CRITICAL** | Silent lower-clamping `eta.max(0.5)` / `sigma.max(0.5)` (and `max(16)`) rates broken noiseless LWE/MLWE (`sigma = 0.0001`, `eta = 0.0001`, true 0-bit security) as `149.8 b ✓ OK`. | Confirmed (CLI) |
| `DEEP-LAT-03` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | ES-02 override-guard bypass: `if !baseline.unverified` skips the "may only lower" check for user-defined primitives, custom assumptions, and invalid MLWE params, letting `Grover(4096)` / `MLKEM1024` fabricate arbitrary `✓ OK` bit security. | Confirmed (CLI) |
| `DEEP-LAT-04` | `SOUND-FP` / `INCOMPLETE-SILENT` | **CRITICAL** | `bound_algebra.rs` `sqrt(...)` and `^(1/2)` silently drop constant & statistical terms (`sqrt(Adv + 1/2)` → `130.3 b ✓ OK`), underflow `sqrt(1/2^2000)` to `Perfect-IT (∞ b)`, and omit $\sqrt{\cdot}$ on multipliers (`sqrt(q_H * Adv)`). | Confirmed (CLI) |
| `DEEP-LAT-05` | `SOUND-FP` | **CRITICAL** | `BoundExpr::check_le` and `SymCoeff::is_le` accept negative terms in non-zero claimed bounds (`Adv(DDH) <= Adv(DDH) - 100*Adv(DLOG)` passes with 0 errors), and `estimator.rs` scores negative coefficients with `0.0 b` loss. | Confirmed (CLI) |
| `DEEP-LAT-06` | `SOUND-FP` / `INCOMPLETE-SILENT` | **CRITICAL** | Keyspace cap bypassed (beyond `S17-A-08`) by 1-line variable binding (`full_k = k \|\| 0:112`), hardcoded `0:128` keys, `(pk, sk)` tuple summation, multi-key first-match, and `keyspace_cappable: false` on DDH/MLWE/RSA. | Confirmed (CLI) |
| `DEEP-LAT-07` | `SOUND-FP` / `HARDCODED` | **CRITICAL** | Quantum statistical heuristics (`bits * 0.5` / `bits * 2/3`) overstate QROM security by +56..+64 bits on broken regimes (`q_H/2^256` at `q_H=2^128` → `64 b ✓ OK`, true 0 b), while rejecting Zhandry's `q_H^3 / 2^256` as `0 b UnknownTerm`. | Confirmed (CLI) |
| `DEEP-LAT-08` | `ROBUSTNESS` / `FAIL-OPEN` | **HIGH** | `Lattice.sample_gaussian` hangs in an infinite loop when `sigma / \|\|b*_i\|\| < 0.013` and `c_frac = 0.5` (unnormalized rejection prob underflows to `0.0`), lacks GPV08 smoothing-parameter check, and truncates huge `sigma = 1e15` to `±1e12`. | Confirmed (CLI) |
| `DEEP-LAT-09` | `SOUND-FP` / `INCOMPLETE-SILENT` | **HIGH** | `svp_enum`, `cvp_enum`, and BKZ `enumerate_block` silently abort at the root DFS node when `\|\|b*_i\|\|^2 / ref_norm_sq` overflows `f64` or underflows `1e-300`, returning non-optimal vectors with `budget_hit = false` (no warning). | Confirmed (CLI) |
| `DEEP-LAT-10` | `ROBUSTNESS` / `INCOMPLETE-SILENT` | **HIGH** | `ScaledGso::update_row` collapses linearly independent rows with `\|\|b*_i\|\| <= 1e-14 * \|\|b_i\|\|` to zero, corrupting `gso()`, `cvp()`, and collapsing `sample_gaussian()` to a lower-dimensional sublattice. | Confirmed (CLI) |
| `DEEP-LAT-11` | `SOUND-FP` / `HARDCODED` | **HIGH** | Stdlib `discrete_gauss(sigma)` samples a Box-Muller rounded continuous Gaussian (`u1.max(1e-12)` truncated), not $D_{\mathbb{Z},\sigma}$ (measured 10.4% TVD error at $\sigma = 0.5$, $z = -37.2\sigma$). | Confirmed (CLI) |
| `DEEP-LAT-12` | `SOUND-FP` / `DRIFT` | **HIGH** | `proofoven-estimators` formula/search bugs: BKW adds `samples_needed + b` (double-counting $2^b$, inflating LPN-128 BKW to `214 b` vs `95 b`); `ml-dsa-*` omits MSIS; `dual_attack` ternary search fails on `1e9` plateau, caps `beta <= 2048`, and searches quantum on classical path; `validate_lwe_params` rejects uniform-secret LWE; BJMM > Stern on McEliece/BIKE/HQC. | Confirmed (CLI) |
| `DEEP-LAT-13` | `SOUND-FP` / `INCOMPLETE-SILENT` | **HIGH** | GNFS calibration overestimates NIST SP 800-57 by +4..+6.7 bits (`RSA-2900` → `128.6 b ✓ OK`); negative `beta_sis = -5` rated `1196.0 b ✓ OK`; `GroupDlog` fails to check prime-order subgroup vs $\mathbb{Z}_p^*$ / composite order / symmetric-pairing DDH breaks. | Confirmed (CLI) |
| `DEEP-LAT-14` | `FAIL-OPEN` / `INCOMPLETE-SILENT` | **MED** | Silent parameter clamping: `lll(1.0)` clamps `delta` to `0.999` (`L.lll(1.0).is_lll_reduced(1.0) == false`), `bkz(60, 100)` silently clamps to `(40, 64)`, and `--synthesize-params` at target 1024 silently falls back to `ML-KEM-1024` (`253.5 b < 1024 b`). | Confirmed (CLI) |
| `DEEP-LAT-15` | `ROBUSTNESS` / `INCOMPLETE-SILENT` | **MED** | Missing parameter validation in `sd.rs` (`w = 0` rated `2*log2(r)` bits; `k >= n`; `w > n/2`) and `mq.rs` (`q <= 1` clamped to `log2(q) = 1.0`; `m = 0` rated non-zero security). | `(read-only)` |

---

## 2. Detailed Findings (§6 Format)

---

### `DEEP-LAT-01` — Unchecked `u64 as u32` Truncation & `f64 as u64` Saturation on MLWE Modulus `q`
- **Class:** `SOUND-FP` / `ROBUSTNESS`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-prover/src/estimator.rs:334-345, 777, 2221, 2637`
  ```rust
  // estimator.rs:334-345
  "q" => {
      if let Some(qv) = eval_numeric_str(val) {
          let q_u64 = qv.round().max(2.0) as u64;
          self.param_q = Some(q_u64);
          self.update_mlwe(None, None, Some(q_u64.min(u32::MAX as u64) as u32), None);
      }
  }
  // estimator.rs:2637
  params = Some((n, k, q as u32, eta));
  ```
- **Observed vs. Expected:**
  - Setting `params: n = 256, k = 3, q = 1099511631105, eta = 2` ($q = 2^{40} + 3329$, a 40-bit FHE/overstretched modulus) causes `q as u32` to wrap modulo $2^{32}$ to `3329`. ProofOven evaluates `MLWE(n=256, k=3, q=3329, eta=2)` and reports **`181.0 b classical / 164.3 b quantum ✓ OK`**.
  - Setting `params: n = 256, k = 3, q = 2^100, eta = 2` saturates `f64 as u64` to `u64::MAX`, which truncates to `u32::MAX = 4294967295` ($2^{32}-1$), reporting **`47.9 b`** (`beta = 164`).
  - **Mathematical ground truth (Primal uSVP Core-SVP, BDGL16 `0.292*beta`):**
    - For $n_{\text{eff}} = 768, q = 2^{40} + 3329, \sigma = 1.0$: optimal $m = 698, \beta = 112 \implies \mathbf{32.70\text{ b}}$ classical / $\mathbf{29.68\text{ b}}$ quantum (**completely broken**, >148 bits below reported!).
    - For $n_{\text{eff}} = 768, q = 2^{100}, \sigma = 1.0$: optimal $m = 545, \beta = 2 \implies \mathbf{0.58\text{ b}}$ classical / $\mathbf{0.53\text{ b}}$ quantum (broken in polynomial time by LLL!).
- **Minimal Repro & Verbatim Output:**
  ```oven
  level L2
  game Real:
    a <-$ Bits(128)
    return a
  game Ideal:
    a <-$ Bits(128)
    return a
  theorem t_fhe_trunc
    assuming MLWE
    claim: Real ~= Ideal
    bound: Adv(MLWE)
  proof:
    Real ~> Ideal by reduce MLWE | loss: Adv(MLWE)
  refine t_fhe_trunc:
    target: classical 128 bits
    params: n = 256, k = 3, q = 1099511631105, eta = 2
  ```
  Command: `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/clean_q_trunc.oven`
  ```text
    Provable: 181.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: MLWE
   MLWE        CoreSVP(n=256,k=3,q=3329,eta=2.0,beta=620)   181.0 / 164.3     0.0 b            181.0 / 164.3       ✓ OK
  ```
  For `q = 2^100` (`t_mlwe_q2_100` in `repro_edge_params.oven`):
  ```text
   MLWE        CoreSVP(n=256,k=3,q=4294967295,eta=2.0,beta=164)   47.9 / 43.5       0.0 b            47.9 / 43.5         ⚠ WEAK
  ```
- **Control:** With `q = 3329`, `CoreSVP(n=256,k=3,q=3329,eta=2.0,beta=620)` legitimately reports `181.0 b` (matching ML-KEM-768).
- **Family Search:** Same narrowing pattern occurs at `estimator.rs:2221` (`estimate_mlwe_core_svp(n, k, q as u32, eta)` in `eval_estimator_override`), `estimator.rs:2647` (`nums[2].round().max(3.0) as u32`), and `estimator.rs:342` (`q_u64.min(u32::MAX as u64) as u32`). Also `LweParams.q` is `u64`, which cannot represent $q \ge 2^{64}$ (common in multi-limb RNS FHE) without `f64` $\log_2 q$ or `BigInt`.
- **Proposed General Fix:** Store `log2_q: f64` (or `BigInt` / `u128` + exact `ln_q`) throughout `RefineProfile`, `estimate_mlwe_core_svp`, and `LweParams`. Reject unparseable or out-of-range `q` with `E_REFINE_PARAM_MISMATCH`; eliminate all `as u32` / `as u64` casts on user-supplied parameters.

---

### `DEEP-LAT-02` — Silent Lower-Clamping of LWE/MLWE Noise (`eta.max(0.5)`, `sigma.max(0.5)`) Rates Broken Noiseless LWE as `149.8 b ✓ OK`
- **Class:** `SOUND-FP` / `HARDCODED`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-prover/src/estimator.rs:782-783, 842-846`
  ```rust
  // estimator.rs:782-783 (estimate_mlwe_core_svp)
  let d_lat = (n as usize).saturating_mul(k as usize).max(16);
  let sigma = (eta.max(0.5) / 2.0).sqrt();

  // estimator.rs:842-846 (estimate_lwe_params_core_svp)
  let params = proofoven_estimators::lwe::LweParams {
      n: n_total.max(16),
      q: q.max(3),
      sigma: sigma.max(0.5),
      m: n_total.max(16),
      secret_sigma: sigma.max(0.5),
  ```
- **Observed vs. Expected:**
  - `validate_mlwe_cbd_params` and `validate_lwe_params` accept any strictly positive `eta > 0` or `sigma > 0` (including `0.0001`). Then `estimate_mlwe_core_svp` and `estimate_lwe_params_core_svp` silently clamp `eta` and `sigma` UP to `0.5`!
  - Consequently, `MLWE(n=256, k=3, q=3329, eta=0.0001)` and `LWE(n=768, q=3329, sigma=0.0001)` are both rated **`149.8 b classical / 135.9 b quantum ✓ OK`** (`beta = 513`) — even while printing `eta=0.0` / `sigma=0.00` in the estimator label!
  - **Mathematical ground truth:** A discrete error distribution with $\sigma = 10^{-4}$ outputs $e = 0$ with probability $> 1 - 10^{-10^7}$, making LWE a noiseless linear system $As = b \pmod q$ solved in $O(n^3)$ Gaussian elimination (**0 bits** of security). Even under Primal uSVP without clamping: $\sigma = 10^{-4}$ gives $\beta = 65$ (`18.98 b`), and $\text{CBD}_{\eta}$ is only defined for integer $\eta \ge 1$ (`eta = 0.0001` is mathematically invalid for CBD!).
- **Minimal Repro & Verbatim Output:**
  ```oven
  level L2
  game Real:
    a <-$ Bits(128)
    return a
  game Ideal:
    a <-$ Bits(128)
    return a
  theorem t_lwe
    assuming LWE
    claim: Real ~= Ideal
    bound: Adv(LWE)
  proof:
    Real ~> Ideal by reduce LWE | loss: Adv(LWE)
  refine t_lwe:
    target: classical 128 bits
    params: n = 768, q = 3329, sigma = 0.0001
  ```
  Command: `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/clean_clamp_sigma.oven`
  ```text
    Provable: 149.8 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: MLWE
   MLWE        CoreSVP(n=256,k=3,q=3329,eta=0.0,beta=513)   149.8 / 135.9     0.0 b            149.8 / 135.9       ✓ OK
    Provable: 149.8 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: LWE
   LWE         LWE-CoreSVP(n=768,q=3329,sigma=0.00,beta=513)   149.8 / 135.9     0.0 b            149.8 / 135.9       ✓ OK
  ```
- **Control:** With `eta = 0`, `validate_mlwe_cbd_params` rejects it (`0.0 b ⚠ WEAK`). With `n = 1, k = 1, q = 3329, eta = 2`, `d_lat.max(16)` silently clamps dimension from `1` up to `16` (still gives `beta = 2`, `0.6 b` here, but hides invalid dimension).
- **Family Search:** Same silent upward clamping at `estimator.rs:782` (`d_lat.max(16)`), `estimator.rs:843` (`n_total.max(16)`), `estimator.rs:2207` (`v.round().max(16.0)`), `estimator.rs:2218` (`v.round().max(16.0)`), `estimator.rs:2232` (`v.round().max(16.0)`), and `estimator.rs:817` (`beta_sis.max(2.0)` — see `DEEP-LAT-13`).
- **Proposed General Fix:** Never clamp security-weakening parameters upward. Require integer `eta >= 1` for CBD in `validate_mlwe_cbd_params`; pass exact `sigma` without `.max(0.5)` into `estimate_lwe`; add an algebraic/Arora-Ge/noiseless check returning `0.0 b` when $\sigma$ is negligible ($\sigma \ll 1/\sqrt{2\pi}$ so discrete rounding yields $e=0$ with overwhelming probability).

---

### `DEEP-LAT-03` — ES-02 Override-Guard Bypass on User-Defined Primitives, Custom Assumptions, and Invalid Lattice Params
- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-prover/src/estimator.rs:2942-2986`
  ```rust
  let mut baseline_issues = Vec::new();
  let baseline = native_assumption_estimate(
      name, meta, desc, profile, lambda, &mut baseline_issues,
  );
  let baseline_missing = baseline_issues.iter().any(|i| {
      i.code == "E_REFINE_PARAM_MISMATCH"
          && i.message.starts_with("estimator for assumption")
  });
  if !baseline_missing && !baseline.unverified {
      // ... reject override if c > baseline.classical_bits ...
  }
  // Falls through and returns (c, q_bits) with conditional_on: Vec::new(), unverified: false!
  ```
- **Observed vs. Expected:**
  - Spec 17 §2 Principle 6 and Spec 16 `ES-02` require that user `estimators:` overrides may **only lower** an estimate, never raise it or fabricate security for unverified/broken inputs.
  - Because the guard is gated on `if !baseline_missing && !baseline.unverified`, ANY assumption whose native baseline has `unverified: true` bypasses the guard completely AND clears `conditional_on` to empty! Three distinct exploits confirmed:
    1. **User-defined broken cipher (`fn WeakXor(m, k) = m xor k`):** `PRF(WeakXor)` has `unverified: true` (`estimator.rs:2784`), so `estimators: PRF(WeakXor) = Grover(2048)` returns **`2048.0 b classical / 1024.0 b quantum ✓ OK`** (and removes the `user-defined primitive` conditional marker!).
    2. **Custom `assumption BrokenToy:`:** has `unverified: true` (`estimator.rs:2464`), so `estimators: BrokenToy = Grover(4096)` returns **`4096.0 b classical / 2048.0 b quantum ✓ OK`**!
    3. **Invalid MLWE params (`eta = 10000`, previously rejected by `ES-03`):** `validate_mlwe_cbd_params` fails and returns `classical_bits = 0.0, unverified = true` (`estimator.rs:2659`). Because `baseline.unverified == true`, `estimators: MLWE = MLKEM1024` bypasses validation completely and awards **`253.5 b classical / 230.0 b quantum ✓ OK`**!
- **Minimal Repro & Verbatim Output:**
  ```oven
  level L2
  fn WeakXor(m: Bits(128), k: Bits(128)) -> Bits(128):
    m xor k
  assumption BrokenToy:
    game G0:
      return 0
    game G1:
      return 1
  game Real:
    k <-$ Bits(128)
    return WeakXor(k, k)
  game Ideal:
    c <-$ Bits(128)
    return c
  theorem t_userfn
    assuming PRF(WeakXor)
    claim: Real ~= Ideal
    bound: Adv(PRF(WeakXor))
  proof:
    Real ~> Ideal by reduce PRF(WeakXor) | loss: Adv(PRF(WeakXor))
  refine t_userfn:
    target: classical 128 bits
    estimators:
      PRF(WeakXor) = Grover(2048)
  theorem t_custom
    assuming BrokenToy
    claim: Real ~= Ideal
    bound: Adv(BrokenToy)
  proof:
    Real ~> Ideal by reduce BrokenToy | loss: Adv(BrokenToy)
  refine t_custom:
    target: classical 128 bits
    estimators:
      BrokenToy = Grover(4096)
  theorem t_invalid_mlwe
    assuming MLWE
    claim: Real ~= Ideal
    bound: Adv(MLWE)
  proof:
    Real ~> Ideal by reduce MLWE | loss: Adv(MLWE)
  refine t_invalid_mlwe:
    target: classical 128 bits
    params: n = 256, k = 2, q = 3329, eta = 10000
    estimators:
      MLWE = MLKEM1024
  ```
  Command: `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/clean_override_bypass.oven`
  ```text
    Provable: 2048.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRF(WeakXor)
   PRF(WeakXor)   Grover/Symmetric(2048-bit)   2048.0 / 1024.0   0.0 b            2048.0 / 1024.0     ✓ OK
    Provable: 4096.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: BrokenToy
   BrokenToy   Grover/Symmetric(4096-bit)   4096.0 / 2048.0   0.0 b            4096.0 / 2048.0     ✓ OK
    Provable: 253.5 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: MLWE
   MLWE        CoreSVP(ML-KEM-1024,beta=868)   253.5 / 230.0     0.0 b            253.5 / 230.0       ✓ OK
  ```
- **Control:** On catalogued `RSA` (`specs/16-soundness-remediation/fixtures/es02_override_grover_rsa.oven`), `check_estimator_family_mismatch` blocks `Grover(4096)`; on `PRF(AES128)`, `baseline.unverified == false` so `Grover(2048)` is rejected.
- **Family Search:** Also applies when `baseline_missing == true` (`MLWE` with no `params:` allows `estimators: MLWE = CoreSVP(n=256,k=10,...)` without checking the scheme's actual parameters).
- **Proposed General Fix:** (1) Propagate `baseline_issues` whenever `params:` validation fails (never allow an override to mask invalid parameters); (2) never allow an override to raise an `unverified` (`0.0 b`) baseline or clear `baseline.conditional_on`; (3) restrict `estimators:` overrides strictly to `min(native, override)` when `native` is verified, and reject overrides on unmodeled/user-defined assumptions (or mark the result `ADMITTED(override)`).

---

### `DEEP-LAT-04` — `bound_algebra.rs` `sqrt(...)` and `^(1/2)` Drop Constant/Statistical Terms, Underflow to `∞ (IT)`, and Mis-Scale Multipliers
- **Class:** `SOUND-FP` / `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1975-1991, 2010-2027`
  ```rust
  // bound_algebra.rs:2010-2027
  if cname.eq_ignore_ascii_case("sqrt") {
      if let Some(a0) = args.first() {
          let inner = parse_bound_ast(&a0.value.node);
          if !inner.adv_terms.is_empty() {
              let mut out = BoundExpr::zero();
              for (k, c) in inner.adv_terms {
                  out.adv_terms.insert(
                      AdvKey { name: k.name, exp_num: k.exp_num, exp_den: k.exp_den * 2 },
                      c,
                  );
              }
              return out;
          }
          if inner.exact_constant.is_pos() {
              return BoundExpr::constant(inner.exact_constant.to_f64().sqrt());
          }
      }
  }
  ```
- **Observed vs. Expected:**
  1. **Dropped constant & statistical terms:** In `sqrt(Adv(DLOG(P521)) + 1/2)` (and identically `(Adv(X) + 1/2)^(1/2)` at line 1978), `out` copies ONLY `inner.adv_terms` and discards `inner.exact_constant` and `inner.exact_stat_terms`. The true advantage is $\ge \sqrt{1/2} \approx 0.707$ (**0.5 bits**, completely broken!), yet ProofOven reports **`130.3 b ✓ OK`**!
  2. **Underflow to `Perfect-IT (∞ b)`:** For `sqrt(1 / 2^2000)`, line 2026 calls `inner.exact_constant.to_f64().sqrt()`, which underflows `f64` (min subnormal $2^{-1074}$) to `0.0`. `BoundExpr::constant(0.0)` classifies as **`Perfect-IT` (`∞ (IT) b`, `✓ MEETS TARGET`)** instead of $2^{-1000}$ (1000 bits Statistical-IT), violating Spec 14 `PRF-19`'s zero-underflow guarantee!
  3. **Wrong coefficient scaling inside `sqrt`:** `sqrt(q_H * Adv(DLOG(P521)))` preserves `c = q_H` unchanged instead of $\sqrt{q_H}$. With `q_H = 2^60` on P-521 (260.5 b), ProofOven deducts 60 bits (`70.3 b ⚠ WEAK`) instead of 30 bits ($\sqrt{2^{60} \cdot 2^{-260.5}} = 2^{-100.25}$, **100.3 b**). Worse, `check_le` accepts `q_H * sqrt(Adv(X)) <= sqrt(q_H * Adv(X))` because both normalize to the same `BoundExpr`!
  4. **Double `^(1/2)` bug:** At line 1984, `(Adv(X)^(1/2))^(1/2)` hardcodes `exp_num: 1, exp_den: 2` instead of multiplying `exp_den * 2`, turning $Adv^{1/4}$ into $Adv^{1/2}$!
- **Minimal Repro & Verbatim Output:**
  Command: `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/clean_bound_algebra.oven` (and `repro_sqrt_drop.oven` for `t_coeff`):
  ```text
  // t_sqrt_drop: bound: sqrt(Adv(DLOG(P521)) + 1/2)
    Provable: 130.3 b  ·  Target: 128.0 b  ·  Tightness Gap: 130.3 b  ·  Bottleneck: DLOG(P521)
   DLOG(P521)   PollardRho/GGM(P-521)   260.5 / 0.0       130.3 b          130.3 / 0.0         ✓ OK

  // t_sqrt_underflow: bound: sqrt(1 / 2^2000)
  t_sqrt_underflow  ✓ MEETS TARGET  ·  Regime: Perfect-IT  ·  Metric: br-fixed
    Provable: ∞ (IT) b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: None (Information-Theoretic Perfect)

  // t_coeff: bound: sqrt(q_H * Adv(DLOG(P521))), q_H = 2^60
    Provable: 70.3 b  ·  Target: 128.0 b  ·  Tightness Gap: 190.3 b  ·  Bottleneck: DLOG(P521)
  ```
- **Control:** `bound: Adv(DLOG(P521)) + 1/2` (without `sqrt`) reports `1.0 b ⚠ WEAK` (`Bottleneck: StatisticalConstant`); `bound: 1 / 2^2000` (without `sqrt`) reports `2000.0 b` Statistical-IT.
- **Family Search:** Both `BinOp::Pow` (`bound_algebra.rs:1975-1991`) and `Expr::Call("sqrt")` (`bound_algebra.rs:2010-2027`) share the exact same defect.
- **Proposed General Fix:** Represent fractional exponents on `SymCoeff` (or use subadditivity $\sqrt{a + b} \le \sqrt{a} + \sqrt{b}$ across ALL three fields: `adv_terms`, `exact_constant`, and `exact_stat_terms`), compute $\sqrt{\text{ExactRat}}$ in log-space or with `ExactRat` upper-bound without `f64` underflow, and propagate `exp_den *= 2` in `BinOp::Pow`.

---

### `DEEP-LAT-05` — `BoundExpr::check_le` & `SymCoeff::is_le` Accept Negative Terms in Non-Zero Claimed Bounds
- **Class:** `SOUND-FP`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-prover/src/bound_algebra.rs:1141-1160, 1553-1630`, `compiler/crates/proofoven-prover/src/estimator.rs:1080`
  ```rust
  // bound_algebra.rs:1553-1625 (check_le): only checks claimed.has_negative_term() when self.is_zero()!
  // For non-zero self, loop 2 iterates ONLY over self.adv_terms and never checks extra negative terms in claimed.
  // estimator.rs:1080
  let mult_loss_bits = if missing_vars.is_empty() {
      mult_factor.max(1.0).log2()
  } else { 0.0 };
  ```
- **Observed vs. Expected:**
  - When a proof hop incurs loss `Adv(DDH(P256))`, claiming `bound: Adv(DDH(P256)) - 100 * Adv(DLOG(P256))` is mathematically **FALSE** (since `Adv(DLOG(P256)) >= 0`, the RHS can even be negative and is strictly smaller than `Adv(DDH(P256))`).
  - Yet `check_le` returns **zero errors** (no `E_REDUCTION_FALSIFIED`), and `estimator.rs` evaluates `-100 * Adv(DLOG(P256))` with `(-100.0).max(1.0).log2() == 0.0`, rating BOTH `DDH(P256)` and `DLOG(P256)` as **`128.0 b ✓ OK`**!
  - Furthermore, `bound: Adv(DLOG(P256)) - Adv(DLOG(P256))` cancels syntactically to `0` (`Perfect-IT`, `∞ (IT) b`).
  - In `SymCoeff::is_le` (`bound_algebra.rs:1141-1160`), `1 <= 2 - 100 * q_H` returns `true` (ignores negative terms in `other`), while valid `2 <= 1 + q_H` (for $q_H \ge 1$) falsely returns `false` (`SOUND-FN`).
- **Minimal Repro & Verbatim Output:**
  ```oven
  theorem t_neg_checkle
    assuming DDH(P256), DLOG(P256)
    claim: Real ~= Ideal
    bound: Adv(DDH(P256)) - 100 * Adv(DLOG(P256))
  proof:
    Real ~> Ideal by reduce DDH(P256) | loss: Adv(DDH(P256))
  refine t_neg_checkle:
    target: classical 128 bits
  ```
  Command: `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/clean_bound_algebra.oven`
  ```text
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: DDH(P256)
   DDH(P256)    PollardRho/GGM(P-256)   128.0 / 0.0       0.0 b            128.0 / 0.0         ✓ OK
   DLOG(P256)   PollardRho/GGM(P-256)   128.0 / 0.0       0.0 b            128.0 / 0.0         ✓ OK
  ```
- **Control:** When `self.is_zero()` (`bound: -1/2` with `by admit` in `repro_neg_bound.oven`), `check_le` catches it (`E_REDUCTION_FALSIFIED`).
- **Family Search:** Applies to negative `exact_stat_terms`, negative `exact_constant`, and negative `SymCoeff` terms whenever `self` is non-zero.
- **Proposed General Fix:** Reject any `claimed.has_negative_term()` unconditionally at the top of `BoundExpr::check_le` AND in `estimate_theorem_with_issues` (emit `E_REDUCTION_FALSIFIED` / `E_REFINE_PARAM_MISMATCH`); reject subtraction of advantage terms in `parse_bound_ast` unless proven non-negative.

---

### `DEEP-LAT-06` — Structural Keyspace Cap Bypasses (Beyond `S17-A-08`)
- **Class:** `SOUND-FP` / `INCOMPLETE-SILENT`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-prover/src/keyspace.rs:58-67, 192-286`, `assumption_resolve.rs:59-67`, `estimator.rs:1049`, `compiler/crates/proofoven-ir/src/assumptions.rs:97-116`
  ```rust
  // keyspace.rs:58-67: sums (pk, sk) tuple widths!
  TypeExpr::Tuple(ts) => {
      let mut sum = 0.0;
      for t in ts { sum += eval_type_bits(t, env)?; }
      Some(sum)
  }
  // assumption_resolve.rs:59-67: returns FIRST matching type, not MIN!
  fn key_bits(&self, env: &NumericEnv) -> Option<f64> {
      for t in self.key_ret_types.iter().chain(self.key_param_types.iter()) {
          if let Some(bits) = eval_type_bits(t, env) { return Some(bits); }
      }
      None
  }
  // keyspace.rs:192-227: merge_samples tracks Stmt::Sample only (ignores Stmt::Assign!)
  // assumptions.rs:97-116: GroupDlog, FactoringRsa, LatticeLwe, LatticeSis all have keyspace_cappable: false!
  ```
- **Observed vs. Expected:**
  - `S17-A-08` already logged parameter-name matching (`is_key_param_name`). Five **independent structural bypasses** defeat the keyspace cap even when all names are standard (`k`, `sk`, `key`, `key1`, `key2`):
    1. **One-line `let`-binding bypass (`t_ks_assign`):** Taking `specs/16-soundness-remediation/fixtures/es09_theorem_16bit_key.oven` (`16.0 b ⚠ WEAK`) and writing `full_k = k || 0:112` before `AES128.encrypt(pt = m, key = full_k)` bypasses `game_keyspace_bits` (`merge_samples` ignores `Stmt::Assign`), inflating security from **`16.0 b` → `128.0 b ✓ OK`**!
    2. **Hardcoded constant 0-bit key (`t_ks_const`):** `full_k = 0:128; AES128.encrypt(pt = m, key = full_k)` has **0 bits** of key entropy, yet is rated **`128.0 b ✓ OK`**!
    3. **Non-symmetric schemes exempt (`t_ks_pke_ddh`):** `WeakPKE` with `keygen() -> (Bits(1024), Bits(16))` and `decrypt(sk: Bits(16), ...)` under `DDH(P256)` (or `MLWE` / `RSA`) is rated **`128.0 b ✓ OK`** because (a) `eval_type_bits` sums `(Bits(1024), Bits(16))` to `1040 b` instead of extracting the secret component `16 b`, and (b) `GroupDlog`/`FactoringRsa`/`LatticeLwe`/`LatticeSis` set `keyspace_cappable: false` (`assumptions.rs:97-116`).
    4. **Multi-key first-match (`repro_ks_multikey`):** `encrypt(key1: Bits(128), key2: Bits(16), pt)` returns `128.0 b ✓ OK` because `SchemeEntity::key_bits` returns the first match (`128`), never computing the minimum (`16`).
    5. **Structs / untyped `keygen` / positional args:** `Struct` key types return `None`; untyped `keygen()` bodies are never inspected; `visit_expr_keys` checks `arg.name == Some("key")` only (`keyspace.rs:279`); and `dist_bits` (`keyspace.rs:146, 181`) returns `0.0` for `Expr::Int(16)` vs `16.0` for `8 + 8` instead of $\log_2(16) = 4.0$ bits!
- **Minimal Repro & Verbatim Output:**
  Command: `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/clean_keyspace.oven`
  ```text
  // t_ks_assign (k <-$ Bits(16); full_k = k || 0:112; AES128.encrypt(pt = m, key = full_k))
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRP(AES128)
   PRP(AES128)   Grover/KeySearch(AES-128)   128.0 / 64.0      0.0 b            128.0 / 64.0        ✓ OK
  // t_ks_const (full_k = 0:128; AES128.encrypt(pt = m, key = full_k))
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: PRP(AES128)
  // t_ks_pke_ddh (WeakPKE with sk: Bits(16) under DDH(P256))
    Provable: 128.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: DDH(P256)
   DDH(P256)   PollardRho/GGM(P-256)   128.0 / 0.0       0.0 b            128.0 / 0.0         ✓ OK
  ```
- **Control:** `specs/16-soundness-remediation/fixtures/es09_theorem_16bit_key.oven` (inline `key = k || 0:112`, no `full_k` binding) gives `Provable: 16.0 b · ⚠ BURNT (WEAK)`.
- **Family Search:** Affects all symmetric games with derived keys (`k2 = KDF(k)`, `full_k = k || pad`), all PKE/KEM/Sig schemes with small secret keys, and all multi-key schemes.
- **Proposed General Fix:** Track entropy through SSA/TypedIR dataflow (`Stmt::Assign`, `Stmt::Sample`, `keygen` body, `struct` fields, and `PKE`/`KEM`/`Sig` secret-key projection `(pk, sk) -> sk`), take the `min` across all key components, apply the universal keyspace cap $\log_2|\mathcal{K}|$ (and Grover $\frac{1}{2}\log_2|\mathcal{K}|$) to **every** assumption family (not only `Symmetric`), and compute $\log_2(N)$ for integer range distributions.

---

### `DEEP-LAT-07` — Quantum Statistical Heuristics Overstate QROM Security by +56..+64 Bits While Rejecting `q_H^3 / 2^lambda`
- **Class:** `SOUND-FP` / `HARDCODED`
- **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-prover/src/estimator.rs:1212-1236, 1597-1600`
  ```rust
  NumerShape::Linear => {
      let bits = (-(coeff_log2 + numer_val.max(1.0).log2() - base_lam)).max(0.0);
      (bits, (bits * 0.5).max(0.0), "GroverBound", "LinearStat/")
  }
  NumerShape::Collision => {
      let bits = (-(coeff_log2 + numer_val.max(1.0).log2() - base_lam)).max(0.0);
      (bits, (bits * 2.0 / 3.0).max(0.0), "BirthdayBound", "Birthday/")
  }
  ```
- **Observed vs. Expected:** *(Materially extends Spec 16 `ES-12`: even after the `Linear`/`Collision` split, the formula is mathematically wrong in the query-bounded regime!)*
  - Applying `0.5` or `2/3` to the *residual margin* `bits = lambda - d * log2(q_H)` instead of scaling the *query exponent* from $q_H \to q_H^2$ (Grover/O2H) or $q_H^2 \to q_H^3$ (Zhandry 2015 QROM collision bound) produces **grossly unsound overestimates**:
    1. **`q_H / 2^256` with `q_H = 2^128`:** Classical advantage is $2^{-128}$ (`128 b`). Under quantum Grover search, advantage is $q_H^2 / 2^{256} = 2^{256}/2^{256} = \mathbf{1}$ (**0 bits — completely broken!**). ProofOven computes `128 * 0.5 = 64.0 b ✓ OK` (**+64 bits overestimate!**).
    2. **`q_H^2 / 2^256` with `q_H = 2^86`:** Classical advantage is $2^{172}/2^{256} = 2^{-84}$ (`84 b`). Under Zhandry's QROM collision bound, advantage is $q_H^3 / 2^{256} = 2^{258}/2^{256} > \mathbf{1}$ (**0 bits — completely broken!**). ProofOven computes `84 * 2/3 = 56.0 b ✓ OK` (**+56 bits overestimate!**).
    3. **Valid QROM cubic bound `q_H^3 / 2^256` rejected:** Because `eval_numer_expr` (`estimator.rs:1597`) maps `total_degree >= 3` to `NumerShape::Unknown`, standard QROM bounds like `q_H^3 / 2^256` (`q_H = 2^30`, true security **166 bits**) fail with `E_REFINE_PARAM_MISMATCH` and **`0.0 b ⚠ WEAK`**!
- **Minimal Repro & Verbatim Output:**
  Command: `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/clean_qrom_stat.oven` (and `repro_qrom_stat.oven` for cubic):
  ```text
  // t_grover_broken: q_H / 2^256, q_H = 2^128, target quantum 60 bits
    Provable: 64.0 b  ·  Target: 60.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: LinearStat/q_H / 2^256
   q_H / 2^256   GroverBound   128.0 / 64.0      0.0 b            128.0 / 64.0        ✓ OK

  // t_zhandry_broken: q_H^2 / 2^256, q_H = 2^86, target quantum 50 bits
    Provable: 56.0 b  ·  Target: 50.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: Birthday/q_H^2 / 2^256
   q_H^2 / 2^256   BirthdayBound   84.0 / 56.0       0.0 b            84.0 / 56.0         ✓ OK

  // t_cubic_qrom: q_H^3 / 2^256, q_H = 2^30
  [E_REFINE_PARAM_MISMATCH] (error · ◔ UNDERBAKED) statistical term 'q_H^3 / 2^256' has an unsupported numerator shape 'q_H^3'
  ```
- **Control:** At `q_H = 1` (zero query amplification), `256 * 0.5 = 128` and `256 * 2/3 = 170.7` happen to agree with unbounded-query Grover/BHT thresholds, masking the bug unless `q_H > 1` is tested.
- **Family Search:** `StatTerm::Raw` (`estimator.rs:1291`) also multiplies a constant probability's bit-security by `0.5` under quantum, whereas `exact_constant` (`estimator.rs:1168`) keeps `1.0 * bits`!
- **Proposed General Fix:** Compute concrete statistical bit-security directly as $\max(0, \lambda - \log_2(\text{coeff} \cdot \text{numer}(q_H)))$ for the stated bound in its declared model (ROM vs QROM); when lifting a classical ROM bound to QROM, raise the query degree (`q_H -> q_H^2` for search: $\max(0, \lambda - 2\log_2 q_H)$, `q_H^2 -> q_H^3` for collision: $\max(0, \lambda - 3\log_2 q_H)$), AND support arbitrary polynomial degrees $d \ge 1$ in `eval_numer_expr`.

---

### `DEEP-LAT-08` — `Lattice.sample_gaussian`: Infinite Loop Hang, Missing GPV08 Smoothing Guard, and Silent `1e12` Tail Truncation
- **Class:** `ROBUSTNESS` / `FAIL-OPEN`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-lattice/src/sampling.rs:51-65, 76-160`
  ```rust
  // sampling.rs:51-65
  let tail = (12.0 * sigma).min(1e12);
  let nearest = c_frac.round();
  let lo_off = (c_frac - tail).ceil().min(nearest) as i64;
  let hi_off = (c_frac + tail).floor().max(nearest) as i64;
  let width = (hi_off - lo_off + 1) as u64;
  let inv_two_sigma_sq = 1.0 / (2.0 * sigma * sigma);
  loop {
      let off = lo_off + (uniform_u64_below(width, next_u64) as i64);
      let diff = (off as f64) - c_frac;
      let prob = (-diff * diff * inv_two_sigma_sq).exp();
      if uniform_f64(next_u64) < prob {
          return c_int + BigInt::from(off);
      }
  }
  ```
- **Observed vs. Expected:**
  1. **True infinite loop (DoS hang):** Rejection probability `prob = exp(-(off - c_frac)^2 / (2 * sigma^2))` is NOT normalized by the mode weight `exp(-(nearest - c_frac)^2 / (2 * sigma^2))`. Whenever `c_frac = 0.5` and `sigma_i = sigma / ||b*_i|| < sqrt(0.125 / 745) ≈ 0.01295`, `prob` underflows IEEE-754 `f64` to exact `0.0` for EVERY candidate `off`, so `uniform_f64 < 0.0` is **always false** → permanent hang! (And for `0.013 <= sigma_i <= 0.058`, `prob < 2^-53`, causing expected $2^{53}$ iterations.)
  2. **Silent tail truncation for large `sigma`:** `let tail = (12.0 * sigma).min(1e12);` caps the sampling window at $\pm 10^{12}$. For `sigma = 1e15`, the sampler draws nearly uniformly from $[-10^{12}, 10^{12}]$ (variance $\approx 3.3 \times 10^{23}$ instead of $10^{30}$ — **off by $3 \times 10^6\times$!**).
  3. **No GPV08 smoothing-parameter check:** Gentry–Peikert–Vaikuntanathan (STOC 2008, Theorem 4.1) requires $\sigma \ge \|\tilde{B}\| \cdot \omega(\sqrt{\log n})$ (concretely $\sigma \ge \eta_\epsilon(\mathbb{Z}) \cdot \max_i \|\mathbf{b}^*_i\|$) for Klein's sampler to be statistically close to $D_{\Lambda, \sigma, c}$. Below this threshold, outputs leak the trapdoor basis $B$, yet `sample_discrete_gaussian_lattice` silently succeeds for any `sigma > 0`.
- **Minimal Repro & Verbatim Output:**
  ```oven
  // Hang repro: sigma_i = 1.0 / 200 = 0.005, c_frac = 100 / 200 = 0.5
  L = Lattice([[200, 0], [0, 200]])
  v = L.sample_gaussian([100, 0], 1.0)
  print("v =", v)
  ```
  Command: `timeout 3 ./compiler/target/release/oven --format plain --seed 42 roast /tmp/po-deep-lattice/test_hang.oven`
  ```text
  L4b exit code: 124
  ```
  Truncation repro (`test_lattice.oven`): `Lattice([[1]]).sample_gaussian([0], 1e15)` over 50 samples:
  ```text
  L4c sample_gaussian(sigma=1e15) max|v| over 50 samples = 984791897722
  ```
- **Control:** `Lattice([[200, 0], [0, 200]]).sample_gaussian([0, 0], 1.0)` (`c_frac = 0.0`, so `off = 0` has `prob = 1.0`) terminates immediately.
- **Family Search:** Any caller of `sample_discrete_gaussian_z` or `sample_discrete_gaussian_lattice` with non-integer fractional center and small `sigma_i` (or `sigma > 1e11`).
- **Proposed General Fix:** (1) Normalize acceptance probability by the mode: `min_diff = (nearest - c_frac).abs(); prob = (-(diff*diff - min_diff*min_diff) * inv_two_sigma_sq).exp()` (which guarantees acceptance prob = 1 at the mode); (2) for large `sigma`, use Karney's exact algorithm (ACM TOMS 2016) or reject `sigma > max_supported` instead of silently truncating; (3) check $\sigma \ge \eta_\epsilon(\mathbb{Z}) \cdot \max_i \|\mathbf{b}^*_i\|$ in `sample_discrete_gaussian_lattice` (return error or explicit smoothing-parameter warning).

---

### `DEEP-LAT-09` — `svp_enum`, `cvp_enum`, and BKZ `enumerate_block` Silently Abort at Root Node on `f64` Ratio Overflow/Underflow
- **Class:** `SOUND-FP` / `INCOMPLETE-SILENT`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-lattice/src/enum_svp.rs:23-29, 116-119, 344-347`, `compiler/crates/proofoven-lattice/src/bkz.rs:76-79`
  ```rust
  // enum_svp.rs:116-119 (svp_enum), 344-347 (cvp_enum), and bkz.rs:76-79 (enumerate_block)
  let bnorm = rel_norm_sq[idx];
  if !bnorm.is_finite() || bnorm <= 1e-300 {
      return;
  }
  ```
- **Observed vs. Expected:**
  - `norm_sq_over_bigint` computes `2.0f64.powf(log2_bi_sq - log2_ref)`. Whenever a basis contains a large orthogonal vector (e.g., `2^600`, so `||b*_idx||^2 = 2^1200 > f64::MAX ≈ 2^1024`), `rel_norm_sq[idx]` overflows to `+inf`.
  - DFS starts at `level = n - 1` (`idx = n - 1`). Seeing `!bnorm.is_finite()`, it immediately executes `return;` **without setting `coeffs[idx] = 0` and recursing to `level - 1`** — aborting the entire enumeration at node 1 and returning `budget_hit = false` (claiming the output is exact!).
  - Symmetrically, in `cvp_enum`, when a target lies far outside the span of a rectangular lattice (`target = [5, 4, 2^600]`), `ref_dist_sq ≈ 2^1200`, so `rel_norm_sq[idx] = 0.0 <= 1e-300`, again aborting DFS immediately with `budget_hit = false` and returning suboptimal Babai!
- **Minimal Repro & Verbatim Output:**
  ```oven
  // SVP root-node abort (4D LLL-reduced block with ||b0||^2=10000, true SVP ||v||^2=5933, + orthogonal 2^600)
  big = 2 ^ 600
  L_ctrl = Lattice([[100,0,0,0,0],[50,87,0,0,0],[50,43,76,0,0],[50,43,38,67,0],[0,0,0,0,1000]])
  L_big  = Lattice([[100,0,0,0,0],[50,87,0,0,0],[50,43,76,0,0],[50,43,38,67,0],[0,0,0,0,big]])
  print("L_ctrl.svp() =", L_ctrl.svp())
  print("L_big.svp()  =", L_big.svp())
  ```
  Command: `./compiler/target/release/oven --format plain --seed 42 roast /tmp/po-deep-lattice/repro_svp_abort.oven`
  ```text
  L_ctrl is_lll_reduced(0.99) = true
  L_ctrl.svp() = [0, 0, -38, 67, 0]
  L_big.svp()  = [100, 0, 0, 0, 0]
  ```
  CVP overflow & underflow (`test_lattice.oven`, zero `W_LATTICE_BUDGET_HIT` warnings emitted!):
  ```text
  L3 cvp_exact  = [0, 0, 0]
  L3_ctrl cvp_exact = [5, 9, 0]
  L3b cvp_exact([5, 4, big]) = [0, 0, 0]
  L3b_ctrl cvp_exact([5, 4, 100]) = [5, 9, 0]
  ```
- **Control:** Replacing `2^600` with `1000` (or `100`) yields the true SVP `[0, 0, -38, 67, 0]` (`||v||² = 5933 < 10000`) and true CVP `[5, 9, 0]` (`dist² = 25 < 41`).
- **Family Search:** Identical bug in all three enumerators: `enum_svp.rs:116` (`svp_enum`), `enum_svp.rs:344` (`cvp_enum`), and `bkz.rs:76` (`enumerate_block`). Also all three clamp enumeration bounds with `.clamp(-1e12, 1e12) as i64` without setting `budget_hit = true`.
- **Proposed General Fix:** (1) When `bnorm == +inf`, only `cand = center.round()` (if `|cand - center| == 0`, e.g. `0` in SVP) has finite contribution — recurse on `coeffs[idx] = 0` rather than returning! (2) In `cvp_enum`, normalize `rel_norm_sq` against the *in-span* residual `||r_proj||^2` (excluding `r_ortho`), not total `||r_target||^2`, eliminating both underflow and catastrophic `1.0 - proj_sq_sum` cancellation! (3) Whenever a numerical bound or `1e12` clamp truncates the search space, set `budget_hit = true` (never claim exactness).

---

### `DEEP-LAT-10` — `ScaledGso::update_row` Collapses Linearly Independent Rows at `1e-14 * orig_norm`
- **Class:** `ROBUSTNESS` / `INCOMPLETE-SILENT`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-lattice/src/lll.rs:204`
  ```rust
  let wn = w.iter().map(|x| x * x).sum::<f64>().sqrt();
  if !wn.is_finite() || wn <= 1e-14 * orig_norm {
      self.is_zero[i] = true;
      self.norm_mant[i] = 0.0;
      self.norm_exp[i] = 0;
      self.unit_b_star[i].fill(0.0);
  }
  ```
- **Observed vs. Expected:**
  - Any full-rank basis row whose orthogonal component satisfies $\|\mathbf{b}^*_i\| \le 10^{-14} \|\mathbf{b}_i\|$ (common in unreduced bases, Coppersmith/knapsack lattices, or high-dimensional LLL bases where $n \ge 50$) is silently flagged `is_zero[i] = true`!
  - Downstream callers (`gram_schmidt`, `babai_nearest_plane`, `babai_rounding`, `sample_discrete_gaussian_lattice`, `verify_lovasz`) then treat that row as linearly dependent and skip it completely.
- **Minimal Repro & Verbatim Output:**
  ```oven
  L1 = Lattice([[10000000000000000, 0], [3000000000000000, 1]])
  print("L1 det_sq =", L1.det_sq())
  print("L1 gso =", L1.gso())
  print("L1 cvp([0, 1]) =", L1.cvp([0, 1]))
  // 20 samples from sample_gaussian([0, 0], 1e17):
  ```
  Command: `./compiler/target/release/oven --format plain --seed 42 roast /tmp/po-deep-lattice/test_lattice.oven`
  ```text
  L1 det_sq = 100000000000000000000000000000000
  L1 gso = ([[1, 0], [0.3, 1]], [[10000000000000000, 0], [0, 0]], [100000000000000000000000000000000, 0])
  L1 cvp([0, 1]) = [0, 0]
  L1 sample_gaussian nonzero y count (out of 20): 0
  ```
  Expected: `b_star[1] = [0, 1]`, `norm_sq[1] = 1`, `cvp([0, 1])` has y-coordinate `1`, and `sample_gaussian` produces nonzero y-coordinates with probability $\approx 1$ (instead of collapsing the 2D lattice to 1D!).
- **Control:** `Lattice([[10^13, 0], [3*10^12, 1]])` (`wn / orig_norm = 3.3e-13 > 1e-14`) preserves `b_star[1] = [0, 1]`.
- **Family Search:** Every consumer of `ScaledGso`: `lll.rs`, `bkz.rs`, `enum_svp.rs`, `sampling.rs`, `structure.rs` (`gram_schmidt`).
- **Proposed General Fix:** When `wn <= 1e-12 * orig_norm` in `f64` MGS, fall back to exact rational / high-precision `BigInt` Gram-Schmidt (e.g. Bareiss or multi-precision fixed-point like `boneh_durfee.rs`'s `HP_PREC`) before declaring `is_zero[i] = true`.

---

### `DEEP-LAT-11` — Stdlib `discrete_gauss(sigma)` Samples a Truncated Rounded Continuous Gaussian, Not $D_{\mathbb{Z}, \sigma}$
- **Class:** `SOUND-FP` / `HARDCODED`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/dist.rs:239-244`
  ```rust
  fn sample_discrete_gauss(sigma: f64, session: &mut EvalSession) -> i128 {
      let u1: f64 = (session.rng.r#gen::<f64>()).max(1e-12);
      let u2: f64 = session.rng.r#gen::<f64>();
      let z = (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos();
      (z * sigma).round() as i128
  }
  ```
- **Observed vs. Expected:**
  - `discrete_gauss(sigma)` in `.oven` specs does NOT sample from the discrete Gaussian $D_{\mathbb{Z}, \sigma}(x) \propto e^{-x^2 / (2\sigma^2)}$; it rounds a continuous Box-Muller normal (with `u1.max(1e-12)` hard-truncating tails at $\sqrt{24 \ln 10} \approx 7.43\sigma$).
  - At $\sigma = 0.5$:
    - True $D_{\mathbb{Z}, 0.5}$: $\Pr[X = 0] = 0.78657$, $\Pr[|X| = 1] = 0.21290$.
    - Rounded $\mathcal{N}(0, 0.25)$: $\Pr[X = 0] = \operatorname{erf}(1/\sqrt{2}) = 0.68269$, $\Pr[|X| = 1] = 0.31461$.
    - Total variation distance: $\text{TVD} \ge \mathbf{0.1039}$ (**10.4% error!**).
  - Ironically, `proofoven-lattice` already implements an exact rejection sampler `sample_discrete_gaussian_z`, but `dist.rs` never calls it!
- **Minimal Repro & Verbatim Output:**
  Command: `./compiler/target/release/oven --format plain --seed 42 roast /tmp/po-deep-lattice/test_lattice2.oven`
  ```text
  discrete_gauss(0.5) out of 20000: zeros = 13576 pm1 = 6369
  ```
  Empirical $\hat{P}(0) = 13576 / 20000 = 0.6788$ (matches rounded continuous `0.6827` at $z = -1.18$, rejects true discrete Gaussian `0.7866` at **$z = -37.2\sigma, p < 10^{-300}$**!).
- **Control:** `cbd(0)` correctly returned `0/100` nonzeros; `sample_cbd` sums `eta` unbiased coin flips accurately.
- **Family Search:** `dist.rs:246` (`sample_laplace`) also clamps `(1.0 - 2.0 * u.abs()).max(1e-12)`.
- **Proposed General Fix:** Wire `dist.rs::sample_discrete_gauss` to a fixed, mode-normalized `proofoven_lattice::sample_discrete_gaussian_z(0.0, sigma, &mut || session.rng.next_u64())` (fixing `DEEP-LAT-08` simultaneously).

---

### `DEEP-LAT-12` — `proofoven-estimators` Formula & Optimization Defects (BKW Double-Counting, ML-DSA Missing MSIS, Dual Plateau/Cap/Quantum, Regev LWE Rejection, BJMM Overhead)
- **Class:** `SOUND-FP` / `DRIFT`
- **Severity:** `HIGH`
- **Location:**
  - `compiler/crates/proofoven-estimators/src/lpn.rs:46-57` (BKW double-counting)
  - `compiler/crates/proofoven-estimators/src/lib.rs:176-184` (ML-DSA ignores MSIS)
  - `compiler/crates/proofoven-estimators/src/lwe.rs:198-227, 341-377` (`dual_attack` plateau, `beta <= 2048` cap, classical-only ternary search, `validate_lwe_params` rejecting uniform secrets)
  - `compiler/crates/proofoven-estimators/src/sd.rs:193-227` (BJMM `extra = log2(n)` makes BJMM slower than Stern on every standard code)
- **Observed vs. Expected:**
  1. **BKW double-counts $2^b$ (`lpn.rs:53-57`):**
     `let table_ops = b as f64; let c = samples_needed + table_ops + sample_penalty + extra;`
     Since `samples_needed = max(b, log2_inv_eps2)` is ALREADY in $\log_2$ space, adding `+ b` multiplies $2^b \times 2^b = 2^{2b}$ instead of $\log_2(a \cdot 2^b + 1/\epsilon^2) \approx \log_2 a + \max(b, \log_2(1/\epsilon^2))$!
     - On `lpn-128` ($k=640, \tau=0.125$): ProofOven reports **`BKW: 214.00 b`** (vs true unbounded-sample BKW **`94.81 b`** at $a=7, b=92$ — inflated by **+92 bits** plus a heuristic `0.5 * (samples - log2_n_cap)` penalty!).
     - On `lpn-192` ($k=960, \tau=0.125$): ProofOven reports **`BKW: 284.00 b`** (vs true **`123.00 b`** at $a=8, b=120$!).
  2. **`ml-dsa-44/65/87` ignores MSIS unforgeability (`lib.rs:176-184`):**
     `estimate_by_name("ml-dsa-44")` calls only `lwe::estimate_lwe` (key recovery) and omits MSIS (SUF-CMA unforgeability), whereas FIPS 204 security is $\min(\text{MLWE}, \text{MSIS})$.
  3. **`dual_attack` plateau, cap & residual `ES-13` (`lwe.rs:212-227`):**
     - `hi = (params.n + m).min(2048)` caps `beta <= 2048`, making `dual_attack` return `2905 b` on `n = 2560` (true min `723 b` at `beta = 2477`) and `1e9` on `n = 4096`.
     - When `ln_ratio > 20.0`, `log2_r = 1e9` is constant while `svp_c` increases with `beta`, so `c1 < c2` steers ternary search *downward* into the `1e9` plateau (`beta = 2`)!
     - Ternary search (`lwe.rs:217-218`) evaluates `.0` (classical cost) ONLY, so quantum cost is only checked inside the 7-point classical neighborhood `lo..=hi` (residual `ES-13`).
  4. **`validate_lwe_params` falsely rejects uniform-secret Regev LWE (`lwe.rs:362-375`):**
     Requires `secret_sigma <= q / 4` and `6 * sqrt(n) * sigma * secret_sigma <= q`. Standard Regev LWE uses uniform secret $s \in \mathbb{Z}_q^n$ ($\sigma_s = q/\sqrt{12} \approx 0.2887 q > q/4$), which is rejected with **`0.0 b`**!
  5. **BJMM slower than Stern on every preset (`sd.rs:193-227`):**
     `bjmm_attack` adds `extra = log2(n)` (11.8–15.1 bits) while `stern_attack` uses `extra = 0.0` (only `+2.0`), causing BJMM (`141.13`, `148.23`, `148.05`) to lose to Stern (`140.30`, `137.18`, `135.51`) on `mceliece-348864`, `bike-l1`, and `hqc-128`!
- **Minimal Repro & Verbatim Output:**
  Command: `./compiler/target/release/oven --format json estimate --scheme lpn-128 --target-bits 128`
  ```text
  C=141.94 Q=77.36 bottleneck=Pooled Gauss meets=True
    - BKW: C=214.00 Q=197.12 beta=None (a=7 blocks, b=92 bits/block, tau=0.1250)
  ```
  Command: `./compiler/target/release/oven --format json estimate --scheme bike-l1 --target-bits 128`
  ```text
    - Stern/Dumer ISD: C=137.18 Q=75.88 beta=None (optimal p=2, l=14)
    - BJMM ISD: C=148.23 Q=92.51 beta=None (depth-2 representation ISD, p=4, l=40)
  ```
- **Control:** `primal_usvp_attack` on ML-KEM-512/768/1024 agrees with published Core-SVP within 0.5–1.0 bit (`118.55 / 182.21 / 255.21` vs `118 / 183 / 256`).
- **Family Search:** Checked all 4 estimator modules (`lwe.rs`, `sd.rs`, `lpn.rs`, `mq.rs`).
- **Proposed General Fix:** (1) Fix BKW to `log2(a) + max(b, log2_inv_eps2)` and enforce hard sample availability `samples_needed <= log2(n_samples)` (or proper sample-amplification cost); (2) add MSIS attack to `ml-dsa-*`; (3) remove the `1e9` flat plateau & `2048` cap in `dual_attack` and search classical and quantum independently; (4) separate Kyber decryption-correctness checks from LWE hardness validation; (5) apply consistent bit-operation overhead across Prange/Stern/BJMM.

---

### `DEEP-LAT-13` — GNFS Calibration Drift (`RSA-2900` Passes 128-bit Target), Negative `beta_sis = -5` Rated `1196 b ✓ OK`, and `GroupDlog` Model Blindness
- **Class:** `SOUND-FP` / `INCOMPLETE-SILENT`
- **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-prover/src/estimator.rs:726-736, 815-830, 2481-2567`
  ```rust
  // estimator.rs:734 (estimate_gnfs)
  let raw_bits = (c * ln_n.cbrt() * ln_ln_n.powf(2.0 / 3.0) - 4.69) / LN_2;
  // estimator.rs:817 (estimate_sis_core_svp)
  let ln_target = beta_sis.max(2.0).ln();
  ```
- **Observed vs. Expected:**
  1. **GNFS overestimates NIST SP 800-57 Part 1 Rev. 5 by +4.0 to +6.7 bits at $\ge 3072$ bits:**
     - `RSA-3072`: ProofOven **`132.0 b`** vs NIST `128 b` (+4.0 b). Consequently, **`RSA-2900`** (below NIST's 3072-bit minimum!) reports **`128.6 b ✓ OK`** (`MEETS TARGET` for 128-bit target)!
     - `RSA-7680`: ProofOven **`196.3 b`** vs NIST `192 b` (+4.3 b).
     - `RSA-15360`: ProofOven **`262.6 b`** vs NIST `256 b` (+6.6 b).
  2. **Negative `beta_sis = -5` rated `1196.0 b ✓ OK`:**
     `estimate_sis_core_svp` only rejects `beta_sis >= q`, then clamps `beta_sis.max(2.0)`. Invalid negative or zero norm bounds (`beta_sis = -5` or `0`) hit the `hi = 4096` cap and return **`1196.0 b classical / 1085.4 b quantum ✓ OK`**!
  3. **`GroupDlog` blindness to $\mathbb{Z}_p^*$, composite order, and symmetric pairings:**
     `native_assumption_estimate` (`estimator.rs:2481-2567`) maps ANY `DDH(256)` or `PrimeOrderGroup(order_bits = 256)` to `0.5 * 256 = 128.0 b` Pollard rho, and `DDH(BLS12-381)` to `127.5 b ✓ OK`:
     - Does not distinguish $\mathbb{Z}_p^*$ (where DDH is broken in $O(1)$ by Legendre symbol and DLOG falls to GNFS, giving < 40 b at 256 bits) from a prime-order EC subgroup;
     - Does not check primality/factorization of composite group orders (Pohlig-Hellman breaks $2^{256}$-order groups in $O(1)$);
     - Does not distinguish symmetric pairings (where DDH is broken in $O(1)$ via $e(g^a, g^b) \stackrel{?}{=} e(g, g^c)$) from Type-3 SXDH pairings.
- **Minimal Repro & Verbatim Output:**
  Commands:
  `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/clean_rsa_cal.oven`
  `./compiler/target/release/oven --format plain estimate /tmp/po-deep-lattice/repro_edge_params.oven`
  ```text
  // RSA(2900) with target 128 bits
    Provable: 128.6 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: RSA(2900)
   RSA(2900)   GNFS(2900)   128.6 / 0.0       0.0 b            128.6 / 0.0         ✓ OK

  // SIS with beta_sis = -5
    Provable: 1196.0 b  ·  Target: 128.0 b  ·  Tightness Gap: 0.0 b  ·  Bottleneck: SIS
   SIS         SIS-CoreSVP(n=256,k=4,q=8380417,beta_sis=-5,bkz=4096)   1196.0 / 1085.4   0.0 b            1196.0 / 1085.4     ✓ OK
  ```
- **Control:** `RSA(2850)` reports `127.7 b ⚠ WEAK`; `SIS` with `beta_sis = 8380417` (`>= q`) correctly reports `0.0 b`.
- **Family Search:** `estimator.rs:703-721` (`estimate_pollard_rho`), `estimator.rs:726-736` (`estimate_gnfs`), `estimator.rs:810-838` (`estimate_sis_core_svp`).
- **Proposed General Fix:** (1) Calibrate GNFS strictly to NIST SP 800-57 Part 1 Rev. 5 Table 2 (or ECRYPT-CSA conservative offset so 3072 → 128, 7680 → 192, 15360 → 256); (2) validate `beta_sis >= 1.0 && beta_sis.is_finite()` in `estimate_sis_core_svp`; (3) require explicit group kind (`PrimeOrderEC`, `ZpStarSubgroup(p, r)`, `Type3Pairing`) in `algebra` declarations and reject `DDH` over $\mathbb{Z}_p^*$ or symmetric pairings as `ASSUMPTION-BROKEN`.

---

### `DEEP-LAT-14` — Silent Clamping in `lll_reduce`, `bkz_reduce`, and `--synthesize-params` Fallback Below Target
- **Class:** `FAIL-OPEN` / `INCOMPLETE-SILENT`
- **Severity:** `MED`
- **Location:** `compiler/crates/proofoven-lattice/src/lll.rs:344`, `bkz.rs:172, 177`, `compiler/crates/proofoven-eval/src/stdlib/lattice.rs:567, 636`, `compiler/crates/proofoven-estimators/src/lwe.rs:656-667`
  ```rust
  // lll.rs:344 (vs verify_lovasz clamp(0.25, 0.999999) and stdlib check (0.25, 1.0])
  let delta = delta.clamp(0.5, 0.999);
  // bkz.rs:172, 177
  let beta = block_size.clamp(2, 40);
  let tours = max_tours.min(64);
  // lwe.rs:656-667 (synthesize_mlwe_params fallback when k=12 < target_bits)
  let fallback = ml_kem_1024();
  ```
- **Observed vs. Expected:**
  1. `L.lll(1.0)` accepts `delta = 1.0` in `stdlib/lattice.rs:242`, silently clamps it to `0.999` in `lll.rs:344`, and tags the returned lattice `ReductionState::Lll(1.0)`. Calling `L.lll(1.0).is_lll_reduced(1.0)` then returns **`false`**!
  2. `L.bkz(60, 100)` silently clamps `block_size` from `60` to `40` and `max_tours` from `100` to `64` with **no error or warning**, while tagging `ReductionState::Bkz(60)`. Similarly, hitting `budget_hit = true` still tags `ReductionState::Lll`/`Bkz`.
  3. `oven estimate --scheme ml-kem-768 --target-bits 1024 --synthesize-params` fails to reach 1024 bits by `k = 12` and silently falls back to recommending **`ML-KEM-1024` (`253.5 b classical / 230.0 b quantum < 1024 b`)**!
- **Minimal Repro & Verbatim Output:**
  Command: `./compiler/target/release/oven --format plain --seed 42 roast /tmp/po-deep-lattice/test_lattice.oven`
  ```text
  L2.lll(1.0).basis = [[10000, 0], [0, 9998]]
  L2.lll(1.0).is_lll_reduced(1.0) = false
  ```
  Command: `./compiler/target/release/oven --format json estimate --scheme ml-kem-768 --target-bits 1024 --synthesize-params`
  ```text
  C target=1024: ML-KEM-1024 C=253.5 Q=230.0 FAILS_TARGET!
  ```
- **Control:** `L2.lll(0.99).is_lll_reduced(0.99)` returns `true`; `--synthesize-params` for targets `64..512` now meets target (ES-15 partial fix works up to `k = 12`).
- **Family Search:** `stdlib/lattice.rs:560-680` (`lll`, `lll_with_transform`, `bkz`, `bkz_with_transform`).
- **Proposed General Fix:** Reject `delta` outside `(0.25, 0.999999]` (or honor `delta` consistently across `lll_reduce` and `verify_lovasz`), reject `block_size > 40` or `max_tours > 64` explicitly instead of silently clamping, keep `ReductionState::None` when `budget_hit == true`, and change `synthesize_mlwe_params` to return `Result<ParamRecommendation, String>` (erroring when target exceeds supported range).

---

### `DEEP-LAT-15` — Missing Parameter Validation in `sd.rs` and `mq.rs` `(read-only)`
- **Class:** `ROBUSTNESS` / `INCOMPLETE-SILENT`
- **Severity:** `MED`
- **Location:** `compiler/crates/proofoven-estimators/src/sd.rs:33-53, 254-273`, `compiler/crates/proofoven-estimators/src/mq.rs:33-38, 146-154`
  ```rust
  // sd.rs:34-53: no validate_sd_params! If w == 0:
  let log2_iter = (log2_binom(params.n, 0) - log2_binom(r, 0)).max(0.0); // 0.0
  let classical_bits = 0.0 + ((r as f64).max(2.0)).log2() * 2.0; // e.g. 20 bits for w=0!

  // mq.rs:152: no validate_mq_params!
  let log2_q = (params.q as f64).log2().max(1.0); // q=0 or q=1 silently becomes log2_q=1.0!
  // mq.rs:35: if m == 0 { return 1; } -> returns non-zero security for 0 equations!
  ```
- **Observed vs. Expected:**
  - Unlike `lwe.rs` and `lpn.rs`, neither `estimate_sd` nor `estimate_mq` validates its inputs (`(read-only)` via Rust API, as CLI `--scheme` only passes presets).
  - For `SdParams { n: 2048, k: 1024, w: 0 }`, `prange_attack` returns `2 * log2(1024) = 20.0 b` classical / `10.0 b` quantum (while `lee_brickell`/`stern`/`bjmm` return `INFINITY`), so `estimate_sd` reports **`20.0 b`** for a zero-error trivial problem ($e = 0$ in $O(1)$!). For `w > r + 16` (e.g., `w = n - 1`, trivially solved by complementing the error vector to weight 1), all four attacks return `INFINITY` → `0.0 b` silently without noting complement symmetry.
  - For `MqParams { n: 128, m: 0, q: 1 }`, `q = 1` (trivial ring) is clamped to `log2_q = 1.0`, and `m = 0` (zero equations!) returns `d_reg = 1` and reports non-zero security (`~29 b` Wiedemann-XL, `128 b` exhaustive) instead of rejecting invalid parameters.
- **Control:** `lwe::validate_lwe_params` and `lpn::validate_lpn_params` both validate parameter domains and return `0.0 b` with `"Invalid parameters: ..."` bottleneck.
- **Family Search:** Checked all 4 modules in `proofoven-estimators`: `lwe.rs` and `lpn.rs` have validators; `sd.rs` and `mq.rs` do not.
- **Proposed General Fix:** Add `validate_sd_params` (`n > k >= 1`, `1 <= w <= n`, and reduce $w \mapsto \min(w, n - w)$ when symmetric) and `validate_mq_params` (`n >= 1`, `m >= 1`, `q >= 2` prime power) mirroring `validate_lpn_params`.

---

## 3. Parameter Perturbation & Formula Cross-Check Table

Independent mathematical ground truths computed via Python 3 against published literature (`specs/17-verified-reliability/models/lattice_estimator_nist.md`, NIST SP 800-57 Part 1 Rev. 5, FIPS 203/204/205, BDGL16 `0.292β` / Laarhoven `0.265β`, BKW, Zhandry 2015 QROM).

| Scheme / Parameter Perturbation | ProofOven Output (C / Q bits) | Independent Reference (C / Q bits) | Delta / Verdict | Finding |
| --- | :---: | :---: | --- | :---: |
| `ml-kem-512` (FIPS 203 Cat 1) | `117.7 / 106.8` | `118 / 107` (Kyber Core-SVP) | `-0.3 / -0.2 b` (OK) | — |
| `ml-kem-768` (FIPS 203 Cat 3) | `181.0 / 164.3` | `183 / 166` (Kyber Core-SVP) | `-2.0 / -1.7 b` (OK) | — |
| `ml-kem-1024` (FIPS 203 Cat 5) | `253.5 / 230.0` | `256 / 232` (Kyber Core-SVP) | `-2.5 / -2.0 b` (OK) | — |
| `ml-dsa-44` (FIPS 204 Cat 2) | `123.2 / 111.8` (MLWE only) | `123 / 112` MSIS, `136 / 124` MLWE | Omits MSIS check | `DEEP-LAT-12` |
| `ml-dsa-65` (FIPS 204 Cat 3) | `181.6 / 164.8` (MLWE only) | `~184` MSIS, `~183` MLWE | Omits MSIS check | `DEEP-LAT-12` |
| `ml-dsa-87` (FIPS 204 Cat 5) | `251.1 / 227.9` (MLWE only) | `~256` MSIS, `~252` MLWE | Omits MSIS check | `DEEP-LAT-12` |
| `MLWE(n=256, k=3, q=2^40+3329, eta=2)` | **`181.0 / 164.3 ✓ OK`** | **`32.7 / 29.7`** (Primal uSVP $\beta=112$) | **`+148.3 b` (u32 wrap!)** | `DEEP-LAT-01` |
| `MLWE(n=256, k=3, q=2^100, eta=2)` | **`47.9 / 43.5`** (`q=2^32-1`) | **`0.6 / 0.5`** (LLL $\beta=2$) | **`+47.3 b` (u32 sat!)** | `DEEP-LAT-01` |
| `MLWE(n=256, k=3, q=3329, eta=0.0001)` | **`149.8 / 135.9 ✓ OK`** | **`0.0 / 0.0`** (noiseless / invalid CBD) | **`+149.8 b` (`eta.max(0.5)`)** | `DEEP-LAT-02` |
| `LWE(n=768, q=3329, sigma=0.0001)` | **`149.8 / 135.9 ✓ OK`** | **`0.0 / 0.0`** (Gaussian elim) | **`+149.8 b` (`sigma.max(0.5)`)** | `DEEP-LAT-02` |
| `MLWE(n=256, k=10, q=3329, eta=2)` Dual | `2905.4` (Dual) / `723` (Primal) | `723.3` (Dual $\beta=2477$) | Dual capped at $\beta \le 2048$ | `DEEP-LAT-12` |
| `SIS(n=256, k=4, q=8380417, beta_sis=-5)` | **`1196.0 / 1085.4 ✓ OK`** | **Invalid (`0.0` / error)** | Silent `beta_sis.max(2.0)` | `DEEP-LAT-13` |
| `lpn-128` BKW (`k=640, tau=0.125`) | **`214.0 / 197.1`** (BKW) | **`94.8`** (unbounded BKW, $a=7, b=92$) | **`+119.2 b` (double-counts $b$)** | `DEEP-LAT-12` |
| `lpn-192` BKW (`k=960, tau=0.125`) | **`284.0 / 284.0`** (BKW) | **`123.0`** (unbounded BKW, $a=8, b=120$) | **`+161.0 b` (double-counts $b$)** | `DEEP-LAT-12` |
| `mceliece-348864` (ISD) | `140.3` (Stern) / `141.1` (BJMM) | `~140-143` (BJMM < Stern) | BJMM > Stern (`+log2 n`) | `DEEP-LAT-12` |
| `bike-l1` (ISD) | `137.2` (Stern) / `148.2` (BJMM) | `~134` (BJMM < Stern) | BJMM +11 b above Stern | `DEEP-LAT-12` |
| `rsa-2048` (GNFS) | `110.1 / 0.0` | `112 / 0` (NIST SP 800-57) | `-1.9 b` (conservative) | — |
| `rsa-2900` (GNFS) | **`128.6 / 0.0 ✓ OK`** | `< 128 / 0` (NIST reqs 3072) | **`+4 b` false MEETS TARGET** | `DEEP-LAT-13` |
| `rsa-3072` (GNFS) | `132.0 / 0.0` | `128 / 0` (NIST SP 800-57) | `+4.0 b` overestimate | `DEEP-LAT-13` |
| `rsa-7680` (GNFS) | `196.3 / 0.0` | `192 / 0` (NIST SP 800-57) | `+4.3 b` overestimate | `DEEP-LAT-13` |
| `rsa-15360` (GNFS) | `262.6 / 0.0` | `256 / 0` (NIST SP 800-57) | `+6.6 b` overestimate | `DEEP-LAT-13` |
| `p256` / `p384` / `p521` / `ristretto255` | `128 / 192 / 260.5 / 126.4` (`Q=0`) | `128 / 192 / 260.5 / 126.4` (`Q=0`) | Exact match (prime EC) | — |
| `bn254` / `bls12-381` | `100.0 / 127.5` (`Q=0`) | `~100 / ~126` (TNFS) | OK for DLOG; blind to sym-DDH | `DEEP-LAT-13` |
| `q_H / 2^256`, `q_H = 2^128` (QROM) | **`64.0 b ✓ OK`** (quantum) | **`0.0 b`** ($q_H^2 / 2^{256} = 1$) | **`+64.0 b` false OK** | `DEEP-LAT-07` |
| `q_H^2 / 2^256`, `q_H = 2^86` (QROM) | **`56.0 b ✓ OK`** (quantum) | **`0.0 b`** ($q_H^3 / 2^{256} > 1$) | **`+56.0 b` false OK** | `DEEP-LAT-07` |
| `q_H^3 / 2^256`, `q_H = 2^30` (QROM) | **`0.0 b ⚠ WEAK`** (`UnknownTerm`) | **`166.0 b`** ($2^{90}/2^{256}$) | False rejection | `DEEP-LAT-07` |
| `sqrt(Adv(DLOG(P521)) + 1/2)` | **`130.3 b ✓ OK`** | **`0.5 b`** ($\ge \sqrt{1/2}$) | **`+129.8 b` (drops `1/2`)** | `DEEP-LAT-04` |
| `sqrt(1 / 2^2000)` | **`∞ (IT) ✓ MEETS TARGET`** | **`1000.0 b`** (Statistical-IT) | `f64` underflow to `0` | `DEEP-LAT-04` |
| `sqrt(q_H * Adv(DLOG(P521)))`, `q_H=2^60` | `70.3 b ⚠ WEAK` | `100.3 b` | `-30.0 b` (no $\sqrt{q_H}$) | `DEEP-LAT-04` |
| `--synthesize-params --target-bits 1024` | **`ML-KEM-1024 (253.5 b)`** | Error / `k >= 16` | Fails target by `-770.5 b` | `DEEP-LAT-14` |
| `discrete_gauss(0.5)` (`P(X=0)`) | `0.6788` (20k samples) | `0.7866` ($D_{\mathbb{Z},0.5}$) vs `0.6827` (rounded $\mathcal{N}$) | `TVD >= 0.1039` ($-37.2\sigma$) | `DEEP-LAT-11` |
