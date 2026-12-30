# Spec 17 — Wave W3 Completion Report (Provenance-Driven Concrete Estimator, Keyspace & Catalog Hardening)

- **Branch:** `spec17-verified-reliability`
- **Base Commit:** `6b4d451` (Wave W2 closed and pushed)
- **Scope:** `39` Core findings in Wave W3 crates + `--synthesize-params` (`DEEP-LAT-14`) + `5` enrichments + `ES-12..15` + `B13` `E_COMPLEX_BELOW_TARGET` fix + `12` internal red-team fixes (`H1–H6`, `M1–M5`, LOW bundle).
- **Deferred Cross-Listed Items:** Per `specs/17-verified-reliability/plan/waves.md`, the `4` cross-listed `proofoven-lattice`/`proofoven-eval` findings (`DEEP-LAT-08`, `DEEP-LAT-09`, `DEEP-LAT-10`, `DEEP-LAT-11`) remain scheduled in Waves **W4-C** and **W7-B**.
- **Status:** **COMPLETE** — Verified on final release binary `compiler/target/release/oven`.

---

## 1. Summary of Changes

All Wave W3 fixes are general, structural root-cause changes with zero fixture-specific hacks. Static invariant preserved: **`0`** occurrences of `to_ascii_lowercase` and **`0`** occurrences of `contains("` in `compiler/crates/proofoven-prover/src/estimator.rs` and `compiler/crates/proofoven-prover/src/assumption_resolve.rs`.

### Stage 1 — Estimators, Catalog Metadata & PQ-Hybrid Disjunctions (`047ad88`, `3dc7138`, `5b91996`)
- **Track W3-A1 (`047ad88` — `compiler/crates/proofoven-estimators/**`, `specs/17-verified-reliability/oracles/estimator_tables/reference_bounds.json`):**
  - `lwe.rs`: Added `log2_q` API (`validate_lwe_params_log2_q`, `validate_mlwe_cbd_params_log2_q`, `estimate_lwe_log2_q`) eliminating `u32`/`u64` truncation (`q = 2^40 + 3329 -> 32.7 b`, `q = 2^100 -> 0.58 b`); integer `eta >= 1` CBD validation; uniform-secret Regev LWE; noiseless `sigma < 0.1 -> 0.0 b`; uncapped continuous-ramp `dual_attack_log2_q` with independent C/Q ternary search; `msis_attack` + `estimate_ml_dsa_44/65/87` (`123.2 / 181.6 / 251.1 b`); `synthesize_mlwe_params_checked` failing closed when unreachable.
  - `lpn.rs`: Removed BKW `table_ops = b` double-counting (`LPN-128 -> 124.81 b`, `LPN-192 -> 167.00 b`) and enforced `q <= c`.
  - `sd.rs`: Added `validate_sd_params`, complement symmetry for `w > n/2`, `lee_brickell_attack` `Q <= C` (`R5-EST-04`), and unified `stern`/`bjmm` overhead so BJMM ≤ Stern.
  - `mq.rs`: Added `validate_mq_params`, fixed underdetermined `m < n` (`AUD-EST-03`), and enforced `q <= c`.
  - `lib.rs`: Added `security_curve_for_family_with_metric` and wired `ml-dsa-44/65/87` to `estimate_ml_dsa_*`.
  - `reference_bounds.json`: Calibrated `fips204_ml_dsa_65` (`183.0±5.0 / 166.0±6.0`) and `fips204_ml_dsa_87` (`252.0±6.0 / 229.0±7.0`) to published FIPS 204 / Dilithium Round 3 Core-SVP `min(MLWE, MSIS)` values.
- **Track W3-A2 (`3dc7138` — `compiler/crates/proofoven-ir/src/{assumptions,primitives,typecheck}.rs`, `compiler/crates/proofoven-certcheck/src/{hop,hop_v2}.rs`):**
  - `assumptions.rs`: Added `AssumptionMeta.{broken, requires_pairing}`, `LowOrder` `shor_broken: true`, split `ggh` (`broken: true, shor_broken: true`) from `subgrouphiding`, marked pairing assumptions `requires_pairing: true`, added `is_multiplicative_zp_star_name` / `is_symmetric_pairing_name`, required `.is_finite()` in `is_numeric_assumption_arg`, lowered `parse_rsa_modulus_bits` floor to `>= 1.0`.
  - `primitives.rs`: Fixed `TripleDES` `quantum_bits_num: 56 -> 32` (only `Q > C` entry among all 68 primitives).
  - `typecheck.rs`: Emitted `W_SCHEME_SHADOWS_STDLIB` for top-level `TopDecl::Fn` shadowing stdlib primitives (`AUD-EST-8`).
  - `hop.rs` & `hop_v2.rs`: Replaced substring `contains("hybrid")` with strict top-level `|` disjunction parsing (`>= 2` non-empty disjuncts with `>= 1` PQ-safe family).

### Stage 2 — Shared Schema & Lean PQ-Hybrid Sync (`7362e03`)
- Added `meets_target: bool` to `ComplexityEstimate` and additive schema fields on `ResolvedAssumptionArg` / `RefineProfile`.
- Synced strict top-level `|` `isPqHybridAssumption` / `isPqHybridStr` in `lean/ProofOven/Kernel/HopProofV2.lean`, `compiler/crates/proofoven-lean-bridge/src/certcheck_bridge.rs`, and `compiler/crates/proofoven-lean-bridge/tests/v2_differential_tests.rs`.

### Stage 3 — Keyspace, Assumption Resolution, Estimator, Prover & CLI (`d207f28`, `632cbfb`, `3a710c1`, `85ac9e1`)
- **Track W3-B (`d207f28` — `keyspace.rs`, `assumption_resolve.rs`, `w3_keyspace_resolve_tests.rs`):**
  - Independent-source `EntropyVal` tracker across `Stmt::Sample` + `Stmt::Assign`, identical-operand cancellation (`b xor b -> 0`), unique-source `Concat` union (`b || b -> 64`, `k || 0:112 -> 16`), byte-slice `Expr::Slice`, EVL-10 bit-slice `__bit_slice`, `Index` (`<= 8 b`), qualified primitive paths + `stdlib_api` key slot, param-name-independent `scheme_method_keyspace_bits`, `eval_secret_key_type_bits` min tuple element, and `dist_bits` ranges/uniform/`Z(n)`.
  - Typed scheme roles, `hash_out_bits` (`AUD-CA-2`), `TopDecl::Const` fixed-point env (`R4-IR-01a`), game-before-unrelated-scheme priority (`R4-IR-01b`), dotted transitive deps (`R4-IR-02`), user-shadows-stdlib lookup (`AUD-EST-8`), finite literal checks + `requires` `UnresolvedArg` + small `RSA(8)`/`const` (`R4-IR-03`), `|` disjunction splitting (`R4-IR-04`), named args (`AUD-EST-11`), `RSA(RSA512, 65537)` modulus preservation (`AUD-EST-12`), and `Z_p^*` / symmetric-pairing algebra metadata (`B07`/`F07`).
- **Track W3-C (`632cbfb` — `estimator.rs`, `prover.rs`, `quantum_estimator_soundness_tests.rs`, `w3_estimator_soundness_tests.rs`):**
  - Exact log-sum-exp `union_bound_bits` (`AUD-EST-1`), unrounded `meets_target` + `floor1` (`AUD-EST-2`), NIST SP 800-57 Rev. 5 Table 2 piecewise-in-`x` GNFS calibration (`DEEP-LAT-13`), `meta.broken` (`GGH`), `Z_p^*` DDH broken / DLOG GNFS, `CurveInfo.pairing_friendly` (`BDH(P256)` broken), symmetric pairing broken, unrecognized group / bare `DDH(>521)` rejected (`AUD-EST-02/07/13`).
  - `eval_log2_numeric_str`, `m`/`secret_sigma`/`N`, `MwWorkfactor` threading, partial/named MLWE overlay, explicit LWE `n, q`, `beta_sis >= 1`, exact override arg matching (`AUD-EST-3`), strict `DEEP-LAT-03` override guard, removed `ro_output_bits` & `target_bits` `lambda` fallbacks, `decl_lambda` conflict check, separate `q` vs `q_H`, recursive-descent log2 `NumerParser` with QROM scaling (`AUD-EST-01`, `DEEP-LAT-07`, `ES-12`), `StatTerm::Raw` quantum check (`R5-EST-04`), negative bound rejection (`DEEP-LAT-05`), universal keyspace cap (`DEEP-LAT-06`), `CRHF` cap (`AUD-CA-2`), and targeted `estimate_theorem_with_issues_forked` (`AUD-PRV-03`).
  - `prover.rs`: `scoped_decls_for_theorem`, tightened `all_unestablished` + `!est.meets_target`, structural `|` PQ-hybrid guard (`AUD-QUANT-01`), targeted `forked_assumptions`, and `exp_den >= 2` forking loss requirement.
- **Track W3-D (`3a710c1` — `estimate.rs`, `w3_estimator_cli_tests.rs`):**
  - Exact `--scheme` symmetric allowlist + finite digit-only `rsa-<bits>`, metric-threaded non-empty `--family` tables, `synthesize_mlwe_params_checked` erroring on unreachable targets (`DEEP-LAT-14`), and unrounded `est.meets_target` CLI/SARIF parity.

### Stage 4 — Post-Merge Bug Fix, Legacy Alignment & Internal Red-Team Closure (This Commit)
- **Spurious `E_COMPLEX_BELOW_TARGET` fix (`prover.rs`, `estimate.rs`):** Guarded `E_COMPLEX_BELOW_TARGET` / `E_COMPLEX_TIGHTNESS_COLLAPSE` and synthetic SARIF emission when `est_has_hard_issue` is true and `overall_provable_bits >= target_bits`; `estimate.rs` renders `"(invalid profile/params)"` / `"⚠ INVALID PARAMS"` instead of `"below target"`.
- **11 legacy tests/fixtures aligned to exact W3 math (zero soundness weakening):**
  - `prover.rs` (`slices_2_4_handoff_tests`, 3 tests), `phase6_prover_and_paradigms_tests.rs` (`etm_ind_cca_lowered`), `tests/phase11_slices234/{prf_mac_euf_cma_v3,hybrid_pke_kem_dem_v3}.oven`, and `specs/17-verified-reliability/oracles/fixtures/w2/w2_11_v3_disables_v1_certcheck.oven` updated to exact union-bound targets (`127` / `123`).
  - `prover_tests.rs` (`feistel_3r_4r_prp`): aligned `q = 2^20`, removed contradictory `lambda = 192`, set `target: classical 88 bits`.
  - `wave2_prover_resolution_tests.rs` (`l2_explicitly_declared_custom_assumption_is_accepted_cleanly`): removed prohibited upward `estimators:` override and added assertion that it fails `DEEP-LAT-03` (`E_REFINE_PARAM_MISMATCH`).
  - `benchmarks/psi/psi_ca.oven`: updated `2^(lambda + 1)` / `2^lambda` to `2^257` / `2^256` matching `H_ideal : Bits(*) -> Bits(256)`.
- **12 Wave W3 internal red-team findings fixed structurally (0 CRITICAL, 6 HIGH, 5 MEDIUM, 1 LOW bundle):**
  - **H1 (`estimator.rs`):** Isolated `explicit_profile_params` (`stat_profile_params` excluding `q`) from `params: q = 3329` so lattice modulus never overwrites adversary query count `profile: q = 2^30` while preserving non-`q` `RefineProfile.explicit_params` compatibility.
  - **H2 (`keyspace.rs`):** Closed all 15 entropy bypass probes — `Z(1)`/`Z(0)` returns `Some(0.0)`; `(a, b) <-$ Bits(16)` shares one `sample#id`; exact `u128` constant/mask tracking for `BitAnd`/`BitOr`/`Mul`/`Mod`/`Shr`/`Shl` (including `(k * 2) % 2 -> 0.0 b`, `k | 0xffff... -> 0.0 b`, `k & 0xffff -> <= 16.0 b`, `k >> 120 -> <= 8.0 b`); identity/negation cancellation (`(k xor 0) xor k`, `k + (0 - k)`); `tuple_elems`/`list_elems` tracking & unpacking; and bounded interprocedural helper-fn return entropy (`depth <= 4`).
  - **H3 (`assumptions.rs`, `prover.rs`):** Unified `is_pq_safe_disjunct_base` allowlist so `RSA(2048) | DES`, `DDH(P256) | MD5`, and `DDH(P256) | AES128` emit `E_ADEQ_QUANTUM_BROKEN_ASSUMP`; marked `des`/`doubledes`/`rc4`/`sha1`/`md5` `broken: true` (keeping `tdes`/`3des`/`tripledes` `broken: false`).
  - **H4 (`assumption_resolve.rs`):** Rejected ambiguous 2-arg positional bare-numeric `RSA(65537, 2048)` as `UnresolvedArg` while preserving `RSA(RSA512, 65537)`, `RSA(2048)`, and `RSA(N=2048, e=65537)`.
  - **H5 (`estimator.rs`):** Added `get_opt_num` returning `Err(())` on explicit `NaN`/`inf`/unparseable override arguments instead of silently substituting defaults (`MSIS(beta=NaN)`, `GNFS(NaN)`).
  - **H6 (`prover.rs`):** Required `by forking(T)` root exponent (`exp_den >= 2 && exp_num * 2 <= exp_den`) specifically on an `AdvKey` matching `T`.
  - **M1 (`estimator.rs`):** Made QROM `degree >= 3` quantum bound monotonically `<=` `degree == 2`.
  - **M2 (`assumption_resolve.rs`):** Tracked `unresolved_consts` (e.g., cyclic `const A = B + 1; const B = A + 1`) so they fail closed as `UnresolvedArg` instead of falling through to assumed `RSA-3072`.
  - **M3 (`assumption_resolve.rs`):** Extracted key-parameter and method-body `key_bits` for `TopDecl::Fn` entities (shadowed `fn AES128(k: Bits(16), ...)` now caps at `16.0 b`).
  - **M4 (`hop.rs`, `hop_v2.rs`, `HopProofV2.lean`, `certcheck_bridge.rs`, `w3_track_a2_tests.rs`):** Synced Rust↔Lean `isPqHybridAssumption`: lowercase before `strip_prefix("std.assump.")`, ASCII alphanumeric filtering (`isAsciiAlphaNum`), and target-matching `declGuardsAssumptionAsPqHybrid`.
  - **M5 (`estimate.rs`):** Rejected `!target_bits.is_finite() || target_bits < 0.0` (preserving W2 `w2_13` / `r2_cmp_05` `--target-bits 0` fail-closed contract) and replaced substring `contains(...)` in `security_curve_for_plot_family` with exact match arms.
  - **LOW bundle:** Dedicated `conditional_on` text when `has_underbaked` stems solely from `est_issues` (`prover.rs`); rejected conflicting `sigma` on CBD/eta presets (`estimator.rs`); rejected negative `Grover(-10)` overrides (`estimator.rs`); guarded `msis_attack` (`lwe.rs`) against the exact full-domain $\ell_2$ bound `q * sqrt((k + l) * 256)` so FIPS 204 / Dilithium `SelfTargetMSIS` remains calibrated (`ML-DSA-65 >= 180 b`, `ML-DSA-87 >= 250 b`) while plain $\ell_2$-SIS retains `beta_sis >= q`; capped `rsa-<bits>` CLI scheme fallback at `<= 1_000_000` bits (`estimate.rs`).

---

## 2. Independent Reviewer Sign-Off on 5 Phase-C Corpus Fixture Math Fixes

Per `specs/17-verified-reliability/plan/corpus.md` §3, zero corpus cases were deleted and zero `.expect.toml` expected verdicts were changed. The Wave W3 Internal Red-Team Reviewer independently verified and signed off on all 5 arithmetic/consistency corrections:

| Corpus Case | Change | Exact Math Check | Sign-Off |
|---|---|---|---|
| `B03_key_128bit` | `target: 124 -> 123` | `2^-128 + 16/2^128 = 17/2^128 = 2^-123.91 > 2^-124` (`123.9 b` meets `123`) | **SIGNED OFF** |
| `B13_mlkem_768_1024_meets_target` | removed contradictory `lambda = 192` | Enclosing module declares `secparam lambda = 128`; `ML-KEM-768` (`164.2 b`) and `ML-KEM-1024` (`229.9 b`) unchanged | **SIGNED OFF** |
| `G02_prf_mac_euf_cma_standing` | `target: 124 -> 123` | `17/2^128 = 2^-123.91 > 2^-124` (`123.9 b` meets `123`) | **SIGNED OFF** |
| `G04_kem_dem_hybrid_standing` | `target: 128 -> 127` | `2^-128 + 2^-128 = 2^-127` (`127.0 b` meets `127`) | **SIGNED OFF** |
| `H05_etm_with_domain_sep_novel` | `target: 123 -> 122` | `2^-128 + 32/2^128 = 33/2^128 = 2^-122.96 > 2^-123` (`122.9 b` meets `122`) | **SIGNED OFF** |

---

## 3. Final Verification Results (Release Binary `compiler/target/release/oven`)

| Check / Oracle | Before (Wave W2 `6b4d451`) | After Wave W3 | Notes |
|---|---:|---:|---|
| `O1 --wave W1` | 38/38 OK | **38/38 OK** | `0 BUG, 0 ERR` |
| `O1 --wave W2` | 14/14 OK | **14/14 OK** | `0 BUG, 0 ERR` |
| `O1 --wave W3` | 4/16 OK (12 BUG) | **16/16 OK** | `0 BUG, 0 ERR` |
| `O4` (`o4_differential.py`) | 11/22 PASS | **22/22 PASS** | `0 FAIL` |
| `O2` (`o2_small_semantics.py`) | 29/29 PASS | **29/29 PASS** | `17` analytical + `12` `roast` differential |
| `O6 --self-test` | 6/6 PASS | **6/6 PASS** | Dry-run kill rate `4/5 = 80.0%` |
| `O7` (`o7_cert_fuzzer.py`) | 27/27 PASS | **27/27 PASS** | `18/18` seeded mutations rejected |
| `O8` (`o8_lean_audit.py`) | 10/10 PASS | **10/10 PASS** | `3/3` live `audit-axioms` bypass probes caught |
| `oven audit-axioms` | clean | **CLEAN** | `153/153` bijection (`0` missing/extra), `877` theorems checked, `0` forbidden axioms |
| `cd lean && lake build` | `37/37` OK | **`37/37` OK** | Plus `3/3` live Lean `M4` `#guard` parity checks |
| 103-Case Corpus (`corpus/run.py`) | 67 ok / 4 bad / 32 UNK / `−42` | **74 CERTAIN-ok / 0 CERTAIN-bad / 29 UNKNOWN (28.2%) / SV-COMP `+93`** | **+135 pts** vs W2, **+557 pts** vs G-W1, **+642 pts** vs Phase C |

All 4 remaining Wave W2 `CERTAIN-bad` corpus cases (`B07_group_zp_star_ddh`, `F02_ggh_3072`, `F07_ddh_in_zp_star`, `F08_bdh_on_p256`) are now **eliminated (`0 CERTAIN-bad`)**.

### Rust Test Suites (All `0 failed`)
- `proofoven-estimators`: `1/1` unit + `13/13` integration (`estimator_tests`)
- `proofoven-ir`: all test targets passing (`0 failed`)
- `proofoven-certcheck`: `1/1` unit + all integration suites incl. `w3_track_a2_tests` (`2/2`)
- `proofoven-prover`: `14/14` unit + all integration suites incl. `w3_estimator_soundness_tests` (`11/11`), `w3_keyspace_resolve_tests` (`4/4` incl. 15/15 `H2` probes), `quantum_estimator_soundness_tests` (`7/7`), `wave5_resolved_estimator_tests` (`12/12`)
- `proofoven-lean-bridge`: `v2_differential_tests` + `slices234_v3_e2e_tests`
- `proofoven-cli`: `w3_estimator_cli_tests` (`8/8`), `wave5_estimator_cli_tests` (`4/4`), `w2_bake_verdict_tests` (`16/16`), `w2_cli_contract_tests` (`10/10`), `w2_peripheral_guardrail_tests` (`5/5`), `slices234_cli_v3_e2e_tests`, `w1p2_cli_security_tests` (`23/23`), `tandem_phase01_suite`, `phase3a_cli_tests`, `phase3_polish_tests`

---

## 4. Next Wave

Proceed to **Wave W4** (Cryptanalysis, Solvers & Lattice Internals: `60` Core findings + `5` enrichments + `AT-07` + cross-listed `DEEP-LAT-08/09/10`), followed by **Wave W5** (Tamarin `1.12.0` + ProVerif `2.05` + `infoflow.rs` → **STOP at External Gate `G-W5`**).
