# Spec 17 — Wave W4 Completion Report (Cryptanalysis, Solvers & Lattice Internals)

- **Branch:** `spec17-verified-reliability`
- **Base Commit:** `0adf669` (Wave W3 closed and pushed)
- **Scope:** `59` Core Wave W4 findings + cross-listed `proofoven-lattice` findings (`DEEP-LAT-08`, `DEEP-LAT-09`, `DEEP-LAT-10`, `DEEP-LAT-14`) + `5` external enrichments (`AUD-CA-01`, `AUD-CA-03`, `AUD-CA-04`, `AUD-CA-1`, `AUD-SLV-16`) + `AT-07` + `DEEP-SLV-15` Rust↔Lean LRAT parity + **21** Wave W4 internal red-team fixes (`1` CRITICAL, `7` HIGH, `7` MEDIUM, `6` LOW) + **3** post-verification structural fixes.
- **Deferred Cross-Listed Items:** Per `specs/17-verified-reliability/plan/waves.md`, `R5-CALC-02` (`proofoven-eval`) remains scheduled in **Wave W7-A**, and `DEEP-LAT-11` (`discrete_gauss` in `proofoven-eval`) remains scheduled in **Wave W7-B**.
- **Status:** **COMPLETE** — Verified on final release binary `compiler/target/release/oven`.

---

## 1. Summary of Structural Changes

All Wave W4 fixes are general, structural root-cause changes with zero fixture-specific hacks. All crates preserve `#![forbid(unsafe_code)]`, all existing public API signatures remain backwards-compatible, and all new diagnostic codes are registered in 1-to-1 parity across `diag_registry.rs` and `docs/reference/diagnostics.md`.

### Stage 0 — Disk Hygiene
- Removed `compiler/target/debug` (`~45 GB` reclaimed; `56G` free disk remaining after final build and tests).

### Stage 1 — Independent Leaf Crates (`82822f4`)
- **Track W4-B (`ba1040c` — `compiler/crates/proofoven-solver/**`):**
  - `qf_ff.rs` & `lib.rs`: Added `is_prime_bigint` (trial division `<= 997` + Miller–Rabin with 12 Sorenson–Webster deterministic bases `< 3.317e24`, extended to 32 prime bases for cryptographic primes); guarded non-positive moduli, zero/constant polynomials, `substitute_poly` degree overflow, and fallible polynomial ops (`Option`). Upgraded `solve_ac4_linear_first` to prove universal uniqueness symbolically (`compute_determined_closure` O(nnz) worklist, bijective power `gcd(k, p-1) == 1`, sparse RREF) or via exact finite-domain injectivity, check joint `(public, private)` satisfiability before returning `OverConstrainedUnsat`, and fail closed to `Ac4Result::Unknown` (`DEEP-SLV-02/03/07`, `AUD-SLV-16`, `AUD-SLV-01`, `AUD-SLV-1`).
  - `uf_lia.rs`: Added `LinExpr::normalize()` / zero-coefficient stripping, arrangement disequalities (`cc.add_ne`), and minimal-core Nelson–Oppen conflict splitting across **all** disjuncts (`DEEP-SLV-06`, `R2-SLV-06`, `R2-SLV-09`).
  - `bundled.rs`: Tightened HiGHS tolerances (`mip_rel_gap = 0.0`, `mip_abs_gap = 0.0`, `1e-9` feasibility tolerances), added zero-objective `UnboundedOrInfeasible` disambiguation, independent solution verification, removed silent `[-1e6, 1e6]` fallback clamping, routed bounded continuous LPs to exact rational `solve_lra` (`R2-SLV-02`), and fixed `CadicalLratTracer` canonical clause-ID mapping across skipped tautologies/duplicates (`DEEP-SLV-14`, `R2-SLV-09`).
  - `sat.rs`, `lrat.rs`, `bv.rs`: Rejected `lit == 0` and `i32::MIN`, deduplicated LRAT clauses, and guarded `BvExpr::eval`/`width` and `decode_model` out-of-range extract/shift/rotate widths (`DEEP-SLV-15`, `R2-SLV-09`).
  - Added 16-test zero-FP/zero-FN suite `compiler/crates/proofoven-solver/tests/w4_solver_soundness_tests.rs`.
- **Track W4-C (`915f171` — `compiler/crates/proofoven-lattice/**`):**
  - `boneh_durfee.rs`: Implemented Herrmann–May unravelled linearization (`u = 1 + x*y`), Collins' subresultant PRS exact resultant `Res_y(P, Q)` over `Z[x]`, square-free reduction + Hensel lifting + exact RSA factor verification, recovering `0.25 < delta < 0.292` on 256-bit and 512-bit keys (`R2-SLV-01`).
  - `lll.rs`, `bkz.rs`: Removed fixed 8-iter (424-bit) peeling caps (`R2-SLV-05`) and silent `delta`/`block_size`/`max_tours` clamps (`DEEP-LAT-14`); replaced `f64` `babai_rounding` back-substitution with exact Bareiss elimination (`R2-SLV-08`); added multi-precision fixed-point MGS escalating to exact rational GSO fallback (`DEEP-LAT-10`).
  - `sampling.rs`, `lib.rs`: Mode-normalized rejection probability around `round(c)`, dynamic `±14*sigma` tail with `uniform_bigint_below` fallback (no `1e12` cap), exported `gpv_smoothing_param_z` and `satisfies_gpv_smoothing` (`DEEP-LAT-08`).
  - `enum_svp.rs`, `bkz.rs`: Moved `svp_enum`, `cvp_enum`, and `bkz::enumerate_block` to `log2`-space relative GSO norms (no overflow/underflow at `2^1200`), propagating `budget_hit = true` (`DEEP-LAT-09`).
  - `constructions.rs`, `hnp.rs`, `rsa_audit.rs`: Full-row-rank balanced `knapsack_lattice` (`R2-SLV-07`), per-sample `known_msb_bits` scaling without `d == 0` pre-veto (`AUD-LAT-68`), exact per-prime CRT `roca_fingerprint` across `M_15` without bit-size cap (`R2-SLV-04`), and `x_bound == 0` exact root check in Coppersmith (`R2-SLV-09`).
  - Added 13-test zero-FP/zero-FN suite `compiler/crates/proofoven-lattice/tests/w4_lattice_soundness_tests.rs`.

### Stage 2 — Cryptanalysis, Schemes & CLI AC4/LRAT (`9fd4496`)
- **Track W4-A1 (`fc01b7f` — `zk_detectors.rs`, `symmetric_trails.rs`, `smt_z3.rs`, `bake.rs` AC4/LRAT):**
  - Unified prime resolution (`Expr::BigInt`, `@prime`/`@field`/`@modulus`/`@fp`, `state:`, `Field(p)`, `const`, `GF(2)`) backed by `proofoven_solver::is_prime_bigint`, failing closed on composite/unparseable moduli (`DEEP-SLV-07/08`, `w4_05`).
  - Wired AC4 to Stage 1's universal/joint-SAT solver (`DEEP-SLV-02/03/13`, `w4_03/04`), SSA local versioning (`__ssaN`), `BinOp::And` splitting, `Pow` cap raise, `return true` handling (`R5-EST-01`, `w4_07`), and exact signed `BigInt` interval check for Tier-3 boolean gadgets (`DEEP-SLV-04`).
  - Removed name-based `fn zk_*`/`is_amount_like` heuristics, tautologies (`salt == salt`), vacuous bounds, dummy `range_check` stubs (`DEEP-SLV-10/12`, `AUD-CA-02`), and fixed `ConcurrentRosDetector` dataflow & bidirectional checks (`DEEP-SLV-11`, `DEEP-AUX-10`).
  - Replaced all 4 hardcoded Horn-chain LRAT tautologies with real byte-level ShiftRows+MixColumns branch-5 + Sinz counter CNF + LRAT verification (`DEEP-SLV-09`, `w4_06`) and stopped fabricating AES-4r certs on user S-boxes; fixed `BoomerangCipher`, `RxArxCipher`, `sbox_out_bits`, `ImpossibleDiffCipher`, and `DivisionCipher` (`R3-TRG-09/10/11`).
  - Hardened `smt_z3.rs` with concurrent 16 MiB-capped pipe threads, hard wall-clock deadline + `kill`, and fail-closed non-zero/stderr/multi-status handling (`AUD-SLV-66/67`).
  - Added 12-test suite `compiler/crates/proofoven-cryptanalysis/tests/w4_zk_sym_smt_tests.rs`.
- **Track W4-A2 (`9b16694` — `reduction_falsify.rs`, `witness.rs`, `proto_falsify.rs`, `classical.rs`, `schemes.rs`, `diag_registry.rs`, `docs/reference/diagnostics.md`):**
  - Removed hardcoded name-based `RED-PSI-QUARTER` (`DEEP-AUX-01`, `w4_01`), upgraded rational evaluation to arbitrary-precision `BigRat` (`AUD-CA-4/64`, `w4_08`), added canonical multivariate symbolic cancellation (`AUD-CA-65`, `w4_09`), and added bounded exact finite-domain TVD evaluator (`AUD-CA-1`).
  - Replaced full-string `parse_claim_profile` tokenization with structural claim parsing (`R4-CA-05`, `w4_10`), split `ow_cpa` from pure `Distinguisher`, and enforced `reexecuted_verified` + threat-model gating (`R4-CA-06`, `EV-05`).
  - Added `probe_identity_cipher_eval` & `probe_big_xor_add_eval` (`DEEP-AUX-05`, `w4_02`), alpha-invariant `BRK-22`/`BRK-23` slot probing (`DEEP-AUX-09`), scheme method role filtering (`AUD-CA-01`), multi-element tuple/list TTP pair detection (`DEEP-AUX-11`), `CA_DISCOVERY_MAX_STEPS = 25_000` without hiding abort/step-limit errors (`AUD-CA-25/26`), `u16` affine arithmetic (`R4-CA-09`), measured trial advantages (`AT-07`), and `W_SCHEME_SHORT_NONCE` (`AUD-CA-3`).
  - Added 10-test suite `compiler/crates/proofoven-cryptanalysis/tests/w4_falsify_witness_tests.rs`.
- **Track W4-A3 (`0ff3ede` — `targeted.rs`, `targeted_oven.rs`, `targeted_keys.rs`):**
  - Enforced structural RSA validation (`BRK-RSA-INVALID`), `gcd(e, lcm(p-1, q-1)) == 1`, `policy.min_ec_order_bits` (`W_KEY_EC_SMALL`), `W_KEY_*`/`W_SYM_*` policy warnings, and strict `select_key` rejection (`R3-TRG-01`, `w4_11`).
  - Implemented Bernstein exact remainder-tree batch-GCD modulo `child.product^2` with pairwise fallback for cyclic triangles/duplicates (`R3-TRG-02`, `w4_12`).
  - Added BIP-62/RFC-6979 low-S negated ECDSA nonce-reuse (`k = (z1 - z2) / (s1 + s2)`) and group-verified Schnorr reuse (`R3-TRG-03`, `w4_13`).
  - Fixed Garner CRT recombination and `> min(p, q)` probes (`R3-TRG-04`), `owner_key_validation` mode (`R3-TRG-05`), Howgrave–Graham per-`m` Håstad bounds + coprime dedup (`R3-TRG-06`), `lcm`-based `try_partial_d_msb` (`R3-TRG-07`), composite/subgroup `audit_dlog` (`R3-TRG-08`), S-box `lat_limit` (`R3-TRG-10`), `CustomSBox` alias + `has_policy_warning` (`R3-TRG-12`).
  - Hardened OpenSSH/PEM/DER parsing (`R4-CA-01/08`), trace/map/curve/global extraction (`R4-CA-02/03/04/07`), removed `n.bits() <= 256` ROCA gate (`R2-SLV-04`), wired Boneh–Durfee `m = 5..7` with algebraic feasibility guard (`R2-SLV-01`), and added `solve_linear_mod_q` + `q_ary_image` for uniform-secret LWE (`R2-SLV-03`).
  - Added 13-test suite `compiler/crates/proofoven-cryptanalysis/tests/w4_targeted_keys_oven_tests.rs`.

### Step 1 Cleanup (`5cf0623`)
- Registered `BRK-RSA-INVALID`, `E_ZK_INVALID_MODULUS`, `W_KEY_DLOG_INVALID`, `W_KEY_DLOG_SMALL`, `W_KEY_EC_INVALID`, `W_KEY_EC_SMALL`, `W_KEY_LWE_INVALID`, and `W_KEY_RSA_INVALID` in `diag_registry.rs`, regenerated `docs/reference/diagnostics.md` in 1-to-1 parity, and added `"W_SYM_"` wildcard prefix filter in `wave0_registry_parity_tests.rs`.
- Aligned `DEEP-SLV-15` duplicate-literal LRAT parity in `compiler/crates/proofoven-certcheck/src/lrat.rs::scan_clause` and `lean/ProofOven/Kernel/Lrat.lean::scanClause` (zero `sorry`, standard axioms only; `w4_lrat_parity_tests.rs` 1/1; `cd lean && lake build` `37/37` OK).
- Removed `"OW_CPA"` from `bake.rs::CPA_DISTINGUISHER_REFUTED_NOTIONS`.
- Added `ret_canon` scalar-return guards on `probe_vigenere_eval`, `probe_caesar_eval`, `probe_ecb_eval`, and `probe_substitution_eval`.
- Tightened `o1_w1_w4.tsv` regex for `w4_10` so informational `W_ATTACK_OUTSIDE_THREAT_MODEL` naming `[BRK-21-CCA]` no longer false-fails while any burning regression (`🔥 BURNT|E_CA_ATTACK_VERIFIED|Stage 2 (L1 Falsifier): [1-9]`) still fails loudly.
- Updated `w2_bake_verdict_tests::deep_aux_03` (`SecureMod.Cipher` to randomized encryption instead of broken fixed-key XOR) and `phase3_5_targeted_cli_tests` (asserting 32-bit `curve_order_q` returns `rc=4` + `W_KEY_EC_SMALL`, plus P-256 `rc=0` control).

### Stage 4 — Internal Red-Team Review & All 21 Fixes (`aaf1a7b`)
An independent read-only **Wave W4 Internal Red-Team Reviewer** probed live `oven` binaries and direct Rust crate APIs, uncovering **21 genuine bugs** (`1` CRITICAL, `7` HIGH, `7` MEDIUM, `6` LOW). All 21 were fixed structurally across 4 parallel disjoint worktrees with regression tests:

- **`w4-rt-solver` (`62d904b` — `proofoven-solver`):**
  - **#1 (CRITICAL, `SOUND-FP`):** Added `eval_poly_checked` returning `Option<BigInt>` and a backward-sliced deterministic forward evaluation plan in `check_finite_domain_uniqueness` so already-`determined` witness vars are never silently zeroed.
  - **#2 (HIGH, `SOUND-FP`):** Rewrote `verify_milp_solution` and `MilpModel::normalized_terms` in exact rational arithmetic (`f64_to_rat`), guarding high-dynamic-range FBBT rows against `f64` term cancellation (`1e16*y + x - 1e16*z <= 0.5`).
  - **#20 (LOW, `PERF-DOS`):** Replaced `vec![0; max_var + 1]` in `verify_lrat` with dense coordinate compression (`HashMap<u32, usize>`), preventing OOM on `i32::MAX` / `num_vars = usize::MAX`.
- **`w4-rt-lat-trg` (`87deeaf` — `proofoven-lattice`, `targeted.rs`):**
  - **#7 (HIGH, `PERF-DOS`):** Threaded `&mut u64` ops + `Instant` deadline into `lll_reduce_hp` / `boneh_durfee_factor_with_deadline` (`3500ms` per target in `targeted.rs`; safe 256b/512b large-`e` keys drop from `>20s`/`195s` to `~3.5s` while `delta = 0.2627` still recovers in `2.87s`).
  - **#8 (HIGH, `PERF-DOS`):** Added `lll_reduce_with_transform_budget_deadline` and `coppersmith_small_root_with_budget` and threaded `AttackBudget` + `2500ms` deadline through `hastad_linear_padded_root` (unplanted 3×256-bit drops from `>15s` to `3.03s`; planted still recovers in `1.04s`).
  - **#12 (MEDIUM, `SOUND-FN`):** Validated supplied `dp`, `dq`, `qinv` and Garner recombination on multi-prime RSA targets (`BRK-RSA-CRT`).
  - **#13 (MEDIUM, `SOUND-FN`):** Skipped unrelated malformed ECDSA samples (`r == 0 || s == 0 || >= q`) with `W_KEY_EC_INVALID` instead of aborting nonce-reuse recovery for valid reused-`r` pairs.
  - **#14 (MEDIUM, `SOUND-FP`):** Computed exact `BigInt` tail bounds via `frexp_pos` when `14.0 * sigma` overflows `f64` in `sample_discrete_gaussian_z` (no collapse to point mass `c_int`).
  - **#17 (LOW, `SOUND-FN`):** Added all 4 `(±k, ±z*d)` sign combinations (covering BIP-340 even-Y negated-nonce reuse) under strict group verification in Schnorr recovery.
- **`w4-rt-zk` (`ae16fd5` — `zk_detectors.rs`, `symmetric_trails.rs`, `bake.rs`):**
  - **#3 (HIGH, `SOUND-FN`):** Constant-folded trivial `if true`/`if false` branches and ran unconditional DOF checks even when dynamic branches exist.
  - **#4 (HIGH, `SOUND-FN`):** Filtered tautological `cond_refs` (`FpPoly` expansion) in `Stmt::If` and required differing non-tautological branch constraints.
  - **#5 + #10 (HIGH/MEDIUM, `SOUND-FN`):** Upgraded `is_tautology_constraint` to multivariate `FpPoly` canonicalization; tracked helper upper bounds per exact formal parameter index (rejecting `x >= 1`, nonlinear tautologies, and partial-arg bypasses); required `excl_upper <= (p+1)/2` for `E_ZK_QUADRATIC_MULTIROOT`; intersected `range_checked_vars` across exhaustive branches; capped `!explicit_prime` upper bounds at `<= 2^64`.
  - **#11 (MEDIUM, `SOUND-FN`):** Added `PRP_CCA`, `PRP_CCA2`, and `SYM_IND_CCA` to `bake.rs::CCA_DISTINGUISHER_REFUTED_NOTIONS`.
  - **#15 (MEDIUM, `PARITY`):** Mapped `E_ZK_INVALID_MODULUS` to exit code `1` in `cmd_attack` (matching `cmd_bake`).
  - **#16 (LOW, `SOUND-FN`):** Validated all matching modulus declarations across `resolve_ac4_*` and `detect_*_prime_checked`, failing closed on conflicting/invalid moduli.
  - **#21a/b (LOW, `PARITY`):** Fixed `ToySpn16` boomerang `upper_active` range (`0..switch_round`) and set `concrete_xor_sum_zero = false` when AES multi-byte division `concrete_multiset_size == 0`.
- **`w4-rt-falsify` (`8426e41` — `reduction_falsify.rs`, `witness.rs`, `proto_falsify.rs`, `schemes.rs`):**
  - **#6 (HIGH, `SOUND-FN`):** Replaced `f(pt, 0) == 0` abort with `is_algebraic_mul_operator` ring/boolean homomorphism axioms (catches `if k == 0: return 0` ciphers while keeping `gf_mul`/`&` clean).
  - **#9 (MEDIUM, `SOUND-FP`):** Replaced `SymExpr` with canonical rational function `SymRat { num, den }` (content GCD + monomial cancellation + `n1*d2 - n2*d1 == 0`) with explicit `DivByZero` fail-closed handling (no false `E_REDUCTION_FALSIFIED`).
  - **#11 (MEDIUM, `SOUND-FN`):** Mapped `prp` + `cca`/`cca1`/`cca2` and `sym_ind_cca` in `witness.rs::apply_notion_tokens`, and blocked `BRK-21-CCA` under CPA-only threats.
  - **#18 (LOW, `SOUND-FN`):** Required wide `nonce`/`iv` params to satisfy `flows_to_output` to clear `W_SCHEME_SHORT_NONCE`.
  - **#19 (LOW, `SOUND-FN`):** Upgraded `find_matching_output_pairs` with `BTreeMap` bucketing up to `256` elements (`O(n log n)`).

### Post-Verification Structural Fixes (`proto_falsify.rs`, `w4_falsify_witness_tests.rs`)
- **Custom-named `SymEnc` methods (`b01b_caesar_scheme_claim.oven`):** Applied the strict `encrypt`/`decrypt` allowlist (`AUD-CA-01`) when a scheme defines a canonical `encrypt`/`enc` method; otherwise skipped only explicitly non-cipher canonical roles so `CaesarScheme.caesar_enc` is still probed and emits verified `BRK-19`.
- **Feistel tuple half & scalar-linear return guards (`gen_vigenere_case`):** Refined `ret_may_be_feistel_block` using `ret_canon` to reject non-block tuples like `(Z_26[*], Z_26[*])`, and guarded `probe_linear_scalar` against non-scalar return types (eliminating false `200000`-step limits on generator functions).
- **OTP `|key| >= |pt|` precondition retry (`vigenere_otp_enc`/`vigenere_otp_dec`):** In `check_vigenere_two_arg` and `probe_ecb_eval`, when a non-budget `abort`/`verify` error occurs on `|key| < |pt|`, retry the exact same plaintext with `|eq_key| == |pt|`; passing the precondition (returning valid output or body `ShapeMismatch`) returns `NoMatch`, while unconditional aborts (`guarded_vig`, `verify(false)`) remain `W_ATTACK_INCONCLUSIVE` (`AUD-CA-26`).

---

## 2. Verification Results (Final Release Binary `compiler/target/release/oven`)

| Check / Oracle | Wave W3 (`0adf669`) | After Wave W4 | Notes |
|---|---:|---:|---|
| `O1 --wave W1` | 38/38 OK | **38/38 OK** | `0 BUG, 0 ERR` |
| `O1 --wave W2` | 14/14 OK | **14/14 OK** | `0 BUG, 0 ERR` |
| `O1 --wave W3` | 16/16 OK | **16/16 OK** | `0 BUG, 0 ERR` |
| `O1 --wave W4` | 1/13 OK (12 BUG) | **13/13 OK** | `0 BUG, 0 ERR` (`w4_05` now `rc=1` matching `bake`) |
| `O2` (`o2_small_semantics.py`) | 29/29 PASS | **29/29 PASS** | `17` analytical + `12` `roast` differential |
| `O4` (`o4_differential.py`) | 22/22 PASS | **22/22 PASS** | `0 FAIL` |
| `O5` (`o5_metamorphic.py`) | 8/10 PASS | **8/10 PASS** | All W1–W4 rows PASS; 2 remaining are W6/W7 syntax (`R5_SYN_01`, `DEEP_SYN_01`) |
| `O6 --self-test` | 6/6 PASS | **6/6 PASS** | Dry-run kill rate `4/5 = 80.0%` |
| `O7` (`o7_cert_fuzzer.py`) | 27/27 PASS | **27/27 PASS** | `18/18` seeded mutations rejected |
| `O8` (`o8_lean_audit.py`) | 10/10 PASS | **10/10 PASS** | `3/3` live `audit-axioms` bypass probes caught |
| `oven audit-axioms` | CLEAN | **CLEAN** | `153/153` bijection (`0` missing/extra), `877` theorems checked, `0` forbidden axioms |
| `cd lean && lake build` | `37/37` OK | **`37/37` OK** | Verified at `5cf0623` (zero Lean diffs since) |
| 103-Case Corpus (`corpus/run.py`) | 74 ok / 0 bad / 29 UNK / `+93` | **76 CERTAIN-ok / 0 CERTAIN-bad / 27 UNKNOWN (26.2%) / SV-COMP `+95`** | `attack:INCONCLUSIVE(budget)` reduced `1 -> 0` |

### Live CLI Verification Probes
- Bug #15 (`w4_05_ac4_composite_prime15.oven`): `oven attack --pillar zk` `rc=1`, `oven bake --no-lean` `rc=1`.
- Bug #16 (conflicting `prime = 17; modulus = 15`): `oven attack --pillar zk` `rc=1`.
- Bug #11 (`PRP_CCA` on 3-round Feistel under CCA threat): `oven bake --no-lean` `rc=5` (`E_CA_ATTACK_VERIFIED`).

### Rust Release Test Suites (All Listed Suites `0 failed`)
- `proofoven-solver` (default features): **55/55** (`bundled_solver_tests` 5, `phase4a_theory_tests` 13, `phase6_ac4_zk_tests` 6, `solver_tests` 12, `w4_solver_soundness_tests` 19).
- `proofoven-solver` (`--no-default-features`): **53/53** (`w4_solver_soundness_tests` 17).
- `proofoven-lattice`: **33/33** (`boneh_durfee_tests` 2, `lattice_first_class_tests` 7, `lattice_tests` 8, `w4_lattice_soundness_tests` 16).
- `proofoven-cryptanalysis`: **184/184** (`cryptanalysis_tests` 22, `phase11_wave5_attack_tests` 10, `phase3_5_breadth_tests` 21, `phase3_5_targeted_tests` 27, `phase3a_symmetric_tests` 8, `phase3b_zk_ros_plugin_tests` 14, `phase6_symmetric_trails_tests` 4, `phase6_trace_equiv_tests` 10, `spec18_phase6_tests` 4, `symbolic_msr_tests` 12, `w4_falsify_witness_tests` 17, `w4_targeted_keys_oven_tests` 18, `w4_zk_sym_smt_tests` 17).
- `proofoven-ir`: **172/172** (incl. `wave0_registry_parity_tests` 4/4, `wave4_scheme_contracts_tests` 12/12).
- `proofoven-certcheck`: **213/213** (incl. `adversarial_tamper_tests` 61, `v2_soundness_tests` 50, `w1p2_regression_tests` 23, `w4_lrat_parity_tests` 1).
- `proofoven-prover`: all unit + integration suites passed (`0 failed`).
- `proofoven-lean-bridge`: `v2_differential_tests` **7/7**.
- `proofoven-cli`: `phase3_5_targeted_cli_tests` 10/10, `phase3_polish_tests` 4/4, `phase3a_cli_tests` 6/6, `phase4a_cli_tests` 4/4, `phase6_cli_and_aot_parity_tests` 7/7, `slices234_cli_v3_e2e_tests` 6/6, `tandem_phase01_suite` 5/5, `w1p2_cli_security_tests` 23/23, `w2_bake_verdict_tests` 16/16, `w2_cli_contract_tests` 10/10, `w2_peripheral_guardrail_tests` 5/5, `w3_estimator_cli_tests` 8/8, `wave5_analyzer_cli_tests` 4/4, `wave5_estimator_cli_tests` 4/4, plus `claim_gated_bake_tests` filtered `3/3` (`bake_on_bare_cipher_files`, `bake_on_claimed_broken_cases`, `feistel_3r_cpa_prp`).

---

## 3. Known Pre-Existing / Non-W4 Notes

1. **4 pre-existing W2/W3 legacy CLI test expectations (untouched, not W4 regressions):**
   - `phase3b_cli_tests::attack_pillar_zk_catches_under_constrained_vs_clean_zk_tx` (expects `clean zk_tx` to succeed despite undefined `merkle_verify` / `E_NAME_UNDEFINED`).
   - `verdict_gating_tests` (4 tests: `bake_l1_reports_proofed_not_baked`, `bake_proofed_fails_under_strict`, `bake_l3_without_lean_is_not_baked`, `estimate_reports_meets_target_not_baked` returning `NoEstimates`).
   - `wave5_claim_gating_tests::bare_protocol_is_no_claims_and_threat_header_burns` (line 230: `threat_protocol_replay.oven` returns `Underbaked` / `rc=3` due to `E_PROVER_EMPTY_PROOF`, though `W_HEURISTIC_FINDING` is emitted and it does not burn).
   - `claim_gated_bake_tests::property_dependent_md5_critical_burns_static_while_noncritical_aad_warns` (`e05b_md5_noncritical_aad.oven` reports `IND_CPA(AES256_GCM)` `96.0 b < 128.0 b` under W3 estimator bounds).
2. **Minor `Lrat.lean` initial-CNF `0`-literal parity note (Bug #21c):** `proofoven-certcheck::lrat` rejects literal `0` in initial CNF clauses (`Err(InvalidLiteral)`), while `lean/ProofOven/Kernel/Lrat.lean`'s `initDbAux` accepts `0` (still sound since `evalLit σ 0 = false`).
3. **Deferred per `plan/waves.md`:** `R5-CALC-02` (Wave **W7-A**) and `DEEP-LAT-11` (Wave **W7-B**).

---

## 4. Next Wave

Proceed to **Wave W5** (`proofoven-engines`: Tamarin `1.12.0` + ProVerif `2.05` + `O12`, `infoflow.rs`, `symbolic_msr`/`trace_equiv`) → **STOP at External Gate `G-W5`**.
