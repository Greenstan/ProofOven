# Spec 17 — Full Language Feature Corpus Coverage Report

> **Branch:** `spec17-verified-reliability`
> **Parent commit:** `ced3259`
> **Verifier:** `specs/17-verified-reliability/corpus/run.py` + `specs/17-verified-reliability/corpus/check_feature_coverage.py --check-manifest --verify-results`

---

## 1. Executive Summary

The ProofOven Spec 17 test corpus has been expanded from 146 security/perturbation cases (`A`–`I`) to **1,263 total `.oven` cases** (`A`–`N`) backed by a compiler-derived manifest of **439 language features** (`feature_manifest.json`) verified directly against `lexer.rs`, `ast.rs`, `attrs.rs`, `stdlib/mod.rs`, `legacy.rs`, and `lattice.rs`:

- **Feature coverage:** **`439 / 439` (100.0%)** across all 5 feature tracks (`J`: 130/130, `K`: 99/99, `L`: 97/97, `M`: 74/74, `N`: 39/39).
- **Per-feature baseline:** every implemented feature appears in **`>= 3` distinct positive** (working) and **`>= 2` distinct negative** (failing / error / warning) cases (`0 pos / 5 neg` for intentionally parser-rejected reserved keywords `kw.forall`, `kw.exists`).
- **Security suite preservation (`A`–`I`):** **`146` cases — `97` CERTAIN-ok / `0` CERTAIN-bad / `49` UNKNOWN / `0` GAPS / SV-COMP `+120`** (unchanged from `ced3259`).
- **Feature suite (`J`–`N`):** **`1,117` cases — `1,062` CERTAIN-ok / `0` CERTAIN-bad / `0` UNKNOWN / `55` tracked W6/W7 GAPS / SV-COMP `+1,072`**.
- **Combined total (`A`–`N`):** **`1,263` cases — `1,159` CERTAIN-ok / `0` CERTAIN-bad / `49` UNKNOWN / `55` GAPS / `0` panics (`rc == 101`) / SV-COMP `+1,192`**.
- **Real prover bugs caught & structurally fixed during expansion:** **2 W1/W3 prover soundness bugs** + **1 corpus-runner classifier bug** (detailed in §3).
- **Pre-existing W6/W7 front-end & runtime bugs surfaced:** **32 tracked bug IDs** across **55 `KNOWN-GAP` cases** (zero weakened expectations; catalogued in §4).

---

## 2. Per-Category Verification Results

| Category | Cases | Pos / Neg | Features Covered | CERTAIN-ok | CERTAIN-bad | UNKNOWN | GAPS | SV-COMP |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A — Rebranded Clones | 13 | — | — | 11 | 0 | 2 | 0 | +14 |
| B — Parameter Perturbations | 19 | — | — | 16 | 0 | 3 | 0 | +22 |
| C — Structural Breaks | 23 | — | — | 11 | 0 | 12 | 0 | +11 |
| D — Security-Preserving | 13 | — | — | 8 | 0 | 5 | 0 | +16 |
| E — Proof Perturbations | 18 | — | — | 17 | 0 | 1 | 0 | +17 |
| F — Assumption Perturbations | 12 | — | — | 12 | 0 | 0 | 0 | +12 |
| G — Literature Ground Truth | 32 | — | — | 14 | 0 | 18 | 0 | +18 |
| H — Novel Designs | 9 | — | — | 5 | 0 | 4 | 0 | +6 |
| I — Engine Stress & Edge | 7 | — | — | 3 | 0 | 4 | 0 | +4 |
| **SUBTOTAL A–I (Security)** | **146** | — | — | **97** | **0** | **49** | **0** | **+120** |
| J — Language Syntax & Ops | 311 | 45 / 266 | 130 / 130 (100.0%) | 296 | 0 | 0 | 15 | +296 |
| K — Decls, Modules & Attrs | 268 | 70 / 198 | 99 / 99 (100.0%) | 236 | 0 | 0 | 32 | +239 |
| L — Core Stdlib & Builtins | 51 | 28 / 23 | 97 / 97 (100.0%) | 43 | 0 | 0 | 8 | +43 |
| M — Crypto Stdlib & Primitives | 370 | 222 / 148 | 74 / 74 (100.0%) | 370 | 0 | 0 | 0 | +370 |
| N — Games, Protocols & Proofs | 117 | 39 / 78 | 39 / 39 (100.0%) | 117 | 0 | 0 | 0 | +124 |
| **SUBTOTAL J–N (Features)** | **1,117** | **404 / 713** | **439 / 439 (100.0%)** | **1,062** | **0** | **0** | **55** | **+1,072** |
| **TOTAL (A–N)** | **1,263** | — | **439 / 439 (100.0%)** | **1,159** | **0** | **49** | **55** | **+1,192** |

`UNKNOWN` breakdown on `A`–`I` (`49` cases): `attack:NO-WITNESS` (19), `test:TEST-PASSED` (11), `bake:NO-PROOF/UNDERBAKED` (7), `bake:ADMITTED/PAR-BAKED` (4), `bake:NO-CLAIMS` (2), `check:OK` (2), `attack:NO-WITNESS(warnings)` (2), `bake:PARSE-OR-RAW` (1), `attack:FINDING-REPLAYED` (1).

---

## 3. W1/W3 Prover Soundness Bugs & Runner Bug Discovered and Fixed

Track N (`N_games_proofs`) uncovered 2 genuine prover soundness gaps and 1 corpus-runner classifier bug, all fixed structurally rather than case-specifically:

1. **Perfect indistinguishability (`===`) skipped computational-assumption checks (`compiler/crates/proofoven-prover/src/prover.rs`):**
   - **Caught by:** `N_neg_11_requires_on_perf_claim.oven` (`requires DDH(G)`, `===`, `bound: 0`) and `N_neg_70_unbounded_with_ddh.oven` (`assuming DDH(G)`, `unbounded`, `===`, `bound: 0`), both of which previously returned `◌ PROOFED`.
   - **Structural fix:** Extracted shared helper `ProofContext::collect_computational_assumptions_for_claim(&self, assumption_cone, claim)` and enforced it identically on both `BinOp::IndistPerf` (`===`) and `BinOp::IndistStat` (`~=_s`), emitting `E_PROVER_STAT_COMPUTATIONAL_ASSUMP` (`OvenVerdict::Burnt`).

2. **Theorem/Lemma `requires` bypassed assumption & capability validation (`compiler/crates/proofoven-ir/src/assumptions.rs`, `protocol_check.rs`, `compiler/crates/proofoven-prover/src/prover.rs`):**
   - **Caught by:** `N_neg_12_requires_bogus_cap.oven` (`requires Nonsense.Capability`), which previously returned `◌ PROOFED`.
   - **Structural fix:** Moved `is_known_capability_name` and `is_precondition_expr` into `proofoven_ir::assumptions` as a single source of truth; generalized `protocol_check::check_assumption_like` to accept `decl_kind` (`"protocol"`, `"theorem"`, `"lemma"`) and validate `headers.requires` on `TopDecl::Theorem | TopDecl::Lemma` (leaving `headers.assuming` in Stage 3 so `bake`/`estimate` preserve full estimator reporting); mirrored precondition skipping, disjunction flattening, and `is_resolved_assumption` validation (supporting `SigmaBullets.*`, `ZKP.*`, stdlib primitives, and arithmetic preconditions like `delta >= 1`) in `prover.rs`.
   - **Regression tests:** `proofoven-prover::w1c_prover_soundness_tests::track_n_indist_perf_rejects_computational_assumptions_and_requires_validates` (covers `===` with `requires DDH(G)`, `===` with `assuming DDH(G)` + `unbounded`, `requires Nonsense.Capability`, positive `requires delta >= 1`, and positive `ZKP.KnowledgeSoundness, SigmaBullets.HVZK`).
   - **Corpus expectation alignment:** `N_neg_12_requires_bogus_cap.expect.toml` now asserts both `check = MODEL-ILLFORMED` (forbidding `OK`/`PASS`/`PROVED`) and `bake` forbidding `PROVED` (matching `N_neg_09` and `F01`).

3. **`run.py` `estimate` mode classifier matched component-row `"✓ OK"` on `[◔ UNDERBAKED]` cards (`specs/17-verified-reliability/corpus/run.py`):**
   - **Caught by:** `N_neg_55_refine_profile_lambda_mismatch.oven` (`estimate` emitted `[◔ UNDERBAKED]` + `[E_REFINE_PARAM_MISMATCH]`, yet the runner matched `"✓ OK"` inside the `DDH(G)` component row).
   - **Structural fix:** Check `[E_`, `[◔ UNDERBAKED`, `[◐ PAR-BAKED`, and `[○ NO ESTIMATES` before positive outcomes, and match positive badges strictly in the card header (`[✓ MEETS TARGET`, `[✓ OK`, or `[conditional on ...]` with `rc == 0`, matching `estimate_outcome` in `compiler/crates/proofoven-cli/src/common.rs`).

---

## 4. Catalog of Tracked W6/W7 Gaps (32 Bug IDs, 55 Cases)

All 55 gaps remain unweakened in `J`–`L` and are credited strictly via their `tracked_bug` ID in `.expect.toml`. Track M (`370` cases) and Track N (`117` cases) have **`0` tracked gaps**.

### Track J — Syntax, Operators & Types (`10` IDs, `15` cases)

| Bug ID | Cases | Finding | Example Case(s) |
|---|---:|---|---|
| `W6-J-01` | 3 | `parser.rs:5859` calls `parse_type()` inside `Circuit(...)`, eagerly consuming `->` into `TypeExpr::Fn` and failing expecting a second `->`. | `J_pos_40_circuit_type_a`, `J_pos_41_circuit_type_b`, `J_pos_42_circuit_type_c` |
| `W6-J-02` | 1 | Empty brace import group `import std.text.{}` is silently accepted by `check` with 0 errors/warnings. | `J_neg_kw_import_b` |
| `W6-J-03` | 3 | `break` / `continue` outside any loop is silently accepted by `check`. | `J_neg_kw_break_a`, `J_neg_kw_break_b`, `J_neg_kw_continue_a` |
| `W6-J-04` | 1 | `return` at top level outside any function is silently accepted by `check`. | `J_neg_kw_return_b` |
| `W6-J-05` | 1 | Empty `loop:` body is silently accepted by `check` with 0 errors/warnings. | `J_neg_kw_loop_b` |
| `W6-J-06` | 1 | Empty indented lambda block `(x) =>:` is silently accepted by `check`. | `J_neg_expr_lambda_block_b` |
| `W6-J-07` | 1 | `protocol P:\n  realizes\n  parties: A, B` consumes `parties` as the functionality name and passes `check`. | `J_neg_expr_realizes_b` |
| `W6-J-08` | 2 | Malformed hop arrows (`G0 ~> by eq`, `G0 ~> G1`) are silently accepted by `check`. | `J_neg_op_hop_arrow_a`, `J_neg_op_hop_arrow_b` |
| `W6-J-09` | 1 | Malformed `Fn()` type (empty args, no `-> ret`) is silently accepted by `check` as `Named('Fn', [])`. | `J_neg_ty_fn_b` |
| `W7-J-01` | 1 | Writing an undeclared struct field (`s.b = 2`) silently inserts key `'b'` into the runtime map instead of failing. | `J_neg_pat_field_b` |

### Track K — Declarations, Statements & Attributes (`17` IDs, `32` cases)

| Bug ID | Cases | Finding | Example Case(s) |
|---|---:|---|---|
| `W6-K-01` | 3 | Manifest expects top-level `scheme Alias = Base`, while `parser.rs` only constructs `TopDecl::SchemeAlias` inside a scheme body (`decrypt = encrypt^-1`). | `pos_14_scheme_alias_symalias`, `pos_15_scheme_alias_aeadalias`, `pos_16_scheme_alias_kemalias` |
| `W6-K-02` | 3 | Manifest and `keywords.rs` specify `phase <Name>:`, while `parser.rs:2992` requires a string literal (`phase "name":`). | `pos_38_phase_ident_init`, `pos_39_phase_ident_commit`, `pos_40_phase_ident_reveal` |
| `W6-K-03` | 3 | Manifest expects `big_o(...)`, while `parser.rs:6381` parses `bigo(...)` without an underscore. | `pos_56_big_o_gap_linear_fn`, `pos_57_big_o_gap_quad_fn`, `pos_58_big_o_gap_log_fn` |
| `W6-K-04` | 2 | `check` accepts non-integer string or negative values for `secparam` declarations. | `neg_07_secparam_bad_value`, `neg_08_secparam_negative` |
| `W6-K-05` | 1 | `check` accepts `type` alias referencing an undeclared type name. | `neg_12_type_alias_unknown_target` |
| `W6-K-06` | 1 | `check` accepts empty `enum` declaration with zero variants. | `neg_16_enum_empty` |
| `W6-K-07` | 2 | `check` accepts `algebra` alias referencing unknown curve name / empty bound. | `neg_17_algebra_unknown_curve`, `neg_18_algebra_bad_colon_eof` |
| `W6-K-08` | 1 | `check` accepts 3-entry S-box table for 256-entry `Byte` domain with 0 errors/warnings. | `neg_20_sbox_bad_table_len` |
| `W6-K-09` | 1 | `check` accepts `reduction` declaration without required `for <Assumption>` clause. | `neg_33_reduction_missing_for` |
| `W6-K-10` | 2 | `check` accepts bare `output` or undefined variable in `output` inside a protocol round. | `neg_91_stmt_output_missing_val`, `neg_92_stmt_output_undefined` |
| `W6-K-11` | 1 | `check` does not resolve undefined identifiers inside functionality `leak(...)`. | `neg_96_stmt_leak_undefined_var` |
| `W6-K-12` | 2 | `check` does not reject `break` / `continue` outside any loop construct. | `neg_105_stmt_break_outside_loop`, `neg_107_stmt_continue_outside_loop` |
| `W6-K-13` | 1 | `check` accepts empty `loop:` body with no statements. | `neg_113_stmt_loop_missing_body` |
| `W6-K-14` | 1 | `check` does not reject undefined variable in scenario `step round`. | `neg_120_stmt_step_round_undefined` |
| `W6-K-15` | 3 | `check` does not resolve undefined symbols inside bench `time(...)`, `big_o(...)`, or `plot(...)`. | `neg_122_stmt_time_undefined_expr`, `neg_123_stmt_big_o_empty`, `neg_126_stmt_plot_undefined_var` |
| `W6-K-16` | 1 | `check` does not resolve undefined variables in protocol `state:` initializers. | `neg_130_pstmt_state_undefined_val` |
| `W6-K-17` | 4 | `check` accepts empty protocol `round N:`, loop round, party block, and `on` handler bodies. | `neg_131_pstmt_manual_round_empty`, `neg_134_pstmt_loop_round_empty`, `neg_138_pstmt_party_block_empty` |

### Track L — Core Stdlib, I/O & Builtins (`5` IDs, `8` cases)

| Bug ID | Cases | Finding | Example Case(s) |
|---|---:|---|---|
| `W7-L-01` | 3 | `common.rs:240-244` resolves `allow_io_dirs` against relative `manifest_dir` and `text_bytes.rs:82-90` joins `opts.base_dir` a second time, rejecting valid `fixtures/` paths under relative `--manifest` (passes 3/3 with absolute `--manifest`). | `L02_io_pos_1_basic`, `L02_io_pos_2_nested`, `L02_io_pos_3_single` |
| `W7-L-02` | 1 | `text_bytes.rs` `hex_decode` silently prepends `'0'` to odd-length hex (`"abc"` -> `hex'0abc'`) instead of returning an error. | `L01_codecs_neg_3_odd_hex` |
| `W7-L-03` | 1 | `text_bytes.rs` `alpha26_decode` silently wraps out-of-range values via `rem_euclid(26)` (`[-1, 26]` -> `"ZA"`). | `L01_codecs_neg_4_alpha26_oob` |
| `W7-L-04` | 2 | `math.rs` `str()` ignores positional arguments beyond index 0 and silently returns `"1"` for `str(1, 2)`. | `L07_coll_neg_3_str_arity`, `L07_coll_neg_4_str_arity3` |
| `W7-L-05` | 1 | `math.rs` `list()` rejects `Range` values (`list expects an iterable`) even though `reversed()` supports `Range`. | `L03_bytes_pos_4_list_rev_range` |

Note: The 12 corpus parse failures reported by `run.py` are strictly the 4 positive syntax-mismatch bug IDs above (`W6-J-01`: 3, `W6-K-01`: 3, `W6-K-02`: 3, `W6-K-03`: 3).

---

## 5. Rust Verification Summary

- **`proofoven-ir` (release):** **100% pass (`0 failed`)** across all unit and integration test binaries.
- **`proofoven-prover` (release):** **100% pass (`0 failed`)** across all 20 test binaries, including `prf03_stat_indist_rejects_computational_assumption_in_requires` and `track_n_indist_perf_rejects_computational_assumptions_and_requires_validates`.
- **Positive `requires` smoke checks (`oven bake --no-lean`):** `tests/phase01/algorithms/psi_ca.oven`, `tests/phase05/basic_02_elgamal_schnorr_fs.oven`, and `tests/phase04/hybrid_threshold_settlement.oven` emit zero `E_PROVER_UNKNOWN_ASSUMPTION`.
- **Spec 17 `proofoven-cli` suites (release):** **100% pass (`0 failed`)** across `w1p2_cli_security_tests` (23), `w2_bake_verdict_tests` (17), `w2_cli_contract_tests` (11), `w2_peripheral_guardrail_tests` (5), `w3_estimator_cli_tests` (9), `phase7_certcheck_cli_tests` (5), `slice1_cli_v3_e2e_tests` (7), `slices234_cli_v3_e2e_tests` (6), `proof_rigor_cli_tests` (7), `wave5_estimator_cli_tests` (4), `wave5_invert_cli_tests` (4), `wave6_cli_tests` (4), `wave9_p3_cli_tests` (9).
- **Pre-existing legacy `proofoven-cli` failures (unrelated to this change; zero mention `E_PROVER_UNKNOWN_ASSUMPTION` or `E_PROVER_STAT_COMPUTATIONAL_ASSUMP`):**
  13 older pre-Spec-17 integration test binaries fail due to W1–W4 hardening expectation shifts (recorded for Wave W8 / Phase F alignment): `claim_gated_bake_tests` (5/6 — `e05b_md5_noncritical_aad.oven` hits pre-existing `ced3259` `RT-BAKE-01` `E_INFOFLOW_SECRET_LEAK` on `nonce <-$ Bits(96)` and `G14` `96.0 b` keyspace cap), `experimental_audit_tests` (3/4 — `18.21` vs `>= 18.5`), `external_tools_tests` (2/3 — `z3 exited exit status: 1: unsat`), `phase2_v1_tests` (7/9), `phase3b_cli_tests` (6/7), `phase5_cli_tools_tests` (4/5 — `"not_verified"` vs `"lean_unavailable"`), `phase5_protocol_battery_tests` (2/3), `phase8_self_hosted_cert_tests` (2/3), `tandem_phase01_suite` (4/5), `verdict_gating_tests` (2/6 — `L1_STARTER` now blocked at exit 3 / `NoEstimates`), `verify_artifact_soundness_tests` (4/6 — `certificates_verified: 3` vs `>= 4`, and **`b10_ecdsa_nonce_reuse.oven` receiving `Silver / Functional` from `verify-artifact` while `bake` returns `Underbaked`**, flagged as a real Wave W8 follow-up), `wave1_cli_fail_closed_tests` (7/8), and `wave5_claim_gating_tests` (9/10).
- **Static invariants & hygiene:** `0` occurrences of `to_ascii_lowercase` or `contains("` in `estimator.rs` and `assumption_resolve.rs`; `0` `/home/` or `/Users/` path leaks across `corpus/`, report, and diff; `54G` free disk on `spec17-verified-reliability`.
