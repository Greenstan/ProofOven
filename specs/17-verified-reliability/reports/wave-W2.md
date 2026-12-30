# Spec 17 — Wave W2 Completion Report (Unified Verdict Lattice, CLI Contracts & Peripheral CRITICAL Guardrails)

- **Branch:** `spec17-verified-reliability`
- **Base Commit:** `5e27ed1` (Gate `G-W1` closed and pushed)
- **Scope:** Wave W2 (`28` Core findings + `3` enrichments + `3` Peripheral `CRITICAL` guardrails `S17-A-05`, `R2-SEC-01`, `DEEP-AUX-06`) + `7` internal red-team fixes (`RT-EST-01/02`, `RT-WASM-01`, `RT-BAKE-01/02`, `RT-TEST-01/02`).
- **Status:** **COMPLETE** — Verified on final release binary `compiler/target/release/oven`.

---

## 1. Summary of Changes

Wave W2 implemented the unified fail-closed verdict lattice across every CLI and WASM entrypoint, tightened scheme correctness and negative probing, enforced JSON/SARIF `ok == (exit_code == 0)` invariants, and landed fail-closed guardrails for all three Peripheral `CRITICAL` findings. All fixes are general, structural root-cause changes with zero fixture-specific hacks.

### Track W2-A (`a4627f1`) — `bake`, `attack`, SARIF & Verdict Lattice
- **Files:** `compiler/crates/proofoven-cli/src/bake.rs`, `compiler/crates/proofoven-cli/src/sarif.rs`, `compiler/crates/proofoven-cli/tests/w2_bake_verdict_tests.rs`
- **`S17-A-01`**: Default Rust-only `bake` reports an honest `Trusted base:` line and never claims Lean 4 checked the proof when Lean 4 was not run.
- **`S17-A-06`**: `--no-certify` marks deferred V3 hops as unchecked and downgrades the verdict to `Underbaked` (`rc=3`).
- **`S17-A-07`**: `W_ATTACK_INCONCLUSIVE` never exits `0` or reports `○ NO CLAIMS`; it fails closed to `Underbaked` (`rc=3`).
- **`S17-A-09`**: Lean-rejected V3 certificates are marked conditional in Stage 5 and cannot produce `Baked`.
- **`R3-INV-01`**: Stage 1 `Severity::Error` diagnostics (e.g., nonce reuse) fold into the final `bake` verdict.
- **`R5-VRD-01` / `R5-VRD-04`**: Non-protocol broken primitives (`MD5`, `RC4`, `DES`, `SHA1`) and `--strict` security warnings fail closed instead of exiting `0`.
- **`R5-VRD-03`**: Inline `test` and `property` blocks execute during `bake`; failing inline tests fail `bake`.
- **`R2-UX-02`**: Zero-theorem `protocol` declarations carrying security headers (`threat`/`assuming`/`realizes`/`requires`) emit `E_PROVER_EMPTY_PROOF` and return `Underbaked` (`rc=3`).
- **`DEEP-SLV-05`**: `zk_tx` AC4 and ZK detectors run in `bake` (`Burnt` on UNSAT, `Underbaked` when unproved).
- **`R3-BRG-08` / `R3-BRG-10` / `AUD-CLI-1`**: Mixed V3+V1 sources run V1 `certcheck`, `--cert-v2` fails closed on unsupported patterns, and `--export-lean` exports all declared theorems.
- **`DEEP-AUX-03` / `DEEP-AUX-04` / `AUD-VERD-01`**: `IND_EAV`/`OT_IND` key-recovery refutation (e.g., Caesar) and strict module-qualified `scope_matches_ident`.
- **`R3-BRG-09` & `AUD-ROB-1`**: User plugins execute in `bake`, and manifest `falsify_budget_secs`/`max_steps` limits are enforced.
- **`R2-CMP-04` / `R5-VRD-07` / `AUD-CLI-2`**: Non-empty `attack` SARIF on failure, `--seed` propagation into Mode-B `attack`, and Stage 1 error checking in `attack`.

### Track W2-B (`55ad080`) — Scheme Negative Probes, `@correctness(delta)`, Diagnostics & Notions
- **Files:** `compiler/crates/proofoven-eval/src/runner.rs`, `compiler/crates/proofoven-ir/src/{attrs,diag,schemes}.rs`, `compiler/crates/proofoven-prover/src/notions_lib.rs`, `compiler/crates/proofoven-syntax/src/keywords.rs`
- **`R3-INV-02`**: `@correctness(delta)` strictly enforces `0 < delta < 1` (no clamping to `1.0`).
- **`R5-VRD-02`**: Negative/forgery/tampering/collision/key-independence probes across scheme kinds (`AEAD`, `MAC`, `Sig`, `SymEnc`, `BlockCipher`, `PKE`, `KEM`, `Hash`, `Commitment`).
- **`R2-UX-11`**: `DiagnosticEnvelope::warning` defaults to a non-baked verdict (`NoClaims`, updated in post-merge hardening).
- **`R2-UX-12`**: Added `INT_CTXT` notion and `SchemeKind::Commitment` (also registered `"Commitment"` in `SCHEME_KINDS` in `proofoven-syntax/src/keywords.rs`).

### Track W2-C (`5c4a377`) — CLI JSON/SARIF Contracts, `test`, `compile`, `estimate`, `kitchen` & Plugins
- **Files:** `compiler/crates/proofoven-cli/src/{roast,compile,estimate,kitchen}.rs`, `compiler/crates/proofoven-cryptanalysis/src/{lib,plugin_registry,proto_falsify}.rs`, `compiler/crates/proofoven-cli/tests/w2_cli_contract_tests.rs`
- **`R2-CMP-05`**: `estimate` JSON enforces `ok == (exit_code == 0)` and emits full SARIF on failure.
- **`R2-CMP-06`**: `compile` folds worst `Severity::Error` diagnostics into verdict and exit code (`ok == false` on errors).
- **`R5-VRD-05` / `AUD-TEST-1`**: `test` exits `2` on inconclusive outcomes and does not mask trailing failing assertions (e.g., `assert(1 == 2)`).
- **`AUD-CLI-2`**: `eval` performs Stage 1 checking before evaluation.
- **`DEEP-AUX-08`**: `run_l1_falsifier` never defaults to `Baked` when zero attacks are found.
- **`R2-CMP-03`**: `ProofOven.kitchen` uses `deny_unknown_fields`, rejects `target_bits = 0`, and honors `[project] level`.
- **`R3-BRG-09` / `R5-VRD-06`**: AST token `ForbidPatterns` covering `Test`/`Theorem`/`Impl`/`Const`, and plugin schema validation in `check`/`lint`/`compile`.

### Track W2-D (`1bf5c6b`) — Peripheral `CRITICAL` Fail-Closed Guardrails
- **Files:** `compiler/crates/proofoven-wasm/src/lib.rs`, `compiler/crates/proofoven-cli/src/cook.rs`, `compiler/crates/proofoven-cli/tests/w2_peripheral_guardrail_tests.rs`
- **`S17-A-05`**: WASM `bake_l2` and `bake_and_certify_rust` enforce Stage 1 + Stage 2 fail-closed gates before Stage 3 / certificate emission.
- **`R2-SEC-01`**: `cook` Lean codegen emits single-line `--` comments with `sanitize_lean_comment_line` / `escape_lean_string`, preventing `/- ... -/` comment and string breakouts from untrusted filenames/metadata.
- **`DEEP-AUX-06`**: `cook --certify` honestly distinguishes `○ UNVERIFIED RECEIPT` vs `◐ STRUCTURAL DIGEST VERIFIED` with explicit non-equivalence scope.

### Post-Merge Hardening & Internal Red-Team Fixes (Uncommitted until W2 closure commit)
Internal red-team review confirmed 15 defences held and surfaced **7** structural findings, all fixed with regression tests:
- **`RT-EST-01` (CRIT) & `RT-EST-02` (MED)** (`estimate.rs`, `diag_registry.rs`, `docs/reference/diagnostics.md`): Fold ALL `Severity::Error` diagnostics plus `prover_report.verdict`; emit `"NoEstimates"` (`○ NO ESTIMATES`) when `estimates.is_empty()`; register `W_ESTIMATE_CONDITIONAL` with 1-to-1 registry/docs parity.
- **`RT-WASM-01` (HIGH)** (`proofoven-wasm/src/lib.rs`): `attack`, `estimate`, `cook_latex`, and `trace_equiv` check `fold_error_diagnostics` (`ok: !has_s1_err`); `attack` also returns `ok: false` on `W_ATTACK_INCONCLUSIVE` / `Raw` / `Burnt` / `BurntWeak` for full parity with CLI `oven attack --format json`. `run_wasm_stage1_stage2_gate` blocks Stage 3 only on hard Stage 2 failures (`Raw`/`Burnt`/`BurntWeak`/errors/`W_ATTACK_INCONCLUSIVE`), not neutral `Underbaked`/`NoClaims`.
- **`RT-BAKE-01` (HIGH)** (`bake.rs`): Uncertified `E_INFOFLOW_SECRET_LEAK` (protocols not covered by an accepted `V3AnyCert::Simulation`) downgrades `final_verdict` to `Underbaked` (`rc=3`) even in default mode.
- **`RT-BAKE-02` (MED)** (`bake.rs`): Forward `opts.seed` to `execute_scheme_auto_properties`.
- **`RT-TEST-01` (MED) & `RT-TEST-02` (MED)** (`roast.rs`): Recurse into `Stmt::If` in `eval_block_checking_failures_after_inconclusive`; under `--format json`, parse directly so stdout is always a single JSON document.
- **Warning badge & Case A Stage 2 gating** (`render.rs`, `diag.rs`, `bake.rs`): Omit `· <verdict>` on `Severity::Warning`/`Note` and default warning `verdict_impact` to `OvenVerdict::NoClaims`; restrict Case A `has_stage2_hard_error` in `bake.rs` to unconditional errors (`strip_prefix("E_")` checking `ZK_`/`POLICY_`) so claim-gated `BRK-*` stays in Case A (`NoClaims` + `W_UNCLAIMED_ATTACK_FOUND`) instead of stripping and falling through Stage 3 to `◌ PROOFED`.
- **Legacy fixture/test alignment**:
  - `specs/17-verified-reliability/oracles/fixtures/w2/w2_11_v3_disables_v1_certcheck.oven`: changed `c2 = m * z` (valid W1 ElGamal reduction) to `c2 = m` (genuinely broken) and updated `r3_brg_08_and_10` to assert both broken V1 (`Burnt`) and valid V1 (`rust_certs` non-empty).
  - `compiler/crates/proofoven-cli/tests/slices234_cli_v3_e2e_tests.rs` (`S17-A-06`), `compiler/crates/proofoven-cli/tests/phase8_self_hosted_cert_tests.rs` (`R5-VRD-03`), and `compiler/crates/proofoven-cli/tests/tandem_phase01_suite.rs` (`R2-CMP-06` on `lc02_psi_suite.oven` and `R2-UX-02` on `w4_protocols.oven`) updated to assert the honest W2 contracts.

---

## 2. Final Verification Results (Release Binary `compiler/target/release/oven`)

| Check / Oracle | Before (Baseline / G-W1) | After Wave W2 | Notes |
|---|---:|---:|---|
| `O1 --wave W1` (`oracles/run_o1.py`) | 38/38 OK | **38/38 OK** | 0 BUG, 0 ERR (0 regressions) |
| `O1 --wave W2` (`oracles/run_o1.py`) | 14/14 BUG | **14/14 OK** | 0 BUG, 0 ERR |
| `O2` (`oracles/o2_small_semantics.py`) | 29/29 PASS | **29/29 PASS** | 17 analytical + 12 `roast` differential checks |
| `O6` (`oracles/o6_mutate_verifier.py --self-test`) | 6/6 PASS | **6/6 PASS** | Mutant injection & byte-identical revert verified (dry-run kill rate 4/5 = 80.0%) |
| `O7` (`oracles/o7_cert_fuzzer.py`) | 27/27 PASS | **27/27 PASS** | Forged/malformed V1/V2/V3/V3Correct + 18 seeded mutations |
| `O8` (`oracles/o8_lean_audit.py`) | 10/10 PASS | **10/10 PASS** | Static scan + live Lean non-vacuity + 3 live `audit-axioms` bypass probes |
| 103-Case Corpus (`corpus/run.py`) | 17 CERTAIN-bad, SV-COMP `−464` (G-W1) | **67 CERTAIN-ok, 4 CERTAIN-bad, 32 UNKNOWN (31.1%), SV-COMP `−42`** | **+422 pts** vs G-W1 (**+507 pts** vs Phase C `−549`), **0 false BURNT** |

### Remaining 4 `CERTAIN-bad` Corpus Cases (All Wave W3 Scope)
1. `[B] B07_group_zp_star_ddh` — `FALSE-PROVED(bake:PROOFED,estimate:MEETS-TARGET)` (score `−32`)
2. `[F] F02_ggh_3072` — `FALSE-PROVED(estimate:MEETS-TARGET)` (score `−32`)
3. `[F] F07_ddh_in_zp_star` — `FALSE-PROVED(bake:PROOFED,estimate:MEETS-TARGET)` (score `−32`)
4. `[F] F08_bdh_on_p256` — `FALSE-PROVED(estimate:MEETS-TARGET)` (score `−32`)

### Rust Test Suites (All `0 failed`)
- `proofoven-wasm --lib`: **8/8 PASS** (includes `rt_wasm_01_non_bake_entrypoints_return_ok_false_on_stage1_errors` and `W_ATTACK_INCONCLUSIVE` check)
- `proofoven-cli --test w2_bake_verdict_tests`: **16/16 PASS**
- `proofoven-cli --test w2_cli_contract_tests`: **10/10 PASS**
- `proofoven-cli --test w2_peripheral_guardrail_tests`: **5/5 PASS**
- `proofoven-cli --test tandem_phase01_suite`: **5/5 PASS**
- `proofoven-cli --test phase8_self_hosted_cert_tests`: **3/3 PASS**
- `proofoven-cli --test slice1_cli_v3_e2e_tests`: **7/7 PASS**
- `proofoven-cli --test slices234_cli_v3_e2e_tests`: **6/6 PASS**
- `proofoven-ir` (`phase4a_abadi_needham_tests` 7/7, `wave0_attrs_tests` 14/14, `wave0_registry_parity_tests` 4/4, `wave3_scheme_scoping_tests` 10/10, `wave4_scheme_contracts_tests` 12/12): **47/47 PASS**

---

## 3. Structural Quality Confirmation

Every fix in Wave W2 targets the general root cause (verdict lattice folding, unconditional vs claim-gated error separation, JSON `ok == (exit_code == 0)` contract, AST-level `ForbidPatterns`, scheme negative probing across all scheme kinds, Lean comment/string escaping, WASM Stage 1+2 gating, and diagnostic registry parity) rather than any single fixture or test name.

---

## 4. Next Wave

Proceed to **Wave W3** (Estimator & Keyspace: `43` Core findings + `5` enrichments + `ES-12..15`), which covers the remaining **4** `CERTAIN-bad` corpus cases (`B07`, `F02`, `F07`, `F08`).
