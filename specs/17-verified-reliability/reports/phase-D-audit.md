# Spec 17 — Phase D Audit Report (`reports/phase-D-audit.md`)

> **Branch:** `spec17-verified-reliability` · **Base commit:** `03babcb` (Waves C1–C3 + Phase D fixes)
> **Scope:** Corpus scorer hardening, full 1,263-case corpus run, live 12-mutant `O6` verifier self-mutation campaign, stratified 24-entry `G-W5` spot-check, `O10`/`O11` provenance reconciliation, and Phase D internal red-team round (`D-4`).

---

## 1. Corpus Scorer Hardening (`corpus/run.py`) & Full 1,263-Case Results

### 1.1 Changes to `specs/17-verified-reliability/corpus/run.py`
Preserved the pre-existing foreign diff (`lines 628–646`) verbatim and applied two scoring integrity fixes:
1. **`FEATURE_CATS` (`J..N`) `tracked_bug` guard:** `KNOWN-GAP` is now awarded **only** when `tracked_bug` is set **and** `prim_obs.verdict == "UNKNOWN"` (and `"UNKNOWN"` is not in `forbidden`). Any definite wrong verdict (`PROVED`, `BURNT`, `BURNT-WEAK`, `MODEL-ILLFORMED`, or any forbidden verdict) scores as `CERTAIN-wrong` (`-32` for false `PROVED`, `-16` otherwise).
2. **Headline unresolved rate:** Added `unresolved` (`unknown + known_gap`) and `unresolved_pct` across `cat_rows`, `_subtotal`, `totals`, and the printed table (`UNRES %` column), plus an explicit headline line below the table.
3. **`--self-test` flag:** `5/5 PASS` (`ST-J-FALSE-PROVED=-32`, `ST-J-FALSE-BURNT=-16`, `ST-J-UNKNOWN-GAP=0`, `ST-A-FALSE-PROVED=-32`, `build_summary` unresolved calculation).

### 1.2 Full 1,263-Case Corpus Run (`compiler/target/release/oven`, `oven 0.5.2`)

| Category | Cases | CERTAIN-ok | CERTAIN-bad | UNKNOWN | GAPS | UNK % | UNRES % | SV-COMP |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A — Rebranded Clones | 13 | 12 | 0 | 0 | 1 | 0.0% | 7.7% | +16 |
| B — Parameter Perturbations | 19 | 14 | 0 | 5 | 0 | 26.3% | 26.3% | +18 |
| C — Structural Breaks | 23 | 16 | 0 | 5 | 2 | 21.7% | 30.4% | +16 |
| D — Security-Preserving | 13 | 9 | 0 | 4 | 0 | 30.8% | 30.8% | +18 |
| E — Proof Perturbations | 18 | 17 | 0 | 1 | 0 | 5.6% | 5.6% | +17 |
| F — Assumption Perturbations | 12 | 12 | 0 | 0 | 0 | 0.0% | 0.0% | +12 |
| G — Literature Ground Truth | 32 | 15 | 0 | 17 | 0 | 53.1% | 53.1% | +18 |
| H — Novel Designs | 9 | 6 | 0 | 3 | 0 | 33.3% | 33.3% | +7 |
| I — Engine Stress & Edge | 7 | 4 | 0 | 3 | 0 | 42.9% | 42.9% | +5 |
| J — Language Syntax & Ops | 311 | 311 | 0 | 0 | 0 | 0.0% | 0.0% | +311 |
| K — Decls, Modules & Attrs | 268 | 268 | 0 | 0 | 0 | 0.0% | 0.0% | +271 |
| L — Core Stdlib & Builtins | 51 | 51 | 0 | 0 | 0 | 0.0% | 0.0% | +51 |
| M — Crypto Stdlib & Primitives | 370 | 370 | 0 | 0 | 0 | 0.0% | 0.0% | +370 |
| N — Games, Protocols & Proofs | 117 | 117 | 0 | 0 | 0 | 0.0% | 0.0% | +124 |
| **SUBTOTAL A–I (Security)** | **146** | **105** | **0** | **38** | **3** | **26.0%** | **28.1%** | **+127** |
| **SUBTOTAL J–N (Features)** | **1117** | **1117** | **0** | **0** | **0** | **0.0%** | **0.0%** | **+1127** |
| **TOTAL** | **1263** | **1222** | **0** | **38** | **3** | **3.0%** | **3.2%** | **+1254** |

- **Headline Security (`A–I`) Unresolved Rate:** **`41/146 (28.1%) [UNKNOWN=38, KNOWN-GAP=3, CERTAIN-wrong=0]`**
- **Tracked gaps (`3`):** `A03_aes_as_codesigndes` (`GW5-Opus55-RT-3-4`, `UNKNOWN`), `C03_schnorr_fixed_nonce` (`GW5-Opus55-RT-4-5`, `UNKNOWN`), `C10_otp_pad_reuse_lambda` (`GW5-Opus55-RT-4-3`, `UNKNOWN`).
- **Companion boundary checks (all green on same build):**
  - `oven audit-axioms`: **AUDIT CLEAN** (`153/153` bijection, `0` forbidden axioms, `878` theorems checked)
  - `verify_artifact_soundness_tests`: **6/6 PASS** (incl. `gate4` & `gate6_performance_budgets`)
  - `O1 gw5`: **14/14 OK** (`0` BUG, `0` ERR)
  - `O2`: **66/66 PASS** (`27` analytical + `19` roast diff + `20` brute-force bounds/ZK)
  - `O12`: **50/50 PASS** (`36` parser + `5` live Z3 + `9` live Tamarin/ProVerif)

---

## 2. Live 12-Mutant `O6` Verifier Self-Mutation Campaign

Harness upgraded (`oracles/o6_mutate_verifier.py`) with per-mutant `oracle_cmd`, `--target-dir`, `--from-working-tree`, and timeout handling (`--self-test`: **6/6 PASS**, `reverts_clean=True`). Executed against isolated detached worktree with working-tree overlay (`oracles/o6_verifier_mutants.json`):

| # | Mutant ID | File | Initial Run | Final Status | Note |
|---:|---|---|---|---|---|
| 1 | `MUT-LIVE-01-V1-SOURCE-BINDING` | `proofoven-certcheck/src/cert.rs` | `KILLED` | **KILLED** | `rc=101` |
| 2 | `MUT-LIVE-02-V1-BOUND-DOMINATES` | `proofoven-certcheck/src/cert.rs` | `KILLED` | **KILLED** | `rc=101` |
| 3 | `MUT-LIVE-03-V3-HYBRID-NOTION` | `proofoven-certcheck/src/core_v3_hybrid.rs` | `KILLED` | **KILLED** | `rc=101` |
| 4 | `MUT-LIVE-04-PROVER-SQRT-POLARITY` | `proofoven-prover/src/bound_algebra.rs` | `SURVIVED` | **KILLED** | Real test gap caught: `w1p2_21` had no multi-term `SymCoeff` (`q + 1`) check; added direct `sqrt_with_polarity(false).is_none()` assertion, unmutated `w1p2_21` passes, mutant killed `rc=101`. |
| 5 | `MUT-LIVE-05-PROVER-BUDGET-EXHAUSTED` | `proofoven-prover/src/game_lower.rs` | `KILLED` | **KILLED** | `rc=101` |
| 6 | `MUT-LIVE-06-AUDIT-INLINE-AXIOM` | `proofoven-lean-bridge/src/audit.rs` | `TIMEOUT` (cold `highs-sys`) | **KILLED** | Killed `rc=101` on warm re-run (`reverts_clean=True`). |
| 7 | `MUT-LIVE-07-AUDIT-RAW-STRING-HASHES` | `proofoven-lean-bridge/src/audit.rs` | `KILLED` | **KILLED** | `rc=101` |
| 8 | `MUT-LIVE-08-ENGINES-DUALITY-FAIL-OPEN` | `proofoven-engines/src/combine.rs` | `KILLED` | **KILLED** | `rc=101` |
| 9 | `MUT-LIVE-09-ENGINES-TAMARIN-MISSING-OBLIGATION` | `proofoven-engines/src/status.rs` | `KILLED` | **KILLED** | `rc=101` |
| 10 | `MUT-LIVE-10-ENGINES-VERSION-MISMATCH-PINNED` | `proofoven-engines/src/registry.rs` | `KILLED` | **KILLED** | `rc=101` |
| 11 | `MUT-LIVE-11-IR-SCHEME-ROLE-SUBSTRING-MAC` | `proofoven-ir/src/scheme_roles.rs` | `KILLED` | **KILLED** | `rc=101` |
| 12 | `MUT-LIVE-12-IR-BIGO-VARY-SPAN-LIMIT` | `proofoven-ir/src/bigo.rs` | `KILLED` | **KILLED** | `rc=101` |

- **Final kill rate:** **`12/12 (100.0%) KILLED`**, `reverts_clean=True`.
- **Two additional test gaps closed during mutant authoring:** added `tamper_non_ind_cpa_notion_name_rejected` in `core_v3_soundness_tests.rs` and `(70_000, 70_001)` endpoint check in `gw5_b5b_ir_tests.rs::validate_bigo_vary_range_unit_checks`.

---

## 3. Stratified 24-Entry `G-W5` Spot-Check (`D-3`)

Sampled across all 5 untouched `red_team/*_G-W5.md` reports (`DS: 5`, `Kimi: 5`, `Opus: 5`, `Qwen3.8: 5`, `Qwen4: 4 [all 4]`), spanning `W1`–`W8` and `C`/`H`/`M`/`L`:
- **Valid & reproducible at `G-W5` freeze (`a2a5719`):** **`24/24 (100.0%)`** (`0` false positives)
- **Live status on `03babcb`:** **`20/24 (83.3%) FIXED`**, **`4/24 (16.7%) STILL-OPEN`** (`3` fully open + `1` partial)

| # | Model | Finding ID | Sev (Rep→Cal) | Wave Owner | Valid at `a2a5719`? | Status on `03babcb` | Summary / Evidence |
|---:|---|---|---|---|---|---|---|
| 1 | DS | `EXT-GW5-153` | C | W1 (`FAM-05`) | Valid (`dup-fam`) | **FIXED** | `gw5_04_claim_arg_strip.oven` `rc=5` `BURNT`. |
| 2 | DS | `EXT-GW5-106` | H | W3 (`FAM-29`) | Valid | **FIXED** | `RSA(3072, e=1)` `estimate` `rc=5`, `0.0` bits. |
| 3 | DS | `EXT-GW5-08` | C | W5 (`FAM-11`) | Valid | **FIXED** | `gw5_06_dead_diff_suppresses.oven` `rc=5` `BURNT`. |
| 4 | DS | `EXT-GW5-20` | L | W6 (`FAM-37`) | Valid | **FIXED** | `big_o(..., vary=["a","b"])` `rc=1` `E_TYPE_MISMATCH`. |
| 5 | DS | `EXT-GW5-45` | M→H | W7 (`FAM-39`) | Valid | **FIXED** | `pad_10star`/`to_bytes_be`/`__bit_slice` caps enforced `rc=1`. |
| 6 | Kimi | `RT-1-1` | C | W1 (`FAM-01`) | Valid | **FIXED** | `gw5_01_sim_state_pad_zero.oven` `rc=3` `UNDERBAKED`. |
| 7 | Kimi | `RT-1-6` | C | W2 (`FAM-22`) | Valid | **FIXED** | `gw5_12_r2ux02_decoy_lemma.oven` `rc=3` `E_PROVER_EMPTY_PROOF`. |
| 8 | Kimi | `RT-6-13` | M→L | W4 (`FAM-33`) | Valid (lib-only) | **FIXED** | `smt_z3.rs:63-140` rejects error/trailing lines after `unsat`. |
| 9 | Kimi | `RT-1-12` | H | W5 (`FAM-20`) | Valid | **FIXED** | `F7Attack` `--engine native` `rc=5` `BURNT`. |
| 10 | Kimi | `RT-5-11` | L | W6 (`FAM-35`) | Valid | **FIXED** | `G0 ~> 123 by eq` `rc=1` `E_TYPE_MISMATCH`. |
| 11 | Opus | `RT-1-9` | C | W1 (`FAM-05`) | Valid | **FIXED** | `gw5_03_l2_inconclusive_hop.oven` `rc=3` `UNDERBAKED`. |
| 12 | Opus | `RT-2-1` | L | W1 (`FAM-03`) | Valid (panic) | **FIXED** | `core_v3.rs:1327-1342` uses `checked_add(1)`. |
| 13 | Opus | `RT-4-1` | H | W2 (`FAM-22`) | Valid | **FIXED** | `W_ATTACK_INCONCLUSIVE` + `symbolic_unknown_protos` `rc=3`. |
| 14 | Opus | `RT-3-3` | M | W4 (`FAM-30`) | Valid | **STILL-OPEN (W4)** | `GoodIsZero`/`SqrtOnly` still false `BURNT` (`E_ZK_UNCONSTRAINED_WITNESS`). |
| 15 | Opus | `RT-1-3` | C | W5 (`FAM-13`) | Valid | **FIXED** | `gw5_09_threat_label_passive.oven` `rc=5` `BURNT`. |
| 16 | Q3.8 | `EXT-GW5-03` | C | W5 (`FAM-14`) | Valid (`dup-fam`) | **STILL-OPEN (partial, W5)** | Orig rejected Stage 1; fixed variant caught via `inj_agree_bob`, but `ir_model.rs:3231-3235` still omits direct `sec_bob_master` on wire-exposed non-key-role `HMAC`. |
| 17 | Q3.8 | `EXT-GW5-07` | H | W5 (`FAM-15`) | Valid | **FIXED** | `s xor 7:128` `rc=3`, `E_INFOFLOW_SECRET_LEAK`. |
| 18 | Q3.8 | `EXT-GW5-15` | L | W4 (`FAM-32`) | Valid | **FIXED** | Schema-driven `resolve_reusable_key_slot` catches `Weird.encrypt`. |
| 19 | Q3.8 | `EXT-GW5-21` | M | W6 (`FAM-35`) | Valid | **STILL-OPEN (W6)** | `phase init round 1:`, `round one:`, `party:` still pass `check rc=0`. |
| 20 | Q3.8 | `EXT-GW5-24` | M | W7 (`FAM-39`) | Valid | **FIXED** | `len(0..5)=5`, `len(0..=3)=4`, `len(reversed(1..4))=3`, `str(0..5)="0..5"`. |
| 21 | Q4 | `EXT-GW5-01` | C | W5 (`FAM-10`) | Valid | **FIXED** | `gw5_05_named_arg_senc_swap.oven` `rc=5` `BURNT`. |
| 22 | Q4 | `EXT-GW5-02` | M | W7 (`FAM-39`) | Valid | **FIXED** | `list(0..1000000000000)` `rc=1` materialization cap. |
| 23 | Q4 | `EXT-GW5-03` | H→M | W5 (`FAM-14`) | Valid | **FIXED** | `gw5_10_psk_name_false_burnt.oven` `rc=0` `PROOFED`. |
| 24 | Q4 | `EXT-GW5-04` | M | W5 (`FAM-15`*) | Valid | **STILL-OPEN (W5)** | ProVerif DH theory still lacks `b2g` (`proverif.rs:269-276`); note `reports/gate-G-W5.md` mis-buckets this under `FAM-18` instead of `FAM-15`. |

### `O10` / `O11` Reconciliation
Confirmed `O10` (8 files in `corpus/G_literature/`, `plan/`, `literature/`) and `O11` (`plan/`, `reports/wave-W5.md`) are non-scripted literature ground-truth and governance oracles. Added [`oracles/README.md`](../oracles/README.md) indexing all `O1`–`O12` and clarified `O10`/`O11` in [`plan/oracles.md`](../plan/oracles.md).

---

## 4. Phase D Internal Red-Team Round (`D-4`) & Remediation

Zero `CRITICAL` findings; **4 `HIGH`**, **5 `MEDIUM`**, and **2 `LOW`** findings identified attacking Phases A/B and Waves C1–C3 defenses:

| # | Sev | Location | Issue | Phase D Status |
|---:|---|---|---|---|
| 1 | **HIGH** | `cert.rs:74-78` | Shallow `has_v1_reduction_hop` skipped `CaseSplit`/`HybridLift`-wrapped V1 reductions. | **FIXED (`D-FIX-1`)** — exhaustive recursive `hop_evidence_has_reduction` shared with `bake.rs` + regression test `d_fix_1_case_split_wrapped_v1_reduction_rejected_as_unbound`. |
| 2 | **HIGH** | `bake.rs` `cmd_verify_cert_mixed` / `cmd_verify_cert` | Silent `.filter` dropped unbound V1 disagreement to top-level `agreed: true`, exit `1` instead of `3`. | **FIXED (`D-FIX-1`)** — honest `agreed`, `parity_status: "UNBOUND_V1_REDUCTION"`, exit `3` (`E_CERT_SOURCE_MISMATCH`). |
| 3 | **HIGH** | `audit.rs` `hasSafeParentWith` | `collectForallDoms` didn't reject `.letE`; `badBVar` only checked mention (accepting `∀ α (f : α → Nat), α`, `List α`, `Nat → Prop`). | **FIXED (`D-FIX-2`)** — recursive `peelSafeElambdaBody` (rejects `Prop`/`False`/`Empty`/`PEmpty` binders & heads, peels curried compiler beta-redexes), codomain-only `isCodomainOfArg` for `_elambda_*` only; verified live by `oven audit-axioms` (`CLEAN`, `878` thms) and `gate4`. |
| 4 | **HIGH** | `infoflow.rs`, `trace_equiv.rs`, `symbolic_msr.rs` | Empty scheme maps in `is_hiding_path_name`/`is_otp_pad_deriver_path`, qualified-owner shadowing gap, `classify_verify_owner` without schemes. | **FIXED (`D-FIX-3`)** — threaded `&self.schemes`, checked owner/root segments against `user_schemes`/`struct_defs`, migrated all `classify_verify_owner` calls to `classify_verify_owner_with_schemes`. |
| 5 | **MEDIUM** | `audit.rs` `extract_declared_axioms` | `split_whitespace()` missed `0;axiom evil : False`, `(axiom ...)`, `axiom«evil»`. | **FIXED (`D-FIX-2`)** — delimiter- & guillemet-aware `scan_decl_tokens` + `d4_m5_extract_declared_axioms_handles_delimiters_and_guillemets`. |
| 6 | **MEDIUM** | `registry.rs` `ToolchainAudit` | `"unknown"` versions of `kernel-v3-lean`/`z3-smt2`/`maude` reported `PinnedMatch`. | **FIXED (`D-FIX-3`)** — fail closed to `VersionMismatch("unknown")` + `unknown_version_fails_closed_for_pinned_core_backends`. |
| 7 | **MEDIUM** | `combine.rs` `heuristic_invariance_passed` | Errored/inconclusive heuristic runs were ignored when `definite_set == ["PROVED"]`. | **FIXED (`D-FIX-3`)** — extracted strict `eval_heuristic_invariance` requiring homogeneous definite verdicts + unit test. |
| 8 | **MEDIUM** | `bake.rs`, `artifact.rs`, `wasm/src/lib.rs` | Frontends still call individual `proofoven-pipeline` helpers instead of `run_pure_verification_pipeline` end-to-end. | **QUEUED (Wave C4)** — full single-entry unification during `bake.rs` decomposition. |
| 9 | **MEDIUM** | `coverage.rs`, `bake.rs`, `artifact.rs` | Bare field/leaf-name match in `coverage.rs`; file-level `v3_live_lean_verified` and leaf-name `ext_engine` attribution. | **FIXED (`D-FIX-1`)** — qualified field check, exact endpoint match, per-theorem `v3_lean_verified_indices`, exact `ext_engine` theorem match. |
| 10 | **LOW** | `proofoven-estimators/src/{lib,lwe}.rs` | Non-finite attack bits skipped in `finalize_estimate`; invalid `primal_usvp_attack` fell through to `beta=d`; unchecked `usize` mul in `msis_attack_core`/`self_target_msis_attack`. | **FIXED (`D-FIX-4`)** — fail-closed `0.0` + checked arithmetic + 2 unit tests. |
| 11 | **LOW** | `audit.rs` `collectReprInstTargets` | Records all used constants inside any `Repr` instance instead of only the `reprPrec` head. | **QUEUED (Wave C4)** — non-exploitable provenance tightening during `audit.rs` split. |
