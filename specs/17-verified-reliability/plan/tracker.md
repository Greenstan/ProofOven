# Spec 17 Execution Tracker (`plan/tracker.md`)

> **Tracking File:** No `.beads` database exists in this repository (`§3`); all Spec 17 phases, waves, gates, and finding closure metrics are tracked here.
> **Branch:** `spec17-verified-reliability` (merged with `main` `94fbba8` / `v0.5.2`; `KI-01` fixed).

---

## 1. Phase & Gate Status

| Phase / Wave | Scope / Deliverables | Findings Assigned | Status | Commit (Pushed) | External Gate / Sign-Off |
|---|---|---:|---|---|---|
| **Phase A** | Baseline, 10 reference tools, 67 literature entries, 5-round exploration (28 reports) + calibration | 311 internal | **DONE** | `65f8ea3` | **Gate `G-A`** |
| **Gate `G-A` Triage** | 4 external auditor models (`191/191` verified, `0` non-repro), cross-dedupe into Master Register | +103 new (+37 broader) = **414** | **DONE** | `216bb20`, `d807abd` | Closed with user approval |
| **Phase B** | `plan/{semantics,tcb,verdicts,engines,oracles,corpus,waves,toolchain,risks,tracker,benchmarks_v3}.md` | — | **APPROVED** | `2d90dd9` + W8 | Approved by user |
| **Phase C** | Build O1–O12 oracles (`oracles/`) + 103-case labelled corpus (`corpus/`) + baseline failing-first run | 121 O1 + 103 Corpus + O2–O12 | **DONE** | `26c4685` | 121/121 BUG, SV-COMP −549 |
| **Wave W1** | Trust Base: Lean 4 kernel/metatheory, V3/V1/V2/V3Correct certcheck, rewrites, `game_lower`, `bound_algebra`, `audit-axioms`, `KI-02` + 4 internal RT rounds (50 wins) + 3 external models across 6 Gate `G-W1` reports (56 wins fixed structurally) | `100` (`82C/8H/10M`) + `12` + `50` int RT + `56` ext RT | **DONE** | `5e27ed1` | **Gate `G-W1` — 56/56 ext findings fixed (`reports/gate-G-W1-triage.md`)** |
| **Wave W2** | Verdict Lattice, `bake`, scheme negative probes, JSON/SARIF `ok` invariant, Peripheral CRIT guardrails (`S17-A-05`, `R2-SEC-01`, `DEEP-AUX-06`) + 7 internal RT fixes | `28` (`18C/6H/4M`) + `3` + `3P` + `7` int RT | **DONE** | `6b4d451` | `O1 W2` 14/14, `O1 W1` 38/38, Corpus 4 CERTAIN-bad / SV-COMP −42 (`reports/wave-W2.md`) |
| **Wave W3** | Estimator (`min`→sum, no defaults, `ES-03/06/07/08/11`), `keyspace.rs`, catalog/provenance tables + `--synthesize-params` (`DEEP-LAT-14`) + 12 internal RT fixes | `39` + `5` + `ES-12..15` + `12` int RT (`DEEP-LAT-08..11` in W4-C/W7-B) | **DONE** | `0adf669` | `O1 W3` 16/16, `O4` 22/22, `O1 W1` 38/38, `O1 W2` 14/14, Corpus `74 ok / 0 bad / SV-COMP +93` (`reports/wave-W3.md`) |
| **Wave W4** | Cryptanalysis (`reduction_falsify`, `witness`, `targeted`), Solvers (`AC4`, `UFLIA`, `LRA`, `MILP`, `Z3`), Lattice + 21 internal RT fixes + 3 post-verify fixes | `59` + `DEEP-LAT-08..10,14` + `5` + `AT-07` + `21` int RT (`R5-CALC-02` W7-A, `DEEP-LAT-11` W7-B) | **DONE** | `b7bd3a9` | `O1 W4` 13/13, `O1 W1..W3` 68/68, `O2` 29/29, `O4` 22/22, `O7` 27/27, `O8` 10/10, Corpus `76 ok / 0 bad / SV-COMP +95` (`reports/wave-W4.md`) |
| **W1–W4 Hardening + Oracle/Corpus Expansion** | Cross-wave internal red-team remediation (`RT-W14-01..35` + 8 §5 leads, §5 #2 documented as future work) + `Adv(A \| B)` disjunction combiner + O(1) `CryptoData::has_effect` + standalone V1 `Reduction` binding + expanded corpus (`103 -> 146`) & `O1`–`O7` suites | `35` int RT wins + `7` §5 leads + `A12`/`G27` | **DONE** | `ced3259` | `O1 W1..W4` 101/101, `O2` 46/46, `O4` 33/33, `O5` 16/18, `O6` 6/6, `O7` 32/32, `O8` 10/10, Corpus `97 ok / 0 bad / SV-COMP +120`, `audit-axioms` CLEAN `153/153` (`reports/redteam-W1-W4-internal.md` §8) |
| **Full Language Feature Corpus Expansion** | Compiler-derived 439-feature manifest (`>= 3` pos + `>= 2` neg per feature) across `J`–`N` (`1,117` new cases; `1,263` total `A`–`N`) + 2 structural W1/W3 prover soundness fixes (`IndistPerf` comp-assump check, `Theorem`/`Lemma` `requires` validation) + `run.py` `estimate` fix | `2` prover bugs + `1` runner bug fixed; `32` W6/W7 bugs (`55` gaps) catalogued | **DONE** | `3a38afa` | `439/439` (100.0%), `A`–`I` `97/0/49/+120`, `A`–`N` `1,159/0/49/55/+1,192`, `0` panics (`reports/corpus-feature-coverage.md`) |
| **Wave W5** | `proofoven-engines` (Tamarin `1.12.0` + ProVerif `2.05` + Maude `3.5.1` + `O12` + `O4` + Dolev–Yao replay), `infoflow.rs`, `symbolic_msr`/`trace_equiv`/`proto_falsify`, WASM `symbolic_msr`, CLI `--engine`/`--shadow` + **all 32 W6/W7 corpus bugs (`55 -> 0` gaps)** + **12 internal RT (`O11`) fixes** | `7` (`4C/2H/1M`) + `32` W6/W7 corpus bugs + `12` int RT | **DONE** | `1c52b08` | **Gate `G-W5` (`reports/gate-G-W5.md`, `443/443` repro)** |
| **G-W5 Phase A (Batch 5A)** | Certified-path Criticals, solver/engine/CLI verdict hardening & regressions | `FAM-01..34` batch A | **DONE** | `551f340` | Reviewer `APPROVE`, `O1 gw5` 14/14 |
| **G-W5 Phase B (Batch 5B)** | Remaining G-W5 core batches (`syntax`/`ir`/`eval`/`prover`/`cryptanalysis`/`cli`) + 5 review fixes | `FAM-01..34` batch B | **DONE** | `64bd55f` | Reviewer `APPROVE`, Corpus `1,222/0/38/3` |
| **Wave C1** | Semantic consolidation: typed `EstimateStatus`, removed 21 quantum clamps, `scheme_roles.rs`, Pattern C removal (`infoflow`/`proto_falsify`/`ir_model`), `A09` fixed, restored `v2_differential_tests` floors | Pattern A/C cleanup | **DONE** | `d78a9a4` | Reviewer `APPROVE`, Cat A `12/13` (`A09` closed) |
| **Wave C2A** | Typed `game_lower` IR & budgets, `VerifiedSourceBinding` capability token, `CheckOutcome`/`StageAudit`, `audit.rs` Lean 4.16 hardening, `check_loc_ceiling.py`, `arch_anti_gimmick_tests` (7 invariants) | Structural C2A | **DONE** | `f13172d` | Reviewer `APPROVE`, `audit-axioms` CLEAN `153/153`, `O1 gw5` 14/14 |
| **Wave C2B** | Pure-core WASM-compatible `proofoven-pipeline` crate (15 `<500` LOC modules; `bake.rs` `17,015→13,155`, `wasm` `−482`), `ClaimProvenance` & `ToolchainAudit`, `BTree` determinism & 12 zero-unwrap crates locked (8 invariants) | Structural C2B | **DONE** | `e0f9818` | Reviewer `APPROVE`, `wasm32` clean, `arch_anti_gimmick_tests` 8/8 |
| **Wave C3** | Alpha-renaming/decoy/determinism suite, edge-value matrix, 32-case bidirectional Rust↔Lean parity + binding audit, multi-thread CLI determinism & 40-program grammar fuzzer, `O2` brute-force entropy/TVD/ZK oracle | Verification C3 | **DONE** | `03babcb` | Reviewer `APPROVE`, `O2` 66/66, `c3_*` 100% pass |
| **Phase D** | Hardened `corpus/run.py` (`J..N` never downgrades `CERTAIN-wrong`, headline `A–I` unresolved rate), live **12/12 `O6`** mutation gate, 24-entry `G-W5` spot-check (`24/24` valid, `20/24` fixed), `O10`/`O11` reconciliation (`oracles/README.md`), internal RT (`D-4`: 9/11 fixed, 2 queued for C4) | Audit & gate hardening | **DONE** | `cbd9e16` | `O6` 12/12 (100%), `O1 gw5` 14/14, `O2` 66/66, `O12` 50/50, `audit-axioms` CLEAN `153/153`, Corpus `1,222/0/38/3/+1,254` (`A–I` unres `41/146 = 28.1%`, `reports/phase-D-audit.md`) |
| **Wave C4-T1** | Tier 1 modularization (**17 → 0** files `> 1,000` LOC across `certcheck`, `rewrite`, `lean-bridge`; repo `Great < 500`: `71/193 (36.8%) → 223/335 (66.6%)`, `Over Ceiling`: `90 → 73`) + `audit.rs` `MEDIUM #3` (`isCodomainOfArgAux`) & `D-4 LOW #11` (`collectReprInstTargets`) + 2 live `.olean` regression tests + `MUT-LIVE-01/02/06/07` sync | Tier 1 modularization + 2 `audit.rs` fixes | **DONE** | `dbdcbf6` (T1a), `092db7f` (T1b) | Both Reviewers `APPROVE`, `audit-axioms` CLEAN `153/153` (`878` thms), `O6` 4/4 moved killed, `arch_anti_gimmick_tests` 8/8, `wasm32` clean, `O1 gw5` 14/14 |
| **Wave C4-T2** | Tier 2 modularization (**22 → 0** files `> 1,000` LOC across `syntax`, `ir`, `prover`; repo `Great < 500`: `223/335 (66.6%) → 568/671 (84.6%)`, `Over Ceiling`: `73 → 51`) + typed `CanonStmt::LoopBarrier` (fixed `lift_impure.rs` fixpoint & lazy `dep` tag, locked in `arch_anti_gimmick_tests` Inv 2) + directory-aware `wave0`/`wave5`/`arch_anti_gimmick` + `MUT-LIVE-04/05` sync | Tier 2 modularization + `LoopBarrier` | **DONE** | `9b7a4b3` (T2a), `4aea317` (T2b), `5aff0f7` (T2c) | All 3 Reviewers `APPROVE`, `proofoven-{syntax,ir,prover}` PASS, `arch_anti_gimmick_tests` 8/8, `wasm32` clean, `O1 gw5` 14/14, `MUT-LIVE-04/05` killed |
| **Wave C4-T3** | Tier 3 modularization (**20 → 0** files `> 1,000` LOC across `proofoven-cryptanalysis` [9] and `proofoven-eval` [11]; repo `Great < 500`: `568/671 (84.6%) → 874/960 (91.0%)`, `Over Ceiling`: `51 → 31`, **Tier 1/2/3 = 0**) | Tier 3 modularization | **DONE** | `2aa038f` (T3a) + T3b | Both Reviewers `APPROVE`, `proofoven-cryptanalysis` & `proofoven-eval` suites PASS (wall-clock/stack-limit checks verified in `--release`; `evl01` debug `RUST_MIN_STACK=16777216`), `arch_anti_gimmick_tests` 8/8, `wasm32` clean, `O1 gw5` 14/14 |
| **Wave C4-T4** | Tier 4 modularization (**31 → 0** files `> 1,000` LOC across `engines`, `solver`, `lattice`, `estimators`, `latex`, `wasm`, `cli` incl. `bake.rs` 13.2k LOC → 51 files; final Rust scorecard **`90 → 0`** over-ceiling across `1,243` files, **`1,188/1,243 (95.6%)` Great `< 500` LOC**, `55 (4.4%)` Acceptable) + `MUT-LIVE-08/09` sync (2/2 KILLED) + `D-4 MEDIUM #8` unified `proofoven-pipeline` across `bake`/`verify-artifact`/`proofoven-wasm` + `D-4 LOW #4` unbound V1 `--both` text-card fix + `artifact/verify_file.rs` Case A unconditional-witness parity fix + **Invariant 9** `no_prod_rust_file_over_1000_loc` (+ 8 Lean 4 files & `frontier_advanced.oven` `> 1,000` LOC queued for user decision) | Tier 4 modularization + pipeline unification + Invariant 9 | **DONE** | `d463303` (T4a), `35fec22` (T4b) + T4c | All Reviewers `APPROVE`, `check_loc_ceiling.py --check-max 1000` PASS (`0` `> 1,000` LOC), `arch_anti_gimmick_tests` **9/9**, `audit-axioms` CLEAN `153/153` (`878` thms), `wasm32` & release 0 warnings, `O6` 12/12, `O1`/`O2`/`O12` & full corpus |
| **Wave W6** | Front-end: `proofoven-syntax` + `proofoven-ir` (full types, scoping, `freshness`, `threat`, `primitives`, `attrs`, `adequacy`, `invert`, `lower`, `schemes`, `protocol_check`, plus W6 eval runtime `w6_07/17/18`) + 2-round internal RT (`13/13` orig + `NEW-1..5,7` closed; `NEW-6` documented grammar separation) + 3-round diff review (`APPROVE`) | `67` (`15C/23H/28M/1L`) + `4` + `19` int RT | **DONE** | *(pending commit)* | `O1 W6` 18/18, `O1 W5` 6/6, `O1 GW5` 14/14, `O1 W1–W4` 101/101, `O5` 18/18, `arch_anti_gimmick` 9/9, LOC ceiling PASS (`1,252` files), Reviewer `APPROVE` |
| **Wave W7** | Runtime: `proofoven-eval` (AST↔VM parity, `KI-03`, `BitVec`, stdlib crypto O9 KATs, protocols/scenarios) — note: 6 corpus bugs (`W7-J-01`, `W7-L-01..05`) already closed in Wave W5 | `70` (`18C/33H/18M/1L`) + `7` | `PENDING` | — | Internal red team |
| **Wave W8** | Peripheral Surfaces (`wasm`, `latex`, `cook --to rust`, `pantry`, `lsp`, `tui`, `diff`, `exotic`, `kernel`, `website`, `studio`, `editors`) | `39` (`3C/26H/8M/2L`) + `1` | `PENDING` | — | Internal red team |
| **Phase F** | Cleanup, full validation, corpus re-bake diff, docs parity, **`benchmarks/v3/`**, `reports/final.md` | All **414** findings closed | `PENDING` | — | **STOP: External Gate `G-END`** |

---

## 2. Open User Decisions Blocking Phase C

1. **Approve Phase B Plan** (`plan/*.md`) to begin Phase C (Oracles + Corpus) and Wave W1.
2. **Confirm Per-Category Uncertainty Targets** (`plan/waves.md` §3) and **Native-Engine Promotion Threshold** (`N = 3` consecutive releases with `0` definite disagreements, `plan/engines.md` §4).
3. **Confirm Local User-Level Install of Tamarin `1.12.0` + Maude + ProVerif `2.05`** (~1.5 GB in `~/.local/bin/` / `~/.opam`, no `sudo`, per `plan/toolchain.md`).

---

## 3. Finding Reconciliation & Closure Ledger

Every external or internal finding admitted at a gate is tracked with the following fields (see `orchestrator_prompt.md §11.3` and `§16.5`):

| Field | Meaning |
|---|---|
| `finding_id` | Canonical ID (`EXT-*`, `RT-*`, etc.); preserve original per-model IDs |
| `source_model(s)` | Model(s) and findings file path(s); never merge files |
| `reconciled_status` | `confirmed-new`, `confirmed-known-unfixed`, `duplicate-exact`, `duplicate-root-family`, `not-reproducible`, `out-of-scope/wrong-severity` |
| `severity` | Normalized severity per `orchestrator_prompt.md §6` |
| `root_cause_family` | Family ID used for batched remediation |
| `wave_owner` | Wave W1–W8 or Phase F; record reopen/bring-forward decision |
| `fixture_id` / `test_id` | Failing-first fixture, manifest row, or corpus case created on the frozen baseline |
| `oracle_gap` | Why existing O1–O12 coverage missed this family; oracle/mutation addition made |
| `remediation_batch` | Family batch that fixes the mechanism and sibling instances |
| `closure_evidence` | Commands/outputs, fresh build, tests, oracles/corpus, independent reviewer and red-team sign-off, or user-accepted residual risk |

A wave/gate is not closed under the new rule until every assigned finding has `closure_evidence` or an explicit user-accepted risk entry, zero `CERTAIN-wrong` results remain, and required oracle/mutation thresholds pass.
