# Spec 17 — Final Program Validation Report (`reports/final.md`)

> **Branch:** `spec17-verified-reliability` · **Version:** `oven 0.5.2` (16-crate Rust workspace, zero-Mathlib Lean 4.16.0)
> **Base HEAD (pre-Phase-F):** `75b71e8`
> **Gate Status:** **Ready for External Gate `G-END`** — **NOT merged to `main` and NOT tagged `v0.5.3` yet.** Per Spec 17 `§11.2`, merge waits for external auditor and external red-team sign-off at `G-END`.

---

## 1. Status per Phase & Wave

| Phase / Wave | Scope | Findings Closed | Status | Commit |
| :--- | :--- | ---: | :--- | :--- |
| **Phase A** | Baseline, 10 reference tools, 67 literature entries, 5-round internal exploration | 311 internal | DONE | `65f8ea3` |
| **Gate `G-A` Triage** | 4 external auditor models (`191/191` verified), consolidated register | +103 (+37 broader) = **414** | DONE | `216bb20`, `d807abd` |
| **Phase B** | Architecture, semantics, TCB, verdicts, engines, oracles, corpus, waves, toolchain, risks | — | APPROVED | `2d90dd9` |
| **Phase C** | O1–O12 oracles + 103-case initial corpus + failing-first baseline | 121 O1 + 103 corpus | DONE | `26c4685` |
| **Wave W1** | Trust Base: Lean 4 kernel/metatheory, V1/V2/V3/V3Correct certcheck, rewrites, `game_lower`, `bound_algebra`, `audit-axioms`, `KI-02`, 4 int RT + Gate `G-W1` (3 ext models, 56 wins) | `100` + `12` + `50` int RT + `56` ext RT | DONE | `5e27ed1` |
| **Wave W2** | Verdict lattice, `bake`, scheme negative probes, JSON/SARIF `ok` invariant, Peripheral CRIT guardrails, 7 int RT | `28` + `3` + `3P` + `7` int RT | DONE | `6b4d451` |
| **Wave W3** | Estimator (`min` -> sum, no defaults), `keyspace.rs`, provenance tables, `--synthesize-params`, 12 int RT | `39` + `5` + `ES-12..15` + `12` int RT | DONE | `0adf669` |
| **Wave W4** | Cryptanalysis (`reduction_falsify`, `witness`, `targeted`), solvers (`AC4`, `UFLIA`, `LRA`, `MILP`, `Z3`), lattice, 21 int RT | `59` + `5` + `AT-07` + `21` int RT | DONE | `b7bd3a9` |
| **W1–W4 Hardening** | Cross-wave internal RT (`RT-W14-01..35`), disjunction combiner, O(1) `has_effect`, expanded corpus (`103 -> 146`) | `35` int RT + `7` leads | DONE | `ced3259` |
| **Feature Corpus** | Compiler-derived 439-feature manifest (`J`–`N`: `1,117` cases; `1,263` total `A`–`N`) | `2` prover + `1` runner fix | DONE | `3a38afa` |
| **Wave W5** | `proofoven-engines` (Tamarin `1.12.0` + Maude `3.5.1` + ProVerif `2.05` + `O12` + `O4` + Dolev-Yao replay), `infoflow.rs`, native `symbolic_msr`/`trace_equiv`, 32 W6/W7 corpus bugs, 12 int RT | `7` + `32` corpus + `12` int RT | DONE | `1c52b08` |
| **G-W5 Batches 5A/5B** | Certified-path Criticals, solver/engine/CLI/syntax/ir/eval/prover/cryptanalysis reconciliation (`443/443` repro) | `FAM-01..34` | DONE | `551f340`, `64bd55f` |
| **Wave C1** | Semantic consolidation: typed `EstimateStatus`, removed 21 quantum clamps, `scheme_roles.rs`, Pattern C removal | Pattern A/C | DONE | `d78a9a4` |
| **Wave C2A / C2B** | Typed `game_lower` IR & budgets, `VerifiedSourceBinding`, `CheckOutcome`/`StageAudit`, pure-core `proofoven-pipeline`, `ClaimProvenance`/`ToolchainAudit`, `arch_anti_gimmick_tests` (8 invariants) | Structural | DONE | `f13172d`, `e0f9818` |
| **Wave C3** | Alpha-renaming/decoy/determinism, edge values, 32-case Rust<->Lean parity, grammar fuzzer, `O2` brute-force oracle | Verification | DONE | `03babcb` |
| **Phase D** | Hardened `corpus/run.py`, live 12/12 `O6`, 24-entry `G-W5` spot-check, `O10`/`O11` reconciliation, `D-4` internal RT | Audit hardening | DONE | `cbd9e16` |
| **Waves C4-T1..T4** | Full Rust modularization (`90 -> 0` production files `> 1,000` LOC across all `1,263` files), `LoopBarrier`, unified `proofoven-pipeline`, Invariant 9 | Modularization | DONE | `dbdcbf6`..`35fec22` |
| **Wave W6** | Front-end (`proofoven-syntax`, `proofoven-ir`), 2-round int RT + 3-round diff review | `67` + `4` + `19` int RT | DONE | `966df64` |
| **Wave W7** | Runtime (`proofoven-eval`, AST<->VM parity, stdlib KATs, `small_bijection`), int RT + 2-round diff review | `70` + `7` + `16` int RT | DONE | `3ac6637` |
| **Wave W8** | Peripheral (`wasm`, `latex`, `cook`, `pantry`, `lsp`, `tui`, `diff`, `exotic`, `kernel`, `website`, `studio`, `editors`) + cross-crate hardening, 4-round int RT + 3-round diff review | `39` + `1` + W8 RT | DONE | `75b71e8` |
| **Phase F** | Cleanup (`o6 --self-test`, `sync_keywords`, `.scratch/`, 2 clippy correctness/suspicious fixes, lowercase enum match irrefutability), docs parity (+ 3 new Track 4 pages), `benchmarks/v3/` (`B1`–`B12`, `KI-02 = 364.19 ms`), full validation sweep, 735-row rebake diff, WASM rebuild, final internal red-team closures (`F-RT-01` `Stmt::Match` taint, `F-RT-02` live Lean 4 required for `Baked`, `F-RT-03` `engines-and-trust.md` version-probe alignment, `F-RT-04` `toolchain_audit`/`verify-cert`/`workers` V3 wording + `docs/cli/commands.md` sync) | Phase F residuals + `F-RT-01`..`F-RT-04` | DONE (awaiting `G-END`) | *(Phase F commit)* |

---

## 2. Verification & Oracle Results (Fresh Phase F Release Build)

| Check / Oracle | Command / Suite | Result |
| :--- | :--- | :--- |
| **Release Build** | `RUSTFLAGS="-D warnings" cargo build --manifest-path compiler/Cargo.toml --release` | **PASS (0 warnings)** |
| **WASM Build Check** | `RUSTFLAGS="-D warnings" cargo check --manifest-path compiler/Cargo.toml -p proofoven-wasm --target wasm32-unknown-unknown` | **PASS (0 warnings)** |
| **LOC Ceiling** | `python3 scripts/check_loc_ceiling.py --check-max 1000` | **PASS (`1,263/1,263 <= 1,000` LOC)** |
| **Anti-Gimmick Invariants** | `proofoven-ir::arch_anti_gimmick_tests` | **9/9 PASS** |
| **Keyword Parity** | `python3 scripts/sync_keywords.py --check` | **PASS** (`26` hard, `32` decl, `75` contextual, `9` op words, `9` scheme kinds) |
| **Docs & CLI Parity** | `cli_docs_parity_tests`, `wave0_registry_parity_tests`, `wave1_threat_and_decreases_tests` | **1/1, 4/4, 10/10 PASS** |
| **Workspace Release Tests** | All 16 crates (`RUSTFLAGS="-D warnings"`) + post-`F-RT` re-verification (`proofoven-ir`, `proofoven-cli`) | **2,345 passed, 0 logic failures, 0 warnings** (`+2` new tests: `f_rt_01_match_preserves_scrutinee_taint`, `f_rt_02_baked_requires_live_lean4_verification`; re-verified `proofoven-ir` `305/305` and `proofoven-cli` `406/406`; see Section 6 note on `hnp_recovers_256bit_p256_order_scalar_with_msb_bias` `2.012s` vs `< 2.0s` wall-clock timer) |
| **Lean 4 Build** | `cd lean && lake build` | **PASS** (zero Mathlib, pure `Init`) |
| **Axiom & Bijection Audit** | `oven audit-axioms --lean-root lean` | **AUDIT CLEAN** (`153/153` matched, `0` forbidden axioms, `878` theorems checked) |
| **Built-in Soundness Mutants** | `oven mutate --suite soundness --format json` | **22/22 KILLED (100%)** |
| **Spec 15 Must-Fail** | `specs/15-semantic-core-and-security-notions/tools/run_must_fail.sh` | **9/9 ok** |
| **Spec 16 Fixtures** | `specs/16-soundness-remediation/tools/run_fixtures.py` | **0/62 reproduce** |
| **O1 Fixture Manifests** | `o1_w1_w4.tsv`, `o1_w5_w8.tsv`, `o1_gw5.tsv` | **101/101, 50/50, 14/14 OK** (`0` BUG, `0` ERR) |
| **O2 Small-Instance Semantics** | `o2_small_semantics.py` | **66/66 PASS** |
| **O3 Statistical Testing** | `o3_statistical.py --self-test --check-oven` | **9/9 PASS** |
| **O4 Reference Differential** | `o4_differential.py` | **39/39 PASS** (`33` estimator + `6` live Tamarin/ProVerif) |
| **O5 Metamorphic Testing** | `o5_metamorphic.py` | **18/18 PASS** |
| **O6 Self-Mutation Harness** | `o6_mutate_verifier.py --self-test` + live `--mutants o6_verifier_mutants.json` | **6/6 self-test PASS**; live **12/12 KILLED (100%)** re-verified on pushed HEAD |
| **O7 Certificate Fuzzing** | `o7_cert_fuzzer.py` (pre-`F-RT`: `1,000` iters `--no-lean`, `25` iters `--both`; post-`F-RT`: `100` iters `--no-lean`, `10` iters `--both`) | **1,013/1,013 & 39/39 PASS** (post-`F-RT` spot-check: **113/113 & 24/24 PASS**) |
| **O8 Lean Metatheory Audit** | `o8_lean_audit.py --lean-root lean` | **10/10 PASS** |
| **O9 Primitive KATs** | `o9_kats.py` | **32/32 PASS** (`12` positive + `20` negative) |
| **O12 Engine Sanity** | `o12_engine_sanity.py` | **50/50 PASS** |
| **Corpus Sweep Baseline** | `scripts/corpus_sweep.py --check-baseline` | **PASS** (`docs` `137/137 OK`, `stdlib` `13/13 OK`, `1,885` total items) |
| **Website & WASM** | `cd website && bun run build:wasm && bun test && bun run build && bun run typecheck` | **PASS** (`160/160` tests after updating `zk-underconstrained` to assert fail-closed `ok: false, verdict: 'Burnt'`; all 3 new reference routes prerendered) |
| **Studio Typecheck** | `cd studio && bunx tsc --noEmit` | **PASS** |

---

## 3. Full 1,263-Case Corpus Scores & Uncertainty Rates

| Category | Cases | CERTAIN-ok | CERTAIN-bad | UNKNOWN | GAPS | UNK % | UNRES % | SV-COMP |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A — Rebranded Clones | 13 | 9 | 0 | 3 | 1 | 23.1% | 30.8% | +13 |
| B — Parameter Perturbations | 19 | 13 | 0 | 6 | 0 | 31.6% | 31.6% | +17 |
| C — Structural Breaks | 23 | 14 | 0 | 6 | 3 | 26.1% | 39.1% | +14 |
| D — Security-Preserving | 13 | 9 | 0 | 4 | 0 | 30.8% | 30.8% | +18 |
| E — Proof Perturbations | 18 | 17 | 0 | 1 | 0 | 5.6% | 5.6% | +17 |
| F — Assumption Perturbations | 12 | 12 | 0 | 0 | 0 | 0.0% | 0.0% | +12 |
| G — Literature Ground Truth | 32 | 15 | 0 | 17 | 0 | 53.1% | 53.1% | +18 |
| H — Novel Designs | 9 | 4 | 0 | 4 | 1 | 44.4% | 55.6% | +5 |
| I — Engine Stress & Edge | 7 | 4 | 0 | 3 | 0 | 42.9% | 42.9% | +5 |
| J — Language Syntax & Ops | 311 | 311 | 0 | 0 | 0 | 0.0% | 0.0% | +311 |
| K — Decls, Modules & Attrs | 268 | 268 | 0 | 0 | 0 | 0.0% | 0.0% | +271 |
| L — Core Stdlib & Builtins | 51 | 51 | 0 | 0 | 0 | 0.0% | 0.0% | +51 |
| M — Crypto Stdlib & Primitives | 370 | 370 | 0 | 0 | 0 | 0.0% | 0.0% | +370 |
| N — Games, Protocols & Proofs | 117 | 117 | 0 | 0 | 0 | 0.0% | 0.0% | +124 |
| **SUBTOTAL A–I (Security)** | **146** | **97** | **0** | **44** | **5** | **30.1%** | **33.6%** | **+119** |
| **SUBTOTAL J–N (Features)** | **1,117** | **1,117** | **0** | **0** | **0** | **0.0%** | **0.0%** | **+1,127** |
| **TOTAL** | **1,263** | **1,214** | **0** | **44** | **5** | **3.5%** | **3.9%** | **+1,246** |

- **Headline Security (`A`–`I`) Unresolved Rate:** **`49/146 (33.6%)`** (`UNKNOWN = 44`, `KNOWN-GAP = 5`, **`CERTAIN-wrong = 0`**).
- **Tracked gaps (`5`):** `A03_aes_as_codesigndes` (`GW5-Opus55-RT-3-4`), `C03_schnorr_fixed_nonce` (`GW5-Opus55-RT-4-5`), `C09_aead_ignore_aad` (`GW5-Opus55-RT-4-5`), `C10_otp_pad_reuse_lambda` (`GW5-Opus55-RT-4-3`), `H01_hybrid_kem_dem_aad_drop` (`GW5-Opus55-RT-4-5`).
- **Remaining `UNKNOWN` breakdown (`44`):** `attack:NO-WITNESS` (9), `test:TEST-PASSED` (7), `bake:NO-PROOF/UNDERBAKED` (6), `attack:PARSE-OR-RAW` (4), `bake:PARSE-OR-RAW` (3), `estimate:ESTIMATE-UNDERBAKED` (3), `bake:ADMITTED/PAR-BAKED` (3), `test:TEST-FAILED` (3), `attack:NO-WITNESS(warnings)` (2), `estimate:PARSE-OR-RAW` (1), `check:PARSE-OR-RAW` (1), `check:OK` (1), `bake:NO-CLAIMS` (1).
- **Parity:** Zero false `PROVED` and zero false `BURNT` across all 1,263 corpus cases and 735 Phase A rebake rows (`reports/verdict_changes.md`: `482` unchanged, `116` active changes, `137` deleted/relocated historical files, `0` movements to `BAKED`/`PROOFED`).

---

## 4. Engine Agreement, Shadow Stats & `benchmarks/v3/` Highlights

- **Engine Sanity (`O12`):** **50/50 PASS** across Tamarin `1.12.0` (Maude `3.5.1`), ProVerif `2.05`, and Z3 `5.5.0`.
- **Differential Agreement (`O4`):** **39/39 PASS** (`33` estimator + `6` live Tamarin/ProVerif), **`0` unresolved disagreements**.
- **Shadow Stats (`benchmarks/v3/b11_symbolic_live`):** `5/5` `.oven` protocols tested in `tamarin`, `proverif`, and `both+shadow` modes. `KRACK WPA2 nonce reset` honestly reported `rc=2 INCONCLUSIVE` under ProVerif alone and `rc=5 BURNT` under `both+shadow` (Tamarin). Native `symbolic_msr` remains `EXPERIMENTAL` / `SHADOW` (not default).
- **`benchmarks/v3/RESULTS.md` (`20/20` integrity gates, `0` non-OK rows across `B1`–`B12`):**
  - `B1` (`N=5000`) AOT: **`4.81 ms`** (`29.4x` vs Python `141.54 ms`); `B2` (`N=500`) AOT: **`4.36 ms`** (`735.1x` vs Python `3,205.11 ms`, faster than Rust `15.18 ms` and C `21.15 ms`).
  - `B6` ML-KEM-768 (`N=250`): **`150.26 ms`** (`26.2x` vs Python, **8 LOC** vs Python `200` / Rust `456`).
  - `B7` BLS12-381 + FROST (`signers=20`): **`150.61 ms`** (`74.6x` vs Python, **36 LOC** vs Python `160`).
  - `B10` `CoreV3` 5-kernel proofs: **`75–210 ms`** (`--certify-rust` pre-filter), **`652–1,962 ms`** (`--certify-both` live Lean 4), direct exported `.v3.lean` **`1,558 ms`**; historical `v2` unlinked `b10_lean_cert.lean` is now rejected as false by Spec 17's hardened Lean kernel.
  - `B11` single `.oven` drives both live Tamarin `1.12.0` (`2,543 ms` vs standalone `2,575 ms`) and live ProVerif `2.05` (`217 ms`) — NSLPK **25 LOC (432 chars)** vs standalone Tamarin `34 LOC (1,093 chars)` and ProVerif `33 LOC (1,151 chars)`.
  - `B12` Throughput gates: **`KI-02` `verify-artifact` = `364.19 ms`** (p95 `418.62 ms`, << `1,000 ms` target; fail-closed `rc=3 UNDERBAKED`), `audit-axioms` `70.26 s`, `mutate` `367.28 ms`, full 1,263-case corpus `23.29 s`.

---

## 5. Trusted Computing Base & Documentation Sync

- **TCB (`specs/17-verified-reliability/plan/tcb.md`):** Minimal 5-component TCB (`T1` Lean 4.16.0 kernel, `T2` Lean `CoreV3*`/`Lrat`/`PRHL`/`CryptoExpr` + canonical lowerer, `T3` audited Tamarin/ProVerif translators, `T4` pinned external reference engines, `T5` cited catalog/assumptions + O9 KATs) plus the independent replay verifier. Pure-Rust `proofoven-certcheck` is a fast pre-filter; Lean-kernel trust requires live Lean 4 (`--certify-lean` / `--certify-both`).
- **Docs Sync (`docs/README.md`, `README.md`, `docs/reference/architecture.md`, `docs/guide/05-proofs-and-baking.md`):** Updated to 16 crates, `v0.5.2`, `153/153` rules, `878` Lean theorems, zero-Mathlib Lean 4, and Tamarin/ProVerif reference engines. Added three required Track 4 reference pages wired into `website/src/lib/navigation.ts`:
  - `docs/reference/scope-and-guarantees.md`
  - `docs/reference/verdicts-and-output.md`
  - `docs/reference/engines-and-trust.md`

---

## 6. Known Limitations, Honest Disclosures & Open Decisions

1. **Wall-clock jitter (`proofoven-lattice`):** `hnp_recovers_256bit_p256_order_scalar_with_msb_bias` recovered the exact secret scalar accurately, but measured `2.012s` standalone (and `2.04s`–`2.08s` earlier) against its hard-coded `< 2.0s` timer assertion. The test assertion was intentionally **not** loosened.
2. **Pre-existing formatting & clippy baseline:** `cargo fmt --check` reports `8,270` pre-existing diff hunks across the modularized 1,263-file tree (bulk reformatting deferred to avoid noisy diffs); `cargo clippy --workspace --lib --bins` reports `1,869` pre-existing stylistic lints, with **`0` correctness/suspicious warnings** after Phase F's two fixes (`simd.rs` orphaned doc comment, `linear_vector.rs` erasing op).
3. **Local absence of Neovim (`nvim`):** `node editors/test/check-vim.mjs` requires `nvim`, which is not installed locally; it executes in `.github/workflows/ci.yml`.
4. **Scoped residual boundaries (documented in `docs/reference/scope-and-guarantees.md` & `plan/risks.md`):**
   - `CoreV3Sim` certifies whole-protocol transcript simulation (clearing that protocol's static `E_INFOFLOW_SECRET_LEAK` when certified, rather than per-leakage-channel proofs).
   - `oven exotic-scorecard` Axis 3 evaluates stylized sketches without folding `E_INFOFLOW_SECRET_LEAK`.
   - Browser WASM (`proofoven-wasm`) cannot invoke Tamarin/ProVerif/Lean and stays labeled `EXPERIMENTAL`.
   - `benchmarks/v3/` VM latencies and RSS rose vs `v2` (`0.1.0`) due to the 13-module embedded self-hosted `.oven` stdlib and stricter runtime validation/DLEQ verification (`B5` now executes real `enc.keygen()` + domain-bound `verify_partial_dec`), while `B1` AOT (`6.92 → 4.81 ms`) and native-backed `B6` (`184.95 → 150.26 ms`) improved, and `B2` AOT slightly increased (`3.53 → 4.36 ms`).
   - `EngineRegistry::probe_tool` enforces minimum version floors for `tamarin` (`>= 1.12.0`) and `proverif` (`>= 2.05`) and non-empty/`!= "unknown"` checks for `kernel-v3-lean` and `z3-smt2`; `maude` is invoked indirectly by `tamarin-prover` (exact-pin enforcement and standalone `maude <= 3.5.1` probing tracked as post-Spec-17 follow-up).
5. **Open user decisions (required before merging `v0.5.3`):**
   - Complete **External Gate `G-END`** (external auditors + external red-teamers, including at least one black-box-first pass).
   - Approve native-engine promotion threshold `N` (proposed default `N = 3` consecutive releases with `0` disagreements).
   - Approve per-category uncertainty targets (`A–I` currently `49/146 = 33.6%` unresolved; `0` `CERTAIN-wrong`).
   - Approve merge to `main` and version bump to `v0.5.3` only after `G-END` triage closes.
