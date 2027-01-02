# External Review Gate `G-END` (`reports/gate-G-END.md`)

> **Branch:** `spec17-verified-reliability`
> **Phase F Implementation Commit:** `4976126` (`4976126c4c6b2cbe3dc0254a92296cc9ad937e70`)
> **Binary Version:** `oven 0.5.2` (`compiler/target/release/oven`, 16-crate Rust workspace)
> **Previous External Gate:** `G-W5` (`1c52b08`)
> **Gate Status:** **OPEN — waiting for external auditors and external red-teamers.** Branch is **not** merged to `main` and **not** tagged `v0.5.3`.
> **Workspace Tree Note:** 22 pre-existing concurrent foreign files (`21` under `specs/17-verified-reliability/corpus/{A_clones,C_structural,D_preserving,G_literature,H_novel,I_stress}/` and `specs/17-verified-reliability/plan/corpus.md`) plus untracked `specs/24-general-simulation-and-forking/` remain outside this commit; `git checkout 4976126` (or the `G-END` gate commit) is self-contained.

---

## 1. Pinned Toolchains (Host)

- `rustc 1.101.0 (4fe83d837 2026-12-22)` · `gcc 13.3.0` · `bun 1.5.0` · `Python 3.12.3`
- `Lean v4.16.0` (`lean/lean-toolchain`, pure `Init`, zero Mathlib)
- `tamarin-prover 1.12.0` + `Maude 3.5.1` (subprocess-isolated)
- `ProVerif 2.05` (subprocess-isolated)
- `Z3 5.5.0` (subprocess-isolated)

---

## 2. Changes Since Gate `G-W5` (`1c52b08` → `4976126`)

| Stage / Wave | Commit(s) | Scope |
| :--- | :--- | :--- |
| **G-W5 Batches 5A & 5B** | `551f340`, `64bd55f` | `443/443` reproduced G-W5 entries reconciled into family batches (`FAM-01..34`) across certcheck, Lean kernel, solver, engine, prover, cryptanalysis, syntax, IR, eval, and CLI |
| **Wave C1** | `d78a9a4` | Semantic consolidation: typed `EstimateStatus`, removed 21 quantum clamps, `scheme_roles.rs`, Pattern C name-heuristic removal, restored `v2_differential_tests` floors |
| **Wave C2A / C2B** | `f13172d`, `e0f9818` | Typed `game_lower` IR and budgets, `VerifiedSourceBinding`, `CheckOutcome`/`StageAudit`, `audit.rs` Lean 4.16 hardening, pure-core WASM-compatible `proofoven-pipeline`, `ClaimProvenance`/`ToolchainAudit`, `arch_anti_gimmick_tests` (8 invariants) |
| **Wave C3** | `03babcb` | Alpha-renaming, decoy, determinism, edge-value matrix, 32-case bidirectional Rust↔Lean parity, 40-program grammar-aware differential fuzzer, `O2` brute-force oracle |
| **Phase D** | `cbd9e16` | Hardened `corpus/run.py` (`J–N` never downgrades `CERTAIN-wrong`; headline `A–I` unresolved rate), live `O6` 12/12, 24-entry G-W5 spot-check, `O10`/`O11` reconciliation |
| **Waves C4-T1..T4** | `dbdcbf6`..`35fec22` | Modularization of all 16 crates (`90 → 0` production Rust files `> 1,000` LOC across `1,263` files), `CanonStmt::LoopBarrier`, unified `proofoven-pipeline`, Invariant 9 (`no_prod_rust_file_over_1000_loc`) |
| **Wave W6** | `966df64` | Front-end (`proofoven-syntax`, `proofoven-ir`): `67` + `4` + `19` internal RT fixes |
| **Wave W7** | `3ac6637` | Runtime (`proofoven-eval`, AST↔VM parity, stdlib KATs, `small_bijection`): `70` + `7` + `16` internal RT fixes |
| **Wave W8** | `75b71e8` | Peripheral (`wasm`, `latex`, `cook`, `pantry`, `lsp`, `tui`, `diff`, `exotic`, `kernel`, `website`, `studio`, `editors`) + cross-crate hardening: `39` + `1` + W8 RT rounds |
| **Phase F** | `4976126` | Script/residual cleanup, 2 clippy correctness/suspicious fixes, lowercase enum match irrefutability, docs parity (+ 3 new Track 4 pages), `benchmarks/v3/` (`B1`–`B12`), full validation sweep, 735-row `verdict_changes.md`, WASM rebuild, and 4 final internal RT fixes (`F-RT-01`: `Stmt::Match` scrutinee taint propagation; `F-RT-02`: live Lean 4 required for `OvenVerdict::Baked` across `bake`/`verify-artifact`/`mutate`; `F-RT-03`: `engines-and-trust.md` version-probe alignment; `F-RT-04`: `toolchain_audit`/`verify-cert`/`workers` V3 wording + `docs/cli/commands.md` sync) |

---

## 3. Verified Suite, Oracle, Corpus & Benchmark Numbers

| Suite / Oracle | Result |
| :--- | :--- |
| **Release Build** (`RUSTFLAGS="-D warnings"`) | PASS (`0` warnings) |
| **WASM Check** (`proofoven-wasm`, `wasm32-unknown-unknown`) | PASS (`0` warnings) |
| **LOC Ceiling** (`scripts/check_loc_ceiling.py --check-max 1000`) | PASS (`1,263/1,263 <= 1,000` LOC) |
| **Anti-Gimmick Invariants** (`arch_anti_gimmick_tests`) | `9/9` PASS |
| **Keyword Parity** (`scripts/sync_keywords.py --check`) | PASS (`26` hard, `32` decl, `75` contextual, `9` op words, `9` scheme kinds) |
| **Workspace Release Tests** (16 crates, `RUSTFLAGS="-D warnings"`) | `2,345` passed, `0` logic failures, `0` warnings (post-`F-RT`: `proofoven-ir` `305/305`, `proofoven-cli` `406/406`) |
| **Lean 4 Build** (`cd lean && lake build`) | PASS (zero Mathlib, pure `Init`) |
| **Axiom & Bijection Audit** (`oven audit-axioms --lean-root lean`) | CLEAN (`153/153` matched, `0` forbidden axioms, `878` theorems) |
| **Built-in Soundness Mutants** (`oven mutate --suite soundness`) | `22/22` KILLED (`100%`) |
| **Spec 15 Must-Fail** (`run_must_fail.sh`) | `9/9` ok |
| **Spec 16 Fixtures** (`run_fixtures.py`) | `0/62` reproduce |
| **O1 Fixture Manifests** (`o1_w1_w4`, `o1_w5_w8`, `o1_gw5`) | `101/101`, `50/50`, `14/14` OK (`0` BUG, `0` ERR) |
| **O2 Small-Instance Semantics** (`o2_small_semantics.py`) | `66/66` PASS |
| **O3 Statistical Testing** (`o3_statistical.py`) | `9/9` PASS |
| **O4 Differential Agreement** (`o4_differential.py`) | `39/39` PASS (`33` estimator + `6` live Tamarin/ProVerif) |
| **O5 Metamorphic Testing** (`o5_metamorphic.py`) | `18/18` PASS |
| **O6 Self-Mutation Harness** (`o6_mutate_verifier.py`) | `6/6` self-test PASS; live `12/12` KILLED (`100%`) executed on pushed `G-END` HEAD |
| **O7 Certificate Fuzzing** (`o7_cert_fuzzer.py`) | `1,013/1,013` (`1,000` iters `--no-lean`) & `39/39` (`25` iters `--both`); post-`F-RT`: `113/113` (`100` iters `--no-lean`) & `24/24` (`10` iters `--both`) |
| **O8 Lean Metatheory Audit** (`o8_lean_audit.py`) | `10/10` PASS |
| **O9 Primitive KATs** (`o9_kats.py`) | `32/32` PASS (`12` positive + `20` negative) |
| **O12 Engine Sanity** (`o12_engine_sanity.py`) | `50/50` PASS |
| **Spec 17 Corpus (`1,263` cases, `A`–`N`)** | `1,214` CERTAIN-ok, `0` CERTAIN-bad, `44` UNKNOWN, `5` KNOWN-GAP, SV-COMP `+1,246`; headline `A–I` unresolved **`49/146 (33.6%)`** |
| **735-Row Rebake Diff** (`reports/verdict_changes.md`) | `482` unchanged, `116` active changes, `137` `MISSING` historical files, `0` transitions to `BAKED`/`PROOFED` |
| **Corpus Sweep** (`scripts/corpus_sweep.py`) | `docs` `137/137` OK, `stdlib` `13/13` OK, `--check-baseline` OK (`1,885` total) |
| **Website / WASM / Studio** | `bun run build:wasm` OK, `bun test` `160/160`, `bun run build` OK (3 new reference routes prerendered), `website` & `studio` `tsc --noEmit` OK |
| **Benchmarks v3** (`benchmarks/v3/RESULTS.md`) | `20/20` integrity gates OK, `0` non-OK rows (`B1` AOT `4.81 ms`, `B2` AOT `4.36 ms`, `B6` `150.26 ms` / 8 LOC, `B10` `--certify-both` `652.22–1,961.75 ms`, `B11` Tamarin/ProVerif live, `B12` `KI-02` `verify-artifact` `364.19 ms`) |

Detailed breakdowns live in `specs/17-verified-reliability/reports/final.md`, `specs/17-verified-reliability/reports/verdict_changes.md`, and `benchmarks/v3/RESULTS.md`.

---

## 4. Suggested Focus Areas for External Reviewers

### External Auditors (`specs/17-verified-reliability/audit_prompt.md`)
- End-to-end TCB soundness: Lean 4 `CoreV3*` / `GameIr` / `Lrat` / `CryptoExpr` statements, `audit.rs` environment checks, and Rust↔Lean differential parity.
- Post-`F-RT-02` certification gating across `bake`, `verify-artifact`, `verify-cert`, `mutate --source`, JSON `claim_provenance`, and `stage_audits`.
- Residual identifier/heuristic paths, fail-open defaults, swallowed errors, or cross-command drift outside `proofoven-pipeline`.
- Reference-engine translation fidelity (`proofoven-engines`: Tamarin/ProVerif/Z3), Dolev–Yao replay checks, and `O12` vacuity/defect guards.
- Estimator soundness, provenance citations, keyspace caps, and exact rational bound algebra.
- Documentation claims vs. live implementation across `docs/reference/{scope-and-guarantees,verdicts-and-output,engines-and-trust}.md`.

### External Red-Teamers (`specs/17-verified-reliability/red_team_prompt.md`)
- Per `orchestrator_prompt.md §11.2`, at least one external `G-END` pass must be **black-box first** (run CLI probes without reading source code, record black-box results, then run a separate glass-box pass).
- Try forging `ProofCertificateV1`/`V2`/`V3`/`V3Correct` (including resealed digests, `--source` binding swaps, duplicate JSON keys, Unicode/NBSP identifiers, mixed-theorem files).
- Try evading `F-RT-01` (`Stmt::Match`, tuple/constructor destructuring, nested matches, loops, closures, helpers, module-qualified enum variants) for two-time-pad / nonce reuse / `infoflow` leaks.
- Try obtaining `✓ BAKED` / `Gold / Certified` / `LeanKernelV3` provenance without live Lean 4 or on admitted/opaque/weakened proofs.
- Try triggering silent `PROVED` on Tamarin/ProVerif vacuity, restriction defects, unframed concatenation, KRACK-style nonce resets, or engine disagreements.
- Try breaking `proofoven-eval` / `proofoven-solver` / `proofoven-lattice` / `proofoven-wasm` with edge values, non-prime moduli, tiny parameters, or malformed inputs.

---

## 5. Known Open Issues & Documented Limitations

1. **5 tracked corpus gaps (`KNOWN-GAP`):** `A03_aes_as_codesigndes` (`GW5-Opus55-RT-3-4`), `C03_schnorr_fixed_nonce` (`GW5-Opus55-RT-4-5`), `C09_aead_ignore_aad` (`GW5-Opus55-RT-4-5`), `C10_otp_pad_reuse_lambda` (`GW5-Opus55-RT-4-3`), `H01_hybrid_kem_dem_aad_drop` (`GW5-Opus55-RT-4-5`).
2. **44 `UNKNOWN` security corpus cases** (`A–I` unresolved `49/146 = 33.6%`, `0` `CERTAIN-bad`). Breakdown in `reports/final.md` §3.
3. **Wall-clock timer jitter (`proofoven-lattice`):** `hnp_recovers_256bit_p256_order_scalar_with_msb_bias` recovered the exact secret scalar accurately, measuring `2.012s` standalone (`2.04–2.08s` earlier) against a `< 2.0s` timer assertion (assertion intentionally not loosened).
4. **Pre-existing formatting / clippy baseline:** `cargo fmt --check` (`8,270` pre-existing diff hunks) and stylistic `cargo clippy` (`1,869` pre-existing lints; `0` correctness/suspicious warnings).
5. **`CoreV3Sim` granularity:** Certifies whole-protocol transcript simulation (clearing that protocol's static `E_INFOFLOW_SECRET_LEAK` error) rather than separate per-leakage-channel obligations.
6. **`exotic.rs` Axis 3 scoring:** Evaluates stylized sketches without folding static `infoflow` findings into Axis 3 scoring.
7. **`EngineRegistry` version probing:** Enforces `>= 1.12.0` (`tamarin`) and `>= 2.05` (`proverif`) plus non-empty/`!= "unknown"` checks (`kernel-v3-lean`, `z3-smt2`); `maude` is invoked indirectly by `tamarin-prover` and is not registered as a standalone entry in `EngineRegistry::new()`.
8. **Browser WASM (`proofoven-wasm`):** Cannot invoke Lean 4, Tamarin, or ProVerif; outputs remain `EXPERIMENTAL`.
9. **Local environment:** `nvim` is not installed locally (`editors/test/check-vim.mjs` runs in CI); `Lean v4.16.0` upgrade past upstream `#14576` is tracked in `plan/toolchain.md`.
10. **`benchmarks/v3/` VM latency/RSS vs `v2` (`0.1.0`):** Higher VM baseline reflects the 13-module embedded self-hosted `.oven` stdlib and stricter runtime validation/DLEQ checks (`B5`). `B11` `KRACK WPA2 nonce reset` reports `rc=2 INCONCLUSIVE` under ProVerif alone and `rc=5 BURNT` under Tamarin / `both+shadow`.
11. **8 Lean 4 files & `frontier_advanced.oven` `> 1,000` LOC:** Excluded from the Rust-only `check_loc_ceiling.py` invariant (tracked separately).
