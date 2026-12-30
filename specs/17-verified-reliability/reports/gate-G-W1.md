# External Review Gate Report — `G-W1` (Wave W1: Trust Base & Proof Kernel)

- **Gate ID:** `G-W1`
- **Branch:** `spec17-verified-reliability`
- **Reviewed Code Commit:** `af0e8a13ed746f3c7bd9be1ea58775f5102400db` (`af0e8a1`)
- **Binary:** `compiler/target/release/oven` (`v0.5.2`, always invoke with `--format plain`)
- **Lean 4 Toolchain:** Lean 4.16.0 (`lean/`, zero Mathlib dependency)
- **Recommended External Review Prompt:** `specs/17-verified-reliability/red_team_prompt.md`
- **Findings Output Path:** `specs/17-verified-reliability/red_team/<LLM_MODELNAME>_Findings_G-W1.md`

---

## 1. Scope Completed Since Gate `G-A`

1. **Phase B & Phase C (Oracles & Corpus):**
   - Built independent verification oracles `O1`–`O12` (`specs/17-verified-reliability/oracles/`) and the 103-case labelled benchmark corpus (`specs/17-verified-reliability/corpus/`, Categories A–I).
2. **Wave W1 (Trust Base & Proof Kernel):**
   - Lean 4 proof kernel & metatheory (`lean/ProofOven/**`), including the 153-rule canonical rewrite table, `GameIr` / `HopProof` / `HopProofV2`, `CoreV3` (Slices 1–4), `CoreV3Correct`, `Lrat`, and `AxiomAudit`.
   - Pure-Rust certificate verifiers (`compiler/crates/proofoven-certcheck/`): V1, V2, V3 (IND-CPA/DDH, EUF-CMA/MAC, Simulation, Hybrid KEM-DEM), Tier D `CoreV3Correct`, and strict JSON pre-scanning.
   - Lean 4 bridge & axiom auditor (`compiler/crates/proofoven-lean-bridge/`): Rust↔Lean differential certification and `oven audit-axioms`.
   - L3 game-hopping prover, typed lowering, rewrite engine, and exact bound algebra (`compiler/crates/proofoven-rewrite/`, `compiler/crates/proofoven-prover/`).
   - CLI Stage 4 certification and `oven verify-cert --source` binding (`compiler/crates/proofoven-cli/`).
   - 4 internal adversarial red-team rounds completed prior to this gate.

---

## 2. Measured Oracle, Manifest & Test Results (at `af0e8a1`)

| Suite / Oracle | Command | Result |
|---|---|---|
| Lean 4 build | `cd lean && lake build` | **37/37 PASS** (0 errors, 0 warnings, 0 `sorry`) |
| Axiom & Bijection Audit | `oven --format plain audit-axioms` | **CLEAN (exit 0)** — `153/153` rules MATCHED, `0` forbidden axioms, `874` theorems audited |
| `O1` Wave W1 Regressions | `python3 specs/17-verified-reliability/oracles/run_o1.py --wave W1` | **38/38 OK** (`0 BUG`, `0 ERR`) |
| `O2` Exact Small Semantics | `python3 specs/17-verified-reliability/oracles/o2_small_semantics.py` | **29/29 PASS** |
| `O6` Mutation Harness Self-Test | `python3 specs/17-verified-reliability/oracles/o6_mutate_verifier.py --self-test` | **6/6 PASS** |
| `O7` Certificate Fuzzer | `python3 specs/17-verified-reliability/oracles/o7_cert_fuzzer.py` | **27/27 PASS** |
| `O8` Lean Metatheory & Audit | `python3 specs/17-verified-reliability/oracles/o8_lean_audit.py` | **10/10 PASS** |
| Spec 15 Must-Fail Fixtures | `cargo test --release -p proofoven-cli --test slice1_cli_v3_e2e_tests --test slices234_cli_v3_e2e_tests` | **9/9 OK** (`0` false `BAKED`) |
| Spec 16 Soundness Fixtures | `python3 specs/16-soundness-remediation/tools/run_fixtures.py` | **0/62 bugs** |
| Core Rust Kernel & Prover Tests | `proofoven-ir`, `proofoven-certcheck` (195/195), `proofoven-rewrite`, `proofoven-prover`, `proofoven-lean-bridge` (306/306 live rule parity, 7/7 V2 diff, 3/3 audit) | **100% PASS (0 failures)** |
| CLI W1 E2E & Security Tests | `phase2_v1` (9), `phase8_self_hosted` (3), `slice1_v3` (7), `slices234_v3` (6), `phase11_wave7` (10), `w1p2_cli_security` (4) | **39/39 PASS** |
| 103-Case Labelled Corpus | `python3 specs/17-verified-reliability/corpus/run.py` | **SV-COMP `−464`** (up from `−549` baseline: `61` CERTAIN-ok, **`0` false `BURNT`**, `17` remaining CERTAIN-wrong all in Waves W2–W5) |

---

## 3. Focus Areas for External Red-Teamers

Focus on **certificates, proof checking, and the Wave W1 trust base**:

1. **Forged or mutated certificates (`oven verify-cert` with and without `--source`, `--rust`, `--lean`, `--both`):**
   - V1 (`ProofCertificateV1`), V2 (`ProofCertificateV2`), V3 Slices 1–4 (`CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`), and Tier D `ProofCertificateV3Correct`.
   - JSON serialization edge cases (duplicate keys, unicode escapes, BOM, trailing bytes, oversized/deep payloads, JSON arrays vs objects, metadata tampering, partial multi-theorem `--source` binding, rigor-level mismatches).
2. **Rust ↔ Lean 4 kernel parity & metatheory soundness (`proofoven-certcheck` ↔ `lean/ProofOven/Kernel/**` & `Metatheory/**`):**
   - Discrepancies between pure-Rust `--rust` and live Lean 4 `--both`.
   - Soundness of the 153-rule `CryptoExpr` rewrite table, `GameIr` pRHL steps (`AlphaRename`, `DeadAssignElim`, `SwapIndependent`, `BijectiveSample`, `ExprRewriteAt`, `InlineCall`, `LoopUnroll`, `BranchCollapse`), `ReductionV2`, `HybridLiftV2`, `CoreV3*` slices, `CoreV3Correct` `Exhaustive`/`Algebraic`/`Derived` checkers, and `Lrat`.
3. **Axiom & trust-base auditing (`oven audit-axioms`):**
   - Any Lean 4 mechanism (`axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, macros, lexer tricks, unimported files, extra `lakefile.toml` libraries) that slips past `oven audit-axioms`.
4. **L3 game-hopping prover, lowering, rewrite engine & exact bound algebra (`oven bake --level L3 --certify-both`):**
   - False `PROOFED` (or false `BURNT`) on L3 game equivalences, reductions, bit-width/domain mismatches, control-flow/branching/loops/closures/impure functions, or bound-algebra inequalities (`sqrt`, `max`, `min`, `negl`, negative/mixed multipliers, `check_bound`).

---

## 4. Known Open Issues (Out of Scope for `G-W1` — Scheduled in Waves W2–W8)

Do not re-report the following already-tracked issues unless you find a new break inside Wave W1's trust base:

- **Wave W2 (Verdicts & `bake` Pipeline):**
  - Default `bake` UX/verdict formatting and `--no-certify` / `W_ATTACK_INCONCLUSIVE` / Stage 1 verdict folding (`O1` `w2_01`..`w2_14`).
  - Zero-theorem protocol files (`C11`, `C12`, `C13`, `G07`, `G11`, `H03`, `H06`, `I01`) and `zk_tx` unsatisfiable constraints (`I04`) currently reporting `PROOFED` when no L3 theorem is declared.
  - `E05_unlinked_reduction` (`bake` verdict folding).
- **Wave W3 (Concrete Estimator & Lattice):**
  - `B07_group_zp_star_ddh`, `F07_ddh_in_zp_star`, `F08_bdh_on_p256`, `F02_ggh_3072`, `E03_missing_hybrid_factor`, union-bound vs `min`, keyspace caps, MLWE/LWE parameter handling (`O1` `w3_01`..`w3_16`).
- **Wave W4 (L1 Cryptanalysis & ZK/SAT Solvers):**
  - `C14_zk_iszero_underconstrained`, `C15_zk_field_to_bits_and_return_true`, AC4 fixed `pub_0=3` probes, composite-modulus panics, LRAT cipher binding, `reduction_falsify`, RSA/ECDSA target checks (`O1` `w4_01`..`w4_13`).
- **Wave W5 (Symbolic Protocol Engines — reviewed at Gate `G-W5`):**
  - Tamarin Prover / ProVerif engine integration, protocol translation, and symbolic trace/equivalence verification (`O1` `w5_*`).
- **Waves W6–W8 (Frontend, Runtime Evaluator & Peripheral Surfaces):**
  - Syntax/IR typing (`w6_*`), AST↔VM evaluator parity & stdlib crypto KATs (`w7_*`), WASM/LaTeX/LSP/TUI/website/studio (`w8_*`), and pre-existing `gate6_performance_budgets` (~3.4s `verify-artifact stdlib/` runtime).
