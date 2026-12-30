# Spec 17 — Gate `G-W1` External Red-Team Triage & Structural Remediation Report

- **Branch:** `spec17-verified-reliability`
- **Scope:** Wave W1 (Trust Base & Proof Kernel: Lean 4 kernel/metatheory, `proofoven-certcheck` V1/V2/V3/V3Correct, `proofoven-rewrite`, `proofoven-prover` lowering/bound algebra/estimator, `proofoven-lean-bridge` V3 semantic lowering & `oven audit-axioms`, `proofoven-ir` Stage 1 validation, `proofoven-cli` `--source` binding)
- **External Red-Team Reports Triaged (6 reports across 3 independent models, all archived untouched under `specs/17-verified-reliability/red_team/`):**
  1. `specs/17-verified-reliability/red_team/Claude_Opus_5_5_Findings_G-W1.md` — **8** findings (Round 1)
  2. `specs/17-verified-reliability/red_team/DeepSeek_V4_1_Flash_1214_Findings_G-W1.md` — **5** findings (Round 1) + **4** findings (Round 2)
  3. `specs/17-verified-reliability/red_team/Gemini_Carbon_Findings_G-W1.md` — **12** findings (Round 1)
  4. `specs/17-verified-reliability/red_team/Gemini_Carbon_Findings_G-W1_R2.md` — **9** findings (Round 2)
  5. `specs/17-verified-reliability/red_team/Gemini_Carbon_Findings_G-W1_R3.md` — **9** findings (Round 3)
  6. `specs/17-verified-reliability/red_team/Claude_Opus_5_5_Findings_G-W1_R2.md` — **9** findings (+ §1.2 `audit-axioms` generalization) (Round 2)
- **Total External Findings Processed:** **56** raw wins (`25` Round 1 + `9` Carbon R2 + `9` Carbon R3 + `4` DeepSeek R2 + `9` Opus R2 + generalized checker/soundness theorem pinning) — **100% fixed structurally at root cause, 0 deferred, 0 case-specific patches**.

---

## 1. Round 1 External Findings (`25` Wins -> `14` Structural Root-Cause Classes `G1`–`G14`)

Commits: `0cf394d`, `76b2091` (Track A), `11b7db9` (Track B), `ea3232a` (Track C), `cbef029` (Track D), `40ad78a` (seams + `G14` Ideal output refinement).

| Class | External IDs | Root-Cause Structural Fix | Key Files | Regression Coverage |
|---|---|---|---|---|
| `G1` | Opus `RT-1-1a/b`, `RT-4-2`; Carbon `RT-1-1` | Span-free AST equality (`stmts_eq_ignore_span`); stdlib shadowing checks across V3 Slices 1–4; semantic validation of local DEM (`OT_IND`) & KEM (`IND_CPA`) assumptions | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs`, `certcheck_v3_slices234.rs` | `w1p2_cli_security_tests::gw1_g1_*` |
| `G2` | Carbon `RT-1-4`, `RT-2-5` | Added `theorem_name` and `notion_name` to `ProofCertificateV3Hybrid` (Rust, Lean `CoreV3Hybrid.lean`, BLAKE3 payload); Slice 4 enforces `notion_name == "IND_CPA"` | `lean/ProofOven/Kernel/CoreV3Hybrid.lean`, `compiler/crates/proofoven-certcheck/src/core_v3_hybrid.rs`, `certcheck_v3_slices234.rs` | `core_v3_hybrid_tests`, `w1p2_cli_security_tests::gw1_g2_and_g3_*` |
| `G3` | Carbon `RT-2-5` | Enforced strict 1-to-1 per-theorem consumed certificate matching in V3 `--source` binding | `compiler/crates/proofoven-cli/src/bake.rs` | `w1p2_cli_security_tests::gw1_g2_and_g3_*` |
| `G4` | Opus `RT-4-3a/b`; Carbon `RT-1-2`, `RT-1-5` | True simulation dataflow verification for Slice 4 `R_KEM`/`R_DEM` and Slice 2 `R_Mac` | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs` | `w1p2_cli_security_tests::gw1_g4_*` |
| `G5` | Carbon `RT-1-3` | Replaced 4-point mod-7 probe in Slice 3 `validate_sim_honest_outputs` with universal symbolic `AffineModQ` identity checking + exhaustive `Z_q^k` verification (`q <= 64, q^k <= 4096`), failing closed beyond | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs` | `w1p2_cli_security_tests::gw1_g5_*` |
| `G6` | Opus `RT-2-1a/b`; DeepSeek `RT-GW1-4` | Ported V2's `reductionSymTermsOk` symbolic dominance invariant into V1 `HopProof.lean` & `hop.rs` | `lean/ProofOven/Kernel/HopProof.lean`, `compiler/crates/proofoven-certcheck/src/hop.rs` | `w1p2_regression_tests`, `HopProofV2TrustBaseTest.lean` |
| `G7` | Opus `RT-2-2`; DeepSeek `RT-GW1-5`; Carbon `RT-2-1` | Canonical V1 re-synthesis under `--source` binding every hop's `CryptoExprEquiv`/`Reduction` endpoints and rejecting empty/non-standard `axioms` | `compiler/crates/proofoven-cli/src/bake.rs` | `w1p2_cli_security_tests::gw1_g7_*` |
| `G8` | Opus `RT-2-3` | Added standalone `validate_trusted_instance_v3` prime-order group registry check in `core_v3.rs::check_cert_v3` | `compiler/crates/proofoven-certcheck/src/core_v3.rs` | `core_v3_soundness_tests` |
| `G9` | Carbon `RT-2-2`, `RT-2-3` | Path-sensitive `callee_is_closed` / `calleeIsClosed` + unified Rust/Lean `inline_oracle_at` footprint disjointness; canonical DDH generator closed as `Sym("g")` | `lean/ProofOven/Kernel/GameIr.lean`, `compiler/crates/proofoven-certcheck/src/game_ir.rs` | `v2_soundness_tests`, `v2_differential_tests` |
| `G10` | Carbon `RT-2-4` | Enforced metavariable closedness (`all_free_metas_bound`) in `apply_rule_root`; split `fresh_frame`/`unused_frame`; closed `rw_agm_linear_rep_expand` (`srs_gen`/`srs_tau`) | `lean/ProofOven/Kernel/CryptoExpr.lean`, `compiler/crates/proofoven-certcheck/src/crypto_expr.rs`, `proofoven-rewrite/src/{lang,rules,engine}.rs` | `phase7_mega_differential_tests` (306/306), `w1p2_regression_tests` |
| `G11a`–`d` | Opus `RT-4-1a/b`; DeepSeek `RT-GW1-1/2`; Carbon `RT-4-1` | Full `lean4checker`-grade `Lean.Environment.replay` over all non-sysroot constants; `findOLean`/`findSysroot` realpath provenance; `ProofOven.Kernel.*` import stratification; global `@[csimp]`/`@[implemented_by]`/`@[extern]` audit; unified `hashes >= 0` raw-string lexer | `compiler/crates/proofoven-lean-bridge/src/audit.rs` | `w1p2_audit_and_v2_tests::g11*` |
| `G12` | DeepSeek `RT-GW1-3` | Fail-closed positive group typing + forward `group_vars`/`non_group_vars` propagation in `game_lower.rs` (plus 2 canonicalizer idempotence fixes) | `compiler/crates/proofoven-prover/src/game_lower.rs` | `gw1_track_b_soundness_tests::g12_*` |
| `G13` | Carbon `RT-5-1` | Added `reversed: bool` to `HopEvidence::CryptoExprEquiv` (`hop.rs`, `HopProof.lean`), `RewriteProofTrace`, `ReductionEndpointTraceIR`, and bridge emission (`E.symm`) | `lean/ProofOven/Kernel/HopProof.lean`, `proofoven-certcheck/src/hop.rs`, `proofoven-rewrite`, `proofoven-lean-bridge/src/{certcheck_bridge,emit}.rs` | `gw1_track_b_soundness_tests::g13_*`, live `--certify-both` |
| `G14` | Opus `RT-7-1` | `assumption_game_min_key_bits` caps classical/quantum bit-security by sampled secret entropy inside declared assumption games (excluding bare idealized `Ideal` outputs such as Goldreich–Levin 1-bit hard-core predicates) | `compiler/crates/proofoven-prover/src/estimator.rs` | `gw1_track_b_soundness_tests::g14_*`, `phase8_self_hosted_cert_tests` |

---

## 2. Round 2 External Findings — Gemini Carbon R2 (`9` Wins)

Commits: `964a188` (Track R2-A), `78bc678` (Track R2-B), `eb0d69c` (Track R2-C).

| External ID | Root-Cause Structural Fix | Key Files | Regression Coverage |
|---|---|---|---|
| `RT2-1-1` | Per-variable SSA value-provenance tracking (`DemGameVal`, `KemGameVal`) capturing provenance immutably at call sites (`A.guess`, `A.distinguish`), defeating dead post-guess overwrites | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs` | `w1p2_cli_security_tests::gw1_r2_rt2_1_1_*` |
| `RT2-1-2` | Monotonic instance-ID provenance (`Coin(id)`, `Msg0/Msg1(choose_id)`, `DemCt/Guess { coin_id, choose_id }`) in `R_KEM` and `R_DEM`, defeating two-coin zero-advantage reductions | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs` | `w1p2_cli_security_tests::gw1_r2_rt2_1_2_*` |
| `RT2-1-3` | Call-site provenance IDs across `HybridPKE.keygen`, `encrypt`, and `decrypt` (blocking `(pk1, sk2)` and mismatched two-`encaps` pairs) | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs` | `w1p2_cli_security_tests::gw1_r2_rt2_1_3_*` |
| `RT2-1-4` | Query-response SSA provenance in `validate_mac_reduction` requiring genuine `A.query()` + `t_q = f(m_q)` + passing genuine oracle tag to `A.forge(...)` | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs` | `w1p2_cli_security_tests::gw1_r2_rt2_1_4_*` |
| `RT2-2-1` | Blocked `private_state` + `OracleCall` aliasing across `BijectiveSample`, `AlphaRename`, `LoopUnroll` (and verified `SwapIndependent`/`DeadAssignElim`) 1-to-1 in Rust and Lean | `lean/ProofOven/Kernel/GameIr.lean`, `compiler/crates/proofoven-certcheck/src/game_ir.rs` | `w1p2_regression_tests`, `HopProofV2TrustBaseTest.lean` |
| `RT2-2-2` | Rejected blank/duplicate identifiers in `params`/`private_state` and aligned `InlineCall` `private_state` merging 1-to-1 between Rust and Lean | `lean/ProofOven/Kernel/GameIr.lean`, `compiler/crates/proofoven-certcheck/src/game_ir.rs` | `w1p2_regression_tests`, `HopProofV2TrustBaseTest.lean` |
| `RT2-2-3` | Audited all 48 forward-erasing rules in the 153-rule table; added `isIndepRejectParam` on `rw_itree_reject_uniform` + purity guards on `rw_aead_aad_mismatch_reject`, `rw_kem_implicit_reject_uniform`, `rw_presample_tape_advance`, `rw_game_dead_assign_elim`, `rw_frame_indep_drop_unused` | `lean/ProofOven/Kernel/CryptoExpr.lean`, `proofoven-certcheck/src/crypto_expr.rs`, `proofoven-rewrite/src/{rules,engine}.rs` | `phase7_mega_differential_tests` (306/306), `w1p2_regression_tests` |
| `RT2-2-4` | Exact 1-to-1 per-case certificate bijection in V1 and V2 `--source` binding | `compiler/crates/proofoven-cli/src/bake.rs` | `w1p2_cli_security_tests::gw1_r2_rt2_2_4_*` |
| `RT2-4-1` | Dynamic `lake env printenv LEAN_PATH` + canonical sysroot filtering + full-workspace `.olean` discovery with `Lean.readModuleData` & kernel replay + removed `Tests/` source-scan exclusion | `compiler/crates/proofoven-lean-bridge/src/audit.rs` | `w1p2_audit_and_v2_tests::rt2_4_1_*` |

---

## 3. Round 3 / Round 2 External Findings — Gemini Carbon R3 (`9`), DeepSeek R2 (`4`), Claude Opus 5.5 R2 (`9` + §1.2)

Commits: `25c22d6` (Track R3-A), `1ffeb46` (Track R3-B), `5aea267` (Track R3-C), `474145f` (Track R3-D), plus Stage 1 `E_DUPLICATE_DECL` in `proofoven-ir/src/typecheck.rs` and `estimator.rs` `eq_ignore_ascii_case`.

| External ID | Root-Cause Structural Fix | Key Files | Regression Coverage |
|---|---|---|---|
| Carbon `RT3-1-1` | Replaced early-return cascade in `collect_party_real_views` with full real-view union; enforced bidirectional honest-output coverage in `validate_sim_honest_outputs` | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs` | `w1p2_cli_security_tests` |
| Carbon `RT3-1-2` | Resolved Slice 1 PKE roles via `canonical_method_role` + aliases (`dec`/`decipher`/`open`) + `@roles(...)`; made `decrypt` mandatory on PKE schemes | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_bridge.rs` | `w1p2_cli_security_tests` |
| Carbon `RT3-1-3` | Stopped `BinOp::Mod` from propagating `LowerShape::Ring(q)` onto enclosing unreduced `+`/`-`/`*`; required genuine typed `Ring(q)` operands + matching return ring context | `compiler/crates/proofoven-lean-bridge/src/correct_v3.rs` | `w1p2_cli_security_tests`, `phase11_wave7_correctness_tests` |
| Carbon `RT3-1-4` | Conservative union across all homonymous declarations in `collect_impure_fns` (`BTreeMap<String, Vec<...>>`) with transitive fixed-point impurity | `compiler/crates/proofoven-prover/src/game_lower.rs` | `gw1_track_b_soundness_tests::rt3_1_4_*` |
| Carbon `RT3-2-1` | Enforced exact canonical role-prefixed `<role>$kp$<id>` in `keyPairMeta`; forbade arbitrary `GameIr` mutation of `$kp$` vars (allowing only canonical `ProjFst`/`ProjSnd` of keygen); added purity guards on rerand rules | `lean/ProofOven/Kernel/{CryptoExpr,GameIr}.lean`, `proofoven-certcheck/src/{crypto_expr,game_ir}.rs`, `proofoven-rewrite/src/{rules,engine}.rs` | `w1p2_regression_tests`, `HopProofV2TrustBaseTest.lean` |
| Carbon `RT3-2-2` | Enforced `GameStmt::Loop` `bound_expr` ↔ `bound_val` consistency (exact canonical match on `LoopUnroll`, plus symbolic `bound_expr` footprint tracking) 1-to-1 in Rust and Lean | `lean/ProofOven/Kernel/GameIr.lean`, `compiler/crates/proofoven-certcheck/src/game_ir.rs` | `w1p2_regression_tests`, `HopProofV2TrustBaseTest.lean` |
| Carbon `RT3-2-3` | Made `listCartesian`/`powCapped` tail-recursive in `CoreV3Correct.lean`; aligned `MAX_EXHAUSTIVE_LIST_LEN = 64` identically in Rust & Lean; return exit code `4` + `E_CERTCHECK_LEAN_DIVERGENCE` on `!agreed` in `scheme_correct.rs` | `lean/ProofOven/Kernel/CoreV3Correct.lean`, `proofoven-certcheck/src/core_v3_correct.rs`, `proofoven-cli/src/scheme_correct.rs` | `core_v3_correct_tests`, `CoreV3CorrectTest.lean`, `w1p2_cli_security_tests` |
| Carbon `RT3-4-1` + Opus §1.2 | Verified compiled `replayedEnv` `ConstantInfo.type` non-triviality for all 153 `RewriteSoundness.<id>_sound` theorems, pinned 16 kernel checkers (rejecting degenerate constant/reflexive defs) & 30 core kernel soundness theorems in `audit.rs`, plus blanket `*_sound` sweep | `compiler/crates/proofoven-lean-bridge/src/audit.rs` | `w1p2_audit_and_v2_tests::rt3_4_1_*` |
| Carbon `RT3-7-1` | Required strict positivity on symbolic hybrid ranges in `try_extract_hybrid_multiplier`; enforced universal `has_negative_term()` check on all inferred hop losses; enforced `main_hops`/case endpoint reachability even when `saw_case == true` | `compiler/crates/proofoven-prover/src/{bound_algebra,prover}.rs` | `gw1_track_b_soundness_tests::rt3_7_1_*` |
| DeepSeek `RT-GW1-6` | Tagged all non-group parameter types (`Int`, structs, untyped) in `non_group_vars`; restricted `field.<gen>` group classification to declared `TopDecl::Algebra` bases (`FileLowerContext`) | `compiler/crates/proofoven-prover/src/{game_lower,prover}.rs` | `gw1_track_b_soundness_tests::rt_gw1_6_*` |
| DeepSeek `RT-GW1-7` | Collected all user-defined `TopDecl::Fn`/`SBox` names in `FileLowerContext::user_defined_fns` and namespaced colliding heads (`user_fn.<name>`) instead of dispatching to builtin crypto ops | `compiler/crates/proofoven-prover/src/{game_lower,prover}.rs` | `gw1_track_b_soundness_tests::rt_gw1_7_*` |
| DeepSeek `RT-GW1-8` + Opus `R2-1` | Unified `Stmt::Assign` and `Stmt::Recv` in `validate_mac_reduction`; updated `Stmt::Sample` to call `clear_var` on all pattern-bound identifiers; audited all Slice 4 validators | `compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs` | `w1p2_cli_security_tests` |
| DeepSeek `RT-GW1-9` | Bound `Reduction.adversary_name` (and audited all `HopEvidence` fields) in `bind_hop_evidence_v1` | `compiler/crates/proofoven-cli/src/bake.rs` | `w1p2_cli_security_tests` |
| Opus `R2-2` | Rejected duplicate (case-insensitive) game names inside `assumption` in both Stage 1 (`E_DUPLICATE_DECL` in `proofoven-ir/src/typecheck.rs`) and V3 validators (`certcheck_v3_bridge.rs`, `certcheck_v3_slices234.rs`) | `compiler/crates/proofoven-ir/src/typecheck.rs`, `proofoven-lean-bridge/src/{certcheck_v3_bridge,certcheck_v3_slices234}.rs` | `w1p2_cli_security_tests` |
| Opus `R2-3`, `R2-4` | `infer_var_bits`/`inferVarBitsRev` stops at `OracleCall`; `BijectiveSample` blocks any free param `fv ∈ (fwd ∪ inv) \ {param}` whenever `rest` contains an `OracleCall` (regardless of caller `private_state`) | `lean/ProofOven/Kernel/GameIr.lean`, `compiler/crates/proofoven-certcheck/src/game_ir.rs` | `w1p2_regression_tests`, `HopProofV2TrustBaseTest.lean` |
| Opus `R2-5` | Strengthened `isIndepRejectParam` / `is_indep_reject_param` to require closed & pure argument (`!hasSample arg && isClosedExpr [] arg`, zero free variables) | `lean/ProofOven/Kernel/CryptoExpr.lean`, `proofoven-certcheck/src/crypto_expr.rs`, `proofoven-rewrite/src/{rules,engine}.rs` | `w1p2_regression_tests`, `phase7_mega_differential_tests` |
| Opus `R2-6` | Implemented exact `natBitLen` and `DEFAULT_MAX_RAT_BITS = 4096` bit-length limit in `HopProof.lean` and `HopProofV2.lean` for 1-to-1 Rust ↔ Lean parity | `lean/ProofOven/Kernel/{HopProof,HopProofV2}.lean` | `HopProofV2TrustBaseTest.lean`, `v2_differential_tests` |
| Opus `R2-7`, `R2-8` | Replaced first-match `.find` & prefix collision in V1/V2 `--source` binding with ordinal `ExpectedCertSlot` 1-to-1 bijection | `compiler/crates/proofoven-cli/src/bake.rs` | `w1p2_cli_security_tests` |
| Opus `R2-9` | `verify_correct_source_binding` rejects uncovered `ir.theorem_items` so correctness-only `ProofCertificateV3Correct` cannot masquerade as covering security theorems | `compiler/crates/proofoven-cli/src/scheme_correct.rs` | `w1p2_cli_security_tests` |

---

## 4. Final Post-Merge Verification Matrix

| Check | Result | Notes |
|---|---|---|
| `cd lean && lake build` | **PASS** | 37/37 jobs, 0 errors, 0 warnings, 0 `sorry` |
| `lake env lean Tests/HopProofV2TrustBaseTest.lean` | **PASS** | 0 errors, 0 forbidden axioms |
| `lake env lean Tests/CoreV3CorrectTest.lean` | **PASS** | ONLY `[propext, Quot.sound]`, `ListOf(Nat(1), 10000)` cleanly rejected without stack overflow |
| `oven --format plain audit-axioms` | **CLEAN** | `153/153 MATCHED`, `0` forbidden axioms, `877` theorems checked, full `Lean.Environment.replay`, 16 pinned checkers, 30 pinned kernel soundness theorems, dynamic `LEAN_PATH` + `readModuleData` |
| `proofoven-ir` (`wave0_registry_parity_tests`) | **4/4 PASS** | Diagnostic registry & `docs/reference/diagnostics.md` parity |
| `proofoven-certcheck` (`core_v3_correct`, `v2_soundness`, `w1p2_regression` + full crate) | **209/209 PASS** | 0 failures |
| `proofoven-rewrite` | **31/31 PASS** | `egg_robustness_tests` (23) + `phase6_relational_egglog_tests` (8) |
| `proofoven-prover` (all 18 test suites) | **164/164 PASS** | Including `gw1_track_b_soundness_tests` (8/8) & `wave5_resolved_estimator_tests` (12/12) |
| `proofoven-lean-bridge` (W1/R3/differential/audit suites) | **28/28 PASS** | Includes 306/306 live Lean vs Rust 153-rule parity, V2 10k Rust + 120 Lean fuzz, all 6 `RT2-4-1` + 6 `RT3-4-1` live audit tests |
| `proofoven-cli` (W1/V1/V2/V3/Correct/Self-Hosted suites) | **54/54 PASS** | Includes `w1p2_cli_security_tests` (23/23), `phase8_self_hosted_cert_tests` (all 12 modules `--certify-both`), Spec 15 Must-Fail (9/9) |
| Oracle `O1` (`--wave W1`) | **38/38 OK** | `0 BUG, 0 ERR` |
| Oracle `O2` (`o2_small_semantics.py`) | **29/29 PASS** | Exact `fractions.Fraction` differential vs `oven roast` |
| Oracle `O6` (`o6_mutate_verifier.py --self-test`) | **6/6 PASS** | Verifier mutation harness integrity verified |
| Oracle `O7` (`o7_cert_fuzzer.py`) | **27/27 PASS** | Adversarial certs + 18 seeded property mutations |
| Oracle `O8` (`o8_lean_audit.py`) | **10/10 PASS** | Independent Lean AST scan + live metatheory non-vacuity + live audit bypass probes |
| 103-Case Corpus (`corpus/run.py`) | **SV-COMP `−464`** | `61 CERTAIN-ok`, `17 CERTAIN-bad` (all Waves W2–W5 scope), `25 UNKNOWN`, `0` false `BURNT`, `0` regressions |
