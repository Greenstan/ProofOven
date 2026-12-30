# Spec 17 — Wave W1 Completion Report (Trust Base & Proof Kernel)

- **Branch:** `spec17-verified-reliability`
- **Scope:** Wave W1 Trust Base (`lean/ProofOven/**`, `proofoven-certcheck`, `proofoven-lean-bridge`, `proofoven-rewrite`, `proofoven-prover`, `proofoven-cli` certification & `--source` binding, `proofoven-ir` diagnostic registry, `KI-02` Parts 1–3).
- **Status:** **COMPLETE — Ready for Mandatory External Review Gate `G-W1`**.

---

## 1. Summary of Changes

Wave W1 hardened the entire ProofOven proof kernel, certificate verifier stack (V1, V2, V3 Slices 1–4, Tier D `CoreV3Correct`), Lean 4 metatheory & axiom auditor, rewrite engine, game lowerer, and bound algebra:

1. **Lean 4 Kernel & Metatheory (`lean/ProofOven/**`)**
   - Promoted `rw_effect_sample_swap` (`KI-02` Parts 1–3) into the canonical **153-rule** table across Lean 4, `proofoven-rewrite`, `proofoven-certcheck`, and `proofoven-lean-bridge`.
   - Eliminated `CryptoBinOp.dec` / `ct_mul` cross-scheme collision by separating `paillier_dec`/`paillier_ct_mul`, `gm_dec`/`gm_ct_mul`, and `elgamal_dec`/`elgamal_ct_mul`; aligned `rw_aead_enc_dec_roundtrip` across all 4 layers with a non-trivial coordinate-indexed `VecDist` model (`guardedCanonicalTableValid_non_trivial`).
   - Added `distinctVarMeta`, `varMetaNotFreeIn`, `keyPairMeta` (`$kp$<id>`), and complete `pureMeta` side-condition guards across all 153 canonical rewrite rules (backed by a programmatic non-linear `pureMeta` audit test).
   - Fixed `GameIr.lean` & `HopProofV2.lean` to match Rust 1-to-1: fail-closed `BadEventV2` with non-vacuous `identical_until_bad_non_vacuous`, `privateState` preservation in `replayPrhlSteps`, `privateState` + oracle guards on `DeadAssignElim` and `BijectiveSample`, `inferVarBitsRev` fail-closed alias-chain width inference, `isLocallyBoundInStmts` path-sensitive binding, `2^n` `exprPreservesDomain` bounds, `SetFlag`/`If`/`Loop` shadowing in `substVarInStmts`, `inlineCallsInStmts` single-call & non-loop guards, `inlineCallsRegistered` (`cert.games` binding), removal of broken `CDH`/`DLOG` indistinguishability games, and `advantageFactor >= 1`.
   - Fixed `CoreV3Correct.lean` non-vacuous preconditions (`SymObligation`, `PkeObligation`, `KemObligation`, `checkPairExhaustive`) and `CoreV3Sim.lean` threshold semantics (`0 <= threshold < totalParties`, `corruptedParties.length <= threshold`).
   - Extended `AxiomAudit.lean` to cover all `CoreV3*` modules (`CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`, `CoreV3Correct`).

2. **Pure-Rust Certificate Verifier (`proofoven-certcheck`)**
   - Full-certificate BLAKE3 digest sealing (`compute_cert_v3_blake3`) for Slice 1 `ProofCertificateV3`, strict Slice 1 `IND_CPA`/`DDH` metadata validation, and 1-to-1 port of `check_ddh_shared_reduction`.
   - Strict `CoreV3Mac` (`EUF_CMA`/`UF_CMA`, `PRF`, decimal-digit sanitization in `emit_lean_v3_mac_module`) and `CoreV3Correct` (`scheme_kind`/`scheme_name` consistency, 128-bit masked `Shl`/`Shr`, `domain_non_empty` across all proof modes including `Derived`, `expr_has_shift` domain-bound checks, hard `Result::Err` limit propagation never observable as `CVal::Err`).
   - Exact 1-to-1 `check_binder_freshness` metavariable parity with `CryptoExpr.lean` across all 153 rules, plus strict `advantage_factor >= 1` in V1 and V2.

3. **Lean Bridge, Axiom Auditor & CLI Source Binding (`proofoven-lean-bridge`, `proofoven-cli`)**
   - Rebuilt `oven audit-axioms` around pure-data `Lean.importModules` (zero `import ProofOven.*` in the audit elaborator, eliminating `#eval`/`#print` macro hijacking) plus guillemet- and string-interpolation-safe (`«...»`, `s!"{'"'}"`) lexical scanning across ALL workspace `.lean` files (excluding `.lake/` and `Tests/`). Enforces zero `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, or unbuilt/unimported modules — running in ~6.5–12.5s (7x faster than before).
   - Enforced full multi-theorem completeness in Stage 4 (V1/V2/V3 never swallow failed theorem certifications), `verify-cert --source` rigor-level bidirectionality (`L3` certs reject `L0`/`L1`/`L2` sources across V1/V2/V3/`CoreV3Correct`), open-`admit` rejection, multi-theorem omission rejection, and upfront 16 MiB `MAX_JSON_BYTES` enforcement before JSON parsing.
   - Standalone `verify-cert` without `--source` explicitly labels output `Source (unbound — pass --source <file.oven> to bind claims to source)`.
   - `--cert-v2` unsupported patterns now fail closed as `UNDERBAKED` (`E_CERT_REJECTED`, exit 3) instead of false `BURNT`, and algebraic `ExprRewriteAt` synthesis now dual-certifies basic algebraic games like `(g^a)^b === g^(a * b)`.

4. **Rewrite Engine, Game Lowering & Bound Algebra (`proofoven-rewrite`, `proofoven-prover`)**
   - Added exact bit-length `$bigint$` literal parsing, excluded `$`-prefixed tokens from `is_untyped_free_symbol`, and added `!is_symbolic_zmod(q)` to `rw_mul_mask_left_elim`.
   - Fixed `game_lower.rs`: dead `Z_q` sample binder normalization (`RT-W1-2`), outer sample alignment (`D05`), lossless `i128` lowering (no `as u64` truncation), early-return vs fall-through branch threading with fail-closed depth cutoff, index/field assignment lowering (`tbl_upd`/`field_upd`), `impure_fns`/`param_types` forwarding into reduction endpoints, unique call-site tagging inside lazy `IfExpr`/`Lambda`/`While.cond`, logical vs bitwise operator separation (`bool_not`/`op_And`/`op_Or`), local closure callee liveness tracking, and alpha-renaming of `__arm_assign_<var>` to prevent stale substitution across `match`.
   - Fixed `bound_algebra.rs` & `prover.rs`: polarity-aware `sqrt` (`ExactRat::sqrt_exact_or_lower`), `max`, `check_bound`, negative `Div`, negative/mixed-sign `SymCoeff` split (`c = c_pos + c_neg`), negative multiplier preservation on `negl(lambda)`, unambiguous parenthesization in `format_expr_compact`, and `>= 1 * Adv(A)` enforcement on `by reduce` hops.

---

## 2. Internal Red-Team Convergence (4 Rounds)

| Round | Focus | Black-Box Wins | Glass-Box Wins | Total Fixed |
|---|---|---:|---:|---:|
| **Round 1** (`reports/redteam-W1-internal.md`) | Full W1 trust base | 4 | 6 | **10** (`RT-W1-1`..`10`) |
| **Round 2** | Deep V1/V2/V3, Lean kernel, `audit-axioms`, prover | 1 | 27 | **28** (`W1-P2-01`..`30`) |
| **Round 3** | Convergence pass | 0 | 7 | **7** (`RT3-W1-01`..`07`) |
| **Round 4** | Historical verifier, proof-assistant & solver bug classes | 0 | 5 | **5** (`RT4-W1-01`..`05`) |
| **Total** | | **5** | **45** | **50** |

Zero black-box wins occurred in Rounds 3 and 4, and **zero Lean 4 kernel wins** occurred in Round 4. All 50 internal red-team wins are fixed and verified.

---

## 3. Final Verification Results

| Check / Oracle | Result | Notes |
|---|---|---|
| `cd lean && lake build` | **37/37 PASS** | 0 errors, 0 warnings, 0 `sorry` |
| `oven --format plain audit-axioms` | **CLEAN (exit 0)** | 153/153 MATCHED, 0 forbidden axioms, 874 theorems + 14,948 kernel decls |
| `O1 --wave W1` (`oracles/run_o1.py`) | **38/38 OK** | 0 BUG, 0 ERR (28 original W1 rows + 10 `RT-W1` regression rows) |
| `O2` (`oracles/o2_small_semantics.py`) | **29/29 PASS** | 17 analytical + 12 `roast` differential checks |
| `O6` (`oracles/o6_mutate_verifier.py --self-test`) | **6/6 PASS** | Mutant injection & byte-identical revert integrity verified |
| `O7` (`oracles/o7_cert_fuzzer.py`) | **27/27 PASS** | Forged/malformed V1/V2/V3/V3Correct + 18 seeded property mutations |
| `O8` (`oracles/o8_lean_audit.py`) | **10/10 PASS** | Static scan + live Lean metatheory non-vacuity + 3 live `audit-axioms` bypass probes |
| Spec 15 Must-Fail (`slice1`/`slices234` tests) | **9/9 OK** | Zero false `BAKED` |
| Spec 16 Soundness Suite (`specs/16-soundness-remediation/tools/run_fixtures.py`) | **0/62 bugs** | All 62 historical soundness fixtures remain closed |
| `proofoven-ir` (`wave0_registry_parity_tests`) | **4/4 PASS** | 1-to-1 diagnostic registry ↔ `docs/reference/diagnostics.md` parity |
| `proofoven-certcheck` (full crate) | **195/195 PASS** | Includes programmatic 153-rule non-linear `pureMeta` audit & `w1p2_regression_tests` |
| `proofoven-rewrite` + `proofoven-prover` | **PASS (0 fail)** | Includes `w1p2_track2_soundness_tests` (9/9) |
| `proofoven-lean-bridge` differential & audit | **PASS (0 fail)** | `phase7_mega_differential_tests` 306/306, `v2_differential_tests` 7/7, `w1p2_audit_and_v2_tests` 3/3 |
| `proofoven-cli` W1 E2E & security suites | **39/39 PASS** | `phase2_v1` (9), `phase8_self_hosted` (3), `slice1_v3` (7), `slices234_v3` (6), `phase11_wave7` (10), `w1p2_cli_security` (4) |
| 103-Case Labelled Corpus (`corpus/run.py`) | **SV-COMP `−464`** | Improved +85 pts from Phase C baseline `−549` (61 CERTAIN-ok, **0 false BURNT**, 17 CERTAIN-wrong all in W2–W5 scope) |

---

## 4. Transparent Notes & Deferred Items

- **`gate6_performance_budgets` (`verify_artifact_soundness_tests.rs:1112`)**: Pre-existing `verify-artifact stdlib/` wall-clock time is ~3.4s vs the 1000 ms budget due to pre-Spec-17 commits (`466c5ed`/`08141d7`) adding 1,205-line `frontier_advanced.oven` and 784-line `frontier_modes.oven` with scheme auto-tests. Wave W1's prover (`12 ms`) and certcheck (`0.33 ms`) introduced zero regression. The budget was intentionally NOT weakened; runtime optimization is tracked for Wave W7/W8.
- **Out-of-scope Waves W2–W8**: Verdict lattice & default `--no-lean` UX (W2), concrete estimator & lattice parameter checks (W3), L1 cryptanalysis & ZK/SAT solvers (W4), Tamarin/ProVerif symbolic protocol engines (W5), frontend syntax/IR typing (W6), runtime evaluator AST↔VM parity (W7), and peripheral surfaces (W8) remain scheduled for their respective waves.
