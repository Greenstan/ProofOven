# ProofOven Current Trusted Computing Base (TCB) Map (Phase A1 — HEAD `488acf9` / v0.5.1)

> **Scope:** Complete audit of every code path in ProofOven that can currently cause a favorable security or verification verdict (`✓ BAKED`, `◌ PROOFED`, `✓ ACCEPTED`, `✓ MEETS TARGET`, `✓ verified`, `Gold / Certified`, `✓ AUDIT CLEAN`, or `equivalent`) to be emitted.
> **Coverage:** All 4 proof/certificate paths (V1 Rust/Lean, V2 Rust/Lean, V3 Core Rust/Lean, Lean bridge + all 36 `.lean` files), `proofoven-prover`, `proofoven-rewrite`, `proofoven-solver` (SAT/SMT/LRAT), `proofoven-cli`, and `proofoven-wasm`.

---

## 1. End-to-End Verdict Architecture & Where Favorable Verdicts Originate

```
.oven source
  │
  ▼ [Stage 1: Parse + Lower + Typecheck + Adequacy + Plugin + Notion Check]
  │  compiler/crates/proofoven-syntax, proofoven-ir
  │  ⚠ FAIL-OPEN: bake.rs:4219-4220 only halts on Raw|Underbaked (Burnt/BurntWeak leak through!)
  │  ⚠ FAIL-OPEN: bake.rs:4262-4274 wraps Owl E_INFOFLOW_SECRET_LEAK as Warning (Baked)!
  │
  ▼ [Stage 2: L1 Falsifier + Legacy Primitives + Scheme Auto-Correctness + L3 Scheme Correctness]
  │  compiler/crates/proofoven-cryptanalysis, proofoven-eval, proofoven-cli/src/scheme_correct.rs
  │  ⚠ FAIL-OPEN: bake.rs:4299 `if let Ok(...) = execute_scheme_auto_properties(...)` swallows Err!
  │  ⚠ UNWIRED: symbolic_msr is NOT called here (unit tests only).
  │  ⚠ BYPASS: scheme_correct.rs:147 defers unsupported L3 correctness for embedded stdlib files.
  │
  ▼ [Stage 3: Game-Hop Prover & Bound Estimator]
  │  compiler/crates/proofoven-prover ({prover, game_lower, estimator, bound_algebra, keyspace}.rs)
  │  compiler/crates/proofoven-rewrite ({engine, rules}.rs)
  │  → Emits `✓ verified` (HopStatus::Verified) and `✓ MEETS TARGET`
  │  ⚠ DEFERRED-TRUST: prover.rs:3339,3345,3573,4097,4394,4507 set `mechanically_verified = true`
  │    assuming Stage 4 V3 will check it — leaks `✓ verified` under `--no-certify` or L2!
  │
  ▼ [Stage 4: Certification Dispatch (bake.rs:3566-3572)]
  │  ├── Path A: V3 Core (`!cert_v2 && any(theorem_targets_v3)`) → certify_prover_report_v3
  │  │     ├── Rust: proofoven-certcheck::core_v3{,_mac,_sim,_hybrid} (DEFAULT → awards `✓ BAKED`!)
  │  │     └── Lean: opt-in (--certify-lean | --certify-both | --strict) via lake env lean
  │  ├── Path B: V2 (`--cert-v2`) → certify_prover_report_v2 (capped at `◌ PROOFED` in bake)
  │  │     ├── Rust: proofoven-certcheck::{cert_v2, hop_v2, game_ir}
  │  │     └── Lean: opt-in via ProofOven.Kernel.HopProofV2 (`verify-cert` awards `✓ ACCEPTED`)
  │  └── Path C: V1 (default for non-V3 theorems) → certify_prover_report (capped at `◌ PROOFED` in bake)
  │        ├── Rust: proofoven-certcheck::{cert, hop, crypto_expr}
  │        └── Lean: opt-in via ProofOven.Kernel.HopProof (`verify-cert` awards `✓ ACCEPTED`)
  │
  ▼ [Stage 5: Bit-Security Probe + Final Verdict Gate (`bake.rs:152-198`)]
     → `✓ BAKED` ONLY if `eff_level == L3 && v3_semantic_certified && (rust_certified || lean_ok)`
     → `◌ PROOFED` for clean L0–L2, `--no-certify`, or V1/V2 L3 runs (exit 0 unless `--strict`)
```

---

## 2. Complete Lean 4 Kernel Audit (`lean/` — All 36 `.lean` Files)

### 2.1 Exhaustive Scan for Axioms, `sorry`, `admit`, and Escapes

Every `.lean` file in the repository (**30 modules** under `lean/ProofOven/**` + **6 test files** under `lean/Tests/**`) was scanned outside comments (`--` and nested `/- ... -/`) for `axiom`, `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `opaque`, `extern`, `noncomputable`, and `ofReduceBool`:

| Check Target | Count Across All 36 `.lean` Files | Notes |
|---|---:|---|
| Custom `axiom` declarations | **0** | Spec 16 PC-06 **fixed**: `lean/ProofOven/Quantum.lean:262-278` replaced `qrom_semiclassical_o2h_axiom` and `qrom_unruh_o2h_axiom` with named `Prop` hypotheses (`QromSemiclassicalO2HBound`, `QromUnruhO2HBound`). |
| `sorry` / `admit` | **0** | Verified zero occurrences outside comments across all 36 files. |
| `unsafe` / `@[implemented_by]` / `@[extern]` | **0** | Zero occurrences. |
| `native_decide` / `Lean.ofReduceBool` | **0** | All V3/V2/V1 emitted certificates use kernel `by decide`, NOT `native_decide`. |
| `partial` / `opaque` / `noncomputable` | **0** | Zero occurrences outside comments. |
| Mathlib dependency | **0** | Pure core Lean 4 `Init` only. |

### 2.2 Lean Audit & Runner Gaps in the TCB

1. **Vacuous axiom check in `verify_lean_source` (`compiler/crates/proofoven-lean-bridge/src/runner.rs:274-277`):**
   - `let (axioms_used, _) = parse_printed_axioms(&combined);`
   - `let axiom_audit_clean = find_forbidden_axioms(&axioms_used).is_empty();`
   - `let verified = exit_ok && axiom_audit_clean;`
   - **TCB gap:** `verify_lean_source` ignores the second tuple element (`per_theorem`) and does **not** assert that `#print axioms <target_thm>` actually appeared in Lean's output! If an emitted file omits `#print axioms` (or fails to print it for the target theorem), `axioms_used` is empty and `axiom_audit_clean` is vacuously `true`. (Note: V3's `run_and_audit_lean_v3` in `certcheck_v3_slices234.rs` checks `expected_theorem` separately, whereas V1/V2 `verify_lean_source` does not.)
2. **Static `AxiomAudit.lean` vs. `oven audit-axioms` (`lean/ProofOven/Metatheory/AxiomAudit.lean:10-23` vs `proofoven-lean-bridge/src/audit.rs:410-480`):**
   - `proofoven-lean-bridge/src/audit.rs` (PC-06 fix) now scans ALL `.lean` files under `lean/ProofOven/` for `sorry`, declared `axiom`s, and public `theorem`s, then runs `#print axioms` via `lake env lean --stdin`.
   - However, `extract_qualified_theorems` (`audit.rs:212`) explicitly skips `private theorem` declarations, and `AxiomAudit.lean` itself does not import `CoreV3*.lean`, `Quantum.lean`, `DensitySem.lean`, `AsyncUC.lean`, `Lrat.lean`, or `EcosystemBridges.lean`.
3. **Cache fingerprint (`runner.rs:25-70`):** Spec 16 PC-08 **fixed** — `lean_sources_fingerprint` now hashes all `lean/ProofOven/**/*.lean`, `lakefile.toml`, and `lean-toolchain` into the cache key.
4. **Block comment injection (`core_v3.rs:2357-2365`):** Spec 16 PC-07 **fixed** — `sanitize_lean_block_comment_field` escapes `-/` before interpolating metadata into `/- ... -/`.

---

## 3. All Four Certificate & Proof Paths Analyzed

### Path 1: V3 Semantic Core Certificates (`schema_version = 3`) — ONLY Path That Awards `✓ BAKED`

| Component | Rust Implementation | Lean 4 Kernel Module | What Is Proved in Lean 4 | Trust Boundary & Gaps |
|---|---|---|---|---|
| **Slice 1: Group IND-CPA ⇐ DDH** (`ind_cpa_ddh`) | `proofoven-certcheck/src/core_v3.rs` (2,434 LOC); lowering in `proofoven-lean-bridge/src/certcheck_v3_bridge.rs` (2,172 LOC) | `lean/ProofOven/Kernel/CoreV3.lean` (3,051 LOC); theorem `checkReductionCertV3_sound` (`L3042`) | **GENUINELY SEMANTIC:** For EVERY lawful cyclic group `Γ : CycGroup` and EVERY isolated stateful randomized adversary `A : CoreAdversary Γ`, `evalProg Γ A emptyEnv realGame = evalProg Γ A emptyEnv ddhRealComposed` and `2 * evalProg Γ A emptyEnv ddhIdealComposed = totalOutcomes Γ A ddhIdealComposed`. Axioms: `[propext, Quot.sound]`. | 1. **Trusted lowering** (`certcheck_v3_bridge.rs`, 2,172 LOC) translates `.oven` AST → `CoreProg`; not machine-checked.<br>2. **Default `oven bake` skips Lean 4** (`bake.rs:2823`), trusting the Rust mirror `core_v3.rs` alone for `✓ BAKED`.<br>3. Narrow fragment: cyclic-group ElGamal-like `IND_CPA ⇐ DDH` only.<br>4. Trusted instance assumption (e.g. `P-256 satisfies CycGroup`). |
| **Slice 2: PRF-MAC EUF-CMA** (`euf_cma`) | `proofoven-certcheck/src/core_v3_mac.rs` (841 LOC); lowering in `certcheck_v3_slices234.rs:773-998` | `lean/ProofOven/Kernel/CoreV3Mac.lean` (907 LOC); theorem `checkEufCmaCertV3_sound` (`L875`) | **GENUINELY SEMANTIC (narrow template):** For EVERY `PrfFamily F` and EVERY isolated stateful oracle adversary `A` with query log `Q` and `qV` forgery attempts, real EUF-CMA equals PRF-real composed, and ideal RF forgery probability `≤ qV / 2^tagBits`. Axioms: `[propext, Quot.sound]`. | 1. Extremely narrow syntactic template: `tagExpr == .prfEval .key .msg` and `verifyExpr == .eqTag .tagArg (.prfEval .key .msg)` (`CoreV3Mac.lean:855-862`).<br>2. Trusted lowering in `certcheck_v3_slices234.rs`.<br>3. Default `bake` trusts Rust mirror without Lean. |
| **Slice 3: Passive Simulation** (`simulation`) | `proofoven-certcheck/src/core_v3_sim.rs` (1,034 LOC); lowering in `certcheck_v3_slices234.rs:1666-1935` | `lean/ProofOven/Kernel/CoreV3Sim.lean` (646 LOC); theorem `checkSimCertV3_sound` (`L625`) | **GENUINELY SEMANTIC (narrow IT masks):** Verifies `requiredCorruptionSets` coverage, strict simulator AST isolation from honest secrets & undeclared leakage, and exact `TVD = 0` bijection (`otp_uniform_mask`, `shamir_linear_mask`) over `Z_q` for all distinguishers `D`. Axioms: `[propext, Quot.sound]`. | 1. Single-sample finite modular masks (`Z_q`) only; passive static corruption only.<br>2. Trusted lowering in `certcheck_v3_slices234.rs`.<br>3. Default `bake` trusts Rust mirror without Lean. |
| **Slice 4: Functor Hybrid KEM-DEM** (`hybrid_kem_dem`) | `proofoven-certcheck/src/core_v3_hybrid.rs` (580 LOC); lowering in `certcheck_v3_slices234.rs:2226-2408` | `lean/ProofOven/Kernel/CoreV3Hybrid.lean` (588 LOC); theorem `checkHybridCertV3_sound` (`L491`) | **GENUINELY SEMANTIC (fixed 2-step template):** For EVERY lawful `KemDemModel M`, `|Pr[G_real] - Pr[G_ideal]| ≤ claimedKemCoeff * kemAdv M + claimedDemCoeff * demAdv M` and ideal game = 1/2. Axioms: `[propext, Quot.sound]`. | 1. Fixed syntactic equality `realCipherExpr == gameRealExpr && h1CipherExpr == gameH1Expr && idealCipherExpr == gameIdealExpr` (`CoreV3Hybrid.lean:474-485`) — lowering maps scheme into 3 fixed tags.<br>2. Default `bake` trusts Rust mirror without Lean. |
| **L3 Scheme Correctness** (`correctness`, Phase 11 Step 7) | `proofoven-certcheck/src/core_v3_correct.rs` (2,099 LOC); lowering in `proofoven-lean-bridge/src/correct_v3.rs` (2,151 LOC); CLI gate `scheme_correct.rs` | `lean/ProofOven/Kernel/CoreV3Correct.lean` (4,949 LOC); theorem `checkProof_sound` (`L4934`) | **GENUINELY SEMANTIC:** Proves `decrypt(encrypt(m, k), k) == m` for all `(m, k)` in declared domains via exhaustive enumeration, XOR/add-mod templates, or composed invertible `DerivedRule` chains. Axioms: `[propext, Quot.sound]`. | 1. Trusted lowering in `correct_v3.rs` (2,151 LOC).<br>2. Embedded stdlib schemes bypass failure via `deferred = true` (`scheme_correct.rs:147-155, 224-243`).<br>3. Default `bake` trusts Rust mirror without Lean (`scheme_correct.rs:259`). |

### Path 2: V2 Certificates (`schema_version = 2`, `--cert-v2`) — Awards `✓ ACCEPTED` in `verify-cert`, Capped at `◌ PROOFED` in `bake`

- **Files:** `proofoven-certcheck/src/{cert_v2.rs, hop_v2.rs, game_ir.rs}`, `proofoven-lean-bridge/src/certcheck_v2_bridge.rs`, `lean/ProofOven/Kernel/{GameIr.lean, HopProofV2.lean}`, `lean/ProofOven/Metatheory/GameIrSoundness.lean`, `lean/ProofOven/Interop/AeneasCertCheck.lean`.
- **What IS genuinely checked:**
  - `ProgramEquiv` (`replay_prhl_steps`) and `StatisticalV2::UniformBijection`: structural `PrhlStep` replay on `GameIr` ASTs.
  - `ReductionV2`: capture-avoiding oracle inlining + private-state disjointness + `PrhlStep` endpoint replay.
  - `HybridLiftV2`: template substitution at `0`, `N`, `i`, `i+1` + `PrhlStep` replay + recursive step check.
  - `LratUnsatV2`: real LRAT RUP proof verification (`check_lrat_with_limits` / `Lrat.checkLrat`).
  - Spec 16 PC-03 & PRF-17 fixes landed: `BadEventV2`, `HCoeffV2`, and 6 of 7 `StatRuleV2` variants now **fail closed** in `hop_v2.rs`; `certcheck_v2_bridge.rs` no longer substitutes `default_canonical_game`.
  - Spec 16 PC-02 fix landed: `check_cert_v2_source_binding` (`bake.rs:7823-7956`) now checks TypedIR digest, rigor, theorem name, assumptions, claimed bound, every `GameIr` in `cert.games` against `source_game_ir_map`, claim endpoints, and hop chain.
- **CRITICAL TCB / Soundness Defects Still Live in V2:**
  1. **Four arithmetic-only / unlinked evidence variants STILL ACCEPTED** in both `hop_v2.rs` AND `HopProofV2.lean`:
     - `QromO2hV2` (`hop_v2.rs:1244-1318`, `HopProofV2.lean:478-493`): checks only `query_count > 0`, `reprogram_var` appears *somewhere* in `g_from`/`g_to`, and `eps^2 >= coeff * P`. Relates arbitrary unrelated games!
     - `IndiffV2` (`hop_v2.rs:1357-1434`, `HopProofV2.lean:495-513`): NEVER inspects `g_from` or `g_to`! Checks only `simulator_game` disjointness from `private_vars`, `!is_unchopped_merkle_damgard`, and birthday arithmetic.
     - `AgmV2` (`hop_v2.rs:1436-1509`, `HopProofV2.lean:514-527`): checks only `linear_rep_vars` appear in `g_from`/`g_to`, `field_bits >= 128`, and `extract_bound >= deg / 2^field_bits`.
     - `TreeForkingV2` (`hop_v2.rs:1511-1575`, `HopProofV2.lean:528-540`): NEVER inspects `g_from` or `g_to`! Arithmetic bound check only.
  2. **`LeanWitnessV2` Rust/Lean divergence & statement-free acceptance** (`hop_v2.rs:1584-1600` vs `HopProofV2.lean:543-544` & `certcheck_v2_bridge.rs:2263-2269`): Rust rejects all `LeanWitnessV2`, whereas Lean `HopProofV2.lean:543` accepts `!isBlankStr theoremName && liveVerified` and the emitted Lean bridge (`certcheck_v2_bridge.rs:2264`) checks ONLY `env.contains wthm` + axiom cleanliness — never the theorem's type/statement! (`Nat.add_comm` satisfies any hop in Lean!)
  3. **Broken denotational semantics (`GameIr.lean:211-285`):** `defaultNatAlgebra` still evaluates `gexp a b = a + b`, `Domain.sampleSize` caps sampling domains at ≤16, and `evalAdv` takes & returns the entire `GameEnv`. `GameIrSoundness.lean` proves only syntactic/arithmetic properties of `isValidFor`, not cryptographic indistinguishability.
  4. **Empty hop chain without `--source` (`cert_v2.rs:256-267`):** accepted whenever `claim_start == claim_end` and the name is in `games`.

### Path 3: V1 Certificates (`schema_version = 1`) — Awards `✓ ACCEPTED` in `verify-cert`, Capped at `◌ PROOFED` in `bake`

- **Files:** `proofoven-certcheck/src/{cert.rs, hop.rs, crypto_expr.rs}`, `proofoven-lean-bridge/src/{certcheck_bridge.rs, emit.rs}`, `lean/ProofOven/Kernel/{Cert.lean, HopProof.lean, CryptoExpr.lean}`.
- **What IS genuinely checked:**
  - `CryptoExprEquiv`: replays 152-rule `CryptoExpr` rewrite steps in both Rust (`crypto_expr.rs`) and Lean (`CryptoExpr.lean`).
  - `Reduction`: requires BOTH `real_endpoint_trace` AND `ideal_endpoint_trace` replayed via `CryptoExpr` (opaque reductions now fail closed in `hop.rs:536` and `HopProof.lean:486`).
  - `LratUnsat`: real LRAT RUP proof checking.
  - `CaseSplit`: recursive check of non-empty branches.
  - Spec 16 PC-04 **fixed**: `BadEvent`, `Statistical`, `QromO2h`, `HCoeff`, `Indiff`, `Agm`, `LeanWitness`, `HybridLift`, `LegacyRewriteEquiv`, and `Admit` all now fail closed (`Err` / `false`) in both Rust `hop.rs` and Lean `HopProof.lean:476-505`!
  - Spec 16 PC-02 **fixed** for `--source`: `check_cert_source_binding` (`bake.rs:7711-7821`) binds TypedIR digest, rigor, theorem, assumptions, bound, claim endpoints, and hop chain to source.
- **Residual TCB Gaps in V1:**
  1. **No game ASTs in V1:** `from_game`/`to_game` are bare strings; `CryptoExprEquiv { lhs, rhs, steps }` is NOT tied to the source game bodies inside the certificate itself (only checked indirectly via `--source` running `prove_ir`).
  2. **Empty hop chain without `--source` (`cert.rs:577-588`):** `hops: []` with `claim_start == claim_end` is still accepted by `verify-cert` without `--source`.
  3. **Substring evidence classification (Spec 14 PRF-20 still open):** `certcheck_bridge.rs` and `lean-bridge/src/emit.rs` still classify strategy strings independently with divergent mappings.

### Path 4: `proofoven-prover`, `proofoven-rewrite`, `proofoven-solver`, `proofoven-cli`, `proofoven-wasm`

| Crate / Module | Role in Favorable Verdicts | Trust Status & Specific Defects |
|---|---|---|
| **`proofoven-prover/src/prover.rs`** | Stage 3 game-hop verifier; produces `HopStatus::Verified` (`✓ verified`) and `ProverReport.verdict == Baked`. | **UNTRUSTED PROPOSER THAT CURRENTLY AFFECTS `◌ PROOFED` AND `✓ verified`:**<br>1. **Deferred V3 hops (`L3339, L3345, L3573, L4097, L4394, L4507`):** set `mechanically_verified = true` in Stage 3 without checking semantics, assuming Stage 4 V3 will check them — emits `✓ verified` under `--no-certify` or L2.<br>2. **Direct `game_lower` return (`L3162-3214`):** returns `HopStatus::Verified` directly from Rust `game_lower` + `proofoven-rewrite` without passing through CoreV3. |
| **`proofoven-prover/src/game_lower.rs`** | Lowers `.oven` games to `CanonExpr` / `CryptoLang` for `egg` and `check_reduction_hop`. | **PARTIALLY FIXED (PC-01):** `normalize_sample_dist` (`L588-610`) preserves `Bits(n)`/`BitVec(n)` widths, **but** fallback branches (`L261, L593, L2496, L2504, L2522`) still collapse untyped/unknown distributions to bare `"BitVec"` (`U` at `L302, L2861`). Not machine-checked against Lean semantics. |
| **`proofoven-prover/src/estimator.rs` & `keyspace.rs`** | Stage 5 concrete bit-security estimator; emits `✓ MEETS TARGET` and `BurntWeak`. | **PARTIALLY HARDENED, STILL HAS TCB GAPS:**<br>1. Substring matching (`ES-08`) removed from `estimator.rs` (`0` `.contains(` hits!).<br>2. **Still hardcoded/fail-open:** `mlwe_params.unwrap_or((256, 3, 3329, 2.0))` (`L450`), `delta.unwrap_or(1.0)` & `q_h.unwrap_or(1.0)` (`L920-921`), `q.unwrap_or(3329)` (`L2171, L2188, L2660`), preset ML-KEM/ML-DSA/LWE defaults (`L2044-2104`).<br>3. **`keyspace.rs:107-115` (`is_key_param_name`)** uses identifier-name matching to cap security by keyspace (`NAME-BASED`).<br>4. **`assumptions.rs:146-153`:** `loworder` marked `shor_broken: false`; `ggh` mapped to RSA instead of broken.<br>5. **`bake.rs:3971-3977`:** `apply_l3_cert_conditional_estimates` forgets to exclude `v3_failed_theorems` when Lean rejects a Rust-accepted V3 cert. |
| **`proofoven-prover/src/infoflow.rs`** | `Owl`-style taint analysis (`E_INFOFLOW_SECRET_LEAK`). | **COMPLETELY NON-BLOCKING IN `bake.rs:4262-4274`:** all findings downgraded to warnings (`verdict_impact: Baked`). |
| **`proofoven-prover/src/cegis.rs`** | `--synthesize-sim` simulator skeleton generator. | Hardcoded template strings (`PRO-12`); advisory printout only, never verified. |
| **`proofoven-rewrite/src/{engine, rules, finite_verify}.rs`** | 152-rule e-graph equality saturation + trace replay + finite-domain `ExactDist` TVD checker (moduli `1..=64`). | **152-rule bijection** audited by `oven audit-axioms` against `RewriteSoundness.lean` (soundness lemmas exist in Lean for the algebraic rules). However, `engine.rs` e-graph extraction is Rust-only until replayed by `CryptoExpr` in certcheck/Lean; `finite_verify.rs` is capped at modulus ≤ 64 and used only as a small-instance oracle/check. |
| **`proofoven-solver/src/{sat, lrat, bv, qf_ff, uf_lia, bundled}.rs`** | Pure-Rust CDCL SAT + LRAT logging, `QF_BV` bit-blaster, `QF_LRA`, `QF_UFLIA`, `QF_FF` AC4/Gröbner, optional bundled `CaDiCaL` / `HiGHS`. | **Split trust:**<br>• **SAT/LRAT UNSAT proofs** (`--certify-lrat`, `LratUnsat`, `LratUnsatV2`) are independently verified by `proofoven-certcheck/src/lrat.rs` AND `lean/ProofOven/Kernel/Lrat.lean` (**genuinely kernel-checked**).<br>• **`QF_BV`, `QF_LRA`, `QF_UFLIA`, `QF_FF` (`solve_ac4_linear_first`), `HiGHS` MILP** emit **no proof certificates**; `UniquelyDetermined` in `ac4_audit` (`bake.rs:6426`) is trusted purely from Rust solver code! |
| **`proofoven-cli/src/bake.rs` & `artifact.rs`** | Top-level orchestration, claim gating, verdict folding, certificate dispatch. | **CRITICAL FAIL-OPEN BUGS IN ORCHESTRATION TCB:**<br>1. `bake.rs:4219-4220, 4558-4566`: Stage 1 `Burnt`/`BurntWeak` errors dropped from final verdict (VD-03).<br>2. `bake.rs:4299`: `execute_scheme_auto_properties` `Err(...)` swallowed (VD-04).<br>3. `bake.rs:4262-4274`: `E_INFOFLOW_SECRET_LEAK` downgraded to warning.<br>4. `bake.rs:4293`: `--seed os` ignored by scheme auto-properties.<br>5. `bake.rs:2823`: V3 `✓ BAKED` defaults to Rust-only without Lean.<br>6. `artifact.rs:380-405`: skips scheme auto-correctness and notion resolution; awards `Gold / Certified` on Rust-only by default. |
| **`proofoven-wasm/src/lib.rs`** | Browser playground engine (`bake_l2`, `bake_and_certify_rust`, `verify_cert`, `trace_equiv`, `resolve`, `attack`). | **SEVERELY WEAKENED TCB:**<br>1. `bake_l2` (`L269-313`): skips Stage 2 attacks and ignores ALL Stage 1 errors → emits `"Proofed", ok: true`.<br>2. `bake_and_certify_rust` (`L1185-1305`): ignores Stage 1 `Burnt`/`BurntWeak`, skips legacy-primitive / scheme-roundtrip / notion checks, uses V1 certs only, returns `ok: true` on `BurntWeak`.<br>3. `verify_cert` (`L1152`): V1 only.<br>4. `trace_equiv` (`L1087`): native bounded engine outputs unqualified `"equivalent"`. |

---

## 4. Three-Tier Classification of the Current TCB

### Tier (i): Genuinely Checked by the Lean 4 Kernel Over Semantic Models (0 `sorry`, 0 custom axioms)

Only when **live Lean 4 is actually invoked** (`--certify-lean`, `--certify-both`, or `--strict` on CLI; `--lean`/`--both` on `verify-cert`), and **modulo the trusted `.oven → Core` lowering in `proofoven-lean-bridge`**:

1. **V3 Slice 1 (`ProofOven.Kernel.CoreV3.checkReductionCertV3_sound`):** Group `IND_CPA ⇐ DDH` over arbitrary lawful `CycGroup` and isolated stateful `CoreAdversary`. Axioms: `[propext, Quot.sound]`.
2. **V3 Slice 2 (`ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_sound`):** Syntactic PRF-MAC `EUF_CMA` with query log `Q` and `qV / 2^tagBits` bound. Axioms: `[propext, Quot.sound]`.
3. **V3 Slice 3 (`ProofOven.Kernel.CoreV3Sim.checkSimCertV3_sound`):** Passive static `P realizes F` with corruption-set coverage, simulator isolation, and single-sample `Z_q` uniform-mask bijections (`otp_uniform_mask`, `shamir_linear_mask`). Axioms: `[propext, Quot.sound]`.
4. **V3 Slice 4 (`ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound`):** Fixed 2-step `HybridPKE(K, D)` KEM+DEM `IND_CPA` composition. Axioms: `[propext, Quot.sound]`.
5. **V3 Correctness (`ProofOven.Kernel.CoreV3Correct.checkProof_sound`):** Concrete `decrypt(encrypt(m, k), k) == m` for finite-domain, XOR/add-mod, or `DerivedRule` invertible schemes. Axioms: `[propext, Quot.sound]`.
6. **LRAT UNSAT Verification (`ProofOven.Kernel.Lrat.checkLrat_sound`):** Machine-checked RUP unsatisfiability proofs for SAT/active-S-box lower bounds. Axioms: standard Lean 4 only.
7. **Deep-Embedded Algebraic Rewrite Replay (`ProofOven.Kernel.CryptoExpr.replayCryptoExprSteps_sound` + 152 `RewriteSoundness.lean` lemmas):** Replays algebraic term equivalences over `CryptoCongruence` (note: soundness holds for expressions, not full stateful games unless wrapped in CoreV3).
8. **Standalone Lean Theory Libraries (NOT yet wired into `.oven` end-to-end V3 certificates):** `ProofOven.Kernel.{PRHL, StatePkg, AsyncUC, TreeForking, HCoeff, Indiff, Agm}`, `ProofOven.DensitySem`, `ProofOven.Quantum`, `ProofOven.Measure`, `ProofOven.Interop.{AeneasCertCheck, EcosystemBridges}`. All compile with 0 `sorry` and 0 custom axioms, but do **not** currently verify user `.oven` programs end-to-end.

### Tier (ii): Checked Only in Rust (Default Paths Without Live Lean 4)

1. **Default `oven bake` L3 V3 certification (`bake.rs:2823`):** Runs `proofoven-certcheck::core_v3{,_mac,_sim,_hybrid,_correct}` in Rust only and awards **`✓ BAKED`** without invoking Lean 4.
2. **Default `oven verify-cert` (`--rust`) & `oven verify-artifact`:** Trusts pure-Rust `proofoven-certcheck` mirrors (V1, V2, V3, V3Correct) and `proofoven-certcheck/src/lrat.rs` without running Lean 4.
3. **All `.oven → CoreV3` / `GameIr` / `CryptoExpr` lowerings (`proofoven-lean-bridge/src/{certcheck_v3_bridge, certcheck_v3_slices234, correct_v3, certcheck_v2_bridge, certcheck_bridge}.rs`):** ~11,400 LOC of unverified Rust translation code inside the TCB even when Lean 4 IS invoked!
4. **Stage 1 static checks (`proofoven-ir`), Stage 3 `game_lower` + `proofoven-rewrite`, Stage 5 `estimator` + `proofoven-estimators`:** Pure Rust, unverified by Lean.
5. **Solver theory backends (`QF_BV`, `QF_LRA`, `QF_UFLIA`, `QF_FF` `AC4`, `HiGHS` MILP) & native symbolic trace equivalence (`trace_equiv`):** Pure Rust with no proof certificates.
6. **Concrete attack re-execution (`proofoven-eval` + `proofoven-cryptanalysis`):** Pure Rust evaluator (currently shares the same evaluator crate rather than an independent reference semantics).

### Tier (iii): Self-Asserted / Arithmetic-Only / Heuristic / Fail-Open Paths That Can Currently Emit a Favorable Verdict

| # | Path & Exact Location | Favorable Verdict Emitted | Why It Is Unsound / Self-Asserted |
|---|---|---|---|
| **T-01** | **V2 `QromO2hV2`, `IndiffV2`, `AgmV2`, `TreeForkingV2`** (`hop_v2.rs:1244-1575`, `HopProofV2.lean:478-540`) | `✓ ACCEPTED` (`verify-cert --rust` & `--both`), `◌ PROOFED` (`bake --cert-v2`) | Purely arithmetic / variable-presence checks; never verify that `g_from` and `g_to` satisfy the claimed relation. |
| **T-02** | **V2 `LeanWitnessV2` in Lean** (`HopProofV2.lean:543-544`, `certcheck_v2_bridge.rs:2263-2269`) | Accepted by Lean `HopProofV2` | Checks only `env.contains wthm` + axiom cleanliness — never compares the theorem's statement against the hop. |
| **T-03** | **V1 / V2 empty hop chain without `--source`** (`cert.rs:577-588`, `cert_v2.rs:256-267`) | `✓ ACCEPTED` (`verify-cert`) | Any `hops: []` with `claim_start == claim_end` passes standalone verification. |
| **T-04** | **Stage 1 `Burnt`/`BurntWeak` bypass in `cmd_bake`** (`bake.rs:4219-4220, 4383, 4558-4566`) | `◌ PROOFED` / `○ NO CLAIMS` (exit `0`) | Stage 1 early-exit checks only `Raw \| Underbaked`; `Burnt`/`BurntWeak` diagnostics are dropped from final verdict. |
| **T-05** | **`E_INFOFLOW_SECRET_LEAK` downgraded to warning** (`bake.rs:4262-4274`) | `◌ PROOFED` / `✓ BAKED` (exit `0`) | Every `Owl` info-flow secret leak is emitted via `DiagnosticEnvelope::warning`, never blocking bake. |
| **T-06** | **Swallowed scheme correctness loader errors** (`bake.rs:4299`) | `◌ PROOFED` / `○ NO CLAIMS` (exit `0`) | `if let Ok(...) = execute_scheme_auto_properties(...)` silently drops `Err(...)` and `_untestable_notes`. |
| **T-07** | **Deferred-to-V3 Stage 3 `mechanically_verified = true`** (`prover.rs:3339, 3345, 3573, 4097, 4394, 4507`) | `✓ verified` + `◌ PROOFED` under `--no-certify` / L2 | Stage 3 marks hops verified before Stage 4 runs; if Stage 4 is skipped, unverified hops display `✓ verified`. |
| **T-08** | **WASM `bake_l2` & `bake_and_certify_rust`** (`proofoven-wasm/src/lib.rs:269-313, 1185-1305`) | `"Proofed"`, `ok: true` | `bake_l2` skips Stage 2 attacks and ignores all Stage 1 errors; `bake_and_certify_rust` ignores Stage 1 `Burnt`/`BurntWeak`, skips legacy/roundtrip/notion checks, and returns `ok: true` on `BurntWeak`. |
| **T-09** | **Lean-rejected V3 estimate not marked conditional** (`bake.rs:3971-3977`) | `✓ MEETS TARGET` / `∞ (IT)` | `apply_l3_cert_conditional_estimates` checks `o.outcome.rust_accepted` without excluding `v3_failed_theorems`. |
| **T-10** | **Vacuous `verify_lean_source` axiom check** (`runner.rs:274-277`) | `LeanCertResult.verified = true` | Does not verify that `#print axioms` actually printed any theorem's axioms before declaring `axiom_audit_clean = true`. |
| **T-11** | **Estimator hardcoded defaults & name-based keyspace** (`estimator.rs:450, 920-921, 2044-2104, 2171, 2188, 2660`; `keyspace.rs:107-115`; `assumptions.rs:146-153`) | `✓ MEETS TARGET` | Fallback defaults (`q=3329`, `delta=1.0`, `q_h=1.0`, preset MLWE), name-matched key parameters (`is_key_param_name`), `loworder` marked quantum-safe, `ggh` marked RSA-hard. |
| **T-12** | **Inconclusive attack stage allowed to pass** (`bake.rs:4450, 4862`) | `◌ PROOFED` / `○ NO CLAIMS` (exit `0`) | `W_ATTACK_INCONCLUSIVE` is advisory only; budget exhaustion during Stage 2 still allows exit `0`. |
| **T-13** | **Native bounded `trace_equiv` without reference cross-check** (`proofoven-cryptanalysis/src/trace_equiv.rs`, `proofoven-wasm/src/lib.rs:1087`) | `Equivalent` (`all_equivalent: true`) | Bounded native search reports definite equivalence with no experimental qualifier or ProVerif/Tamarin verification. |
| **T-14** | **Embedded stdlib L3 correctness deferral** (`scheme_correct.rs:147-155, 224-243`) | `◌ PROOFED` / `✓ BAKED` | Source-string match against embedded stdlib modules bypasses `E_L3_ADMIT_FORBIDDEN` for unproved L3 scheme correctness obligations. |

---

## 5. Key Metrics of the Current TCB Footprint

- **Lean 4 kernel + metatheory (`lean/ProofOven/`):** 30 files (~11.5k LOC across `CoreV3*` + `GameIr` + `Lrat`, plus `DensitySem`, `Quantum`, `Measure`, `RewriteSoundness`, `HopProof*`, `AsyncUC`, etc.) — **0 `sorry`, 0 custom `axiom`, 0 `unsafe`/`native_decide`**.
- **Pure-Rust certificate verifier (`proofoven-certcheck/src/`):** 14 files, **14,487 LOC** (`#![forbid(unsafe_code)]`, zero internal `proofoven-*` deps) — currently acts as the **default trusted base for `✓ BAKED`** because Lean 4 is opt-in!
- **Untrusted-but-actually-in-TCB lowering & bridge (`proofoven-lean-bridge/src/`):** 10 files, **15,056 LOC** (translating `.oven` AST/IR to V1/V2/V3/CorrectV3 certificates and Lean modules).
- **Orchestration & prover crates that can currently mint/leak favorable verdicts:** `proofoven-cli/src/bake.rs` (9,593 LOC), `artifact.rs` (1,163 LOC), `scheme_correct.rs` (910 LOC), `proofoven-prover/src/prover.rs` (8,149 LOC), `estimator.rs`, `game_lower.rs`, `proofoven-wasm/src/lib.rs` (1,446 LOC).

**Bottom line for Phase B (`plan/tcb.md`):** ProofOven already has a genuinely sound, axiom-clean Lean 4 core for 4 narrow V3 slices + V3 scheme correctness + LRAT, **but** the actual effective TCB today is huge and porous because (a) default `bake` awards `✓ BAKED` on Rust-only without running Lean, (b) ~15k LOC of lowering and ~10k LOC of `bake.rs` contain fail-open verdict bugs (`VD-03`, `VD-04`, `E_INFOFLOW_SECRET_LEAK` warning downgrade, deferred `✓ verified`, WASM `bake_l2`), (c) V2 retains 4 arithmetic-only evidence forms + statement-free `LeanWitnessV2`, and (d) the symbolic engine (`symbolic_msr`) advertised in docs is completely unwired.
