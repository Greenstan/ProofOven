# Phase 10 (V5.5+) — EasyCrypt-Grade Kernel Soundness (`ProofCertificateV2`)

## 1. Objective & Roadmap Placement

Phase 10 closes the remaining trust gap between ProofOven's fast `ProofCertificateV1` checker and EasyCrypt's relational proof kernel while keeping ProofOven's smaller TCB (~4k LOC `#![forbid(unsafe_code)]` Rust + zero-`sorry` pure-Init Lean 4 kernel vs. EasyCrypt's ~50k LOC OCaml + unverified SMT solvers).

It sits immediately after Phase 8 (Self-Hosted Certified `.oven` Stdlib) and Phase 9.2 (First-Class `std.lattice.Lattice` + Cryptographic Proof Rigor), fulfilling the previously deferred Step 4 ("Close the Label-Only Hop-Evidence Gap") and Step 3 (Aeneas TCB verification harness for `proofoven-certcheck`).

### Explicit Non-Goals (Low Soundness ROI)
- No estimator citation tweaks (EasyCrypt has no concrete bit-security estimator).
- Do not move heuristic `ReductionFalsifier` into `proofoven-certcheck` (testing refutes bugs; it does not prove reductions).
- Full Charon + Aeneas execution on host is provisioned via a reproducible harness/CI script (`scripts/verify_certcheck_aeneas.sh` + `lean/ProofOven/Interop/AeneasCertCheck.lean`) for environments where `@pack/verify-rust` is installed.

---

## 2. Architecture

### Pillar 1 — Deep-Embedded Stateful `GameIr` AST (`GameIr.lean` & `game_ir.rs`)
- Exact 1-to-1 mirror between `lean/ProofOven/Kernel/GameIr.lean` (pure Init, zero Mathlib, zero `sorry`) and `compiler/crates/proofoven-certcheck/src/game_ir.rs` (`#![forbid(unsafe_code)]`, `wasm32`-clean, zero `unwrap()`/`expect()`/`panic!()`, `#[serde(deny_unknown_fields)]`).
- Statements: `Assign`, `Sample`, `If`, `Loop`, `OracleCall`, `AdvCall` (explicit `read_state` / `write_state` footprint), `SetFlag` (strictly monotonic `false -> true` only), `Return`.
- Denotational `FinSPMF` semantics `evalGame : Fuel -> OracleSem -> GameIr -> GameEnv -> FinSPMF (Nat x GameEnv)` built directly on `ProofOven.Kernel.PRHL` and `StatePkg`.
- `ProofCertificateV2` replaces string-only `from_game`/`to_game` labels with `games: BTreeMap<GameId, GameIr>` and verifies exact structural endpoint lookup and chain continuity.

### Pillar 2 — Replayable Kernel-Checked Hop Rules (`HopProofV2.lean` & `hop_v2.rs`)
Every V1 label-only or boolean-trusted hop is replaced by a kernel-replayed V2 rule:

| V2 Hop Rule | Kernel Verification Check |
| :--- | :--- |
| `ProgramEquiv` | Replays pRHL steps on `GameIr`: `AlphaRename`, `DeadAssignElim`, `SwapIndependent`, `BijectiveSample` (verified via `CryptoExpr` inverse replay), `ExprRewriteAt` (via 152-rule `CryptoExpr` table), `InlineCall`, `LoopUnroll`, `BranchCollapse`. |
| `BadEventV2` | Computes syntactic `isIdenticalUntilBad(G_from, G_to, bad_flag)` directly on `GameIr` (monotonic flag, every diff dominated by `bad_flag == true`), checks structured `PrBadProof` (`UnionBound`, `BirthdayCollision`, `DomainGuess`, `FailureEvent`) in exact `NonNegRat`. Eliminates `identical_outside: bool`. |
| `ReductionV2` | Explicit reduction context `R : GameIr` + canonical kernel `(L_A, R_A)` assumption pair (or explicit custom pair) + private-state isolation check + two `ProgramEquiv` traces `G_from ≡ inline(R, L_A)` and `inline(R, R_A) ≡ G_to` + positive `advantage_factor` + exact bound dominance. |
| `StatisticalV2` | Structured rules only (`UniformBijection`, `BirthdayBound`, `FailureUnionBound`, `LeftoverHash`, `SchwartzZippel`, `StatisticalSmearing`, `LagrangeInterpolation`) checked in exact `NonNegRat`. Eliminates free-text `detail: String`. |
| `HybridLiftV2` | Indexed template `H(i) : GameIr`, `ProgramEquiv` witnesses `G_from ≡ H(0)` and `H(N) ≡ G_to`, parametric step `H(i) ~> H(i+1)` validated against `step_loss`, exact check `N * step_loss <= hop_loss`. |
| `QromO2hV2` | Checks reprogramming variable presence in `G_from`/`G_to`, `query_count > 0`, exact squared O2H bound (`extract_bound^2 >= 4 * q^2 * p_guess`), and `extract_bound <= hop_loss`. |
| `HCoeffV2` | Structured `PrBadProof` for `T_bad`, non-vacuous `bad + ratio_deficit < 1`, exact sum `<= hop_loss`. |
| `IndiffV2` | Inspects `simulator_game : GameIr` AST to prove zero reads/writes of `private_vars` (eliminates `sim_isolated: bool`), rejects unchopped Merkle-Damgard, checks `q^2 / 2^c` bound. |
| `AgmV2` | Verifies extracted `linear_rep_vars` present in `G_from`, rejects `quantum_threat` without PQ hybrid, checks `deg / 2^field_bits <= extract_bound <= hop_loss`. |
| `TreeForkingV2` | Positive arities, query count, challenge bits, and exact bound check. |
| `LratUnsatV2` | Full LRAT UNSAT replay via `Lrat.lean` / `lrat.rs`. |
| `LeanWitnessV2` | Never trusts caller-supplied axiom vectors; verified directly via `#print axioms` inside live Lean 4. |

### Pillar 3 — Prover-to-Certificate, CLI & Independent TCB Verification
- `proofoven-prover::game_lower`: lowers `CanonGame` to `GameIr` and emits V2 hop evidence.
- `proofoven-lean-bridge::certcheck_v2_bridge`: emits canonical `ProofCertificateV2`, generates 1-to-1 live Lean 4 verification modules (`emit_lean_from_cert_v2`), and runs dual Rust + Lean 4 differential verification (`verify_cert_v2_differential`).
- `proofoven-cli`: `--cert-v2` flag on `oven bake`, auto-detect V1/V2 in `oven verify-cert`, and V2 soundness mutants in `oven mutate`.
- Reproducible Aeneas TCB verification contract (`lean/ProofOven/Interop/AeneasCertCheck.lean` + `scripts/verify_certcheck_aeneas.sh`).

---

## 3. Six Verification Gates

1. **Gate 1 — Classic Textbook & Research Corpus (Positive Completeness):** 12 EasyCrypt-class `.oven` L3 V2 proofs under `tests/phase10_v2/` (OTP, PRF-CPA, Hashed ElGamal IND-CPA, Hybrid multi-user ElGamal, FO/ML-KEM IND-CCA2, Schnorr/FS EUF-CMA, CBC-MAC PRF, Sponge Indiff, Chop-MD Indiff, Shamir SS, Even-Mansour H-Coeff, KZG AGM), all certified with `--cert-v2 --certify-both` (`0` admits, `0` `sorry`).
2. **Gate 2 — 35+ Adversarial Soundness Mutants (Zero False Accepts):** Reduction cheating, identical-until-bad cheating, pRHL cheating, hybrid cheating, statistical cheating, QROM/H-Coeff/Indiff/AGM/LeanWitness cheating — ALL rejected by BOTH Rust `proofoven-certcheck` V2 AND live Lean 4.
3. **Gate 3 — 10,000+ Randomized Rust <-> Lean 4 Differential Fuzz Tests:** Randomized `GameIr` + `ProofCertificateV2` fuzzing asserting 100% `Accept <-> Accept` / `Reject <-> Reject` agreement, `0` panics, `0` false accepts.
4. **Gate 4 — Lean 4 Metatheory Soundness Proofs:** `program_equiv_sound`, `bad_event_v2_sound`, `reduction_v2_sound`, `hybrid_lift_v2_sound`, and `checkHopChainV2_sound` in `lean/ProofOven/Metatheory/GameIrSoundness.lean`, registered in `AxiomAudit.lean` (`0` `sorry`, `[propext, Classical.choice, Quot.sound]` only).
5. **Gate 5 — Performance & Scaling Gate:** Rust `proofoven-certcheck` V2 verifies multi-hop certificates in `< 2 ms`; live Lean 4 completes in `< 5 s` per theorem.
6. **Gate 6 — Independent TCB Verification Harness:** `lean/ProofOven/Interop/AeneasCertCheck.lean` compiles cleanly in `lake build` and `scripts/verify_certcheck_aeneas.sh` validates `proofoven-certcheck` zero-dep `#![forbid(unsafe_code)]` readiness and drives Charon + Aeneas when installed.
