# Minimal Trusted Computing Base (`plan/tcb.md`)

> **Spec 17 Phase B Deliverable (synced with Waves W1–W8):** `plan/tcb.md` (`v0.5.2`, 16-crate Rust workspace, `153/153` rewrite bijection, `878` Lean theorems audited clean).
> **Rule:** Every `CERTAIN` verdict (`PROVED`/`BAKED`/`BURNT`/`BURNT-WEAK`) depends **only** on the five minimal components below. Everything else is an **untrusted proposer**.

---

## 1. The Five Trusted Components (Target TCB)

| # | Trusted Component | Exact Location / Artifact | Version / Pin | Audit & Verification Mechanism |
|---|---|---|---|---|
| **T1** | **Lean 4 Kernel** | `lean/lean-toolchain` (`lake env lean`) | `leanprover/lean4:v4.16.0` *(zero Mathlib, pure `Init`; upgrade past `#14576` tracked in `plan/toolchain.md`)* | External C++ type-checking kernel (~10k LoC). Invoked with `-DwarningAsError=true`; `audit.rs` hardened (`peelSafeElambdaBody`, `isCodomainOfArgAux`, delimiter-/guillemet-aware `scan_decl_tokens`, `collectReprInstTargets`); **`878` theorems audited CLEAN** (`oven audit-axioms --lean-root lean`, `0` forbidden axioms, `0` `sorry`, `153/153` rewrite bijection). |
| **T2** | **ProofOven Semantic Core & Certificate Checker** | `lean/ProofOven/Kernel/{CoreV3,CoreV3Mac,CoreV3Sim,CoreV3Hybrid,CoreV3Correct,Lrat,PRHL,CryptoExpr}.lean` + single canonical `.oven → CoreV3` lowerer in `proofoven-lean-bridge` + Rust mirror `proofoven-certcheck` + shared `proofoven-pipeline` | Workspace `v0.5.2` (16 crates) + `BLAKE3` digest + `VerifiedSourceBinding` | All kernel soundness theorems proved in Lean 4 with `0` `sorry`, `0` vacuous proofs, and `O6` `12/12` live verifier self-mutation kill rate (`mutate --suite soundness` `22/22` KILLED). Pure-Rust `proofoven-certcheck` is a **fast pre-filter only** — `✓ BAKED` / `PROVED` claiming Lean kernel trust requires live Lean 4 (`--certify-lean` / `--certify-both`). All V1/V2 unlinked evidence rules fail closed; recursive `hop_evidence_has_reduction` rejects wrapped unbound V1 reductions. **Residual note:** `CoreV3Sim` verifies **whole-protocol transcript simulation** (covering that protocol's static `E_INFOFLOW_SECRET_LEAK` error rather than per-leakage-channel proofs; tracked as a post-Spec-17 follow-up). |
| **T3** | **Audited Reference-Engine Translators** | `compiler/crates/proofoven-engines/src/{tamarin,proverif,ir_model}/` | Pinned translator spec + golden digests | Minimal, typed IR-to-target translators (`BTree` deterministic, zero-unwrap, `<= 1,000` LOC ceiling). Validated by golden tests, `O4` differential tests, and `O12` (`50/50`) consistency/vacuity/symmetry guards. Emitted model file and its `BLAKE3` digest are preserved with every `PROVED` result. |
| **T4** | **Pinned Reference Engines** | External subprocesses (never vendored/linked): `tamarin-prover`, `maude`, `proverif`, `z3`, optional `cryptoverif` | Tamarin `1.12.0` + Maude `3.5.1`, ProVerif `2.05`, Z3 `5.5.0`, CryptoVerif `>= 2.10` | Treated as fallible: gated by `O12` consistency (`all-traces` vs `exists-trace`), mandatory reachability/vacuity lemmas, defect guards (reject `last()` in Tamarin restrictions), strict `ToolchainAudit` fail-closed on `"unknown"` versions, and cross-engine agreement (`ENGINE-DISAGREEMENT`, exit `6`). |
| **T5** | **Catalogued Assumptions, Notions & Provenance Tables** | `compiler/crates/proofoven-ir/src/{assumptions,notions_lib,primitives}.rs` + `specs/17-verified-reliability/oracles/estimator_tables/` | Versioned catalog + pinned `lattice-estimator` commit SHA | Every assumption, notion, and cost formula carries a verifiable literature/standard citation (O10/O11). Human/user sign-off required on `std.notions` and `std.assump` definitions. Every runtime-backed primitive validated by O9 NIST/RFC/Wycheproof KATs; `constant_time: true` restricted strictly to verified implementations. |

*(Plus the **Independent Attack Replay Verifier** — `O2` reference semantics / isolated replay harness — which gates every `BURNT` verdict on fresh runtime-random inputs per §1.)*

---

## 2. Explicitly Demoted to Untrusted Proposers (Cannot Produce `CERTAIN` Alone)

The following components are **NEVER** in the TCB; their output becomes `CERTAIN` only after passing T1+T2, T3+T4, or independent replay:
- Game-hop tactics & proof search (`proofoven-prover`, `proofoven-rewrite` / `egg`, `relational.rs`, `cegis.rs`);
- Concrete security estimator heuristics & optimizer (`proofoven-estimators`, `estimator.rs`, `keyspace.rs`) — produces `BURNT-WEAK` only from provenance-cited models + verified bounds;
- Cryptanalysis attack searchers (`proofoven-cryptanalysis`: cipher probes, `targeted.rs`, `zk_detectors.rs`, `reduction_falsify.rs`, `symmetric_trails.rs`);
- Native symbolic engines (`symbolic_msr.rs`, `trace_equiv.rs`) — remain `EXPERIMENTAL` / `SHADOW` until promoted per §5.4;
- `QF_BV` / `QF_LRA` / `QF_UFLIA` / `QF_FF` (AC4) / `HiGHS` MILP solvers when lacking kernel-checked proofs (SAT UNSAT becomes kernel-checked only when bound to the actual VC + verified in `Lrat.lean`; `sat` models become `BURNT` only after independent replay);
- Static information-flow analyzer (`infoflow.rs`) — conservative warnings / blocking non-`PROVED` unless an attack is replayed (§9);
- `cook --to rust/bin/latex`, `proofoven-wasm` (browser results always labelled `EXPERIMENTAL`), `pantry`, `studio/`, `website/`.

---

## 3. TCB Hardening & Closure Status (Waves W1–W8 Completed)

1. **Unified lowering & pipeline (`DONE` — W1, C2B, C4-T4):** `proofoven-pipeline` (pure-core, WASM-compatible) is shared across `oven bake`, `oven verify-artifact`, and `proofoven-wasm`; all **1,263/1,263** production Rust files comply with the `<= 1,000` LOC ceiling (`scripts/check_loc_ceiling.py`), and `arch_anti_gimmick_tests` locks **9/9** structural invariants (incl. zero `unsafe` in `src/`, 12 zero-unwrap crates, 12 `BTree`-deterministic crates).
2. **Lean metatheory & `audit.rs` hardened (`DONE` — W1, C2A, C4-T1, W8):** **`153/153`** rewrite bijection and **`878` Lean theorems** audited clean (`oven audit-axioms --lean-root lean`, `0` forbidden axioms, `0` `sorry`); `CoreV3*` statements, width-checked OTP/masking rewrites, and `audit.rs` lexer/lambda/Repr checks closed (`D-FIX-2`, `MEDIUM #3`, `LOW #11`).
3. **V1/V2 backdoors closed (`DONE` — W1, D-FIX-1, C4-T4):** Unlinked V1/V2 evidence variants fail closed, `VerifiedSourceBinding` requires `--source` to cover every theorem/scheme/level/admit, and recursive `hop_evidence_has_reduction` rejects `CaseSplit`/`HybridLift`-wrapped unbound V1 reductions.
4. **Documented residual items (post-Spec-17 follow-up):**
   - **`CoreV3Sim` granularity:** Accepted `CoreV3Sim` certificates verify whole-protocol transcript simulation and clear that protocol's static `E_INFOFLOW_SECRET_LEAK` error rather than proving separate per-leakage-channel obligations.
   - **`exotic.rs` Axis 3 sketch note:** `compiler/crates/proofoven-cli/src/exotic.rs` Axis 3 checks adequacy/broken-legacy/falsifier/mutant catching without folding static `infoflow` findings into Axis 3 scoring.
