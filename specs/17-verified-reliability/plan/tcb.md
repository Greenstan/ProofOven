# Minimal Trusted Computing Base (`plan/tcb.md`)

> **Spec 17 Phase B Deliverable:** `plan/tcb.md` (§5 item 2, §2 principle 2).
> **Rule:** Every `CERTAIN` verdict (`PROVED`/`BAKED`/`BURNT`/`BURNT-WEAK`) depends **only** on the five minimal components below. Everything else is an **untrusted proposer**.

---

## 1. The Five Trusted Components (Target TCB)

| # | Trusted Component | Exact Location / Artifact | Version / Pin | Audit & Verification Mechanism |
|---|---|---|---|---|
| **T1** | **Lean 4 Kernel** | `lean/lean-toolchain` (`lake env lean`) | `leanprover/lean4:v4.16.0` *(upgrade past `#14576` tracked in `plan/toolchain.md`)* | External C++ type-checking kernel (~10k LoC). Invoked with `-DwarningAsError=true`; `#print axioms` parsed strictly with exact target-theorem matching (`S17-A-12`, `AUD-LEAN-01/02`); allowed axioms ⊆ `{propext, Classical.choice, Quot.sound}` ∪ catalogued `A`. |
| **T2** | **ProofOven Semantic Core & Certificate Checker** | `lean/ProofOven/Kernel/{CoreV3,CoreV3Mac,CoreV3Sim,CoreV3Hybrid,CoreV3Correct,Lrat,PRHL,CryptoExpr}.lean` + single canonical `.oven → CoreV3` lowerer in `proofoven-lean-bridge` + Rust mirror `proofoven-certcheck` | Workspace crate version + `BLAKE3` digest of lowered source & certificate | All kernel soundness theorems proved in Lean 4 with 0 `sorry`, 0 vacuous `false = true` proofs (`R2-LEAN-02`), 0 inconsistent `CanonicalTableValid` (`R2-LEAN-01`), and elaborated-statement equality checks (O8). Pure-Rust `proofoven-certcheck` is a **fast pre-filter only** — `✓ BAKED` / `PROVED` claiming Lean kernel trust requires live Lean 4 verification (`S17-A-01`). All V1/V2 unlinked evidence rules (`TreeForkingV2`, `QromO2hV2`, `IndiffV2`, `AgmV2`, `LeanWitnessV2`, unlinked `LratUnsat*`) fail closed. |
| **T3** | **Audited Reference-Engine Translators** | `compiler/crates/proofoven-engines/src/translate/{tamarin,proverif,cryptoverif}.rs` | Pinned translator spec + golden digests | Minimal, typed IR-to-target translators (no string hacks). Validated by golden tests, round-trip parsing, O4 cross-engine differential tests, and O12 consistency/vacuity/symmetry guards. Emitted model file and its `BLAKE3` digest are preserved with every `PROVED` result (§1). |
| **T4** | **Pinned Reference Engines** | External subprocesses (never vendored/linked): `tamarin-prover`, `proverif`, optional `cryptoverif`, `z3` | Tamarin `1.12.0` (Maude `<= 3.5.1`), ProVerif `2.05`, Z3 `5.5.0` (or pinned release), CryptoVerif `>= 2.10` | Treated as fallible (§2 principle 11): gated by O12 consistency (`all-traces` vs `exists-trace`), mandatory reachability/vacuity lemmas, defect guards (e.g., reject `last()` in Tamarin restrictions), and cross-engine agreement (`ENGINE-DISAGREEMENT`). |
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

## 3. TCB Hardening & Shrinkage Milestones (Wave W1)

1. **Delete duplicated lowering:** Consolidate duplicated V3 Slice 1–4 & `CoreV3Correct` AST lowering into one shared, typed, fail-closed lowerer (eliminating ~40% of `proofoven-lean-bridge` drift and closing `DEEP-KRN-01..11`, `R5-PRV-01..03`, `AUD-KRN-01..12`, `AUD-COR-38..43`).
2. **Close all Lean metatheory soundness gaps:** Replace `CanonicalTableValid`, delete all 10 vacuous `false = true` theorems, link `CoreV3` reduction endpoints, include protocol AST & honest outputs in `CoreV3Sim`, fix `CoreV3Hybrid` factor-of-2 & length checks, fix `CoreV3Correct` `.nat 0` & bounded `Bits(w)` semantics, fix `AsyncUC` port/coin isolation, and fix `oven audit-axioms` lexer/attribute blind spots (`AUD-LEAN-01/02`).
3. **Eliminate V1/V2 backdoors:** Reject all self-asserted / unlinked V1/V2 evidence variants in both Rust and Lean, require `--source` binding covering **every** theorem/scheme/level/admit in the source file (`DEEP-KRN-14`, `R3-BRG-03`, `AUD-CRT-1`), and remove the V3-disables-V1 skip (`AUD-CLI-1`).
