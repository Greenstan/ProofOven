# ProofOven Feature Gap Analysis & Defect Register (Phase A4 — HEAD `488acf9` / `v0.5.1`)

> **Spec 17 Deliverable:** `exploration/gaps.md` (Phase A4).
> **Baseline binary:** `compiler/target/release/oven` (`oven 0.5.1`, built from `488acf9`, tested with `--format plain`).
> **Status vocabulary (per §4 A4):** `sound` · `unsound` · `unimplemented-silent` · `unimplemented-rejected`.
> **Rubric (per §6):** `SOUND-FP`, `SOUND-FN`, `FAIL-OPEN`, `NAME-BASED`, `SELF-ASSERTED`, `HARDCODED`, `LABEL-ONLY`, `TYPE-ERASURE`, `INCOMPLETE-SILENT`, `UNCERTAINTY-HIDDEN`, `TRANSLATION-UNSOUND`, `MAPPING-WRONG`, `DRIFT`, `ROBUSTNESS`, `ELEGANCE`.

---

## 1. Feature-by-Feature Gap Matrix

| Exposed Feature | Required Security Model | Closest Reference Tool / Engine | Current Status (`v0.5.1`) | Evidence (Fixtures, Commands & Real Outputs) |
|---|---|---|---|---|
| **1. V3 Semantic Core Proofs (`IND_CPA⇐DDH`, `EUF_CMA⇐PRF`, `Sim` passive `Z_q`, `HybridPKE` KEM-DEM, `CoreV3Correct`)** | Computational (PPT, exact finite-sum sub-distributions, isolated stateful adversary) | **Lean 4** (`KERNEL`) + HOPSCOTCH / SSProve / CryptoVerif | **`sound` *(with `--certify-lean`/`--strict`)* / `unsound` *(default CLI & scope gap)*** | Live Lean 4 `CoreV3*` has 0 `sorry`, 0 custom axioms (`oven audit-axioms`: `CLEAN`, 783 theorems). **Gaps:** (1) default `oven bake tests/phase11_slice1/elgamal_ind_cpa_v3.oven` awards `✓ BAKED` on pure-Rust checking alone while printing `Trusted base : Lean 4 kernel` (**S17-A-01**); (2) covers only 4 narrow slices (`0/15` `Category A` benchmarks in `benchmarks/v2/correctness_suite/CORRECTNESS_REPORT.md` bake to `BAKED`; 10 `Underbaked`, 4 `Burnt` via KI-01); (3) `--no-certify` prints `✓ verified` for V3-deferred hops (**S17-A-06**); (4) `bake.rs:3971` skips conditional marking if Rust accepts and Lean rejects (**S17-A-09**); (5) pinned Lean `v4.16.0` predates upstream kernel bug `#14576` (`models/lean4.md`). |
| **2. V2 GameIr / pRHL Certificates (`--cert-v2`, `verify-cert`)** | Computational (PPT, relational program logic) | EasyCrypt (`pRHL`) / Lean 4 (`CoreV3`) | **`unsound`** | Spec 16 `pc03` rows (`FailureUnionBound`, `BadEventV2`, `HCoeffV2`) now reject (`0/62` bugs in `run_fixtures.py`). **Still unsound:** forged V2 certificate relating `Bits(1)` to `Bits(128)` via `tree_forking_v2` passes `oven verify-cert --both` as **`✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)`** (`rc=0`, **S17-A-02**). `QromO2hV2`, `IndiffV2`, `AgmV2`, `TreeForkingV2` remain arithmetic-only; `LeanWitnessV2` accepts any theorem name in Lean (`HopProofV2.lean:543`); `GameIr.lean:211-285` still uses `gexp = a + b`, `sampleSize ≤ 16`, and unisolated `evalAdv`. |
| **3. V1 Legacy Certificates (`verify-cert`)** | Computational / algebraic replay | Lean 4 (`CoreV3`) | **`unsound` *(without `--source`)* / `unimplemented-rejected` *(most evidence)*** | Spec 16 `pc02`/`pc04` (`--source` and opaque/self-reported evidence) now reject (`0/62` bugs). Standalone `verify-cert` without `--source` still accepts empty `hops: []` when `claim_start == claim_end` (`cert.rs:577-588`), and V1 carries no game ASTs. |
| **4. Game-Hop Prover Tactics (`bad_event`, `h_coeff`, `indiff`, `agm`, `ggm`, `stat_tvd`, `renyi`, `forking`, `hybrid`, `sim_synth`, `egg`, `reduce`)** | Computational (PPT/IT) | Lean 4 (`CoreV3`) / CryptoVerif / EasyCrypt | **`unimplemented-rejected` *(mostly)* / `unsound` *(KI-01, deferred V3)*** | Spec 15 F3 closed label-only tactics at L3 (`E_PROVER_UNCHECKED_TACTIC`, `run_must_fail.sh`: `0/9` baked). **Gaps:** `KI-01` causes false `🔥 BURNT` (`E_PROVER_REDUCTION_ENDPOINT_MISMATCH`) on alpha-equivalent games (`Red_FROST_Forking`, `A10`–`A13`); deferred-to-V3 hops leak `✓ verified` under `--no-certify` (**S17-A-06**); `game_lower.rs` fallback paths still erase unknown distribution widths to bare `"BitVec"`; `qrom_o2h` / `E_ADEQ_QROM_CLASSICAL_INSPECT` documented in guide but never implemented (**S17-A-11**). |
| **5. Symbolic Protocol Verification (Secrecy, Auth, Replay, FS, PCS)** | Symbolic (Dolev–Yao, unbounded sessions, mutable state) | **Tamarin `1.12.0`** (primary) + **ProVerif `2.05`** (secondary) | **`unimplemented-silent`** | **No Tamarin or ProVerif adapters exist.** Native `symbolic_msr::analyze_ir_symbolic` is **completely unwired** from `oven attack`, `oven bake`, and `proofoven-wasm` (**S17-A-04**), despite being advertised across `docs/guide/05`, `06`, `architecture.md`, and `website/`. CLI protocol detectors (`PROTO-REPLAY`, `PROTO-MISSING-ZKP`, `PROTO-FROZEN-HEART`, `NONCE-REUSE`) are static AST heuristics downgraded to advisory `W_HEURISTIC_FINDING`, so broken protocols (`b10_ecdsa_nonce_reuse.oven`, `e11_psica_no_replay.oven`) bake **`◌ PROOFED` (`rc=0`)**. |
| **6. Symbolic Observational Equivalence / Privacy (`--pillar equiv`, `trace_equiv`)** | Symbolic (Dolev–Yao diff-equivalence) | **Tamarin `--diff`** + **ProVerif `choice`** | **`unsound` *(label/completeness)*** | Native bounded Rust search (`trace_equiv.rs`, `proofoven-wasm::trace_equiv`) outputs unqualified `Equivalent` (`all_equivalent: true`) with no `EXPERIMENTAL` qualifier, no completeness bound disclosure, and no Tamarin/ProVerif cross-check. |
| **7. Information-Flow / Secret-Leak Pre-Pass (`Owl` / `infoflow.rs`)** | Noninterference / taint | Noninterference type system + DY\* / EasyCrypt `sim` | **`unimplemented-silent` / `unsound`** | `bake.rs:4262-4274` wraps every `E_INFOFLOW_SECRET_LEAK` finding in **`DiagnosticEnvelope::warning`** (`verdict_impact: Baked`). Reproduced on `b10_ecdsa_nonce_reuse.oven`: emits `[E_INFOFLOW_SECRET_LEAK] (warning · ◌ PROOFED)` and exits `0` (**S17-A-03**), directly contradicting `docs/guide/05-proofs-and-baking.md:742`. |
| **8. Bake Verdict Aggregation & Scheme Auto-Checks (`oven bake`)** | Soundness-first verdict lattice (§1 / §1.1) | Why3 / Dafny / Kani / SV-COMP | **`unsound`** | Spec 16 `vd01`..`vd09` manifest rows pass (`0/62`), **but:** (1) `bake.rs:4219-4220, 4558-4566` still fails to fold Stage 1 `Burnt`/`BurntWeak` errors into final verdict (residual VD-03); (2) `bake.rs:4299` still swallows `execute_scheme_auto_properties` `Err(...)` (residual VD-04); (3) `W_ATTACK_INCONCLUSIVE` exits `0` (`○ NO CLAIMS` / `◌ PROOFED`, **S17-A-07**); (4) `bake.rs:4293` ignores `--seed os` for scheme auto-properties; (5) no §1.1 per-obligation format, explicit `M`/`A`/`T`, or structured uncertainty classes (`UNSUPPORTED`, `NO-PROOF`, `ENGINE-DISAGREEMENT`, `REPLAY-FAILED`, `MODEL-ILLFORMED`, `MODEL-GAP`). |
| **9. Browser Playground / WASM Engine (`proofoven-wasm`)** | Must label `EXPERIMENTAL` & match CLI fail-closed rules (§5.4) | CLI `oven` (labelled `EXPERIMENTAL` in browser) | **`unsound`** | `proofoven-wasm/src/lib.rs:269-313` (`bake_l2`) skips Stage 2 attacks and ignores ALL Stage 1 errors (`Raw`/`Burnt`/`Underbaked`), returning `"Proofed", ok: true` (**S17-A-05**). `bake_and_certify_rust` (`L1185-1305`) drops Stage 1 `Burnt`/`BurntWeak`, skips legacy-primitive/roundtrip/notion checks, uses V1 certs, and returns `ok: true` on `BurntWeak`. |
| **10. Concrete Bit-Security Estimator (`oven estimate`, Stage 5)** | Concrete cryptanalytic cost models with provenance | **`malb/lattice-estimator`** + NIST SP 800-57 / PQC Cat 1–5 | **`unsound`** | Spec 16 `es01`..`es11` manifest rows pass (`0/62`), and `.contains(` name-matching is gone from `estimator.rs`. **Still unsound:** (1) `keyspace.rs:107-115` uses `is_key_param_name` (`NAME-BASED`): renaming `k: Bits(16)` → `material: Bits(16)` flips `oven estimate` from `16.0 b BURNT WEAK (rc=4)` to `128.0 b (rc=0)` (**S17-A-08**); (2) `assumptions.rs:146-153` marks `GGH(3072)` as `132.0 b ✓ OK (GNFS)` instead of broken, and `LowOrder(G)` as `shor_broken: false` under `--quantum` (**S17-A-10**); (3) `estimator.rs` retains silent defaults (`q=3329`, `delta=1.0`, `q_h=1.0`, MLWE presets); (4) `ES-12`/`ES-13`/`ES-14` (quantum `2/3` on all `Pow2Ratio`, quantum-along-classical-min in `proofoven-estimators`, ISD/BKW formulas) need cross-check against `lattice-estimator` tables; (5) no provenance tuples. |
| **11. Automated Cryptanalysis & Attack Replay (`oven attack`)** | Experimental refutation with fresh random inputs + independent replay | Independent O2/O3 verifier + SV-COMP Witness 2.0 | **`unsound` *(partial)*** | Spec 16 `at01`..`at11` pass (`0/62`) and static heuristics no longer emit `BURNT`. **Gaps:** (1) replay uses the same `proofoven-eval` crate rather than an independent reference semantics (O2); (2) `E_BROKEN_PRIMITIVE` emits `BURNT` with `reexecuted_verified: false` (`bake.rs:1620-1645`); (3) `W_ATTACK_INCONCLUSIVE` does not block `PROOFED`/`NO CLAIMS` (`rc=0`); (4) `KI-02` (`gate6_performance_budgets`: `verify-artifact` stdlib takes `2979 ms > 1000 ms` due to Stage 2 step-budget exhaustion). |
| **12. Static Checks, Primitive/Assumption/Notion Registry (`proofoven-ir`, `notions_lib.rs`)** | Single resolved registry backed by KATs | O9 NIST/RFC/Wycheproof KATs | **`unsound` *(metadata drift)*** | Spec 16 `sc01`..`sc06` pass (`0/62`). **Still broken:** (1) `primitives.rs` marks **38** primitives `constant_time: true` (35/38 unverified, incl. `num-bigint` RSA and all 8 `runtime_backed: false` primitives); (2) `TripleDES` has `quantum_bits_num: 56 > classical_bits_num: 32`; (3) 11 of 14 `std.notions` entries are name-validated only without Core semantics; (4) 7 unregistered emitted diagnostic codes & 21 dead registered codes (`claims_inventory.md` §B.2). |
| **13. Algebraic Rewriting (`proofoven-rewrite`)** | Typed equational congruence (untrusted proposer + Lean replay) | `egg` / `egglog` + Lean `RewriteSoundness` | **`sound` *(rule bijection)* / `unsound` *(lowering)*** | `oven audit-axioms`: **152/152** Rust↔Lean rewrite bijection CLEAN. Gaps: `KI-01` alpha-renaming false `BURNT` in `game_lower.rs`; untyped `"BitVec"` fallbacks in `game_lower.rs:261,593,2496`. |
| **14. SAT / SMT / ZK Constraint Solvers (`proofoven-solver`)** | Proof-carrying UNSAT (LRAT) / independent model replay | `CaDiCaL` + LRAT / Z3 + cvc5 + AC4 / ACL2 PFCS | **`sound` *(LRAT only)* / `unimplemented-silent` *(QF_BV/FF/LRA/AC4)*** | SAT/LRAT UNSAT is kernel-checked in `Lrat.lean`. `QF_BV`, `QF_LRA`, `QF_UFLIA`, `QF_FF` (`solve_ac4_linear_first` → `UniquelyDetermined`), and `HiGHS` MILP emit **no proof certificates**, do not separate AC4 `PS` vs `AS` verdicts, and have no dual-solver differential checking. `zk_tx` does not emit R1CS/PLONKish or persist state (Spec 14 `PRO-17`). |
| **15. Evaluator & Sampling Semantics (`proofoven-eval`)** | Exact small-instance / unbiased sampling / explicit seed policy | O2 independent interpreter + O9 KATs | **`unsound` *(residual EV-03..05 & seed)*** | Spec 16 `ev01`, `ev02`, `vd05` pass (`0/62`). **Remaining:** `bake.rs:4293` ignores `--seed os` on scheme auto-properties; Spec 16 `EV-03` (`--random-inputs` 4-digit scalars), `EV-04` (modulo bias / fallback domain values), `EV-05` (witness filter heuristics), and Spec 14 `PRO-02`/`PRO-08`/`PRO-09`/`PRO-10`/`PRO-14`/`PRO-18` (scenario `expect`/`attack`/`inputs`, `zk_tx` `require`, protocol handlers) remain open. |
| **16. Documentation, Website & CLI `--help`** | Parity with actual code behavior | Parity CI tests | **`unsound` *(DRIFT)*** | 13 major doc/website/help claims contradict HEAD (`claims_inventory.md` §D): unwired `symbolic_msr`, non-blocking `E_INFOFLOW_SECRET_LEAK`, missing `E_ADEQ_QROM_CLASSICAL_INSPECT`, Rust-only `✓ BAKED`, stale V1/V2/V3 tables, stale rule counts, 3 inconsistent adequacy gate counts. |

---

## 2. Spec 16 Manifest Status Summary on `v0.5.1` (`488acf9`)

Running `python3 specs/16-soundness-remediation/tools/run_fixtures.py compiler/target/release/oven`:
- **Result:** **0 of 62 fixtures still reproduce a soundness bug** (`exit 0`), and **0/62** hit early parse/arg-order errors (`exploration/baseline.md`).
- **However, Spec 16 remediation is NOT complete at the family/root-cause level:**
  - **Open Spec 16 read-only / unmanifested items:** `PC-05` (Lean `HopProofV2.lean:543` + `certcheck_v2_bridge.rs:2264` still accepts statement-free `LeanWitnessV2`), `ES-12` (`Pow2Ratio` 2/3 quantum law), `ES-13`/`ES-15` (`proofoven-estimators` quantum minimization & ISD/BKW formulas), `ES-14` (`negl(λ)`/`Raw`), `AT-07` (asserted advantages/query counts), `SC-05` (35/38 unverified `constant_time: true` flags, 8 `runtime_backed: false` primitives), `EV-03`, `EV-04`, `EV-05`.
  - **Open Spec 16 v0.5.1 Known Issues (§J.1):** `KI-01` (false `🔥 BURNT` on alpha-equivalent games in `game_lower.rs`, visible on `A10`–`A13` and `Red_FROST_Forking`), `KI-02` (`gate6_performance_budgets` fails at `2979.48 ms > 1000 ms` in `cargo test --release --workspace`).
  - **Still-live residual code paths of manifest-passing Spec 16 items:** `VD-03` (`bake.rs:4219-4220, 4558-4566` still drops Stage 1 `Burnt`/`BurntWeak`), `VD-04` (`bake.rs:4299` still swallows `execute_scheme_auto_properties` `Err`), `PC-02` (empty V1/V2 chains accepted without `--source`), `PC-03` (4 remaining V2 evidence variants still arithmetic-only — see `S17-A-02` below).

---

## 3. New Phase A Findings (§6 Rubric Format, Orchestrator-Reproduced)

### `S17-A-01` — Default `oven bake` awards `✓ BAKED` and prints `Trusted base: Lean 4 kernel` without invoking Lean 4
- **Class:** `DRIFT`, `UNCERTAINTY-HIDDEN` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:2823, 2964, 3076`, `bake.rs:152-198`, `compiler/crates/proofoven-ir/src/diag.rs:13-16`
  ```rust
  let want_lean = !opts.no_lean && (opts.certify_lean || opts.certify_both || opts.strict);
  ```
- **Observed vs. Expected:** Running `oven --format plain bake tests/phase11_slice1/elgamal_ind_cpa_v3.oven` (no flags) returns `✓ BAKED` (`rc=0`) using pure-Rust `proofoven-certcheck` only, **yet prints** `Trusted base : Lean 4 kernel (ProofOven.Kernel.CoreV3)`. Expected per §1/§2/§5.4 & `diag.rs:13-16`: `PROVED`/`BAKED` claiming Lean 4 kernel trust must actually invoke Lean 4 (or explicitly state `Rust mirror only — Lean 4 not executed`).
- **Repro (exact command & output):**
  - Command: `compiler/target/release/oven --format plain bake tests/phase11_slice1/elgamal_ind_cpa_v3.oven`
  - Output:
    - `== ProofOven Bake [✓ BAKED [253ms]] ==`
    - `• Certification: Rust-Checked (proofoven-certcheck)`
    - `Trusted base  : Lean 4 kernel (ProofOven.Kernel.CoreV3); .oven -> CoreV3 lowering (blake3:8e2848c0...); trusted instance: P256 satisfies PrimeOrderGroup`
- **Family search:** `bake.rs:2823, 2964, 3076` (V3 slices 1–4), `scheme_correct.rs:259` (V3 correctness), `artifact.rs:956` (`Gold / Certified` without `--strict`/`--certify-lean`).
- **Proposed general fix (W1/W2):** Require live Lean 4 execution (or label Rust-only checking explicitly as `Rust-Checked (Lean not run)` and never print `Trusted base: Lean 4 kernel` unless Lean actually ran and passed `#print axioms`).

### `S17-A-02` — Forged V2 certificate (`TreeForkingV2`) for `Bits(1)` vs `Bits(128)` is `✓ ACCEPTED (Dual-Certified: Rust + Lean 4 Parity)`
- **Class:** `SOUND-FP`, `SELF-ASSERTED` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-certcheck/src/hop_v2.rs:1244-1575` (`QromO2hV2`, `IndiffV2`, `AgmV2`, `TreeForkingV2`) and `lean/ProofOven/Kernel/HopProofV2.lean:478-544` (`qromO2hV2`, `indiffV2`, `agmV2`, `treeForkingV2`, `leanWitnessV2`).
  ```rust
  // hop_v2.rs:1511-1575 — TreeForkingV2 never inspects g_from or g_to
  ```
- **Observed vs. Expected:** Starting from `specs/16-soundness-remediation/fixtures/pc03_forged_v2.json` (`Real = sample a: Bits(1); return a`, `Ideal = sample x: Bits(128); return x`), replacing `hops[0].evidence` with `{"kind":"tree_forking_v2","arities":[2],"query_count":1,"challenge_bits":128,"extract_bound":{"const_part":{"num":"1","den":"1000"},"terms":{}}}` (with `loss = claimed_bound = 1/1000` and recomputed `proof_pure_digest`) is accepted by **both** Rust and live Lean 4! Expected (§1, §2 principle 4): any V2 evidence rule without a semantic checker binding `g_from`/`g_to` must fail closed (`E_CERT_RULE_UNSUPPORTED`).
- **Repro (exact command & output):**
  - Command: `compiler/target/release/oven --format plain verify-cert --both <forged_tree_forking_v2.json>` (exact repro generated from `specs/16-soundness-remediation/fixtures/pc03_forged_v2.json`)
  - Output (`rc=0`):
    - `== ProofOven Verify-Cert V2 (Dual-Certified: Rust + Lean 4) [✓ PARITY ACCEPTED] ==`
    - `Verdict  ✓ ACCEPTED (ProofCertificateV2 · Dual-Certified: Rust + Lean 4 Parity)`
    - `cert[0] rust_ok=true lean_ok=true agreed=true blake3=9433a5e012cb7e2d`
- **Family search:** All 4 arithmetic-only V2 rules (`QromO2hV2`, `IndiffV2`, `AgmV2`, `TreeForkingV2`) in both `hop_v2.rs:1244-1575` and `HopProofV2.lean:478-540`, plus `LeanWitnessV2` in `HopProofV2.lean:543-544` & `certcheck_v2_bridge.rs:2263-2269`.
- **Proposed general fix (W1):** Fail closed on all 5 V2 evidence forms in BOTH Rust `hop_v2.rs` AND Lean `HopProofV2.lean` until semantic `CoreV3` checkers exist; deprecate V2 acceptance in favor of source-bound V3.

### `S17-A-03` — `E_INFOFLOW_SECRET_LEAK` is downgraded to an advisory warning (`◌ PROOFED`, `rc=0`)
- **Class:** `FAIL-OPEN`, `DRIFT`, `SOUND-FP` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:4262-4274` vs `docs/guide/05-proofs-and-baking.md:742`.
  ```rust
  // bake.rs:4262-4274 wraps every infoflow_report.findings in DiagnosticEnvelope::warning(&f.code, ...)
  ```
- **Observed vs. Expected:** `b10_ecdsa_nonce_reuse.oven` triggers `E_INFOFLOW_SECRET_LEAK` ("secret `s` flows directly into `Signer -> Verifier`"), yet `oven bake` prints `(warning · ◌ PROOFED)` and exits `0`! Expected per `docs/guide/05-proofs-and-baking.md:742` and §1/§5.4: either enforce a noninterference type system that blocks `PROVED`/`PROOFED` (or emit an explicit uncertainty/warning class that never prints `PROOFED` with exit `0`).
- **Repro (exact command & output):**
  - Command: `compiler/target/release/oven --format plain bake --no-lean benchmarks/v2/correctness_suite/cases/broken/b10_ecdsa_nonce_reuse.oven`
  - Output (`rc=0`):
    - `== ProofOven Bake [◌ PROOFED [344ms]] ==`
    - `[E_INFOFLOW_SECRET_LEAK] (warning · ◌ PROOFED) [protocol ECDSA_NonceReuse] secret s flows to sink Signer -> Verifier`
- **Family search:** `bake.rs:4219-4220, 4558-4566` (Stage 1 `Burnt`/`BurntWeak` errors not folded into final verdict — residual VD-03), `bake.rs:4299` (swallowed `execute_scheme_auto_properties` `Err` — residual VD-04), `bake.rs:3452, 3845` (`E_LEAN_BRIDGE_ERROR` wrapped as warning).
- **Proposed general fix (W2/W5):** Unify verdict aggregation so `overall_verdict` is the strict lattice worst over all obligations and diagnostics; implement the noninterference type system in W5 with clear warning vs. replay-verified `BURNT` semantics (§5.4).

### `S17-A-04` — Advertised "Tier-0 Symbolic Protocol Engine (`symbolic_msr`)" is completely unwired from CLI & WASM
- **Class:** `DRIFT`, `UNBACKED` (`INCOMPLETE-SILENT`) · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs` (0 call sites in `proofoven-cli` or `proofoven-wasm`) vs `docs/guide/05-proofs-and-baking.md:494-496`, `docs/guide/06-cryptanalysis-and-bench.md:19, 120-124`, `docs/reference/architecture.md:19`, `website/src/components/ToolsShowcase.tsx:180`.
- **Observed vs. Expected:** Docs and website state that `oven attack --pillar proto` and `oven bake` Stage 2 run the Tier-0 Horn-clause + Stateful MSR symbolic protocol engine. In reality, `analyze_ir_symbolic` is only called in unit tests (`symbolic_msr_tests.rs`). Protocols with broken security rely solely on static AST heuristics (`W_HEURISTIC_FINDING`) and bake `◌ PROOFED`.
- **Repro:** `rg "analyze_ir_symbolic" compiler/crates/` matches only `proofoven-cryptanalysis/src/symbolic_msr.rs` and `proofoven-cryptanalysis/tests/symbolic_msr_tests.rs` (0 matches in `proofoven-cli` or `proofoven-wasm`).
- **Family search:** `trace_equiv` (wired, but unbounded/unlabelled native search), `E_ADEQ_QROM_CLASSICAL_INSPECT` (documented in guide, never emitted).
- **Proposed general fix (W5):** Wire Tamarin `1.12.0` (primary) and ProVerif `2.05` (secondary) as the default `REFERENCE` symbolic engines per §5.4, and wire `symbolic_msr` strictly as `EXPERIMENTAL` / `SHADOW` behind `--engine native` / `--shadow`.

### `S17-A-05` — Browser WASM `bake_l2` skips Stage 2 attacks and ignores all Stage 1 errors (`"Proofed"`, `ok: true`)
- **Class:** `FAIL-OPEN`, `SOUND-FP`, `DRIFT` · **Severity:** `CRITICAL`
- **Location:** `compiler/crates/proofoven-wasm/src/lib.rs:269-313` (`bake_l2`) and `lib.rs:1185-1305` (`bake_and_certify_rust`).
- **Observed vs. Expected:** `bake_l2` runs `lower_and_check` + `prove_ir`, ignores all errors in `compiled.diagnostics` (`Raw`/`Burnt`/`Underbaked`), never calls `run_l1_falsifier`, and returns `verdict: "Proofed", ok: true` whenever `prove_ir` sees 0 failed theorems. `bake_and_certify_rust` drops Stage 1 `Burnt`/`BurntWeak`, skips legacy-primitive/roundtrip/notion checks, and returns `ok: true` for `BurntWeak`. (Code-read confirmed in `exploration/claims_inventory.md`; browser WASM runtime test to be added in Phase C.)
- **Family search:** `proofoven-wasm/src/lib.rs:1087-1135` (`trace_equiv` emits unqualified `"equivalent"`).
- **Proposed general fix (W2/W5):** Route WASM through the same shared verdict/check pipeline as CLI, enforce fail-closed folding of all diagnostics, and label all browser results `EXPERIMENTAL` per §5.4.

### `S17-A-06` — Deferred-to-V3 hops print `✓ verified` in Stage 3 under `--no-certify` or L2 without running V3
- **Class:** `LABEL-ONLY`, `SOUND-FP` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-prover/src/prover.rs:3339, 3345, 3573, 4097, 4394, 4507`.
- **Observed vs. Expected:** Running `oven bake --no-certify tests/phase11_slices234/prf_mac_euf_cma_v3.oven` (and `otp_f_smt_sim_v3.oven`) prints `✓ verified Start ~> Goal by bad_event | loss: q_V / 2^128` (`◌ PROOFED`, `rc=0`) even though Stage 4 V3 never ran to check the hop.
- **Repro (exact command & output):**
  - Command: `compiler/target/release/oven --format plain bake --no-certify tests/phase11_slices234/prf_mac_euf_cma_v3.oven`
  - Output (`rc=0`): `✓ verified Start ~> Goal by bad_event | loss: q_V / 2^128` and `== ProofOven Bake [◌ PROOFED [644ms]] ==`
- **Family search:** All 6 deferred-V3 sites in `prover.rs:3339, 3345, 3573, 4097, 4394, 4507`.
- **Proposed general fix (W1/W2):** Never set `mechanically_verified = true` in Stage 3 for hops not checked in Stage 3; emit `PendingKernelCheck` (`UNKNOWN(NO-PROOF)`) unless the kernel actually checks the hop.

### `S17-A-07` — `W_ATTACK_INCONCLUSIVE` (budget exhaustion) exits `0` with `○ NO CLAIMS` / `◌ PROOFED`
- **Class:** `UNCERTAINTY-HIDDEN`, `FAIL-OPEN` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:4450, 4862`.
- **Observed vs. Expected:** On `specs/16-soundness-remediation/fixtures/at06_vigenere_budget_exhausted.oven`, Stage 2 exceeds the 200,000-step budget and emits `W_ATTACK_INCONCLUSIVE`, yet `oven bake --no-lean` exits `0` with header `○ NO CLAIMS`. Expected (§1, §2 principle 1): budget exhaustion must produce an `INCONCLUSIVE(budget)` verdict with non-zero exit when claims/targets are under analysis.
- **Repro (exact command & output):**
  - Command: `compiler/target/release/oven --format plain bake --no-lean specs/16-soundness-remediation/fixtures/at06_vigenere_budget_exhausted.oven`
  - Output (`rc=0`): `== ProofOven Bake — No Security Claims [○ NO CLAIMS [548ms]] ==` and `[W_ATTACK_INCONCLUSIVE] ... step limit exceeded (200000 steps)`.
- **Family search:** `bake.rs:3452, 3845` (Lean bridge error warning exiting `0`), `bake.rs:4299` (swallowed scheme auto-property errors).
- **Proposed general fix (W2/W4):** Promote `INCONCLUSIVE(budget | timeout)` to a first-class uncertain obligation status in the §1.1 verdict lattice that prevents clean `PROVED` / exit `0`.

### `S17-A-08` — Key-space estimator (`keyspace.rs`) uses identifier-name matching (`is_key_param_name`)
- **Class:** `NAME-BASED`, `SOUND-FP` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-prover/src/keyspace.rs:107-115`.
- **Observed vs. Expected:** For a `SymEnc` scheme `fn encrypt(k: Bits(16), m: Bits(128))` claiming `IND_CPA` under `PRP(AES128)`, `oven estimate` caps provable security at `16.0 b` (`⚠ BURNT (WEAK)`, `rc=4`). Renaming `k` → `material` removes the key-space cap completely and yields `Provable: 128.0 b` (`rc=0`)! Expected (§2 principle 3, O5 invariance): key parameter identification must come from scheme-kind role/type signatures (`SymEnc.encrypt` key slot / `keygen` return type), never identifier spelling.
- **Repro (exact command & output):**
  - Control (`k: Bits(16)`): `oven --format plain estimate <ci14_nogen_k.oven>` → `rc=4`, `Provable: 16.0 b · Target: 128.0 b`, `[E_COMPLEX_BELOW_TARGET]`.
  - Renamed (`material: Bits(16)`): `oven --format plain estimate <ci14_nogen_material.oven>` → `rc=0`, `Provable: 128.0 b · Target: 128.0 b`.
- **Family search:** Check all remaining parameter-role heuristics in `proofoven-prover/src/keyspace.rs` and `proofoven-ir/src/schemes.rs`.
- **Proposed general fix (W3/W6):** Derive key parameters strictly from typed scheme-kind role metadata (`@roles` / kind contract signatures), enforced by O5 alpha-renaming metamorphic tests.

### `S17-A-09` — Lean-rejected V3 certificate is not marked conditional in Stage 5 estimates
- **Class:** `FAIL-OPEN`, `UNCERTAINTY-HIDDEN` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:3971-3977`.
- **Observed vs. Expected:** `apply_l3_cert_conditional_estimates` populates `certified_names` from `o.outcome.rust_accepted && o.outcome.certificate.is_some()` without excluding `v3_failed_theorems` (where live Lean 4 rejected the certificate). (Read-only confirmed from `bake.rs:3971-3977`.)
- **Proposed general fix (W1/W2):** Require `rust_accepted && (!want_lean || lean_verified_and_axiom_clean)` before marking any theorem certified for Stage 5 estimates.

### `S17-A-10` — Broken/quantum-broken catalog errors: `GGH` rated as RSA-hard, `LowOrder` marked quantum-safe, `TripleDES` quantum > classical
- **Class:** `SOUND-FP`, `HARDCODED`, `DRIFT` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-ir/src/assumptions.rs:146-153` (`loworder`, `ggh`), `compiler/crates/proofoven-ir/src/primitives.rs` (`TripleDES`: `classical_bits_num: 32`, `quantum_bits_num: 56`).
- **Observed vs. Expected:**
  - `assuming GGH(3072)` → `oven estimate`: `Provable: 132.0 b`, `GNFS(3072) 132.0 / 0.0 ✓ OK` (`rc=0`). Expected: GGH multilinear maps have polynomial-time zeroizing attacks (`ASSUMPTION-BROKEN`).
  - `assuming LowOrder(G)` under `oven bake --no-lean --quantum` (`target: quantum 128 bits`): exits `0` (`◐ PAR-BAKED`) without emitting `E_ADEQ_QUANTUM_BROKEN_ASSUMP`, because `loworder` sets `shor_broken: false` despite hidden-order groups being broken by Shor's order-finding algorithm.
  - `TripleDES` lists `quantum_bits_num: 56 > classical_bits_num: 32` (impossible: quantum attack cost cannot exceed classical attack cost).
- **Proposed general fix (W3/W6):** Audit every `std.assump` and `primitives.rs` entry with literature citations (O10/O11), enforce invariant `quantum_bits <= classical_bits`, and mark broken assumptions (`GGH`, `SIDH`, `Rainbow`, `GeMSS`, `SHA1`, `MD5`) with `ASSUMPTION-BROKEN(citation)`.

### `S17-A-11` — Unverified `constant_time: true` catalog flags (35/38) & unimplemented `E_ADEQ_QROM_CLASSICAL_INSPECT`
- **Class:** `LABEL-ONLY`, `DRIFT` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-ir/src/primitives.rs:481-1700` (38 entries marked `constant_time: true`, including `RSA_OAEP`/`RSA_PSS` using `num-bigint` and all 8 `runtime_backed: false` primitives); `compiler/crates/proofoven-ir/src/diag_registry.rs` (`E_ADEQ_QROM_CLASSICAL_INSPECT` `Reserved`, 0 emitters) vs `docs/guide/05-proofs-and-baking.md:458`.
- **Proposed general fix (W6/Phase F):** Remove `constant_time: true` from every primitive lacking verified CT evidence (keep only `check_binary_ct.sh`/`dudect`-audited implementations, explicitly labelling the verification scope), implement or remove `E_ADEQ_QROM_CLASSICAL_INSPECT` from docs, and add a CI parity test between docs, registry, and runtime.

### `S17-A-12` — `verify_lean_source` sets `axiom_audit_clean = true` vacuously if `#print axioms` output is absent
- **Class:** `FAIL-OPEN`, `SELF-ASSERTED` · **Severity:** `HIGH`
- **Location:** `compiler/crates/proofoven-lean-bridge/src/runner.rs:274-277`, `audit.rs:212`, `lean/ProofOven/Metatheory/AxiomAudit.lean:10-23`.
- **Observed vs. Expected:** `verify_lean_source` checks `find_forbidden_axioms(&axioms_used).is_empty()` without asserting that `#print axioms <target_thm>` actually printed a line for the expected theorem; `audit.rs:212` skips `private` theorems; `AxiomAudit.lean` omits `CoreV3*`. (Read-only confirmed.)
- **Proposed general fix (W1):** Require exact 1-to-1 theorem-name match in `parse_printed_axioms` (fail closed if missing), audit all theorems (including `CoreV3*` and `private`), compile emitted Lean with `-DwarningAsError=true`, and verify elaborated statement equality (O8).

---

## 4. Deep-Dive 14-Crate + Lean Adversarial Sweep (`deep_*.md`)

Following the initial A1/A4 pass (`S17-A-01`..`S17-A-12`), a 6-track adversarial deep-dive covered **every single workspace crate and `lean/`** against the fresh `oven 0.5.1` release binary (including live Lean 4 `--certify-both` / `--both` and Python/NIST/RFC KATs). Full §6 repros, controls, family searches, and proposed fixes live in the six track reports under `specs/17-verified-reliability/exploration/`:

| Track Report | Crates / Scope | Raw Findings | Distinct New | Severity Breakdown (`CRIT` / `HIGH` / `MED`) | Orchestrator Spot-Reproduced |
|---|---|---:|---:|---|---|
| `exploration/deep_syntax_ir.md` | `proofoven-syntax`, `proofoven-ir` | 15 | 15 | `5 / 7 / 3` (15 CLI-confirmed) | `DEEP-SYN-01`, `02`, `03` |
| `exploration/deep_eval_stdlib.md` | `proofoven-eval`, stdlib KATs, VM/AOT parity | 21 | 19 *(2 cross-track overlaps)* | `4 / 9 / 6` (all CLI-confirmed; 2 overlap `AUX-06`, `LAT-11`) | `DEEP-EVAL-02`, `03` |
| `exploration/deep_lattice_estimators.md` | `proofoven-lattice`, `proofoven-estimators`, `estimator.rs`, `keyspace.rs`, `bound_algebra.rs` | 15 | 15 | `7 / 6 / 2` (14 CLI-confirmed, 1 read-only) | `DEEP-LAT-01`, `02`, `03` |
| `exploration/deep_solver_zk.md` | `proofoven-solver`, `zk_detectors.rs`, `zk_tx`, `@circuit`, `ac4_audit`, `lrat.rs` | 15 | 14 *(1 cross-track overlap)* | `9 / 4 / 1` (12 CLI-confirmed, 3 read-only; 1 overlaps `AUX-10`) | `DEEP-SLV-01` (live Lean 4), `05` |
| `exploration/deep_kernel_rewrite.md` | `proofoven-certcheck`, `proofoven-lean-bridge`, `proofoven-rewrite`, `prover.rs`, `game_lower.rs`, `infoflow.rs`, `lean/ProofOven/**` | 16 | 16 | `14 / 1 / 1` (15 live CLI/Lean-confirmed, 1 read-only) | `DEEP-KRN-02`, `04`, `06` (all live Lean 4 `--certify-both`) |
| `exploration/deep_cryptanalysis_aux.md` | `proofoven-cryptanalysis` (non-ZK), `proofoven-latex`, `proofoven-wasm`, `proofoven-cli` subcommands | 16 | 16 | `7 / 8 / 1` (15 CLI-confirmed, 1 read-only) | `DEEP-AUX-01`, `05` |
| **Deep-Dive Total (deduplicated)** | **All 14 crates + `lean/`** | **98** | **95** | **`46 CRITICAL` · `35 HIGH` · `14 MED`** *(raw pre-calibration)* | **13/13 critical spot-repros confirmed** |
| **Phase A + Round 1 Subtotal** | **Full ProofOven toolchain (R0 + R1)** | **110** | **107** | **`50 CRITICAL` · `43 HIGH` · `14 MED`** *(see §5 for R0–R5 calibrated totals)* | — |

*(Cross-track overlaps deduplicated in counts above: `DEEP-EVAL-01` = `DEEP-AUX-06` [`cook --to rust --certify` tautological cert + `i64` codegen divergence]; `DEEP-EVAL-15` = `DEEP-LAT-11` [`discrete_gauss` Box-Muller TVD bias]; `DEEP-SLV-11` overlaps `DEEP-AUX-10` [`ConcurrentRosDetector` dead-code bypass].)*

### 4.1 Critical Findings Index Across All 6 Tracks (46 Distinct Deep-Dive `CRITICAL`s)

- **V3 Semantic Core, Lowering, Correctness & Rewrite (`deep_kernel_rewrite.md` — 14 `CRITICAL`, ALL live Lean 4 confirmed):**
  - `DEEP-KRN-01`: Slice 3 `CoreV3Sim` lowers only `corrupted_names.first()` → certifies **Shamir 2-of-3 perfectly secure (`TVD=0`, `✓ BAKED`, live Lean 4) against 2-of-3 corruption**.
  - `DEEP-KRN-02`: Slice 3 `CoreV3Sim` takes only `msgs.first()` → `OTPChannel` sending raw plaintext after `ct` gets **`✓ BAKED` (live Lean 4)**.
  - `DEEP-KRN-03`: Slice 3 `CoreV3Sim` treats `pad <-$ Z(1)` (constant `0`) as uniform and drops `% 2` / malicious threat → **`✓ BAKED` (live Lean 4)**.
  - `DEEP-KRN-04`: Slice 4 `CoreV3Hybrid` drops `Stmt::If`, overwrites earlier `return`, ignores `keygen`/`decrypt`/`R_KEM`/`R_DEM` → plaintext-returning `HybridPKE` gets **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4)** with identical `core_blake3`.
  - `DEEP-KRN-05`: Slice 4 `CoreV3Hybrid` matches trailing `(<param>)` only → vacuous assumptions `TRIVIAL_K(K), TRIVIAL_D(D)` get **`✓ BAKED` (live Lean 4)**.
  - `DEEP-KRN-06`: Slice 2 `CoreV3Mac` drops `Stmt::If`, overwrites earlier `return`, lowers any 2-arg call (`fn LeakKey(k, m): return k`) to `PrfEval`, ignores `keygen` → backdoored `PrfMac` gets **`✓ BAKED` + `✓ MEETS TARGET` (live Lean 4)**.
  - `DEEP-KRN-07`: Slice 2 `CoreV3Mac` fails to evaluate `Bits(1 + 0)` and defaults to `128` → 1-bit MAC certified as `16 / 2^128` (**`✓ BAKED`, live Lean 4**).
  - `DEEP-KRN-08`: Slice 1 `CoreV3` accepts `algebra G : Z_p_star` + `params: G = DummyTinyGroup` as **`✓ BAKED` + `128.0 b ✓ MEETS TARGET` (live Lean 4)**; `CoreV3Correct.lean:773-776` defines `CorrectObligation (.pke | .kem) = True` (accepts broken `decrypt`).
  - `DEEP-KRN-09`: `CoreV3Correct` `Stmt::Expr` drops trailing statements (`return 0` certifies in live Lean 4).
  - `DEEP-KRN-10`: `CoreV3Correct` lowers `<<<`/`>>>` to unbounded `Shl`/`Shr` (broken `Bits(4)` cipher certifies in live Lean 4); hardcoded `"__x"` helper capture causes both live Lean 4 FP and FN.
  - `DEEP-KRN-11`: `CoreV3Correct` treats `assert`/`verify` as an implication hypothesis on `.exhaustive`; `assert(false)` vacuously certifies `decrypt = 0` in live Lean 4.
  - `DEEP-KRN-12`: `game_lower` erases game parameter widths (`m: Bits(256)`), `rules.rs` defaults untyped symbols to `128`, `to_lean()` erases `$bits$128` to `"BitVec"` → 128-bit OTP hiding 256-bit `m` passes `verify-cert --source --both` (live Lean 4).
  - `DEEP-KRN-13`: `rules.rs` / `CryptoExpr` drop Lean's `keyPair` preconditions (`rw_tdp_eval_invert`, `rw_kem_encaps_decaps_roundtrip`, `rw_*_rerand_dec`) and equate `prf_stretch === prg_stretch` → unrelated `td2` inverts `pk1` in live Lean 4.
  - `DEEP-KRN-14`: V3 `verify-cert --source` checks only theorems present in the cert file, accepting a 1-theorem cert against a `--source` containing a broken second V3 theorem.
- **Solvers, LRAT & ZK (`deep_solver_zk.md` — 9 `CRITICAL`):**
  - `DEEP-SLV-01`: `LratUnsat` (V1) & `LratUnsatV2` (V2) never bind `cnf` to `from_game`/`to_game`/`loss` → `cnf = [[1], [-1]]` certifies `Bits(1) ~= Bits(128)` with **zero loss (`0/1`)** through **live Lean 4 (`verify-cert --both`, `✓ PARITY ACCEPTED`)**.
  - `DEEP-SLV-02` & `DEEP-SLV-03`: `run_ac4_zk_audit` tests ONLY one hardcoded point (`pub_i = i + 3`) → false `✓ uniquely_determined` on Circom `IsZero`, `(x^2-25)*y==0`, and `FieldToBits` missing `< p`; false `OVER-CONSTRAINED UNSAT` on valid `w^2 == x` mod `65537` and `x*(x-1) == 0`.
  - `DEEP-SLV-04`: Tier 3 boolean-gadget verifier bit-blasts mod `2^16 = 65536` instead of `F_65537` → false `UniqueLratCertified` on an under-constrained 1-bit circuit.
  - `DEEP-SLV-05`: `oven bake` registers `zk_tx` as a claim but never runs ZK/AC4 checks → `require: 1 == 0` with unconstrained private witnesses bakes **`◌ PROOFED` (`rc=0`)**.
  - `DEEP-SLV-06` `(read-only)`: `solve_uflia` splits multi-equality EUF conflicts on only the last pair → false `Unsat` on satisfiable `QF_UFLIA`.
  - `DEEP-SLV-07`: Composite `state: { prime = 15 }` causes a **live panic (`rc=101`)** at `qf_ff.rs:611`.
  - `DEEP-SLV-08`: `run_ac4_zk_audit` silently ignores 254-bit BN254/BLS12-381 `BigInt` primes and `GF(2)`, silently auditing in `F_65537`.
  - `DEEP-SLV-09`: All 4 symmetric LRAT "certificates" (`symmetric_trails.rs`) are hardcoded 6–8 clause Horn tautologies; `oven attack --certify-lrat` prints `[LRAT CERTIFIED]` ("4-round AES Wide Trail >= 25 active S-boxes") for a broken **1-round toy cipher** with no MixColumns/ShiftRows.
- **Lattice & Estimators (`deep_lattice_estimators.md` — 7 `CRITICAL`):**
  - `DEEP-LAT-01`: `u64 as u32` wrap on MLWE `q = 2^40 + 3329` rates a 32.7-bit FHE parameter set **`181.0 b ✓ OK`**.
  - `DEEP-LAT-02`: `eta.max(0.5)` / `sigma.max(0.5)` clamps noiseless `MLWE(eta=0.0001)` & `LWE(sigma=0.0001)` to **`149.8 b ✓ OK`** (true `0 b`).
  - `DEEP-LAT-03`: ES-02 override-guard bypass fabricates `2048 b` / `4096 b ✓ OK` for user primitives, custom assumptions, and invalid MLWE params (`eta=10000` + `MLKEM1024` → `253.5 b ✓ OK`).
  - `DEEP-LAT-04`: `sqrt(Adv(DLOG(P521)) + 1/2)` silently drops `+ 1/2` (`130.3 b ✓ OK`, true `0.5 b`); `sqrt(1/2^2000)` underflows to `Perfect-IT (∞ b)`.
  - `DEEP-LAT-05`: `check_le` ignores negative terms in claimed bounds (`Adv(DDH) <= Adv(DDH) - 100 * Adv(DLOG)` passes with 0 errors and `128.0 b ✓ OK`).
  - `DEEP-LAT-06`: `full_k = k || 0:112` or `0:128` bypasses `game_keyspace_bits`; `(pk, sk)` tuple sums widths; `DDH`/`MLWE`/`RSA`/`SIS` set `keyspace_cappable: false`.
  - `DEEP-LAT-07`: QROM scaling multiplies residual bits by `0.5`/`2/3` instead of raising query degree ($q_H \to q_H^2$, $q_H^2 \to q_H^3$), overstating broken QROM regimes by +56..+64 bits.
- **Cryptanalysis, `trace_equiv`, `symbolic_msr`, CLI & Codegen (`deep_cryptanalysis_aux.md` — 7 `CRITICAL`):**
  - `DEEP-AUX-01`: `RED-PSI-QUARTER` fabricates a hardcoded `1/4` TVD `🔥 BURNT` witness (`✓ VERIFIED (re-executed)`) for ANY theorem whose name contains `guess`/`prop_a2`/`prop_a3`/`psi_guess` with `bound: 0` — even on identical games (`TVD = 0`).
  - `DEEP-AUX-02`: `trace_equiv` (`--pillar equiv`) drops `for`/`while`/`on`/`state`/`recv`, collapses `List`/`HexBytes`/`Unary`/`Field` to `"opaque"`, truncates `encrypt` past 2 args, and returns **`✓ EQUIVALENT` (`rc=0`)** on 4 secret-leaking protocols.
  - `DEEP-AUX-03`: `KEY_RECOVERY_REFUTED_NOTIONS` omits `IND_EAV`, so Caesar cipher claiming `IND_EAV` gets **`◌ PROOFED` + `✓ MEETS TARGET` + `Provable: ∞ (IT) b` (`rc=0`)**.
  - `DEEP-AUX-04`: `scope_matches_ident` strips module qualifiers; unclaimed broken `LegacyMod.Cipher` burns `claim: SecureMod.Cipher is IND_CPA` (`🔥 BURNT`).
  - `DEEP-AUX-05`: Identity cipher `encrypt(k, m) = return m` claiming `IND_CPA` gets **`◌ PROOFED` (`Provable: ∞ (IT) b`, `rc=0`)**; 128-bit fixed-key XOR gets `NO ATTACK FOUND`.
  - `DEEP-AUX-06` *(also `DEEP-EVAL-01`)*: `oven cook --to rust --certify` prints **`✓ CERTIFIED` + `Lean 4 translation cert: VERIFIED`** without calling Lean 4 on a tautological `.cert.lean`, while `rust_codegen.rs` diverges semantically from `oven roast` (`i64::wrapping_mul`, truncating `/` vs floor `/`, duplicate `fn main()`).
  - `DEEP-AUX-07` `(read-only)`: Unwired `symbolic_msr.rs` returns `MsrVerdict::Verified` after hitting `budget.max_depth` / `max_branching_per_rule`, uses name-based secret/DH matching, and collapses equal-length hex literals.
- **Syntax, Parser, Typechecker & IR (`deep_syntax_ir.md` — 5 `CRITICAL`):**
  - `DEEP-SYN-01`: Decoy `module Decoy: scheme MD5:` exempts `std.legacy.MD5` file-wide (`🔥 BURNT` → `◌ PROOFED`); local alias `let ns = std.legacy; ns["MD5"]` bypasses MD5; comment `// #![allow(legacy_primitive)]` silences warnings via raw `.contains(...)`.
  - `DEEP-SYN-02`: Wholesale type erasure (`Z(17)↔Z(23)`, `F(7)↔F(13)`, `G1.Elem↔G2.Elem↔Str`, `Secret→Public`, `Bits(128) xor Bits(256)` all pass `oven check` with `0 error(s)`).
  - `DEEP-SYN-03`: Call-site argument types discarded (`let _ = ...`); mutable variable type-changing reassignment passes `oven check` with `0 error(s)`.
  - `DEEP-SYN-04`: Local reassignment (`let mut m = m1; ...; m = m2`) or storing `pad` in `{ 0: pad }` / `[pad]` bypasses BOTH `E_TYPE_NONCE_REUSE` AND `BRK-25`.
  - `DEEP-SYN-05`: Parameter `[secret]` bracket attributes silently dropped (disabling `@constant_time`); duplicate `claim:`/`threat:`/`bound:` headers silently overwrite earlier ones; effect rows discard arbitrary garbage.
- **Evaluator, Algebra & Stdlib Runtime (`deep_eval_stdlib.md` — 4 additional `CRITICAL`):**
  - `DEEP-EVAL-02`: `ZKP.prove`/`SigmaBullets.prove` & `verify` ignore the statement-witness relation and prove a freshly hashed dummy scalar (`ZKP.verify(7*G, ZKP.prove(7*G, 999999)) == true`, `SigmaBullets.verify("dlog", "0 == 1", ...) == true`).
  - `DEEP-EVAL-03`: Wesolowski `VDF.verify` accepts the $O(1)$ forgery `(y = 0, pi = 0)` for every `g`, `T = 10^9`, and `N >= 3`.
  - `DEEP-EVAL-04`: `Pr[e1] == Pr[e2]` bypasses `EV-01` confidence intervals, comparing raw 1,000-trial point estimates (`assert(Pr[f(1e-6)] == Pr[1 == 2])` passes `oven test` with `Inconclusive: 0`).
  - `DEEP-EVAL-05`: `P256`/`Ristretto255`/`BLS12_381` `is_on_curve` ignores curve identity (returns `true` for points from other curves), accepts non-canonical `x + p`, and `ec_add`/`ec_scalar_mul` skip curve/torsion validation.

### 4.2 High & Medium Deep-Dive Findings Summary (36 `HIGH`, 13 `MED` — full details in `exploration/deep_*.md`)
- **Syntax/IR (`deep_syntax_ir.md`):** `DEEP-SYN-06` (`@constant_time` 6 bypasses), `DEEP-SYN-07` (`QReg` no-cloning 6 bypasses), `DEEP-SYN-08` (L3 `decreases` 4 bypasses), `DEEP-SYN-09` (cross-party `HKDF` bypass), `DEEP-SYN-10` (Adequacy Gate 4/7 & zero-leakage bypasses), `DEEP-SYN-11` (bit-width suffix lexer/parser collision), `DEEP-SYN-12` (multi-kind scheme/AEAD/alias/duplicate-decl gaps), `DEEP-SYN-13` (degenerate `Bits(0)`/`Bits(-8)`/`Z(0)`/`F(4)`), `DEEP-SYN-14` (block-comment indentation break), `DEEP-SYN-15` (`E_SYN_AMBIGUOUS_XOR` alias bypass).
- **Eval/Stdlib (`deep_eval_stdlib.md`):** `DEEP-EVAL-06` (`FROST`/`AdaptorSig` accept identity PK `O` & `(O, 0)`), `DEEP-EVAL-07` (`Shamir.split` `n >= p` leaks plaintext at `x = p`), `DEEP-EVAL-08` (`Rabin`/`GM`/`Paillier` bogus/unvalidated outputs), `DEEP-EVAL-09` (AST vs VM `Byte` bitwise divergence), `DEEP-EVAL-10` (`exec_protocol` flat scope overwrites across parties), `DEEP-EVAL-11` (`ThresholdExp` string literal re-triggers `EV-02` hardcoded `sk_s=1`), `DEEP-EVAL-12` (`OnHandler` silently ignored in protocols/functionalities), `DEEP-EVAL-13` (composite-modulus `Matrix` det/inv false singular errors), `DEEP-EVAL-14` (`Bits(8)`/`Bytes(1)` sample as `Int`, `Bits(5)||Bits(12)` → 24 bits), `DEEP-EVAL-16` (`Bits(-8)` OOM SIGABRT, `Set(Bool,-1)` panic, `uniform(0..=i128::MAX)` wrap), `DEEP-EVAL-17` (`1 clmul -1` infinite loop), `DEEP-EVAL-18` (`abs(-2^127)` & `1<<127` wrap, `0^-1 = inf`), `DEEP-EVAL-19` (cross-ring/field `<` & `GF` degree promotion), `DEEP-EVAL-20` (`<-$` accepts deterministic RHS), `DEEP-EVAL-21` (`ElGamal` `r=0` & 6.67% Ristretto255 modulo bias).
- **Lattice/Estimators (`deep_lattice_estimators.md`):** `DEEP-LAT-08` (`sample_gaussian` infinite hang & truncation), `DEEP-LAT-09` (`enum_svp` silent root abort on `f64` overflow), `DEEP-LAT-10` (`ScaledGso` collapses 2D lattices to 1D), `DEEP-LAT-11` (`discrete_gauss` 10.4% TVD bias, also `DEEP-EVAL-15`), `DEEP-LAT-12` (`lpn.rs` double-counts $2^b$, `ml-dsa-*` omits MSIS, `dual_attack` plateau & ES-13 residual, `sd.rs` BJMM), `DEEP-LAT-13` (GNFS +4..6.6 b overestimate, negative `beta_sis=-5` → `1196 b`, `Z_p^*`/composite/pairing DDH undetected), `DEEP-LAT-14` (silent `lll`/`bkz`/`--synthesize-params` clamping), `DEEP-LAT-15` (`sd.rs`/`mq.rs` missing validation).
- **Solvers/ZK (`deep_solver_zk.md`):** `DEEP-SLV-10` (ZK name-based heuristics `priv_*`/`amount`/`range_check`), `DEEP-SLV-12` (`salt==salt` bypass, `and`/`Pow>8` disables AC4, local reassignment false UNSAT), `DEEP-SLV-13` (`Ac4Result::Unknown` exits `0` as `NO WITNESS`), `DEEP-SLV-14` (`HiGHS` `UnboundedOrInfeasible` mapping & fallback clamping), `DEEP-SLV-15` (`CdclSolver` literal `0` strip & LRAT duplicate-literal divergence).
- **Kernel (`deep_kernel_rewrite.md`):** `DEEP-KRN-15` (`infoflow.rs` misses implicit flows, renamed secrets, `hash_leak`, `FakeEnc`), `DEEP-KRN-RO1` (`tag_bits=0`, `threshold=0`, `modulus=1`, `ZMod(0)` collapse).
- **Cryptanalysis/CLI/LaTeX/WASM (`deep_cryptanalysis_aux.md`):** `DEEP-AUX-08` (`run_l1_falsifier` defaults JSON/WASM verdict to `"Baked"`, `wasm::roast` swallows test errors), `DEEP-AUX-09` (`BRK-22`/`23` `param_name_is_key`), `DEEP-AUX-10` (`ConcurrentRosDetector` dead-code bypass, overlaps `DEEP-SLV-11`), `DEEP-AUX-11` (`BRK-25` bypassed by 3-tuple `(c1,c2,c3)`), `DEEP-AUX-12` (`verify-artifact` awards `SILVER` to empty file & unclaimed Caesar), `DEEP-AUX-13` (`resolve` calls 40 primitives "L3-certified" when 0/13 stdlib files certify), `DEEP-AUX-14` (`proofoven-latex` drops theorems/admits/`with:` base/threat headers & corrupts `~=_s`), `DEEP-AUX-15` (`mutate --suite soundness` counts `✓ BAKED` as `KILLED` via private checks), `DEEP-AUX-16` (`NONCE-REUSE` FP on long-term AES-GCM key; `trace_equiv` FP on `if diff(0,1)==0: 42 else: 42`).

### 4.3 `KI-02` Root Cause Identified (`deep_cryptanalysis_aux.md`)
Per-file `verify-artifact` profiling across all 13 `compiler/crates/proofoven-eval/stdlib/*.oven` files isolated ~2.5–2.6 s of the 2.98 s total to two files:
1. `frontier_modes.oven` (`882–1408 ms`): Stage 2 cipher probing drives `complete_subtree_cover` to `CA_EVAL_MAX_STEPS = 200_000` (`W_ATTACK_INCONCLUSIVE`).
2. `frontier_advanced.oven` (`1036–1760 ms`): Stage 3 saturates two large e-graphs hitting `KI-01` (`Red_FROST_Forking`: 1,353 nodes / 18 iters; `Red_BSW07_Pairing`: 1,959 nodes / 19 iters).

---

## 5. Multi-Round Convergence Sweep (Rounds 2–5) & Orchestrator Severity Calibration

Following Round 1, four additional targeted adversarial exploration rounds (22 reports, >2,900 differential and randomized fuzz cases) swept every remaining unaudited module (~78.5k LOC across Rounds 3–4), all 30 Lean 4 modules as mathematical statements, real-world cryptographer workflows, and finally a 5-track **core-only convergence pass** (Round 5).

### 5.1 Round 2–5 Track Reports

| Round | Track Report | Scope | Raw Findings (`C / H / M / L`) | Status / Convergence |
|---|---|---|---:|---|
| **R2** | `exploration/r2_compiler_lsp_kitchen.md` | Parser fuzzer (697 cases), `match`/enums, Kitchen, SARIF/JSON, LSP, `init`/`fmt` | `14` (`5 / 7 / 2 / 0`) | 14 CLI-confirmed |
| **R2** | `exploration/r2_advanced_stdlib_kats.md` | Scenarios, `BLS12_381`, `SigmaBullets`, `merkle_root`, `Poseidon2`, `FROST`/`ABE`/`IPFE`/`TLP`/`PathORAM` | `13` (`6 / 5 / 2 / 0`) | 13 CLI-confirmed |
| **R2** | `exploration/r2_lean_metatheory_audit.md` | Statement-level formal audit of all 30 `lean/ProofOven/**/*.lean` modules | `11` (`7 / 2 / 2 / 0`) | 9 live Lean 4.16.0 proofs (0 `sorry`) |
| **R2** | `exploration/r2_solver_lattice_internals.md` | `bv`/`lra`/`uf_lia`/`sat`/`bundled` & `boneh_durfee`/`rsa_audit`/`lll`/`bkz`/`sampling` | `9` (`2 / 4 / 3 / 0`) | 5 CLI + 4 read-only |
| **R2** | `exploration/r2_rust_security_robustness.md` | Codegen/Lean/LaTeX injection, Pantry traversal, `allow_io`, OOM/recursion, `website/` | `10` (`4 / 5 / 1 / 0`) | 9 CLI + 1 read-only; 0 `unsafe` |
| **R2** | `exploration/r2_cryptographer_workflows.md` | 8 end-to-end cryptographer workflows, 22 examples, docs code blocks | `12` (`1 / 8 / 3 / 0`) | 12 CLI-confirmed (`R2-UX-07` = `R2-STD-01`) |
| **R3** | `exploration/r3_invert_attrs_lower.md` | `invert.rs`, `attrs.rs`, `lower.rs`, Stage 1 `Burnt` fold, `@correctness` | `11` (`3 / 5 / 3 / 0`) | 11 CLI-confirmed |
| **R3** | `exploration/r3_targeted_trails.md` | `targeted.rs`, `symmetric_trails.rs`, `batch_gcd`, RSA CRT, ECDSA/Schnorr, S-boxes | `12` (`3 / 7 / 2 / 0`) | 11 CLI + 1 Python-verified |
| **R3** | `exploration/r3_gpu_math_vm.md` | `vm.rs` vs `eval.rs`, `math.rs`, `stdlib/mod.rs` (`H(-x)==H(x)`), `gpu_kernels.rs` | `15` (`1 / 9 / 5 / 0`) | 15 CLI-confirmed |
| **R3** | `exploration/r3_pantry_cli_editors.md` | `pantry.rs`, `bench`/`bigo`/`sweep`/`trace`, `dist.rs`, `studio/`, `editors/vscode/` | `12` (`2 / 6 / 4 / 0`) | 12 CLI-confirmed |
| **R3** | `exploration/r3_rules_prover_audit.md` | Exhaustive 152-rule audit (`rules.rs` vs `certcheck`/`CryptoExpr.lean`) + `prover.rs`/`game_lower.rs` | `14` (`8 / 5 / 1 / 0`) | 12 CLI/live Lean 4 + 2 read-only |
| **R3** | `exploration/r3_bake_bridge_parity.md` | Multi-module shadowing, Rust↔Lean `substExpr` parity, `verify-cert`, `cook --to lean`, plugins | `10` (`3 / 6 / 1 / 0`) | 10 CLI (8 live Lean 4 confirmed) |
| **R4** | `exploration/r4_threat_names_resolve.md` | `threat.rs`, `names.rs`, `assumption_resolve.rs`, `protocol_check.rs`, `stdlib_api.rs`, `keywords.rs` | `9` (`2 / 6 / 1 / 0`) | 9 CLI-confirmed (`keywords.rs` clean) |
| **R4** | `exploration/r4_pk_sym_extra.md` | `pk_sym_extra.rs` (Ascon/SPECK/RSA-OAEP/PSS KATs), `dist.rs`, `trace_primitives.rs`, `value.rs` | `5` (`0 / 3 / 2 / 0`) | **CONVERGED** (`0C`; 3 overlap R3) |
| **R4** | `exploration/r4_targeted_oven_keys.md` | `targeted_oven.rs`, `targeted_keys.rs`, `witness.rs`, `classical.rs` | `9` (`0 / 6 / 3 / 0`) | **CONVERGED** (`0C`) |
| **R4** | `exploration/r4_gameir_relational.md` | `game_ir.rs`, `relational.rs`, `cegis.rs`, `mutate.rs` | `9` (`4 / 3 / 2 / 0`) | 9 CLI/live Lean 4 (`relational`/`cegis` converged) |
| **R4** | `exploration/r4_cli_surfaces.md` | `diff.rs`, `exotic.rs`, `kernel.rs`, `tui.rs`, `tui_attack.rs`, `render.rs` | `8` (`2 / 3 / 2 / 1`) | 7 CLI + 1 read-only (`render.rs` clean) |
| **R5** | `exploration/r5_core_syntax_types.md` | Core syntax/parser/types/freshness/scoping fuzzer (464 cases) | `6` (`1 / 3 / 2 / 0`) | **CONVERGED** (0 panics/hangs) |
| **R5** | `exploration/r5_core_calc_vm_fuzz.md` | Core calculations/algebra/EC/crypto AST↔VM↔Python fuzzer (1,010 cases) | `2` (`0 / 2 / 0 / 0`) | **CONVERGED** (`0C`, 0 AST↔VM diffs) |
| **R5** | `exploration/r5_core_prover_kernel.md` | Core prover/CoreV3/Lean kernel cross-interaction audit | `6` (`3 / 1 / 2 / 0`) | **NEAR-CONVERGED** (3C in V3/`refine` seam) |
| **R5** | `exploration/r5_core_verdicts_attacks.md` | Core `check`/`test`/`roast`/`attack`/`bake` verdict & scheme-probe contract | `7` (`2 / 3 / 2 / 0`) | **CONVERGED** |
| **R5** | `exploration/r5_core_solver_estimator_fuzz.md` | Core solver/lattice/estimator monotonicity & `F_p` fuzzer (1,240+ cases) | `4` (`0 / 1 / 3 / 0`) | **CONVERGED** (`0C`) |

### 5.2 Calibrated Grand Totals & Core-vs-Peripheral Split (Full Details in `exploration/severity_calibration.md`)

Applying §6 strictly across all **318 raw findings** (merging **7** cross-round duplicates, downgrading **15** over-rated DoS/host-security/peripheral/FN items, and upgrading **41** under-rated verdict-flipping/certificate-invalidating/crypto-forgery items):

- **Deduplicated & Calibrated Total:** **311 unique findings** — **`136 CRITICAL` · `113 HIGH` · `60 MED` · `2 LOW`**
  - **CORE (`Waves W1–W7`):** **272 unique findings** — **`133 CRITICAL` · `87 HIGH` · `52 MED` · `0 LOW`**
  - **PERIPHERAL / DEFERRED (`website/`, `studio/`, `editors/`, `pantry`, `tui`, `kernel`, `exotic`, `diff`, `lsp`, `init`, `fmt`, `bench`, `bigo`, `sweep`, `trace`, `latex`, `wasm`, `cook --to rust`):** **39 unique findings** — **`3 CRITICAL` · `26 HIGH` · `8 MED` · `2 LOW`**
- **Raw `CRITICAL` Convergence Curve (R1 → R5):** **`47 → 25 → 20 → 8 → 6`** (calibrated Core `CRITICAL`s: **`47 → 24 → 30 → 14 → 10`**, with Round 5's 10 concentrated in already-diagnosed V3 bridge/`bake.rs` root causes and `0–1` each in Core Syntax, Core Calculations/VM, and Core Solvers/Lattice/Estimators).
- **8 Core Architectural Root-Cause Families:** Catalogued in `exploration/severity_calibration.md` §6, mapping directly to Phase D Waves W1–W7.
