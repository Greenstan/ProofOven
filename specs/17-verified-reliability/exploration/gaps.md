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
