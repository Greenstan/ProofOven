# Scope, Guarantees & Trusted Computing Base

ProofOven separates **what it proves**, **what it checks**, **what it estimates**, and **what it finds** so every verdict states its exact evidentiary strength and never presents a heuristic, static check, or bounded search as a formal proof.

> **Companion references:** See [Verdicts & Output Format](verdicts-and-output.md) for exit codes, JSON/SARIF invariants, and provenance tags, and [Engines & Trust Levels](engines-and-trust.md) for pinned external backends, GPL isolation, and O12 consistency guards.

---

## 1. Guarantee Matrix: Proves vs. Checks vs. Estimates vs. Finds

| Category | What ProofOven Does | Primary Mechanism / Artifact | Trust Basis | Can It Yield `CERTAIN`? |
| :--- | :--- | :--- | :--- | :--- |
| **Proves** *(Computational)* | Mechanized V3 semantic proofs (`IND_CPA`, `EUF_CMA`, transcript simulation `Sim`, `HybridPKE`, correctness) and LRAT UNSAT certificates over pure `Init` (0 `sorry`, 0 Mathlib) | `lean/ProofOven/Kernel/{CoreV3,CoreV3Mac,CoreV3Sim,CoreV3Hybrid,CoreV3Correct,Lrat}.lean` + `lean/ProofOven/Metatheory/{RewriteSoundness,GameIrSoundness,AxiomAudit}.lean` | Lean 4 `v4.16.0` kernel; axioms restricted to `[propext, Classical.choice, Quot.sound]`; `153/153` rewrite soundness bijection and `878` theorems checked by `oven audit-axioms` | **Yes** (`✓ BAKED` / `PROVED`) when verified live by Lean 4 |
| **Proves** *(Symbolic)* | Unbounded-session Dolev–Yao trace properties (secrecy, injective/non-injective agreement, replay resistance, keystream uniqueness) and `diff`/`choice` equivalence | Audited translators in `compiler/crates/proofoven-engines/` invoking pinned `tamarin-prover 1.12.0` (`Maude <= 3.5.1`) and `proverif 2.05` with O12 sanity/vacuity guards | Pinned `REFERENCE` engines + O12 self-consistency & reachability lemmas + model `BLAKE3` digest | **Yes** (`PROVED`) within the stated symbolic model |
| **Checks** | Fast certificate pre-filtering, static typing, scoping, key/nonce freshness, Adequacy Gates 1–6, conservative information-flow analysis, known-answer tests (KATs), and small-instance semantic checks | `proofoven-certcheck` (independent Rust verifier mirror), `proofoven-ir`, `proofoven-prover/src/infoflow.rs`, `O9` NIST/RFC/Wycheproof KATs (`32/32`), `O2` exact small-instance oracle (`66/66`) | Rust static/runtime checkers (`proofoven-certcheck` is a **fast pre-filter only** — Lean-trusted `✓ BAKED` requires live Lean 4) | **Blocks bad verdicts** (emits errors/`UNDERBAKED`/`MODEL-ILLFORMED`); does **not** certify Lean kernel trust alone |
| **Estimates** | Concrete classical and quantum bit-security estimates for lattice, factoring, DLP/EC, coding, MQ, and symmetric assumptions plus keyspace entropy caps | `proofoven-estimators` (`estimator-tables`: pinned `lattice-estimator` SHA + NIST SP 800-57 / FIPS 203–205) + `keyspace.rs` | Provenance-cited clean-room cost tables; exact union-bound sums without rounding up | **Never a proof.** Produces `BURNT-WEAK` (exit `4`) when a bound falls strictly below `target_bits` |
| **Finds** | Concrete cryptanalysis attacks, parameter breaks, reduction falsifications, ZK witness counterexamples, and symbolic attack traces | `proofoven-cryptanalysis` + external engine counterexamples + independent replay verifier (re-executes on fresh runtime-random inputs) | Attack must be independently replayed (`reexecuted_verified == true`) before awarding `BURNT` | **Yes** (`🔥 BURNT`, exit `5`) only after independent replay; failed replay emits `REPLAY-FAILED` (exit `6`) |

### What ProofOven Explicitly Does **Not** Prove

- **Physical & microarchitectural side channels** (timing, power, EM, cache, fault injection) outside the declared model `M` — properties outside `M` map to `UNKNOWN(MODEL-GAP)`, not `PROVED`.
- **Concrete bit-level advantage under symbolic Dolev–Yao:** Symbolic proofs abstract away bitstrings, key lengths, and probability bounds; they are never silently combined with computational claims.
- **Quantum security under classical assumptions:** Post-quantum or `QROM`/`QPT` guarantees hold only when explicitly modeled under `QROM(H)` / `QPT` (classical assumptions remain restricted to `PPT`).
- **Unverified `constant_time` implementations or external libraries** outside ProofOven's audited runtime kernels and generated Rust targets.
- **Admitted steps, unresolved stubs, or uncertified tactics:** `by admit(...)`, Lean `sorryAx`, uncatalogued axioms, and Rust-only checks without live Lean 4 never produce `✓ BAKED`.
- **Browser WASM runs as certified proofs:** `proofoven-wasm` omits live Lean 4, Tamarin, and ProVerif and badges every output `EXPERIMENTAL`.
- **Heuristic estimates as hardness proofs:** Cost formulas from `proofoven-estimators` reflect cited attack models at pinned versions and never prove mathematical hardness.

---

## 2. Minimal 5-Component Trusted Computing Base (TCB)

Per `specs/17-verified-reliability/plan/tcb.md`, every `CERTAIN` verdict depends **only** on five minimal components (plus the independent attack replay verifier that gates `BURNT`):

| # | Component | Repository Location | Pin / Audit Mechanism |
| :--- | :--- | :--- | :--- |
| **T1** | **Lean 4 Kernel** | `lean/lean-toolchain` (`lake env lean`) | `leanprover/lean4:v4.16.0`; exact target-theorem `#print axioms` matching restricted to `{propext, Classical.choice, Quot.sound}` ∪ catalogued `A`; workspace audit via `oven audit-axioms` |
| **T2** | **Semantic Core & Certificate Checker** | `lean/ProofOven/Kernel/{CoreV3,CoreV3Mac,CoreV3Sim,CoreV3Hybrid,CoreV3Correct,Lrat,PRHL,CryptoExpr}.lean` + canonical lowerer in `proofoven-lean-bridge` + Rust mirror `proofoven-certcheck` | Zero `sorry`, zero Mathlib, `153/153` guarded rewrite soundness, `BLAKE3` digest binding lowered source to certificate; V1/V2 unlinked evidence variants fail closed |
| **T3** | **Audited Reference-Engine Translators** | `compiler/crates/proofoven-engines/src/` (Tamarin, ProVerif, and optional CryptoVerif translation modules) | Typed IR-to-target translation with golden tests, round-trip validation, O4 cross-engine checks, and O12 guards; emitted model file digest preserved with every `PROVED` result |
| **T4** | **Pinned Reference Engines** | External subprocesses (never vendored/linked): `tamarin-prover`, `proverif`, optional `cryptoverif`, `z3` | Tamarin `1.12.0` (`Maude <= 3.5.1`), ProVerif `2.05`, Z3 `5.5.0`, CryptoVerif `>= 2.10`; gated by O12 consistency, vacuity/reachability lemmas, and defect guards |
| **T5** | **Catalogued Assumptions, Notions & Provenance Tables** | `compiler/crates/proofoven-ir/src/` (assumptions, notions, primitives) + `specs/17-verified-reliability/oracles/estimator_tables/` | Versioned catalog with literature/standard citations and pinned `lattice-estimator` commit SHA; runtime primitives checked by O9 NIST/RFC/Wycheproof KATs |

*(Plus the **Independent Attack Replay Verifier**, which re-executes every candidate `BURNT` witness on fresh runtime-random inputs.)*

### Explicitly Demoted to Untrusted Proposers

The following components are **outside the TCB** and cannot produce `CERTAIN` verdicts on their own:

- Game-hop tactics and proof search (`proofoven-prover`, `proofoven-rewrite` / `egg`, `relational`, `cegis`)
- Concrete security estimators and parameter optimizers (`proofoven-estimators`, `keyspace.rs`)
- Cryptanalysis searchers (`proofoven-cryptanalysis`: cipher probes, targeted attacks, ZK detectors, reduction falsifiers, symmetric trails)
- Native symbolic engines (`native-symbolic-msr`, `native-trace-equiv`) — remain `EXPERIMENTAL` / `SHADOW`
- `QF_BV` / `QF_LRA` / `QF_UFLIA` / `QF_FF` (AC4) / `HiGHS` MILP solvers when lacking kernel-checked proofs or replayed counterexamples
- Static information-flow analyzer (`infoflow.rs`) — produces conservative blocking diagnostics unless an attack is replayed
- Auxiliary/UI surfaces: `cook --to rust/bin/latex`, `proofoven-wasm`, `pantry`, `studio/`, and `website/`

---

## 3. Formal Security Models (Non-Mixing)

Per `specs/17-verified-reliability/plan/semantics.md`, every obligation carries an explicit model tag `M`. Models are **never** silently mixed; properties outside `M` return `UNKNOWN(MODEL-GAP)`.

### 3.1 Computational Model (`M = Computational(Params, OracleModel)`)

Mechanized in `lean/ProofOven/Kernel/CoreV3*.lean`:

- **Parameters:** `OracleModel ∈ {Standard, ROM(H), QROM(H), AGM(G), GGM(G)}` and `AdversaryClass ∈ {PPT, QPT, Unbounded}`. Under `Unbounded`, computational assumptions (`PRF`, `DDH`, `LWE`, etc.) are forbidden; only perfect (`===`) or statistical (`~=_s`) steps apply.
- **Typed domains & non-empty sampling:** Static domains are preserved end-to-end: `Bool`, `Bits(w)` (`w >= 1`, `Fin (2^w)` with explicit MSB-0 slicing), `Byte` (`Bits(8)`), `Z(q)` (`q >= 2`, `ZMod q`), `F(p)`, `GF(2^n, poly)`, distinct `GroupElem(G)` sorts (`G1 ≠ G2 ≠ GT`, `Z_p^* ≠ PrimeOrderGroup`), and injective `Tuple`/`List`/`Set`/`Map`/`Struct`/`Enum` constructors. Every sampling domain satisfies `card(D) >= 1`.
- **Sub-distributions & advantage scaling:** Games evaluate in the finite sub-distribution monad `SubDist α := α → NonNegRat` with `∑_x μ(x) ≤ 1` (deficit represents `abort`/`⊥`). Distance uses `TVD(μ, ν) := (1/2) ∑_x |μ(x) - ν(x)| ∈ [0, 1]`, and distinguishing advantage is `|Pr[G0 = true] - Pr[G1 = true]|` uniformly scaled on `[0, 1]`.
- **State-isolated adversaries & stateful oracles:** Adversary state `St_A` and coins `Coins_A` are disjoint from challenger state `St_G` and coins `Coins_G`. Oracles maintain explicit finite state (e.g., memoized `PRF_ideal` tables).
- **Compositional reduction linking:** A reduction `R` must compose to both `Real` and `Ideal` (`compose(R, AssumpReal) ≡ Real` and `compose(R, AssumpIdeal) ≡ Ideal`) through the exact same `R`, respecting declared oracle interfaces, query budgets, and exact assumption parameters/group preconditions.
- **Simulation soundness:** `Proto realizes Func` against corruption set `C` (`|C| <= t`) requires a simulator `S` given only corrupted inputs/outputs and explicit `leak(...)`, matching the joint distribution `(View_C(Real), Out_Honest(Real))` against `(S(In_C, Out_C, Leak), Out_Honest(Ideal))` within `ε`.
- **Guarded rewrites & exact bound algebra:** Rewrite rules require side-condition-guarded `GuardedRuleValid` preconditions from one canonical table shared across `proofoven-rewrite`, `proofoven-certcheck`, and `CryptoExpr.lean`. Bounds use normalized exact rational/symbolic polynomials without absorbing fixed-denominator constants into `negl(lambda)`.

### 3.2 Symbolic Model (`M = Symbolic(EqTheory, Sessions)`)

Delegated to pinned reference engines under `EqTheory ⊆ {SubtermConvergent, DH, XOR_AC, BilinearPairing, Multiset}` and `Sessions ∈ {Unbounded}`:

- **Dolev–Yao network adversary:** Intercepts, drops, replays, injects, and synthesizes terms over fresh nonces, keys, variables, public constants, and explicit cryptographic constructors (`senc`/`sdec`, `aenc`/`adec`, `sign`/`verify`, `hash`, `kdf`, `dh_exp`, `xor`, `pair`/`fst`/`snd`) modulo `E`, with dynamic corruption events matching the protocol's `threat:` header.
- **Properties & mapping:** Covers trace properties (secrecy, injective/non-injective agreement, replay resistance, forward secrecy, post-compromise security) and `diff`/`choice` observational equivalence.
  - **Tamarin `1.12.0` (primary):** Multiset rewrite rules, `all-traces` lemmas, mandatory `exists-trace` sanity/reachability lemmas, `#917` `last()` restriction guard.
  - **ProVerif `2.05` (secondary on shared subterm-convergent fragment):** Typed applied pi-calculus, correspondence/secrecy queries, mandatory reachability sanity queries (`query event(E)` must return `is false.`).
  - **CryptoVerif `>= 2.10` (optional cross-check):** Shared computational game-hopping fragment; `Could not prove` maps to `UNKNOWN(NO-PROOF)`.
  - **EasyCrypt `r2026.05+` (optional interactive export only):** Emits `.ec` `pRHL` modules; never a push-button default.

---

## 4. Current Scoped Boundaries (Disclosed Limitations)

The following boundaries apply at the Wave W8 baseline (`75b71e8`):

1. **`CoreV3Sim` granularity:** `CoreV3Sim` certifies whole-protocol transcript simulation (`realizes` for the supported simulation slice). When certified, it clears that protocol's static `E_INFOFLOW_SECRET_LEAK` error as a whole-protocol simulation result rather than issuing separate per-leakage-channel proofs.
2. **`oven exotic-scorecard` Axis 3:** Axis 3 evaluates stylized sketches using static adequacy checks, broken-legacy-primitive detection, `run_l1_falsifier`, and paired broken-mutant detection (`compiler/crates/proofoven-cli/src/exotic.rs`). It does not fold `E_INFOFLOW_SECRET_LEAK` into the Axis 3 score.
3. **Browser WASM (`proofoven-wasm`):** Runs only the pure in-memory `proofoven-pipeline` subset without live Lean 4, Tamarin, or ProVerif. Every browser result is badged `EXPERIMENTAL`.
4. **Native symbolic & ZK solvers:** `native-symbolic-msr` (`EXPERIMENTAL`), `native-trace-equiv` (`SHADOW`), and `native-ac4-ff` uniqueness proofs (`EXPERIMENTAL`) are not substitutes for reference engines or proof-carrying certificates (though replayed `BURNT` counterexamples remain `CERTAIN`).
5. **Unframed concatenation (`||`):** Symbolic engines refuse to award `PROVED` when a protocol uses unframed variable-length concatenation (`||`) lowered as injective tuple pairing (`compiler/crates/proofoven-engines/src/combine/merge.rs`).

---

## 5. Measured Corpus Uncertainty Rates & SV-COMP Scores

ProofOven is evaluated continuously against the Spec 17 **1,263-case labelled corpus** (`specs/17-verified-reliability/corpus/`, Categories `A`–`I` security tests + Categories `J`–`N` language/stdlib feature coverage).

### 5.1 Current Phase F Per-Category Corpus Results (`oven 0.5.2`)

| Category | Cases | CERTAIN-ok | CERTAIN-bad | UNKNOWN | GAPS | UNK % | UNRES % | SV-COMP |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A — Rebranded Clones | 13 | 9 | 0 | 3 | 1 | 23.1% | 30.8% | +13 |
| B — Parameter Perturbations | 19 | 13 | 0 | 6 | 0 | 31.6% | 31.6% | +17 |
| C — Structural Breaks | 23 | 14 | 0 | 6 | 3 | 26.1% | 39.1% | +14 |
| D — Security-Preserving | 13 | 9 | 0 | 4 | 0 | 30.8% | 30.8% | +18 |
| E — Proof Perturbations | 18 | 17 | 0 | 1 | 0 | 5.6% | 5.6% | +17 |
| F — Assumption Perturbations | 12 | 12 | 0 | 0 | 0 | 0.0% | 0.0% | +12 |
| G — Literature Ground Truth | 32 | 15 | 0 | 17 | 0 | 53.1% | 53.1% | +18 |
| H — Novel Designs | 9 | 4 | 0 | 4 | 1 | 44.4% | 55.6% | +5 |
| I — Engine Stress & Edge | 7 | 4 | 0 | 3 | 0 | 42.9% | 42.9% | +5 |
| J — Language Syntax & Ops | 311 | 311 | 0 | 0 | 0 | 0.0% | 0.0% | +311 |
| K — Decls, Modules & Attrs | 268 | 268 | 0 | 0 | 0 | 0.0% | 0.0% | +271 |
| L — Core Stdlib & Builtins | 51 | 51 | 0 | 0 | 0 | 0.0% | 0.0% | +51 |
| M — Crypto Stdlib & Primitives | 370 | 370 | 0 | 0 | 0 | 0.0% | 0.0% | +370 |
| N — Games, Protocols & Proofs | 117 | 117 | 0 | 0 | 0 | 0.0% | 0.0% | +124 |
| **SUBTOTAL A–I (Security)** | **146** | **97** | **0** | **44** | **5** | **30.1%** | **33.6%** | **+119** |
| **SUBTOTAL J–N (Features)** | **1,117** | **1,117** | **0** | **0** | **0** | **0.0%** | **0.0%** | **+1,127** |
| **TOTAL** | **1,263** | **1,214** | **0** | **44** | **5** | **3.5%** | **3.9%** | **+1,246** |

- **Headline Security (`A`–`I`) Unresolved Rate:** **`49/146 (33.6%)`** (`UNKNOWN = 44`, `KNOWN-GAP = 5`, `CERTAIN-wrong = 0`).
- **Tracked gaps (`5`):** `A03_aes_as_codesigndes`, `C03_schnorr_fixed_nonce`, `C09_aead_ignore_aad`, `C10_otp_pad_reuse_lambda`, and `H01_hybrid_kem_dem_aad_drop`.
- **Change vs. Phase D (`03babcb`):** Stronger fail-closed checks across Waves W6–W8 moved 8 security cases from `CERTAIN-ok` to `UNKNOWN`/`KNOWN-GAP` (`105 -> 97` `CERTAIN-ok`, `41 -> 49` unresolved), while keeping **`CERTAIN-wrong = 0`** across all 1,263 cases.

### 5.2 Last Audited Phase D Reference (`03babcb`)

For historical comparison prior to Waves W6–W8, `specs/17-verified-reliability/reports/phase-D-audit.md` recorded `1,222 CERTAIN-ok`, `0 CERTAIN-wrong`, `38 UNKNOWN`, `3 KNOWN-GAP`, `SV-COMP +1,254`, and `A–I` unresolved `41/146 (28.1%)`.

In the Phase D scorer (`corpus/run.py`), `KNOWN-GAP` is awarded strictly when a case has a tracked bug **and** returns `UNKNOWN`; any definite wrong verdict (`PROVED`, `BURNT`, `BURNT-WEAK`, `MODEL-ILLFORMED`, or any forbidden verdict) scores as `CERTAIN-wrong` (`-32` for false `PROVED`, `-16` otherwise).
