# ProofOven Module 4 — Lean 4 Certifying Core, Certificate Wire Protocol & Proof-Search Sub-Plan

> **Parent Module:** [`specs/04-security-prover-and-complexity/plan.md`](plan.md)  
> **Companion Specs:** Grammar & Diagnostics ([`../01-language-and-ir/grammar-and-proof-dsl.md`](../01-language-and-ir/grammar-and-proof-dsl.md)) · Runtime & IPC ([`../06-rust-runtime-and-integrations/plan.md`](../06-rust-runtime-and-integrations/plan.md)) · Rich `oven` CLI ([`../06-rust-runtime-and-integrations/cli-plan.md`](../06-rust-runtime-and-integrations/cli-plan.md)) · Metatheory & Mutation Suite ([`../08-verification-and-test-suite/plan.md`](../08-verification-and-test-suite/plan.md))  
> **Owner Crates & Lean Root:** `crates/proofoven-prover`, `crates/proofoven-rewrite`, `crates/proofoven-lean-bridge`, and `lean/ProofOven/`

---

## 1. Architectural Thesis: Untrusted Search, Fast Minimal Kernel

ProofOven's soundness rests on a strict separation of concerns:
- **Untrusted Search & Falsification (Rust):** `proofoven-rewrite` (`egg`/`egglog`), `proofoven-prover` (adequacy, pattern-directed assumption matching, $\delta$-hybrid lifting, CEGIS simulator synthesis), and `proofoven-cryptanalysis::proto_falsify` (`ReductionFalsifier`) do all heavy search and emit a deterministic, content-addressed **`ProofCertificateV1`**.
- **Trusted Certifying Kernel (Lean 4 + Sliced Mathlib4):** `proofoven-lean-bridge` lowers `ProofCertificateV1` into direct Lean 4 proof-term combinator applications—**never brittle heuristic tactic soup**—and verifies them in a warm persistent Lean 4 worker (`lake env lean --server`) followed by an automated `#print axioms` gate.

### Hard Engineering Budgets
| Metric | Target | Enforcement Mechanism |
| :--- | :--- | :--- |
| **Trusted Kernel Size (`ProofOven.Kernel`)** | **≤ 4,500 LOC** (zero `sorry`, zero `unsafe`) | CI LOC & axiom audit (`oven audit-axioms --strict`) |
| **Incremental Certificate Re-Check Latency** | **< 1.5 s** (p95, warm Lean LSP + `.olean` cache) | Strict Mathlib import slicing + per-hop BLAKE3 cache |
| **Cold Certificate Check (Reactive `PSI-CA`)** | **< 15 s** (prebuilt kernel `.olean`s) | Direct proof-term combinators (no `aesop`/blind `simp` loops) |
| **Rewrite Rule Soundness Coverage** | **100% 1-to-1 bijection** | CI manifest lock (`rewrites.manifest.json` ↔ `RewriteSoundness.lean`) |
| **`ReductionFalsifier` Fast-Burn Latency** | **< 2.0 s** on broken reductions (e.g., reactive `PSI-CA` `1/4` guessing bug) | Progressive finite-domain shrinking + exact rational WMC/SMT |

---

## 2. Lean 4 Workspace (`lean/`), Lake Setup & Mathlib Import Slicing

A common failure mode in Lean 4 verification tools is importing `Mathlib` monolithically, which pulls 3,000+ `.olean` files and adds 15–35 seconds of startup/elaboration overhead to every generated theorem. ProofOven enforces **strict three-tier Mathlib import slicing**:

```text
lean/
├── lean-toolchain                        # Pinned Lean 4 release (e.g., leanprover/lean4:v4.16.0)
├── lakefile.toml                         # Pinned Mathlib4 commit + optional VCVio dependency
└── ProofOven/
    ├── Kernel/                           # TIER A: Minimal imports (~30 Mathlib leaf files, <1s load)
    │   ├── CostExpr.lean                 # Symbolic cost/query expressions (pow/log2/sqrt) + normalizer
    │   ├── Dist.lean                     # Finite discrete sub-distributions (SPMF), TVD, Rényi div
    │   ├── Interface.lean                # Typed reactive Interface, OracleSpec, DomainTag
    │   ├── GradedComp.lean               # Free monad with State + Sample + Query + Tick + Abort
    │   ├── StatePkg.lean                 # SSP reactive packages, comp (∘), par (‖), framing
    │   ├── PRHL.lean                     # Tier 0 relational pRHL combinators (coupling, bad-event, loop)
    │   ├── Adequacy.lean                 # Kernel-checked ProtocolDigest, SimIsolated, ReactiveHorizon
    │   ├── Meta.lean                     # Triangle ineq, Fundamental Lemma, δ-hybrid, Forking, TreeForking, UC
    │   ├── Rewrites.lean                 # @[proofoven_rewrite_sound] lemmas (1-to-1 with egg / egglog)
    │   └── BoundNorm.lean                # Fast certified non-negative real inequality checker
    ├── Measure/                          # TIER B (Phase 3b): Isolated continuous distributions (CKKS, continuous Laplace/Gaussian DP)
    │   └── SMeasure.lean                 # MeasureTheory.SubProbabilityMeasure + SPMF.toSMeasure coercion
    ├── Quantum/                          # TIER B: Isolated quantum imports (never pulled by classical proofs!)
    │   ├── QOracle.lean                  # Superposition oracle interface + depth/query grading
    │   ├── QromLifting.lean              # Audited Phase-4 O2H / SC-O2H / DS-O2H / M&R rules
    │   └── DensitySem.lean               # Phase-5 cq-states, Kraus CPTNI, trace distance (Mathlib Matrix)
    ├── Interop/
    │   ├── VCVioBridge.lean              # Optional bidirectional functor to Verified-zkEVM/VCVio
    │   ├── SampCertBridge.lean           # Discrete Gaussian / Laplace sampler certificates (SampCert)
    │   ├── CompPolyBridge.lean           # Polynomial / NTT / Reed-Solomon bridge (CompPoly)
    │   └── ArkLibBridge.lean             # SNARK / FRI / IOP soundness lemmas (ArkLib)
    ├── Std/                              # Certified stdlib interfaces (Groups, Rings, SBoxes, Assumptions)
    └── Metatheory/                       # Module 08 soundness suite (BitWordSem, AxiomAudit, LRATSoundness, ...)
```

### 2.1 `lakefile.toml` Skeleton & Import Discipline
```toml
name = "ProofOven"
defaultTargets = ["ProofOven"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "<pinned-mathlib-rev>"

# Optional VCVio bridge gated behind lake option / separate target so core kernel builds stay fast
[[lean_lib]]
name = "ProofOven"
globs = ["ProofOven.Kernel.+", "ProofOven.Std.+"]

[[lean_lib]]
name = "ProofOvenQuantum"
globs = ["ProofOven.Quantum.+"]

[[lean_lib]]
name = "ProofOvenMetatheory"
globs = ["ProofOven.Metatheory.+"]
```

**Import Slicing Rule (CI-Enforced):**
- `ProofOven.Kernel.*` may **only** import leaf modules from `Std` and minimal `Mathlib` (`Mathlib.Data.ENNReal.Basic`, `Mathlib.Data.NNReal.Basic`, `Mathlib.Probability.ProbabilityMassFunction.Monad`, `Mathlib.Data.Fintype.Basic`, `Mathlib.Data.ZMod.Basic`, `Mathlib.Algebra.Group.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Positivity`).
- Heavy `Mathlib.Analysis.*`, `Mathlib.MeasureTheory.*`, and `Mathlib.LinearAlgebra.Matrix.*` are **forbidden** inside `ProofOven.Kernel.*` and confined strictly to `ProofOven.Quantum.DensitySem` and `ProofOven.Std.Lattice` so classical protocol certificates typecheck in sub-second time.

---

## 3. Exact Lean 4 Kernel Formalization (`ProofOven.Kernel`)

### 3.1 Avoiding Universe & Measurability Traps (`Dist.lean`)
Cryptography over bitvectors, finite fields, prime-order cyclic groups, and discretized lattice distributions operates over **countable/finite discrete supports**. Using continuous `MeasureTheory.Measure` inside the kernel creates massive measurability proof obligations on every `bind`.

Instead, `ProofOven.Kernel.Dist` defines discrete **sub-probability mass functions (`SPMF α`)** directly as `PMF (Option α)` (where `none` = `abort` / $\bot$ mass, and `some a` = value `a`):
- Zero measurability side-obligations (`Measurable f` never appears!).
- Exact `Monad` (`pure`, `bind`) with `LawfulMonad`, `bind_comm` for independent draws, and `bijective_reparam` via `Equiv` on `Fintype`.
- **Total Variation Distance:** `tvd (p q : SPMF α) : ℝ≥0∞ := (1/2) * ∑' x, edist (p x) (q x)` with machine-checked triangle inequality, data-processing inequality (`tvd (p.bind f) (q.bind f) ≤ tvd p q`), and exact `tvd p q = 0 ↔ p = q`.
- **Rényi Divergence (`RenyiDiv α P Q`):** Defined over discrete supports for $\alpha \in (1, \infty)$ with the Bai–Lepoint–Roux-Langlois–Sakzad–Stehlé–Steinfeld search-game probability lifting lemma (`renyi_search_lift`) for lattice smudging / Gaussian flooding proofs.

### 3.2 Reactive Stateful Packages & Cost Grading (`GradedComp.lean`, `StatePkg.lean`)

```lean
namespace ProofOven.Kernel

/-- Symbolic cost & query expression (matches Rust `SymNat`, supporting O2H `sqrt`, IPA `log2`, and tree-extraction `pow`). -/
inductive CostExpr (Var : Type) where
  | const : ℕ → CostExpr Var
  | var   : Var → CostExpr Var
  | add   : CostExpr Var → CostExpr Var → CostExpr Var
  | mul   : CostExpr Var → CostExpr Var → CostExpr Var
  | pow   : CostExpr Var → CostExpr Var → CostExpr Var
  | log2  : CostExpr Var → CostExpr Var
  | sqrt  : CostExpr Var → CostExpr Var
  | max   : CostExpr Var → CostExpr Var → CostExpr Var
  deriving DecidableEq, Repr

/-- Typed reactive interface (small universe `Type 0` to keep composition universe-clean). -/
structure Interface where
  Op  : Type
  Dom : Op → Type
  Cod : Op → Type
  [decOp : DecidableEq Op]

/-- Empty interface (closed package). -/
def EmptyIface : Interface := ⟨PEmpty, PEmpty.elim, PEmpty.elim⟩

/-- Disjoint sum of two interfaces for parallel package composition (P₁ ‖ P₂). -/
def SumIface (I₁ I₂ : Interface) : Interface where
  Op  := I₁.Op ⊕ I₂.Op
  Dom := Sum.elim I₁.Dom I₂.Dom
  Cod := Sum.elim I₁.Cod I₂.Cod

/-- Cost-graded stateful probabilistic computation over state S importing interface I. -/
inductive GradedComp (I : Interface) (S : Type) : Type → Type 1 where
  | ret    : α → GradedComp I S α
  | abort  : GradedComp I S α
  | sample : {β : Type} → SPMF β → (β → GradedComp I S α) → GradedComp I S α
  | get    : (S → GradedComp I S α) → GradedComp I S α
  | put    : S → GradedComp I S α → GradedComp I S α
  | query  : (op : I.Op) → I.Dom op → (I.Cod op → GradedComp I S α) → GradedComp I S α
  | tick   : CostAtom → GradedComp I S α → GradedComp I S α

/-- Reactive Stateful Package (SSP): imports I, exports E, owns private state State. -/
structure StatePkg (I E : Interface) where
  State   : Type
  init    : State
  handler : (op : E.Op) → E.Dom op → GradedComp I State (E.Cod op)
```

**Core Algebraic Operators & Certified Meta-Theorems (`StatePkg.lean`, `Meta.lean`):**
1. **Sequential Composition (`P ∘ Q : StatePkg I E`):** Given `P : StatePkg M E` and `Q : StatePkg I M`, state is `P.State × Q.State`; every `query op x` in `P` invokes `Q.handler op x` threading `Q.State` while framing `P.State` untouched.
2. **Disjoint Parallel Composition (`P ‖ Q : StatePkg (SumIface I₁ I₂) (SumIface E₁ E₂)`):** State is `P.State × Q.State`; handlers touch *only* their own half of the product state, making state disjointness **structural by construction**!
3. **Contextual Congruence (`SSP.whiskering`):**
   ```lean
   theorem SSP.whiskering {I M E : Interface}
       (C : StatePkg M E) (P Q : StatePkg I M) (ε : BoundExpr)
       (h : PkgIndist P Q ε) :
       PkgIndist (C ∘ P) (C ∘ Q) (ε.liftCost C.staticGrade)
   ```
4. **Identical-Until-Bad (`GameHop.fundamental_lemma`):** Given two packages `P, Q : StatePkg I E` instrumented with a shared Boolean `bad` flag whose handlers are syntactically identical while `bad = false`, `∀ D, Advantage D P Q ≤ Pr[bad = true in run D P]`.
5. **$\delta$-Round Hybrid Induction (`Hybrid.delta_round_lift`):** Given a family `H : Fin (δ + 1) → StatePkg I E` and a uniform step bound `∀ i : Fin δ, PkgIndist (H i.castSucc) (H i.succ) ε_step`, proves `PkgIndist (H 0) (H (Fin.last δ)) (δ * ε_step)` with exact runtime/query translation.
6. **General Forking Lemma (`Forking.general_forking`):** Bellare–Neven (2006) concrete bound `ε_fork ≥ ε * (ε / q_H - 1 / |Ch|)` with runtime `2 * t + t_fork` for Fiat–Shamir / $\Sigma$-Bullets knowledge extraction.

**Reactive Scope Clarity (V1.0 Atomic `StatePkg` vs. Phase 4–5 Re-Entrant Asynchronous UC):**
- **V1.0 (`StatePkg` — `SSP_Realizes` / `Sim_Secure`):** `handler` executes atomically per turn (`on input` / `on recv`), which is exact for Game-Based proofs, SSP, and turn-based/synchronous multi-round reactive protocols (including `PSI-CA` / `PSI-SUM`, 2PC, OPRF, OT, KEMs, Signatures, Sigma/NIZK).
- **Phase 4–5 (Resumption ITM + Coin-Tape Layer — Full Async `UC_Realizes`):** Adds small-step `Yield` continuations and explicit randomness-tape logging for arbitrary re-entrant multi-session asynchronous UC scheduling and adaptive-corruption-without-erasures (`CDNO` deniable encryption).
- **Closing the Dual-Lowering TCB Gap:** `BitWordSem.lean`, `AlgLatQSem.lean`, and `ProtoSem.lean` expose computable Lean reference evaluators (`#eval` / compiled runner) differentially cross-checked against `proofoven-eval` on small KAT & `proptest` traces in Tier-1 PR CI to guarantee bit-exact alignment between Rust execution and Lean semantics.

### 3.3 Kernel-Enforced Model Adequacy (`Adequacy.lean`)

The Anti-Shortcut Gate is enforced *twice*—fast in Rust (`proofoven-prover::adequacy`), and unbypassably inside Lean 4 types:
- **`ProtocolDigest` Identity (`Gate 2`):** Every generated security theorem takes the exact lowered `RealPkg Π` term with a checked `protocolDigestEq : digest Π = 0x<blake3_hex>` certificate; swapping in a hand-edited `Π_toy` fails Lean typechecking (`E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`).
- **`SimIsolated` Interface Typing (`Gate 4`):** A simulator `Sim` for `Ideal F` has type `StatePkg (F.LeakageIface ⊕ TrapdoorIface) AdvViewIface`. Because `F`'s honest-party inputs are *not* in `F.LeakageIface`, a simulator **cannot even be typed** if it tries to read honest inputs or coins (`E_ADEQ_SIM_ISOLATION_VIOLATION`).
- **`ReactiveHorizon` Indexing (`Gate 1`):** Functionalities with persistent mutable state carry `Horizon.MultiRound δ`, which cannot be passed to `OneShotGame` theorems (`E_ADEQ_STATEFUL_COLLAPSE`).
- **`NonVacuousComplete` Obligation (`Gate 5`):** Every `✓ BAKED` theorem requires a companion completeness witness proving honest execution terminates without unconditional abort (`Pr[HonestRun Π ≠ abort ∧ Output = F] ≥ 1 - ε_correct`), blocking vacuous security proofs (`E_ADEQ_VACUOUS_PROTOCOL`).
- **Presampling Tapes (`Clutch`/`Foxtrot`-style Asynchronous Sampling):** `StatePkg` supports optional presampling tape slots in `S` (coupling coins sampled lazily in Round $r_2$ by `Sim` against coins sampled eagerly in Round $r_1$ by `Real`), eliminating the biggest lockstep-pRHL pain point in multi-round reactive proofs.

### 3.4 Certified Rewrite Bijection Lock (`Rewrites.lean` ↔ `proofoven-rewrite`)

Every `egg` rewrite rule in Rust carries a unique `RuleId` (e.g., `"rw_otp_mask_elim"`, `"rw_ro_lazy_eager"`, `"rw_sample_comm"`, `"rw_ddh_factor"`). At build time:
1. `proofoven-rewrite` exports `rewrites.manifest.json` (`rule_id`, `lhs_sexp`, `rhs_sexp`, `side_conds`, `blake3`).
2. Every soundness lemma in `ProofOven/Kernel/Rewrites.lean` is tagged with a custom Lean 4 attribute:
   ```lean
   @[proofoven_rewrite_sound "rw_otp_mask_elim"]
   theorem rw_otp_mask_elim {n : ℕ} (m : BitVec n) :
       (SPMF.uniform (BitVec n)).bind (fun k => pure (k ^^^ m)) = SPMF.uniform (BitVec n) := by
     exact SPMF.bijective_reparam (Equiv.xorRight m)
   ```
3. `oven audit-axioms --strict` runs a Lean meta-check asserting a **100% 1-to-1 bijection** between `rewrites.manifest.json` and `@[proofoven_rewrite_sound]` zero-`sorry` theorems.

---

## 4. Rust ↔ Lean 4 Proof Certificate Wire Protocol (`ProofCertificateV1`)

`proofoven-prover` never generates fragile tactic scripts. Instead, it emits a canonical, deterministic `ProofCertificateV1` consumed by `proofoven-lean-bridge`:

```rust
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProofCertificateV1 {
    pub schema_version: u32,               // 1
    pub protocol_blake3: [u8; 32],         // Gate 2 exact identity digest H(Π)
    pub scenario_id: String,               // e.g., "S3_MaliciousL_SemiHonestS"
    pub rigor_level: RigorLevel,           // L2 | L3
    pub target_claim: ClaimCert,           // UCRealizes | SimSecure | GameIndist | CryptanalyticBound
    pub declared_assumptions: Vec<AssumptionRef>,
    pub hops: Vec<HopCertificate>,         // Ordered DAG edges H_0 ~> H_1 ~> ... ~> H_k
    pub final_bound_ast: BoundAstCert,     // Exact symbolic BoundExpr + CostPoly map
    pub axiom_policy: AxiomPolicy,         // StrictClassical | AuditedQromLayer1
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum HopCertificate {
    /// Zero-loss e-graph equivalence replay (direct 1-to-1 rule applications, zero search in Lean).
    EggEquiv {
        from_game: GameId,
        to_game: GameId,
        steps: Vec<EggExplanationStep>,    // Each step = (RuleId, subst, subterm_path, side_cond_proof)
    },
    /// Bellare-Rogaway identical-until-bad hop.
    BadEvent {
        from_game: GameId,
        to_game: GameId,
        bad_flag: SymbolId,
        bad_bound: BoundAstCert,
        bad_bound_steps: Vec<EggExplanationStep>,
    },
    /// Statistical TVD or Rényi divergence hop.
    Statistical {
        from_game: GameId,
        to_game: GameId,
        metric: StatMetric,                // Tvd | Renyi { alpha }
        bound: BoundAstCert,
        lemma_id: String,
    },
    /// Computational assumption reduction via SSP whiskering.
    AssumptionReduction {
        from_game: GameId,
        to_game: GameId,
        assumption: AssumptionRef,
        reduction_pkg: PackageIr,          // Wrapper R such that from ≡ R∘L_A and to ≡ R∘R_A
        left_factor_steps: Vec<EggExplanationStep>,
        right_factor_steps: Vec<EggExplanationStep>,
        cost_overhead: CostPolyCert,       // Exact Δt(q) and query map φ_R(q)
    },
    /// Inductive δ-round or U-user hybrid lifting.
    HybridLift {
        from_game: GameId,
        to_game: GameId,
        count_expr: SymNat,                // δ or U
        param_game: ParamGameIr,           // H(i)
        boundary_zero_steps: Vec<EggExplanationStep>,
        boundary_end_steps: Vec<EggExplanationStep>,
        step_cert: Box<HopCertificate>,
    },
    /// Multi-round (k_1, ..., k_μ)-tree special-soundness extraction (AFK21: Bulletproofs IPA / FRI).
    TreeForking {
        from_game: GameId,
        to_game: GameId,
        arities: Vec<SymNat>,
        oracle: SymbolId,
        bound: BoundAstCert,
    },
    /// Well-founded recursive proof induction (e.g., Nova / HyperNova IVC folding).
    WellFoundedInduction {
        from_game: GameId,
        to_game: GameId,
        measure: SymNat,
        base_cert: Box<HopCertificate>,
        step_cert: Box<HopCertificate>,
    },
    /// QROM O2H / SC-O2H / DS-O2H / Measure-and-Reprogram hop.
    QromO2h {
        from_game: GameId,
        to_game: GameId,
        mode: O2hMode,                     // Unruh | SemiClassical | DoubleSided | MeasureReprogram
        query_var: SymbolId,
        find_bound: BoundAstCert,
    },
    /// SAT LRAT cryptanalytic active S-box lower bound (HiGHS MILP finds B; CaDiCaL SAT proves < B UNSAT + LRAT).
    CryptanalyticBoundCert {
        target_fn: BitWordFnId,
        theorem_kind: SymBoundKind,        // MinTrailActiveSBoxes | MaxMarkovTrailWeight (explicit Markov scope!)
        min_weight: u32,
        cnf_blake3: [u8; 32],
        lrat_path: String,
    },
    /// L2 outline only (rejected with E_L3_ADMIT_FORBIDDEN under L3 / --strict).
    AdmitHop { from_game: GameId, to_game: GameId, reason: String, claimed_bound: BoundAstCert },
    /// Tier-3 interactive human Lean lemma fallback.
    LeanEscape { from_game: GameId, to_game: GameId, lean_lemma_name: String },
}
```

### 4.1 Deterministic Lean 4 Code Emission & Persistent LSP Checking

`proofoven-lean-bridge` compiles each `HopCertificate` into an independent cached Lean theorem (`hop_0`, `hop_1`, …) composed via `GameHop.triangle_ineq`:

```lean
-- Auto-generated by proofoven-lean-bridge from ProofCertificateV1 (BLAKE3: e4f19a7c...)
import ProofOven.Kernel.Meta
import ProofOven.Kernel.Rewrites
import ProofOven.Std.PK.ElGamal

namespace ProofOven.Cert.PSI_CA

theorem hop_0_lazy_ro : PkgIndist H0 H1 0 := by
  refine ProofOven.Kernel.Rewrites.rw_ro_lazy_eager ?_
  decide

theorem hop_1_extract_zkp (h_ks : KnowledgeSoundBound ZKP ε_ks) :
    PkgIndist H1 H2 ε_ks := by
  refine SSP.whiskering ExtractL (ZKP.Real) (ZKP.Ideal) ε_ks h_ks

theorem hop_2_delta_ddh (h_ddh : DDHBound G ε_ddh) :
    PkgIndist H2 H3 (δ * ε_ddh) := by
  refine Hybrid.delta_round_lift H_hyb (fun i => ?_)
  exact SSP.whiskering (RedDDH i) (DDH.Real G) (DDH.Ideal G) ε_ddh h_ddh

theorem psi_ca_malicious_sim
    (h_ddh : DDHBound G ε_ddh)
    (h_ks  : KnowledgeSoundBound ZKP ε_ks) :
    PkgIndist (RealPkg PSI_CA) (IdealPkg F_PSI_CA ∘ Sim_PSI_CA)
      (δ * ε_ddh + ε_ks + stat_coll) := by
  refine GameHop.triangle_ineq hop_0_lazy_ro ?_
  refine GameHop.triangle_ineq (hop_1_extract_zkp h_ks) ?_
  exact GameHop.bound_mono (hop_2_delta_ddh h_ddh) (by bound_norm)

-- Mandatory Axiom Audit Epilogue (fails build on sorryAx or undocumented axioms)
#proofoven_audit_axioms psi_ca_malicious_sim [StrictClassical]
end ProofOven.Cert.PSI_CA
```

**Caching & Warm Worker Flow:**
1. Compute `cert_key = BLAKE3(canonical_bytes(HopCertificate) || kernel_olean_digest || lean_version)`.
2. Check L2 disk cache (`.proofoven/cache/lean/<cert_key>.ok`). On hit, skip Lean invocation (`0 ms`).
3. On miss, dispatch the single hop file to the persistent `lake env lean --server` LSP worker pool (`didOpen` → wait for diagnostics → parse `E_LEAN_*` errors back to exact `.oven` spans via `SourceMap`).
4. Cache verified `.olean` + axiom audit digest; return certified `BoundAST` to `proofoven-complexity`.

---

## 5. Deterministic Proof-Search Schedule & `ReductionFalsifier` Algorithm

To make `oven bake` predictable (never hanging unpredictably and reliably burning broken reductions in seconds), `proofoven-prover` and `proofoven-cryptanalysis::proto_falsify` follow two exact deterministic algorithms.

### 5.1 Stratified `egg` Saturation & Secret-Isolation Factoring (`proofoven-prover`)

**Fast Type-Directed Pre-Pass (`Owl`-Inspired, Phase 3) & Stratified `egg` Saturation:**
Before invoking full equality saturation, an optional **`Owl`-style information-flow / secrecy-label pre-pass** (Phase 3) discharges routine KEM/AEAD/PRF/MAC confidentiality & authenticity obligations in milliseconds—leaving `egg` and Lean 4 for the creative algebraic, hybrid, and simulation hops.

Instead of firing all rewrite rules simultaneously (which causes e-graph blowup on multi-round protocols), saturation runs in **4 deterministic strata** with fixed per-stratum budgets (`node_limit`, `iter_limit`, `timeout_ms`), **De Bruijn / scoped binder indexing** (preventing capture bugs), **strictly zero-loss ($\varepsilon = 0$) e-classes** (all $\Delta > 0$ hops live solely as outer DAG edges), and deterministic tie-breaking by `(ast_cost, blake3_hash)`:

| Stratum | Active Rule Families | Purpose | Typical Budget |
| :---: | :--- | :--- | :--- |
| **S0** | Algebraic / Group / Field / Pairing / BitVec normalization | Canonicalize expressions (`(g^a)^b → g^(a*b)`, `x ⊕ x → 0`) | 20k nodes / 150 ms |
| **S1** | SSP Package Algebra (`comp_assoc`, `par_interchange`, framing, dead-state pruning) | Align package boundaries and commute disjoint state ops | 30k nodes / 250 ms |
| **S2** | Probabilistic Blinding / OTP reparam / Lazy↔Eager RO | Erase one-time masks and prepare oracle tables | 40k nodes / 400 ms |
| **S3** | Assumption-Boundary Factoring (`L_A` pattern match + Secret Isolation) | Synthesize reduction wrapper $\mathcal{R}$ such that $G \equiv \mathcal{R} \circ L_A$ | 50k nodes / 600 ms |

**Tier 1 Lean 4 Ecosystem Libraries (`ProofOven/Interop/`):**
Alongside `Verified-zkEVM/VCVio`, ProofOven integrates three focused Lean 4 libraries as optional Tier 1 bridges (keeping `ProofOven.Kernel` minimal and fast):
- **`SampCert`** — machine-checked discrete Gaussian and Laplace sampler certificates for lattice cryptography and differential privacy.
- **`CompPoly`** — verified polynomial, NTT, and Reed–Solomon algebra shared with SNARK/STARK/PQC specifications.
- **`ArkLib`** — verified IOP, FRI, and SNARK soundness lemmas imported as certified leaf assumptions.

**`egglog` Rewrite Rollout (33 → 120+ Rules, Phase 4):**
The current Phase 2 rule bank has **33 `egg` rules** with a 100% 1-to-1 `@[proofoven_rewrite_sound]` bijection lock. In Phase 4, ProofOven expands to **120+ relational `egglog` rules** in three Lean-verified batches (**33 → 65 → 120+**), every batch gated by `oven audit-axioms --strict` ensuring zero unproven rules ever enter the prover.

**Side-Condition Discharge & `lean-smt`:** Purely syntactic side-conditions (`free_vars`, `state_writes`, `is_uniform_fresh`) are checked in $O(1)$ via `CryptoAnalysis` e-class metadata. Arithmetic/domain-tag side-conditions (e.g., $x \neq y$, disjoint `Domain` prefixes, `SymNat` inequalities) are discharged by a bounded cached query (50 ms cap) via pure-Rust **`proofoven-solver`** or optional **`@pack/smt`** (`Z3`/`cvc5`), with `cvc5` proof terms optionally reconstructed directly inside Lean 4 via **`ufmg-smite/lean-smt`** so SMT solvers remain 100% outside the TCB.

**Secret-Isolation Failure → `E_PROVER_SECRET_ESCAPE`:**
When S3 matches assumption pattern $L_A$ (e.g., `DDH` secrets `a, b`) inside game $G$, it computes the live dataflow escape set of $L_A$'s bound secrets into the surrounding context $\mathcal{R}$. If any secret variable escapes (e.g., `send(a + r)`), factoring aborts cleanly and populates `BurnCause::ReductionSecretEscape { assumption, secret_var, alloc_span, escape_span }` so `oven bake` prints the exact `🔥 BURNT` autopsy.

### 5.2 `ReductionFalsifier` Concrete Algorithm (`proofoven-cryptanalysis::proto_falsify`)

Before `oven bake` spends seconds running full E-graph/CEGIS/Lean proof search—or whenever a `hop H_i ~> H_j` fails to discharge—`ReductionFalsifier` tests whether the claimed hop inequality $|\Pr[G_{\text{left}}(\mathcal{A}) = 1] - \Pr[G_{\text{right}}(\mathcal{A}) = 1]| \le \varepsilon_{\text{claimed}}$ is **mathematically false** (e.g., a reactive `PSI-CA` draft's invalid `1/4` guessing reduction or dropped advantage term):

1. **Progressive Finite-Domain Instantiation Schedule:**
   Instantiates symbolic parameters on an ascending ladder of tiny exact finite models (respecting user overrides from `.pohint` `falsify_domain`):
   - **Stage F0 (Micro — < 100 ms):** Group order $p = 3$, bit-width $w = 2$, set universe $|U| = 2$, rounds $\delta = 1$, queries $q = 1$.
   - **Stage F1 (Small — < 500 ms):** $p = 5$, $w = 3$, $|U| = 3$, $\delta = 2$, $q = 2$.
   - **Stage F2 (Medium — < 1.5 s):** $p = 7$, $w = 4$, $|U| = 4$, $\delta = 3$, $q = 3$.
2. **Exact Rational Probability Compilation (Zero Floating-Point Error):**
   - Lowers both `G_left` and `G_right` on the finite model into an exact finite decision/probability DAG where adversary choices are symbolic variables $\vec{\alpha}$ and challenger coin draws are weighted branches with exact `BigRational` (`num-bigint`) weights.
   - Compiles the adversary-maximization query $\exists \vec{\alpha}, D^*.\; \left|\Pr[G_{\text{left}}(\vec{\alpha}, D^*) = 1] - \Pr[G_{\text{right}}(\vec{\alpha}, D^*) = 1]\right| > \varepsilon_{\text{claimed}}(\text{model})$ into **`Z3` (`QF_LRA` / `QF_BV`)** (or direct exact-rational dynamic programming when $|\vec{\alpha}| \le 12$).
3. **Zero-False-Positive Re-Execution:**
   - If `SAT`, extracts the concrete adversary lookup table $\mathcal{A}^*$ and input distribution $D^*$, computes exact rational probabilities by running `proofoven-eval` exhaustively over the finite coin space, verifies $\text{Adv}_{\text{exact}}(\mathcal{A}^*) > \varepsilon_{\text{claimed}}$, and emits **`E_REDUCTION_FALSIFIED`** (`🔥 BURNT`) with the exact rational counterexample (e.g., `1/4 = 0.25 > 0`).
   - If `UNSAT` on all finite stages, returns `NoCounterexampleFound` and hands off cleanly to full proof search (never claiming soundness from bounded testing!).

---

## 6. Two-Layer Quantum Core (`ProofOven.Quantum`) & `VCVio` Bridge

### 6.1 Audited Axiom Governance (`AxiomAudit.lean`)
Every Lean theorem emitted by `proofoven-lean-bridge` ends with `#proofoven_audit_axioms <thm> [<policy>]`, which inspects Lean's environment recursively via `Lean.collectAxioms`:
- **`StrictClassical` policy:** Permits **only** Lean's 3 standard foundations (`propext`, `Classical.choice`, `Quot.sound`). Any `sorryAx` or custom axiom fails with **`E_LEAN_AXIOM_AUDIT_FAIL`** (`🔥 BURNT`).
- **`AuditedQromLayer1` policy** *(Phase 4, `--quantum` only)*: Additionally permits explicitly whitelisted, literature-cited axioms tagged `@[proofoven_audited_axiom "<citation>"]` (`Unruh14_O2H`, `AHU19_SC_O2H`, `BHH+19_DS_O2H`, `DFMS19_MR`, `EasyPQC_ClassicalLift`). Every used quantum axiom is **surfaced explicitly** in the `oven bake` Security Dossier and LaTeX bound table until discharged from linear algebra in Phase 5 (`DensitySem.lean`).

### 6.2 Phase-5 First-Principles Quantum Discharge (`DensitySem.lean`)
- Models $n$-qubit quantum registers as finite-dimensional positive semidefinite operators $\rho \in \text{Matrix}(\text{Fin } 2^n, \text{Fin } 2^n, \mathbb{C})$ with $\text{Tr}(\rho) \le 1$, paired with classical states as cq-states $\sum_c p_c |c\rangle\langle c| \otimes \rho_c$.
- Models measurements and partial trace (`discard`) as completely positive trace-non-increasing (CPTNI) Kraus superoperators $\mathcal{E}(\rho) = \sum_i K_i \rho K_i^\dagger$ with $\sum_i K_i^\dagger K_i \preceq I$.
- Proves `PQ.classical_equiv_lift` and `AHU19_SC_O2H` directly over trace distance $T(\rho, \sigma) = \frac{1}{2}\|\rho - \sigma\|_1$, shrinking the quantum TCB to Mathlib linear algebra.

### 6.3 Bidirectional `VCVio` Adapter (`ProofOven.Interop.VCVio`)
- Translates stateless/single-oracle `StatePkg`s to and from `Verified-zkEVM/VCVio`'s `OracleComp` via `toOracleComp` and `ofOracleComp`, accompanied by `VCVioBridgeSoundness.lean` proving exact `evalDist` preservation (`PMF`/`SPMF` equality).
- Allows importing verified `ArkLib` / `VCVio` primitives (e.g., Plonk, FRI, Fiat–Shamir gadgets) directly as certified leaf assumptions inside ProofOven reactive protocols.

---

## 7. Phased Implementation Plan (Aligned with `ROADMAP.md` Phases 0–5)

| Phase (`ROADMAP.md`) | Kernel, Wire Protocol & Search Deliverables | Hard Exit Gate |
| :--- | :--- | :--- |
| **Phase 0** *(Months 1–2)* | Initialize `lean/` Lake workspace with strict Mathlib leaf slicing; implement `Dist.lean`, `CostExpr.lean`, `Interface.lean`, `GradedComp.lean`, and `AxiomAudit.lean`. | `lake build ProofOven` succeeds cleanly; single-file leaf import load time `< 1.0 s`; zero `sorry`. |
| **Phase 1** *(Months 3–5)* | Implement `ReductionFalsifier` (Stages F0–F2 with exact `BigRational` + `Z3`) and wire into `oven bake --level L1`. | Catches reactive `PSI-CA` `1/4` guessing bug & dropped advantage term in `< 2.0 s` with re-executed rational counterexample (`E_REDUCTION_FALSIFIED`). |
| **Phase 2** *(Months 6–9, **V1.0**)* | Complete `StatePkg.lean` (`SSP_Realizes` / `Sim_Secure`), `PRHL.lean` (Tier 0 relational combinators), `Adequacy.lean`, `Meta.lean` (triangle ineq, Fundamental Lemma, $\delta$-hybrid, Forking), `Rewrites.lean` + CI bijection lock (33 rules), `BoundNorm.lean`, `ProofCertificateV1` emitter, warm Lean 4 LSP worker pool, precompiled kernel `.olean` tarball caching (`@pack/lean`), and 4-stratum binder-safe `egg` saturation + secret-isolation factoring (with explicit `.oven` `simulator` blocks for V1.0). | Full `✓ BAKED` Lean 4 certificates (zero `sorry`, clean `StrictClassical` axiom audit, `< 1.5 s` warm hop check) for `OTP`, `Shamir`, `PRF→IND-CPA`, `ElGamal/DDH`, `Schnorr/FS`, and reactive `PSI-CA` / `PSI-SUM`. |
| **Phase 3a** *(Months 10–12, V1.3)* | Add `CryptanalyticBoundCert` (`HiGHS` search → `CaDiCaL` SAT + `Std.Tactic.BVDecide.LRAT`) wired to default-bundled permissive solvers (`default = ["bundled-cadical", "bundled-highs"]`). | AES-4r/PRESENT/Ascon `MinTrailActiveSBoxes` bounds Lean-certified via LRAT. |
| **Phase 3b** *(Months 12–14, V1.5)* | Add `TreeForking` (AFK21), isolated Tier-B `ProofOven.Measure` (`SMeasure` for continuous DP & CKKS), Tier 1 bridges (`VCVioBridge`, `SampCertBridge`, `CompPolyBridge`, `ArkLibBridge`), pure-Rust **`proofoven-solver`** (`QF_BV` CDCL SAT+LRAT), and automated **CEGIS simulator synthesis** emitting `ProofCertificateV1`. | `VCVio`/`SampCert`/`CompPoly`/`ArkLib` bridge soundness checks green; CEGIS auto-synthesizes reactive `PSI-CA` simulator. |
| **Phase 4** *(Months 15–19, V2.0)* | Implement `ProofOven.Quantum.QOracle` & `QromLifting` (`AuditedQromLayer1` O2H / SC-O2H / DS-O2H / M&R), **`egglog` 33 → 65 → 120+ rule rollout** (each batch Lean-verified under `@[proofoven_rewrite_sound]`), `QromO2h` + `WellFoundedInduction` (IVC/Nova) certificate emission. | 120+ rules pass bijection lock; ML-KEM FO-transform `✓ BAKED` under `--quantum` with audited `AHU19_SC_O2H` tag visibly reported in dossier. |
| **Phase 5** *(Months 20–30+, V3.0+)* | Complete `ProofOven.Quantum.DensitySem` discharging Layer-1 O2H and classical-lift axioms from finite-dimensional Kraus/cq-state semantics. | Zero Phase-4 quantum axioms remaining in `#print axioms` for ML-KEM FO & BB84 QKD. |

---

## 8. Planned Future Track — Independent Rust Certificate Checker (`proofoven-certcheck`), Optional Lean Backend & Closing the Label-Only Hop Gap

> **Status:** Planned Later Track *(deferred; design decisions in §8.4 to be finalized before implementation).*

### 8.1 Current Audit of What Lean Actually Checks (`HopProof.lean`)

Today, `oven cook <file.oven> --to lean` emits per-theorem goals of the form:
```lean
theorem <name>_hop_chain_valid :
  checkHopChain hops_<name> claimed_<name> = true := by decide
```
`by decide` evaluates the deterministic boolean checker `checkHopChain` (`lean/ProofOven/Kernel/HopProof.lean`) on the certificate data, and the library-level theorem `hop_chain_bound_sound` (proved once in `ProofOven.Kernel.HopProof`) establishes that acceptance implies `sumHopLosses hops ≤ claimed`.

Inspecting `HopEvidence.isValid` (`HopProof.lean`) reveals an important split in what the kernel independently checks versus what currently relies on the Rust prover:

| `HopEvidence` variant | What `HopProof.lean` currently checks | Gap / Status |
| :--- | :--- | :--- |
| `rewriteEquiv` | Replays every `CryptoStep` continuously against the registered rule manifest (`canonicalRewriteRules`) | Real independent check |
| `cryptanalyticLrat` | Runs `Lrat.checkLrat` (backed by `Lrat.checkLrat_sound`) | Real independent check |
| `hybridLift` | Non-empty `countExpr` + recursive `inner.isValid` | Structural (inherits inner gap) |
| `treeForking` | Non-empty `arities` with every `k > 0` | Structural only |
| `admitHop` | Always rejected (`false`) | Real rejection |
| `statistical`, `badEvent`, `assumptionReduction`, `equivStrategy`, `qromO2h`, `leanWitness` | **Only `!label.isEmpty`** | **Label-only gap** — actual step validity is checked only in `proofoven-prover`, not independently re-checked in the certificate |

On top of `HopEvidence.isValid`, `checkHopChain` checks consecutive game continuity (`toGame == next.fromGame`) and exact non-negative rational + symbolic bound arithmetic (`NonNegRat` / `RatBound`). Consequently, a Lean-backed `✓ BAKED` currently certifies *"the bound arithmetic holds, the games chain up, rewrites replay, LRAT checks out, and no admits remain"*—not yet *"every individual statistical, bad-event, or reduction hop is independently verified."*

### 8.2 Four-Step Planned Architecture

1. **Step 1 — Independent Pure-Rust Certificate Checker (`proofoven-certcheck`) as Default:**
   - Add a small, minimal-TCB crate `compiler/crates/proofoven-certcheck` (`#![forbid(unsafe_code)]`, `wasm32`-compatible) that shares **zero code with `proofoven-prover`** (preserving prover/checker independence so a prover bug cannot sign off on itself).
   - Mirror the exact deterministic checks of `HopProof.lean`: canonical rewrite-rule replay, LRAT checking, game-chain continuity, exact `NonNegRat`/`RatBound` bound arithmetic, and `admitHop` rejection.
   - Enables default `oven bake` with **no Lean install**, sub-millisecond certificate checks, and in-browser certificate checking in `proofoven-wasm` / `/playground`.
2. **Step 2 — Optional Lean 4 Certification (`--certify-lean` / `camera-ready` Profile) + CI Differential Parity:**
   - Retain Lean 4 as an opt-in strongest-claim certification backend (e.g., `oven bake --certify-lean` or `profile = "camera-ready"` in `ProofOven.kitchen`) for machine-checked soundness (`hop_chain_bound_sound`), `#print axioms` audits, and camera-ready reviewer credibility.
   - Enforce a mandatory CI differential test asserting bit-for-bit accept/reject agreement between `proofoven-certcheck` and Lean's `checkHopChain` across every benchmark, positive certificate, and mutation negative fixture.
3. **Step 3 — Formal Verification of `proofoven-certcheck` Against the Lean Spec *(Phase 5 / `@pack/verify-rust`)*:**
   - Because `proofoven-certcheck` is intentionally small, pure, and `#![forbid(unsafe_code)]`, verify it directly against `ProofOven.Kernel.HopProof` via `Charon` + `Aeneas` (`@pack/verify-rust`) once that toolchain lands—eliminating the "Rust checker is unverified trusted code" soundness gap.
4. **Step 4 — Close the Label-Only Hop Evidence Gap *(Certificate Format Upgrade)*:**
   - Regardless of whether Rust or Lean executes `checkHopChain`, replace label-only `HopEvidence` variants with structured, independently checkable evidence (upgrading both `HopProof.lean` and `proofoven-certcheck` in lockstep):
     - `statistical`: explicit distributions/parameters and checkable TVD / Rényi / collision-bound derivation.
     - `badEvent`: instrumented game/event structure supporting an identical-until-bad syntactic check plus the bad-event probability bound justification.
     - `assumptionReduction`: reduction context package `R`, factoring witnesses (`from ≡ R ∘ L_A`, `to ≡ R ∘ R_A`), and exact cost/query overhead terms.
     - `equivStrategy`, `qromO2h`, `leanWitness`: concrete checkable strategy / O2H / theorem evidence rather than non-empty strings.
   - Without Step 4, a `✓ BAKED` badge overstates independent hop verification in either backend.

### 8.3 Trade-Offs & Sequencing Notes

- **Steps 1–2** are a contained change (a few hundred lines of independent Rust plus CLI/CI plumbing) that immediately removes the mandatory Lean runtime dependency for day-to-day workflows and WASM.
- **Step 4** is the deeper soundness investment and requires a versioned certificate schema bump (`ProofCertificateV2` / expanded `HopEvidence`).
- **Step 3** naturally follows `@pack/verify-rust` (`Charon`+`Aeneas`) in Phase 5.

### 8.4 Open Design Decisions (To Resolve Before Implementation)

1. **Verdict / Badge Naming:** Should a Rust-only `proofoven-certcheck` pass emit `✓ BAKED` (with the Fine-Print Receipt explicitly recording `checker: proofoven-certcheck` vs. `lean4-kernel`), or receive a distinct status/name so `✓ BAKED` stays reserved strictly for Lean-certified runs?
2. **Initial Milestone Scope:** Land Steps 1–2 first as a self-contained PR series (default Rust checker + `--certify-lean` + CI parity), or couple Step 4 (structured non-label hop evidence) into the same milestone?
