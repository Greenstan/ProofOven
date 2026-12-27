# Module 4: Security Proof Checker, Scenario/Game Graph Generator & Concrete Complexity Engine

**Status:** Architectural Specification (v1.0)  
**Target Path:** `specs/04-security-prover-and-complexity/plan.md`  
**Companion Sub-Plan:** [`lean-kernel-plan.md`](lean-kernel-plan.md) *(Lean 4 Certifying Core, Mathlib Import Slicing, `ProofCertificateV1` Wire Protocol, Stratified `egg` Search & `ReductionFalsifier` Algorithm)*  
**Core Stack:** Rust Engine (`proofoven-prover`, `proofoven-rewrite`, `proofoven-solver`, `proofoven-estimators`, `proofoven-lean-bridge`, `egg`/`egglog`, default-bundled `CaDiCaL`/`HiGHS`, opt. `@pack/smt`) + Lean 4 Certifying Core (`ProofOven.Kernel`, `ProofOven.Quantum`) + Tier 0 pure-Rust **`proofoven-estimators`** (Core-SVP, Dual/Hybrid, MQ/SD/LPN, GNFS, Pollard-$\rho$, Shor/Grover/BHT)

---

## 0. Executive Summary & Architectural Thesis

Module 4 is ProofOven's flagship differentiator. Most formal cryptography tools force a painful trade-off: either full manual proof engineering in an interactive theorem prover (EasyCrypt, SSProve, Coq, Lean) with no concrete parameter sizing, or automated symbolic/computational analysis (ProVerif, Tamarin, CryptoVerif) without machine-checked proof certificates or real cryptanalytic bit-security accounting. Worse, hand-written and LLM-generated proofs routinely commit **model-collapse shortcuts**—proving a single-round toy version of a multi-round stateful protocol, silently rewriting the protocol inside the security game, or invoking weak primitive assumptions where simulation requires extractability.

Module 4 eliminates this gap with a **four-stage, LLM-free, kernel-certified pipeline**:

```mermaid
flowchart LR
    In["Input Tuple: (Π, F/Goal, A, T)"] --> Gate["1. Model Adequacy Checker<br/>(Anti-Shortcut Gate)"]
    Gate -->|"Rejected (Defects)"| Err["Actionable Structural<br/>Diagnostic Report"]
    Gate -->|"Adequate"| Matrix["2. Scenario Matrix &<br/>Proof Obligation DAG"]
    Matrix --> Search["3. Rust Deterministic Prover<br/>(egg E-Graphs + Pattern Match +<br/>δ-Hybrid + CEGIS Simulator)"]
    Search -->|"Proof Certificate +<br/>Cost/Loss AST"| Lean["4. Lean 4 Certifying Core<br/>(Reactive SSP + Cost Grading +<br/>QROM/qRHL)"]
    Lean -->|"Kernel-Verified Bound"| Calc["5. Concrete Complexity &<br/>Break-Cost Calculator"]
    Calc --> Out["Certified Security Dossier:<br/>Classical/Quantum Bits, Tightness Gap,<br/>128/192/256-bit Params, Bottleneck"]
```

**Non-Negotiable Design Invariants:**
1. **Zero LLM in the Soundness or Search Loop:** Every rewrite, assumption application, hybrid induction, simulator candidate, and complexity bound is produced by deterministic Rust algorithms and checked by the Lean 4 kernel.
2. **Untrusted Search, Trusted Kernel:** The Rust prover (`proofoven-prover`) and CEGIS synthesizer are *untrusted proof-finding engines*. Only theorems accepted by the minimal Lean 4 kernel (`ProofOven.Kernel`) count as verified.
3. **Exact Protocol Identity:** Security experiments reference the *exact* typed IR of protocol $\Pi$ used for correctness and code generation—never a hand-transcribed abstraction.
4. **Tightness-First Concrete Security:** Every computational reduction exports its exact symbolic loss and runtime overhead directly from the Lean 4 theorem into real cryptanalytic estimators (`lattice-estimator`, GNFS, Pollard-$\rho$, Shor/Grover/BHT), surfacing both provable bit-security and the tightness gap.

---

## 1. Automated Scenario Tree & Proof Graph Generation

### 1.1 Formal Input Contract

Module 4 consumes a canonical typed specification tuple $\mathcal{I} = (\Pi, \mathcal{G}, \mathcal{A}, \mathcal{T})$ emitted by ProofOven's frontend IR:

```rust
pub struct SecuritySpec {
    /// Executable typed protocol IR (shared verbatim with correctness & codegen).
    pub protocol: ProtocolIr,          // Π: parties, persistent state, round transitions, oracle calls
    /// Target security goal: either an Ideal Functionality F or a Game-based Property.
    pub goal: SecurityGoal,            // F (Reactive Ideal Package) | GameGoal (IND-CCA, EUF-CMA, ...)
    /// Available cryptographic assumptions & primitive interfaces.
    pub assumptions: Vec<Assumption>,  // A: typed primitive specs + hardness claims + parameters
    /// Threat model envelope to enumerate.
    pub threat_model: ThreatModel,     // T: corruption classes, oracle models, adaptivity, resource profile
}
```

### 1.2 Automated Scenario & Threat-Model Matrix

Given $(\Pi, \mathcal{G}, \mathcal{A}, \mathcal{T})$, the `ScenarioMatrixGenerator` deterministically expands all security scenarios that must be proved (or explicitly marked out-of-scope / refuted):

| Matrix Axis | Enumerated Dimensions | Pruning & Dominance Rules |
| :--- | :--- | :--- |
| **Party Corruption Lattice** | For parties $P = \{P_1, \dots, P_n\}$ and corruption modes $M \subseteq \{\text{Honest}, \text{SemiHonest}, \text{Covert}, \text{Malicious}\}$, builds the lattice $C \subseteq M^n$ filtered by $\mathcal{T}.\text{threshold}$ (e.g., dishonest majority, $t < n/2$, asymmetric client-malicious / server-semi-honest). | Prune all-corrupted trivial case ($|H| = 0$). All-honest ($|H| = n$) maps to **Correctness / Completeness** obligation. Dominance: `Malicious` subsumes `SemiHonest` for the same corrupted subset. |
| **Interaction Horizon** | `OneShot` (stateless, single call) vs. `MultiRoundSequential` ($\delta$ adaptive rounds with persistent state) vs. `MultiSessionConcurrent` ($U$ concurrent sessions / UC environment). | Automatically locked to `MultiRound*` whenever `Π` or `F` declares persistent state or reactive entrypoints (enforced by Section 1.4). |
| **Corruption Timing** | `Static` (corrupted set fixed before `Init`) vs. `Adaptive` (corruptions interleaved with rounds, parameterized by `WithErasures` vs. `WithoutErasures`). | Adaptive-without-erasures automatically marks straight-line equivocal simulators as required (disabling simple rewinding). |
| **Setup / Oracle Model** | `STD` (Standard Model), `ROM` (programmable / non-programmable), `QROM` (quantum superposition queries to RO), `CRS` (global vs. local/programmable), `GGM` / `AGM`. | Automatically selected from primitive declarations in $\mathcal{A}$. If $\mathcal{T}.\text{adversary} = \text{Quantum}$, `ROM` is **automatically upgraded** to `QROM` (blocking classical-only RO proofs under quantum claims). |
| **Composition Regime** | `Standalone`, `UniversalComposability (UC)`, `ConstructiveCryptography (CC)`, `GameBased`. | Determined by $\mathcal{G}$ and whether $\Pi$ invokes sub-functionalities $\mathcal{F}_{\text{sub}}$ in hybrid mode. |

Each cell in the matrix produces a **Scenario Cell** `S_id` with a concrete verification obligation, status (`Pending`, `Proved`, `BlockedByAdequacy`, `OutOfScope`, `Refuted`), and dominance link to stronger cells.

### 1.3 Proof Obligation Tree & Game-Hop DAG Generation

For each non-pruned Scenario Cell, the generator constructs a **Proof Obligation Tree** rooted at the target theorem, branching over candidate proof paradigms and game-hop strategies in a directed acyclic graph (DAG) so shared intermediate games are verified once:

```mermaid
flowchart TD
    Root["Scenario Obligation:<br/>(Π, F/Goal, Corrupted=C, Model=M)"] --> Paradigms{Paradigm Selector}
    Paradigms -->|"GameGoal"| GB["Game-Based DAG<br/>(IND-CPA/CCA, EUF-CMA, Soundness/ZK)"]
    Paradigms -->|"IdealFunctionality F"| SIM["Reactive Simulation DAG<br/>(Real_Π,Z ≈ Ideal_F,S,Z)"]
    Paradigms -->|"Zero Comp. Assumptions"| IT["Information-Theoretic DAG<br/>(Perfect ε=0 / Statistical TVD ≤ ε / Rényi)"]
    Paradigms -->|"Adversary = Quantum"| QM["Quantum / QROM DAG<br/>(qRHL / Semi-Classical O2H / M&R)"]

    SIM --> SimSynth["Branch A: Direct Simulator S<br/>(Straight-Line / RO-Program / Extract)"]
    SIM --> HybLift["Branch B: δ-Round Hybrid Chain<br/>H_0(Real) → H_1 → ... → H_δ(Ideal)"]
    GB --> GameSeq["Sequence of Games<br/>G_0 → G_1(rewrite) → G_2(assump) → G_k"]
    QM --> QLift["EasyPQC Classical Lifting +<br/>QROM O2H / SC-O2H Reductions"]
```

**Supported Obligation Classes:**
- **Game-Based:** `IND-CPA`, `IND-CCA1`, `IND-CCA2`, `IND-CCA-KEM`, `EUF-CMA`, `SUF-CMA`, `PRF`/`PRP`, `CRHF`, `Binding`/`Hiding`, `Soundness`, `SpecialSoundness`, `KnowledgeSoundness`, `HVZK`, `NIZK-ZK`.
- **Reactive Simulation-Based:** Standalone real/ideal simulation (`Real_Π ≈_ε Ideal_F ∘ S`), **State-Separating Proofs (SSP)** package equivalence (`G_0 ≈_ε G_k`), **UC / Constructive Cryptography** (`Π^{G} ≥_S F` with environment $\mathcal{Z}$ and hybrid sub-functionalities).
- **Information-Theoretic:**
  - *Perfect security* ($\varepsilon = 0$): exact `PMF` equality (e.g., Shamir secret sharing, One-Time Pad, perfect blinding).
  - *Statistical security* ($\Delta(P, Q) \le \varepsilon_{\text{stat}}$): Total Variation Distance (TVD), statistical distance via bad-event bounding, and **Rényi divergence** $R_\alpha(P \| Q)$ for lattice smudging / Gaussian noise flooding (avoiding quadratic tightness loss when converting Rényi to TVD in search games).
- **Quantum:** Post-quantum computational security in `STD` (quantum adversary against classical oracles), `QROM` (superposition hash queries via O2H, Semi-Classical O2H, Double-Sided O2H, Measure-and-Reprogram), and `qRHL` relational proofs for quantum protocols/states.

Every node in the DAG is a canonical hash-consed `PackageNodeId`, and every edge is a typed `ProofStep`:
- `EquivRewrite` ($\varepsilon = 0$, sound e-graph rewrite),
- `BadEventHop` ($\Delta \le \Pr[\text{bad}]$, Fundamental Lemma),
- `StatisticalHop` ($\Delta \le \varepsilon_{\text{stat}}$, TVD / Rényi),
- `AssumptionHop` ($\Delta \le \text{Adv}^{\mathcal{A}_i}(\mathcal{B})$, explicit reduction package),
- `HybridInduction` ($\Delta \le \delta \cdot \text{Adv}_{\text{step}}$, $\delta$-round hybrid),
- `QromO2hHop` ($\Delta \le 2 q_H \sqrt{P_{\text{find}}}$ or SC-O2H tight bound).

### 1.4 Model Adequacy Checker (Anti-Shortcut Gate)

The **Model Adequacy Checker** runs *deterministically before proof search* and again *as a kernel-verified structural invariant* on the emitted Lean 4 theorem. Any violation triggers a hard block (`AdequacyError`) with a precise diagnostic—the prover refuses to emit a "Verified" badge for an inadequate model.

#### Gate 1: Multi-Round & Persistent State Anti-Collapse
- **Static Inspection:** Computes the stateful call graph of `Π` and `F`:
  - Detects mutable state fields (`State<S>`), append-only logs, databases, accumulators, or multi-phase entrypoints (e.g., reactive `PSI-CA`'s `Setup`, `Update(op, x)`, `Query()`).
  - Checks whether outputs in round $r$ depend on state mutated in rounds $1 \dots r-1$ (data-dependence cycle through persistent state).
- **Enforcement Rule:** If `Π` or `F` is stateful or exposes $\ge 2$ reactive entrypoints, the gate **blocks** any `OneShot` / single-round security goal or any experiment that resets state between queries. It mandates a reactive multi-round environment $\mathcal{Z}$ with adaptive query scheduling over $\delta$ rounds and persistent cross-round adversary view.

#### Gate 2: Exact Protocol-to-Experiment Code Sharing (Anti-Toy-Model Gate)
- **Static Inspection:** Every protocol IR module `Π` has a content-addressed BLAKE3 digest `H(Π)` computed over its normalized typed AST (identical to the IR consumed by Functional Correctness and Codegen modules).
- **Enforcement Rule:** In both the Rust prover and the generated Lean 4 theorem, `Real_Π` MUST reference `Π` by definitional identity (`RealExperiment Π`), not by a rewritten copy. If a user or hint attempts to substitute a simplified `Π_toy` (e.g., dropping serialization, padding, domain tags, error branches, or state checks), the gate rejects with `ProtocolIdentityMismatch { expected: H(Π), found: H(Π_toy) }`.

#### Gate 3: Primitive Interface & Security-Strength Adequacy
- **Static Inspection:** Inspects every primitive capability invoked by `Π` *and* by any candidate simulator `S` or reduction `B` against the declared assumptions $\mathcal{A}$:
  - **Extractability Check:** If a malicious-party simulation requires extracting a party's private input/witness (e.g., malicious client in ZK-augmented `PSI-CA` / `PSI-SUM` or malicious prover in Sigma/SNARK), the gate **blocks** plain `Soundness` and mandates `KnowledgeSoundness` (with explicit `Extract` interface) plus verification of compatibility with composition (`StraightLineExtract` for UC/adaptive, `RewindingExtract` only permitted in standalone non-concurrent scenarios).
  - **RO Programmability & Quantum Compatibility:** If `S` or `B` programs or inspects random oracle queries (`RO.program`, `RO.query_list`), the gate rejects `NonProgrammableROM` or `STD` claims; if $\mathcal{T}.\text{adversary} = \text{Quantum}$, classical query-list inspection (`RO.query_list`) is **blocked** unless routed through certified QROM O2H / Compressed-Oracle / Measure-and-Reprogram primitives.
  - **Domain Separation & Key-Reuse Check:** Verifies that distinct hash usages (e.g., $H_1$ vs. $H_2$, or Fiat-Shamir vs. key derivation) carry provably disjoint domain-separation prefixes; otherwise flags `DomainSeparationCollision` and refuses to treat them as independent random oracles.
  - **Channel Authentication & Replay Guard:** Checks whether `Π` assumes authenticated/confidential channels ($\mathcal{F}_{\text{auth}}, \mathcal{F}_{\text{smt}}$) and forces those exact hybrid functionalities into the theorem's explicit assumption list.

#### Gate 4: Simulator Isolation & Non-Circularity Check
- **Information-Flow Check:** Verifies via static taint/interface typing that simulator `S` only receives: (i) messages from corrupted parties, (ii) ideal leakage `F.leakage(C)` explicitly declared by `F`, and (iii) declared trapdoors of programmable setup (`CRS.td`, `RO.program`). Any covert read of honest party inputs or honest randomness is a hard type error in both Rust IR and Lean 4.
- **Assumption Graph Acyclicity:** Verifies that no assumption in $\mathcal{A}$ depends circularly on $\Pi$ or on a weaker instantiation of itself, and that all query/runtime budgets in reductions are explicitly bounded.

#### Gate 5: Mandatory Non-Vacuity & Completeness Check (`E_ADEQ_VACUOUS_PROTOCOL`)
- **Why It Matters:** Without a non-vacuity check, an accidental protocol bug that causes an honest party to always abort (e.g., inverted `verify` condition) can satisfy security indistinguishability or safety *vacuously*!
- **Enforcement Rule:** Before emitting `✓ BAKED`, ProofOven verifies that the all-honest Scenario Cell `S1` terminates without aborting and matches ideal functionality `F` with probability $\ge 1 - \varepsilon_{\text{correct}}$ (via deterministic execution on valid inputs at L1–L2, and a Lean 4 completeness theorem obligation at L3). Failure blocks certification with `E_ADEQ_VACUOUS_PROTOCOL` (`◔ UNDERBAKED`).

---

## 2. Deterministic, LLM-Free Proof Search Engine (Rust)

The proof search engine lives in the Rust workspace crate `proofoven-prover` (zero LLM calls, seeded/deterministic tie-breaking, bit-for-bit reproducible runs). It operates over **Package-IR**, a compact SSA/monadic representation of stateful probabilistic oracle packages mirroring Lean 4's `StatePkg`.

### 2.1 E-Graph / Equality Saturation (`egg`) Over Sound Crypto Rewrites

We use the Rust `egg` (and/or `egglog` for relational side-conditions like variable-freshness and disjoint-state invariants) equality saturation framework to explore equivalence classes of cryptographic games simultaneously without committing prematurely to a single rewrite order.

#### Package-IR E-Graph Language (`CryptoLang`)
```rust
define_language! {
    pub enum CryptoLang {
        // Core probabilistic / monadic constructors
        "ret" = Return(Id),
        "bind" = Bind([Id; 3]),          // bind(var_sym, rhs_comp, body_comp)
        "sample" = Sample([Id; 2]),      // sample(dist_id, domain_params)
        "call" = OracleCall([Id; 3]),    // call(oracle_id, method_id, arg)
        "get" = StateGet(Id),            // get(state_slot)
        "put" = StatePut([Id; 2]),       // put(state_slot, val)
        "ite" = IfThenElse([Id; 3]),     // ite(cond, then_b, else_b)
        "assert" = Assert(Id),           // abort/⊥ on false

        // Package algebra (State-Separating Proofs)
        "comp" = PkgComp([Id; 2]),       // P1 ∘ P2
        "par" = PkgPar([Id; 2]),         // P1 ∥ P2 (disjoint state)
        "pkg" = PkgDef(Box<[Id]>),       // { state_slots, exported_oracles }

        // Algebraic & Crypto Primitives
        "xor" = Xor([Id; 2]),
        "add" = Add([Id; 2]),            // field / ring / Z_q add
        "mul" = Mul([Id; 2]),            // field / ring / Z_q mul
        "inv" = Inv(Id),                 // multiplicative inverse
        "gexp" = GroupExp([Id; 2]),      // g^x
        "gmul" = GroupMul([Id; 2]),      // g1 * g2
        "pair" = Pairing([Id; 2]),       // e(g1, g2)
        "ro" = RoEval([Id; 2]),          // H(domain_tag, x)
        "bad" = BadFlag(Id),             // instrumented bad event marker
        Symbol(egg::Symbol),
        Num(i64),
    }
}
```

#### E-Class Analysis (`CryptoAnalysis`)
Every e-class carries deterministic static analysis metadata computed bottom-up during saturation:
- `free_vars: BitSet`: variables read by expressions in the e-class.
- `state_reads / state_writes: StateSlotSet`: exact state-footprint for framing & commutation.
- `oracle_footprint: OracleSet`: oracles queried (needed for purity & lazy/eager RO checks).
- `is_uniform_fresh: bool`: tracks freshly sampled uniform variables with single linear use (enabling one-time-pad & bijective blinding rewrites soundly).

#### Sound Crypto Rewrite Rule Catalog (1-to-1 with Lean 4 Lemmas)

Every rewrite rule in `egg` has a unique `RuleId` pointing to a pre-proved Lean 4 theorem in `ProofOven.Kernel.Rewrites`, so extracting a proof path from `egg`'s explanation engine (`Runner::with_explanations_enabled()`) yields a direct sequence of Lean 4 tactic steps:

| Category | Representative Rewrite Rules | Side-Condition (Checked by `CryptoAnalysis`) | Lean 4 Certificate |
| :--- | :--- | :--- | :--- |
| **Commutation & Framing** | `bind(x, sample(D1), bind(y, sample(D2), k))` $\leftrightarrow$ `bind(y, sample(D2), bind(x, sample(D1), k))` | $x \notin \text{FV}(D2) \land y \notin \text{FV}(D1)$ | `Bind.sample_comm` |
| **State Disjointness** | `bind(x, c1, bind(y, c2, k))` $\leftrightarrow$ `bind(y, c2, bind(x, c1, k))` | `writes(c1) ∩ (reads(c2) ∪ writes(c2)) = ∅` and symmetric; disjoint oracles | `StatePkg.frame_comm` |
| **Bijective Blinding / OTP** | `bind(r, sample(Unif(G)), k[r ⊕ m])` $\leftrightarrow$ `bind(u, sample(Unif(G)), k[u])` | `r` used only in `r ⊕ m` (or `r + m mod q`, `r * m` for $m \in \mathbb{Z}_q^\times$); `r ∉ FV(m)` | `Dist.bijective_reparam` |
| **Group / Field / Pairing Algebra** | `(g^a)^b ↔ g^(a*b)`, `g^a * g^b ↔ g^(a+b)`, `e(g^a, h^b) ↔ e(g, h)^(a*b)`, `(x + y) - y ↔ x` | Typed algebraic structure (`CyclicGroup`, `Field`, `BilinearGroup`, `ModuleRing`) | `Algebra.group_simp` |
| **Lazy / Eager RO** | Eager table pre-sampling $\leftrightarrow$ Lazy on-demand RO table `if x ∈ T then T[x] else (y ← $Y; T[x]:=y; y)` | Domain finite; adversary sees only RO interface | `RO.lazy_eager_equiv` |
| **Package Algebra (SSP)** | `(P ∘ Q) ∘ R ↔ P ∘ (Q ∘ R)`, `(P₁ ∥ P₂) ∘ (Q₁ ∥ Q₂) ↔ (P₁ ∘ Q₁) ∥ (P₂ ∘ Q₂)`, dead-state pruning | Disjoint state footprints for `∥` | `SSP.comp_assoc`, `SSP.par_interchange` |
| **Identical-Until-Bad** *(Outer DAG Edge — NOT E-Class Merge)* | `G_0 ≈ G_1` up to `Pr[bad]` (strictly an outer weighted edge `Δ = Pr[bad]` in the Game-Hop DAG; never merged into an `egg` e-class!) | Syntactic AST identity outside `if bad then ...` branches | `GameHop.fundamental_lemma` |

**E-Graph Soundness Invariants (Binder Safety & Zero-Loss Separation):**
1. **Capture-Avoiding Binders:** `bind` and loop binders in `CryptoLang` use **De Bruijn indices** (or `egglog` scoped freshness relations) rather than raw capture-prone named symbols, preventing binder-capture mismatches during saturation.
2. **Strictly Zero-Loss E-Classes:** `egg` merges **only $\varepsilon = 0$ equivalences** (algebraic + `PerfectIT` + SSP framing). Every lossy transition ($\Delta > 0$: `BadEvent`, `Statistical`, `AssumptionReduction`, `HybridLift`, `QromO2h`) is strictly a directed weighted edge in the outer Game-Hop DAG—never merged into an e-class.
3. **Saturation Resource Caps:** To guarantee predictable latency and avoid e-graph blowup, saturation runs with strict deterministic budgets (`node_limit`, `iter_limit`, `time_limit`, and 4-stratum rule stratification — see [`lean-kernel-plan.md`](lean-kernel-plan.md)).

### 2.2 Pattern-Directed Assumption Matching (CryptoVerif-Style) & $\delta$-Round Hybrid Lifting

Equality saturation handles zero-loss equivalences; computational hops are driven by a **Pattern-Directed Assumption Matcher** inspired by Bruno Blanchet's CryptoVerif and SSP package factoring:

1. **Assumption Library Schema:** Each assumption $A \in \mathcal{A}$ is registered as a pair of canonical packages $(L_A, R_A)$ plus a concrete advantage symbol $\text{Adv}^{A}(t, \vec{q})$ and side-conditions:
   - Example — **DDH**: $L_{\text{DDH}}$ samples $a, b \leftarrow \mathbb{Z}_q$ and returns $(g^a, g^b, g^{ab})$; $R_{\text{DDH}}$ samples $a, b, c \leftarrow \mathbb{Z}_q$ and returns $(g^a, g^b, g^c)$.
   - Example — **MLWE** $(n, k, q, \chi_s, \chi_e)$: $L_{\text{MLWE}}$ returns $(\mathbf{A}, \mathbf{A}\mathbf{s} + \mathbf{e})$; $R_{\text{MLWE}}$ returns $(\mathbf{A}, \mathbf{u})$ with $\mathbf{u} \leftarrow R_q^k$.
   - Example — **OPRF / PRF**: $L_{\text{PRF}}$ evaluates $F_k(x)$ for secret $k$; $R_{\text{PRF}}$ evaluates a lazy random function $\mathcal{R}(x)$.
   - Example — **NIZK-ZK / NIZK-KS**: Real `(CRS, Prove)` vs. Simulated `(SimCRS, SimProve)` / `(ExtCRS, Extract)`.
2. **Factoring Algorithm (`factor_assumption`):**
   - Searches the saturated e-graph for sub-expressions matching $L_A$ (up to e-class equivalence!).
   - Performs **Secret Isolation / Secrecy Dataflow Analysis** (CryptoVerif-style): verifies that all secret variables bound inside $L_A$ (e.g., $a, b$ in DDH, or key $k$ in PRF, or secret $\mathbf{s}$ in MLWE) have *zero* escaping uses outside the matched pattern, except via the permitted oracle outputs of $L_A$.
   - Automatically synthesizes the **Reduction Context Package** $\mathcal{R}$ such that:
     $$G_{\text{curr}} \equiv_{\text{e-graph}} \mathcal{R} \circ L_A \quad \text{and} \quad G_{\text{next}} := \mathcal{R} \circ R_A$$
   - Automatically computes the exact **Cost & Query Overhead** of $\mathcal{R}$: counts every primitive op, group exponentiation, hash evaluation, and oracle call performed inside $\mathcal{R}$ per environment query to emit the exact reduction time $t' = t + t_{\mathcal{R}}(\vec{q})$ and query translation $\vec{q}' = \phi_{\mathcal{R}}(\vec{q})$.
3. **$\delta$-Round / Multi-Instance Hybrid Lifting:**
   - When a pattern occurs across a loop, array, session table, or $\delta$ reactive protocol rounds (e.g., $\delta$ updates/queries in reactive `PSI-CA`, or $U$ users in multi-user IND-CPA):
   - The engine constructs the parameterized hybrid package $H(i)$ for $i \in \{0, \dots, \delta\}$: rounds $< i$ use $R_A$ (ideal/random), rounds $\ge i$ use $L_A$ (real).
   - Verifies boundary equivalences $H(0) \equiv G_{\text{curr}}$ and $H(\delta) \equiv G_{\text{next}}$ in the e-graph.
   - Synthesizes the single-step distinguishing reduction $\mathcal{B}_{\text{hyb}}$ that samples $i^* \leftarrow \{0, \dots, \delta - 1\}$ (or applies the telescoping sum), proves $H(i) \equiv \mathcal{B}_{\text{hyb}}(i) \circ L_A$ and $H(i+1) \equiv \mathcal{B}_{\text{hyb}}(i) \circ R_A$, and emits the exact multiplicative tightness factor $\delta$:
     $$\text{Adv}_{H(0), H(\delta)}(t, \vec{q}) \le \delta \cdot \text{Adv}^{A}\big(t + t_{\text{hyb}}(\delta, \vec{q}),\; \vec{q}'\big)$$

### 2.3 Template-Based Simulator Synthesis via CEGIS

For simulation-based goals (`Real_Π ≈ Ideal_F ∘ S`), the simulator `S` is often *not* given by the user. ProofOven synthesizes `S` deterministically using **Counterexample-Guided Inductive Synthesis (CEGIS)** over a domain-specific **Simulator Sketch Grammar** for canonical protocol classes (2PC, PSI / PSI-CA / PSI-SUM, OPRF, OT-extension, Sigma/ZK protocols, AKE):

```mermaid
flowchart LR
    Sk["1. Sketch Instantiator<br/>(Canonical 2PC/PSI/ZK/OPRF<br/>Templates)"] --> SMT["2. SMT Parameter Solver<br/>(z3/cvc5: Bindings, Trapdoors,<br/>Backpatch Map)"]
    SMT -->|"Candidate S_k"| Check["3. Bounded Trace &<br/>E-Graph Equivalence Verifier"]
    Check -->|"Mismatch Trace τ"| Refine["4. Counterexample Analyzer<br/>(Extract Distinguishing<br/>Invariant / Blocking Clause)"]
    Refine --> SMT
    Check -->|"All Bounds Match"| Prove["5. Full Prover +<br/>Lean 4 Kernel Certifier"]
```

**Canonical Simulator Template Library:**
1. **`DummyInputExec`**: Runs honest party code on canonical dummy inputs (e.g., $0^\ell$ or random set elements) and relies on IND-CPA / OT / garbled-circuit privacy to erase real inputs.
2. **`OutputBackpatchBlinding`**: Intercepts ideal leakage from `F` (e.g., intersection cardinality $|X \cap Y|$ or delta $\Delta_r$ in round $r$ of reactive `PSI-CA`), samples fresh uniform tags for non-intersecting elements, and constructs a permutation-invariant matching subset of size $|X \cap Y|$ consistent across rounds.
3. **`ROProgramEquivocate`**: Maintains an internal lazy RO table `T_sim`; answers corrupted party RO queries uniformly, then backpatches `T_sim[x] := target` once `F` reveals outputs (guarded by a bad-event check `x ∈ dom(T_sim)` bounded by guessing probability).
4. **`ExtractThenSimulate`**: Invokes `KnowledgeSoundness.Extract` (or trapdoor decryption `Dec(td, ct)` / `CRS.td`) on corrupted party's proof/ciphertext to recover effective input $\hat{x}$, forwards $\hat{x}$ to `F`, and runs template (2) or (3) on `F`'s response.

**CEGIS Loop Mechanics:**
- **Finite-Horizon Symbolic Testing (Fast Filter):** Before invoking full e-graph/hybrid proof search, evaluates `Real_Π` vs. `Ideal_F ∘ S_k` over symbolic traces of length $r \in \{1, 2, 3\}$ (covering `Init → Query`, `Init → Insert → Query`, `Init → Insert → Delete → Query`). SMT checks observable view consistency (transcript lengths, algebraic invariants, repeat-query consistency, leakage sufficiency).
- **Counterexample Blocking:** If an adversary trace distinguishes `S_k` (e.g., "corrupted client queries element $x$ in round 1, sees tag $t_1$; server deletes $x$ in round 2; `S_k` fails to remove $t_1$ from the simulated intersection"), the counterexample analyzer extracts the violated cross-round consistency predicate and constrains the next template instantiation.
- **Soundness Guarantee:** Passing bounded CEGIS tests *never* suffices for verification; `S_k` must still discharge the full unbounded proof in the e-graph/hybrid engine and pass Lean 4 kernel checking.

### 2.4 Honest Automation Boundary (Undecidability & Escape Hatches)

Program equivalence for probabilistic interactive systems and existence of cryptographic simulators are **undecidable in general**. ProofOven is explicitly engineered around a transparent three-tier automation contract so users know exactly what is automatic vs. guided:

| Tier | Scope of Protocols & Proofs | User Input Required | Soundness Guarantee |
| :--- | :--- | :--- | :--- |
| **Tier 1: Fully Automatic** | Canonical symmetric/AEAD/KEM-DEM/FO-transform constructions, DDH/OPRF/PSI/PSI-CA/PSI-SUM/OT-extension/2PC protocols, standard Sigma/NIZK compositions, $\delta$-round hybrid lifts, bounded CEGIS simulator templates, IT blinding & secret sharing. | Only `(Π, F/Goal, A, T)`. Zero proof scripts. | 100% Lean 4 kernel-verified. |
| **Tier 2: Hint-Guided Semi-Automatic** | Protocols needing custom cross-round state invariants, non-standard intermediate game definitions, custom algebraic identities, or bespoke simulator skeletons (e.g., stateful ratchet protocols like Signal/MLS, complex adaptive-corruption equivocation). | Typed **Proof Hints** (`.pohint` file): milestone game sketches, loop/state invariants, custom assumption orderings, or simulator skeleton. | Hints are **untrusted advice**; every hop and invariant is still 100% Lean 4 kernel-verified. |
| **Tier 3: Interactive Lean 4 Fallback** | Frontier proof techniques outside automated tactics: bespoke AGM/GGM polynomial root bounds, new QROM compressed-oracle theorems, novel lattice Rényi-divergence / smudging proofs, custom forking-lemma variants. | ProofOven exports the exact Lean 4 file with Model-Adequacy-certified theorem statement, package definitions, and completed hops, leaving explicit `sorry` subgoals for the human cryptographer. | Partial verification clearly flagged (`INCOMPLETE: k open Lean obligations`) until all `sorry`s are closed and checked by `lean`. |

---

## 3. Lean 4 Certifying Core & Quantum Extensions

### 3.1 Unified Reactive Stateful Package Semantics (`ProofOven.Kernel`)

The certifying core implements a **State-Separating Reactive Package Calculus** in Lean 4, unifying information-theoretic, statistical, computational, and resource-graded proofs under a single semantic foundation.

#### Core Semantic Primitives (Lean 4 Architecture Sketch)
```lean
namespace ProofOven.Kernel

/-- Typed interface: maps oracle/method identifiers to (InputType, OutputType). -/
structure Interface where
  Op  : Type
  Dom : Op → Type
  Cod : Op → Type

/-- Separable resource vector: abstract compute cost + per-oracle query counts. -/
structure ResourceGrade (I : Interface) where
  ops     : CostExpr          -- symbolic cost polynomial (group muls, hashes, field ops, etc.)
  queries : I.Op → NatExpr    -- exact query bound per oracle method

/-- A stateful, probabilistic, cost-graded computation over state S querying imports I. -/
inductive GradedComp (I : Interface) (S : Type) : Type → Type 1 where
  | ret    : α → GradedComp I S α
  | sample : (d : FiniteDist β) → (β → GradedComp I S α) → GradedComp I S α
  | get    : (S → GradedComp I S α) → GradedComp I S α
  | put    : S → GradedComp I S α → GradedComp I S α
  | query  : (op : I.Op) → I.Dom op → (I.Cod op → GradedComp I S α) → GradedComp I S α
  | tick   : CostAtom → GradedComp I S α → GradedComp I S α   -- explicit cost accounting
  | abort  : GradedComp I S α                                 -- sub-probability (SPMF)

/-- Reactive Stateful Package: exports interface E, imports interface I, private state S. -/
structure StatePkg (I E : Interface) where
  State   : Type
  init    : State
  handler : (op : E.Op) → E.Dom op → GradedComp I State (E.Cod op)

/-- Closed package (I = ∅) evaluated against a reactive distinguisher D yields a sub-distribution (SPMF)
    together with an exact verified resource transcript. -/
def Advantage (D : Distinguisher E) (P Q : StatePkg ∅ E) : ℝ≥0∞ :=
  |evalProb (run D P) true - evalProb (run D Q) true|
```

#### Unified Multi-Regime Security Judgments
All four security paradigms are instances of one parameterized judgment `PkgIndist P Q bound costMap`:
1. **Perfect Information-Theoretic (`bound = 0`):** $\forall \mathcal{D}$ (unbounded), $\text{evalDist}(\text{run } \mathcal{D}\ P) = \text{evalDist}(\text{run } \mathcal{D}\ Q)$ in `SPMF`.
2. **Statistical (`bound = ε_stat`, unbounded compute, bounded queries $\vec{q}$):** $\forall \mathcal{D}$ making at most $\vec{q}$ queries, $\text{TVD}(\text{run } \mathcal{D}\ P, \text{run } \mathcal{D}\ Q) \le \varepsilon_{\text{stat}}(\vec{q})$ (with optional `RenyiBound α R` lifting lemma `renyi_to_search_advantage` for lattice/Gaussian proofs).
3. **Computational (`bound = AdvBoundExpr`):** Every assumption hop produces a **concrete certified reduction** `R : StatePkg A_iface E` with *machine-checked*:
   - **Equivalence witnesses:** `P ≡ R ∘ L_A` and `Q ≡ R ∘ R_A`,
   - **Query translation proof:** `∀ q, queries(D ∘ R) ≤ φ_R(q)`,
   - **Runtime overhead proof:** `∀ t q, ops(D ∘ R) ≤ t + t_R(q)`.
   This guarantees the **Concrete Complexity Engine** (Section 4) receives *kernel-certified* tightness factors and runtime overheads, not unverified estimates!
4. **Core Certified Meta-Theorems in `ProofOven.Kernel.Meta`:**
   - `SSP.comp_assoc`, `SSP.par_disjoint_comm`, `SSP.whiskering` (contextual congruence: `P ≈_ε Q ⇒ (C ∘ P) ≈_ε (C ∘ Q)` with exact resource transformation `cost(C)`),
   - `GameHop.triangle_ineq` (additive composition of DAG hops),
   - `GameHop.fundamental_lemma` (Bellare–Rogaway identical-until-bad: $|\Pr[G_0] - \Pr[G_1]| \le \Pr[\text{bad}]$),
   - `Hybrid.delta_round_lift` (inductive $\delta$-round hybrid theorem with exact factor $\delta$),
   - `UC.compose_subfunctionality` (reactive UC/SSP composition theorem replacing ideal $\mathcal{F}_{\text{sub}}$ with real $\Pi_{\text{sub}}$).

### 3.2 Architectural Evaluation: `Verified-zkEVM/VCVio` vs. Custom Minimal Lean 4 Core

We evaluated building directly on `Verified-zkEVM/VCVio` versus implementing a custom minimal Lean 4 reactive core.

| Dimension | `Verified-zkEVM/VCVio` (Direct Foundation) | Custom Minimal Lean 4 Reactive Core (`ProofOven.Kernel`) |
| :--- | :--- | :--- |
| **Core Abstraction** | `OracleComp` (free monad over polynomial functor `OracleSpec`), `QueryImpl`, `simulateQ`, `evalDist` to `PMF`/`SPMF`. | `StatePkg` (SSP reactive packages with explicit `State`, `Interface`, `comp`/`par` algebra) + `GradedComp`. |
| **Reactive Multi-Round / UC Support** | Weak out of the box: designed primarily for single-shot oracle games (SNARKs, Fiat-Shamir); lacks first-class SSP disjoint-state framing, session tables, and UC environment composition. | First-class: built directly for reactive stateful simulation, multi-round `PSI-CA` / `PSI-SUM` / MPC, and SSP/UC composition. |
| **Separable Cost & Query Grading** | Partial: query counting is possible via `QueryImpl` instrumentation, but no built-in algebraic cost/runtime model (`t' = t + O(...)`) required for concrete tightness accounting. | Native: `tick` + `ResourceGrade` are first-class in `GradedComp`, automatically synthesizing reduction overhead proofs. |
| **Quantum / QROM Support** | None currently; `OracleComp` assumes classical query-response types and classical `PMF`/`SPMF` semantics. | Designed with clean separation for `ProofOven.Quantum` (QROM lifting layer + finite-dim Hilbert/Kraus semantics). |
| **Ecosystem & Mathlib Coupling** | Tightly coupled to `ArkLib` / `Verified-zkEVM` conventions and specific Mathlib snapshots; higher TCB surface and upgrade churn. | Minimal TCB (~3.5k–5k LOC) depending only on stable Mathlib primitives (`PMF`, `ENNReal`, `Fintype`, `Matrix`, `InnerProductSpace`). |
| **Interoperability Value** | High value for reusing verified ZK / SNARK / Fiat-Shamir components from `ArkLib`. | Requires a thin translation bridge to import `VCVio`/`ArkLib` lemmas. |

**Architectural Decision: Minimal Custom Reactive Core + Bidirectional `VCVio` Adapter.**
- **`ProofOven.Kernel`** is implemented as a dedicated, minimal-TCB Lean 4 reactive package core with first-class SSP state separation, separable cost/query grading, and QROM hooks.
- **`ProofOven.Interop.VCVio`** provides a thin, certified functor translating stateless/single-oracle `ProofOven` games to and from `VCVio`'s `OracleComp`/`OracleSpec` (`toOracleComp` / `ofOracleComp` with `evalDist` preservation theorem). This gives ProofOven the best of both worlds: full reactive/UC/cost-graded/quantum power in the core *and* seamless reuse of `Verified-zkEVM` / `ArkLib` verified cryptographic primitives (e.g., Plonk, FRI, Fiat-Shamir) as leaf assumptions.

### 3.3 Quantum & QROM Extensions (`ProofOven.Quantum`)

Full quantum circuit verification (like arbitrary Shor/Grover circuit analysis) is overkill for 95% of post-quantum protocol proofs (e.g., ML-KEM/FO-transform, ML-DSA, PQ-OPRF, PQ-PSI), whereas ignoring quantum superposition oracle access renders ROM proofs unsound against quantum adversaries. Drawing directly from **Dominique Unruh's `qrhl-tool`**, **Barbosa et al.'s `EasyPQC`**, and **Ambainis–Hamburg–Unruh (CRYPTO 2019)**, ProofOven uses a **two-layer quantum architecture**:

#### Layer 1: Post-Quantum & QROM Lifting Calculus (Immediate Production Target)
Following `EasyPQC`'s core insight, most hops in a post-quantum protocol proof involve *purely classical packages* interacting with a quantum adversary $\mathcal{A}_Q$ via classical interfaces (plus superposition access to random oracles $H$):
- **Quantum Adversary Lifting (`PQ.classical_equiv_lift`):** If two classical reactive packages $P, Q$ have identical classical input/output distributions (exact or statistical TVD $\le \varepsilon$ across all adaptive classical query sequences), then *any* quantum distinguisher with classical access to $P$ vs. $Q$ has advantage $\le \varepsilon$. This allows our Rust `egg` rewrites and IT/statistical hops to transfer directly to post-quantum proofs!
- **QROM Superposition Oracle Interface (`QOracle`):** Models a hash function $H : X \to Y$ via the unitary $U_H |x, y\rangle = |x, y \oplus H(x)\rangle$ with query depth $d_H$ and total queries $q_H$.
- **Certified QROM Reduction Rules (available directly to the Rust prover):**
  1. **Original O2H (Unruh 2014):** Bounding distinguishing advantage when reprogramming $H$ on a secret set $S$: $\Delta \le 2 q_H \sqrt{P_{\text{guess}}}$.
  2. **Semi-Classical O2H (Ambainis–Hamburg–Unruh, CRYPTO 2019):** Replaces $U_H$ with a semi-classical puncture oracle $O_S^{\text{SC}}$ that measures the single bit $\llbracket x \in S \rrbracket$ per query, yielding the tighter bound:
     $$\left|\Pr[1 \leftarrow \mathcal{A}^{H}] - \Pr[1 \leftarrow \mathcal{A}^{G}]\right| \le 2 \sqrt{(q_H + 1) \cdot P_{\text{find}}}$$
     (and even tighter $\sqrt{d_H \cdot P_{\text{find}}}$ in terms of **query depth** $d_H$, critical for concrete bit-security under NIST `MAXDEPTH`!).
  3. **Double-Sided O2H (Bindel et al., TCC 2019):** Tighter reductions for Fujisaki–Okamoto (FO) implicit-rejection KEMs (such as ML-KEM / Kyber).
  4. **Measure-and-Reprogram (DFMS19) & Compressed Oracles (Zhandry 2019):** For QROM Fiat–Shamir signatures and extractable commitments (ML-DSA / Dilithium, PQ-NIZKs).

#### Layer 2: Foundational Quantum Semantics (`qRHL-Lite` in Lean 4)
To avoid keeping O2H theorems as permanent axioms, Layer 2 builds a minimal finite-dimensional quantum semantics on Mathlib's `Matrix` and `InnerProductSpace`:
- **Quantum States:** Positive semidefinite trace-$\le 1$ density operators $\rho \in \mathcal{D}(\mathcal{H}_Q)$ coupled with classical state distributions (cq-states $\sum_c p_c |c\rangle\langle c| \otimes \rho_c$, mirroring `qrhl-tool`'s classical/quantum variable separation).
- **Quantum Operations:** Unitary gates, projective measurements, and completely positive trace-non-increasing (CPTNI) Kraus superoperators; trace distance $T(\rho, \sigma) = \frac{1}{2}\|\rho - \sigma\|_1$ generalizes classical TVD.
- **Verification Roadmap for Layer 2:** Phase 1 exposes Layer 1 O2H / Semi-Classical O2H as audited, explicitly tagged kernel axioms (visibly listed in every proof's axiom audit report via `#print axioms`). Phase 2 discharges `SC-O2H` and `PQ.classical_equiv_lift` as Lean 4 theorems proven from Layer 2's cq-state & trace-distance semantics, shrinking the quantum TCB to standard linear algebra.

---

## 4. Concrete Complexity & Break-Cost Calculator (Non-IT Protocols)

When the Lean 4 certified theorem is **purely information-theoretic** (zero computational leaf assumptions), ProofOven outputs `Regime: UNCONDITIONAL (Information-Theoretic)` with exact statistical bit-security $\lambda_{\text{stat}} = -\log_2(\varepsilon_{\text{stat}})$ (or $\infty$ for perfect $\varepsilon = 0$) and stops.

Whenever the certified theorem contains **one or more computational or QROM leaf assumptions**, the **Concrete Complexity & Break-Cost Calculator** (`proofoven-complexity`) automatically consumes the Lean-verified `AdvBoundExpr` and `ResourceGrade` AST to produce actionable, cryptanalytically grounded bit-security and parameter recommendations.

### 4.1 Exact Reduction Tightness & Bit-Security Accounting

From the certified Lean 4 proof DAG, ProofOven extracts the exact concrete advantage inequality:
$$\text{Adv}^{\text{goal}}_{\Pi}(\mathcal{A}) \le \varepsilon_{\text{stat}}(\vec{q}, \delta, \vec{p}) + \sum_{k=1}^{m} L_k(\vec{q}, \delta, U) \cdot \left(\text{Adv}^{A_k}\!\big(\mathcal{B}_k\big)\right)^{\alpha_k}$$
along with each reduction $\mathcal{B}_k$'s certified resource map:
$$t'_k = t + \Delta t_k(\vec{q}, \delta), \qquad \vec{q}'_k = \phi_k(\vec{q}, \delta)$$
where:
- $L_k$ is the exact **multiplicative tightness loss** (e.g., $q_H$, $q_S$, $\delta$ rounds, user count $U$, constant factors like $2$ or $4$).
- $\alpha_k \in (0, 1]$ is the **root exponent loss** (e.g., $\alpha = 1$ for standard/hybrid reductions, $\alpha = 1/2$ for Forking Lemma or QROM O2H / Semi-Classical O2H).
- $\varepsilon_{\text{stat}}$ collects all **additive statistical / bad-event terms** (e.g., collision bounds $q_H^2 / 2^{\ell+1}$, abort probabilities, Rényi-to-TVD terms).

#### Dual Bit-Security Conventions (Bellare–Rogaway Fixed-Budget vs. Micciancio–Walter 2018)
Because cryptography literature uses two distinct conventions that differ by a factor of 2 on decision-game hybrid losses, ProofOven explicitly parameterizes `--metric br-fixed | mw-workfactor` and computes $\lambda_{\text{prov}}$ by **numerically inverting the exact Lean-certified `BoundAST`** rather than approximate rules of thumb:
- **`br-fixed` (Bellare–Rogaway Fixed-Budget Envelope, default for concrete protocol sizing):** Given deployment limits $(t_{\max}, \vec{q}_{\max}, \delta_{\max})$, requires $\text{Adv}^{\text{goal}}(t_{\max}, \vec{q}_{\max}) \le 2^{-\lambda_{\text{target}}}$ (a multiplicative hybrid factor $\delta$ costs $1 \log_2 \delta$ bits).
- **`mw-workfactor` (Micciancio–Walter, EUROCRYPT 2018):**
  - *Search Games* (CDH, DL, Factoring, SIS, EUF-CMA, Key Recovery): $T / \varepsilon \ge 2^\lambda \implies \lambda = \min_{\mathcal{A}} \log_2(T / \varepsilon)$.
  - *Decision Games* (DDH, LWE/MLWE, IND-CPA, IND-CCA, PRF): quadratic work factor $T / \varepsilon^2 \ge 2^\lambda \implies \lambda = \min_{\mathcal{A}} \log_2(T / \varepsilon^2)$ (note: under `mw-workfactor`, a multiplicative hybrid factor $\delta$ in a decision game costs **$2 \log_2 \delta$ bits** because $\varepsilon$ is squared!).

For every leaf assumption $A_k$ with cryptanalytic bit-security $\lambda_{A_k}(\vec{p})$ at parameter vector $\vec{p}$, ProofOven inverts the exact inequality under the chosen metric to report:
1. **Provable (Reduction-Tight) Bit-Security** $\lambda_{\text{prov}}$ (honoring every tightness loss $L_k, \alpha_k$, reduction runtime overhead $\Delta t_k$, and additive $\varepsilon_{\text{stat}}$), and
2. **Best-Known Direct Cryptanalytic Bit-Security** $\lambda_{\text{direct}} = \min_k \lambda_{A_k}(\vec{p})$ (ignoring proof looseness),
explicitly surfacing the **Tightness Gap** $\Delta_{\text{tight}} = \lambda_{\text{direct}} - \lambda_{\text{prov}}$, the active metric (`br-fixed` or `mw-workfactor`), and exact bits lost per edge of the Game-Hop DAG.

### 4.2 Cryptanalytic Cost Estimator Backends

Each hardness assumption family connects to authoritative, version-pinned cryptanalytic estimators (all invoked deterministically with pinned versions/commits and logged cost-model metadata):

| Assumption Family | Primary Estimator Backend | Evaluated Attacks & Exact Cost Models | Classical Metric | Quantum Metric |
| :--- | :--- | :--- | :--- | :--- |
| **LWE, MLWE, RLWE, SIS, MSIS, NTRU** | Tier 0 pure-Rust **`proofoven-estimators`** (Phase 3a; replacing default Python/Sage IPC for `malb/lattice-estimator`) | Primal uSVP, Primal BDD, Dual, Improved Dual / FFT-Dual (**MATZOV** — with explicit flag for Ducas–Pulles heuristic caveat), Hybrid Primal/Dual, BKW, Algebraic. BKZ basis simulation via CN11/ZLH. | **Core-SVP**: $2^{0.292\beta}$ (`RC.BDGL16` / Becker–Ducas–Gama–Laarhoven); plus concrete gate/RAM-penalized `BDGL16` model. | **Quantum Core-SVP**: $2^{0.265\beta}$ (Laarhoven / Chailloux–Loyer quantum sieving); respects NIST `MAXDEPTH`. |
| **RSA, Factoring, FFDH, Paillier** | Native Rust **GNFS** (`proofoven-estimators`) + **Shor Resource Estimator** | **GNFS**: $L_N[1/3, (64/9)^{1/3}] = \exp\big(1.9229 (\ln N)^{1/3} (\ln\ln N)^{2/3}\big)$, calibrated to RSA-250 / NIST SP 800-57 / ECRYPT-CSA. Plus ECM / Pollard-$(p-1)$ sanity checks on small factors. | Classical gate/bit security (RSA-2048 $\approx 112$-bit, RSA-3072 $\approx 128$-bit, RSA-7680 $\approx 192$-bit, RSA-15360 $\approx 256$-bit). | **Shor's Algorithm (Gidney–Ekerå 2021 / Gidney 2025)**: poly-time $\implies \lambda_Q = 0$ (**Quantum-Broken**), reporting physical qubits & wall-clock runtime (e.g., $<1\text{M}$–$20\text{M}$ noisy qubits, hours to days for RSA-2048). |
| **ECDLP, CDH, DDH, Bilinear Pairings, $q$-SDH** | Native Rust **ECC/Pairing Estimator** (`proofoven-estimators`) | **Pollard-$\rho$ / GGM**: $\sqrt{\pi n / 2}$ group ops (prime subgroup $n$). **Cheon's Attack** for $q$-SDH / $q$-DLOG ($O(\sqrt{n/d} + \sqrt{d})$ when auxiliary degree-$d$ powers like KZG SRS are present!). **TNFS / Kim–Barbulescu** on extension target group $\mathbb{F}_{p^k}^*$ for BN/BLS curves. | $\approx \frac{1}{2}\log_2 n$ bits (plus TNFS cap for pairings, e.g., BLS12-381 $\approx 126$–$128$ bits, BN254 $\approx 100$ bits). | **Shor for ECDLP (Roetteler et al. 2017 / Häner et al. 2020)**: poly-time $\implies \lambda_Q = 0$ (**Quantum-Broken**), reporting logical qubits & Toffoli count. |
| **Code-Based (SD, Rank-SD, LPN), Multivariate (MQ), PKP** | Tier 0 pure-Rust **`proofoven-estimators`** (Phase 3a; replacing default Python/C IPC for `Crypto-TII/CryptographicEstimators`) | Information Set Decoding (Prange, Lee–Brickell, Stern, Dumer, BJMM, Both–May), Statistical Decoding (LPN), XL / Gröbner F4/F5 / Wiedemann (MQ), Recursive PKP. | Minimum $\log_2(\text{time})$ across all attacks (plus memory-adjusted cost). | Grover-accelerated ISD / MQ search variants. |
| **Symmetric (PRF, PRP, AEAD) & Hash / RO** | Native Rust **Symmetric & Quantum Search Estimator** | Exhaustive key search ($2^k$), Birthday collision ($2^{n/2}$), multi-target preimage ($2^k / U$), generic sponge/indifferentiability capacity ($2^{c/2}$). | $\min(k - \log_2 U,\; n/2)$ bits. | **Grover's Algorithm** with **NIST `MAXDEPTH`** $\in \{2^{40}, 2^{64}, 2^{96}\}$: total gate cost scales as $\max(2^{k/2} \cdot g_{\text{oracle}},\; 2^k / \text{MAXDEPTH})$ (avoiding naive $k/2$ over-pessimism!). **BHT** collision search ($O(2^{n/3})$ queries) + CNS/Bernstein hardware-cost comparison. |

### 4.3 Automated Parameter Synthesizer & Bottleneck Diagnosis

Given a verified protocol proof and target security profiles—**128-bit, 192-bit, and 256-bit** (Classical and Post-Quantum / NIST Levels I, III, V)—plus deployment limits $(\delta_{\max}, q_H, q_S, U, \text{MAXDEPTH})$:

1. **Parameter Synthesis (`synthesize_parameters`):**
   - Solves for minimum parameter sizes $\vec{p}^*$ satisfying $\lambda_{\text{prov}}(\vec{p}^*) \ge \lambda_{\text{target}}$ (and optionally a secondary column for $\lambda_{\text{direct}}(\vec{p}^*) \ge \lambda_{\text{target}}$ for practitioners following standard non-tight heuristics).
   - Uses monotone binary search for 1D parameters (curve order, RSA modulus bits, hash length $\ell$, statistical $\kappa$) and Pareto frontier search over lattice tuples $(n, k, q, \eta/\sigma)$ subject to decryption-failure / correctness constraints imported from Module 2/3!
2. **Bottleneck & Tightest-Attack Attribution:**
   - Identifies the exact **Bottleneck Assumption** $k^* = \arg\min_k \lambda_{\text{prov}, k}$ (or `StatisticalTerm` if $\lambda_{\text{stat}}$ dominates).
   - Reports the **Tightest Concrete Attack** (algorithm name, BKZ blocksize $\beta$ or gate count, memory footprint $\log_2(\text{mem})$, cost model version).
   - Emits a **Hop-by-Hop Tightness Attribution Table** showing every game hop that lost bits (e.g., `Hop 3 (δ-hybrid over 2^20 updates): -20.0 bits`, `Hop 5 (QROM SC-O2H): -16.5 bits`), guiding protocol engineers on *where* to tighten either the protocol or the proof.

### 4.4 Asymptotic Big-$O$ & Multi-Axis Algorithm Complexity Analyzer (`proofoven-prover::bigo`)

Beyond cryptographic break-cost estimation, cryptographers constantly need the **algorithmic asymptotic complexity** ($O$, $\Theta$, $\Omega$) of their own constructions (prover time, verifier time, proof/communication size, round count, sequential depth, oracle queries, space, and quantum T-depth) for paper tables and scalability checks. Because `.oven` already lowers every function and protocol to typed loops, recurrences, and `CostExpr`, `proofoven-prover::bigo` provides a built-in, zero-drift Big-$O$ utility (`oven bigo` / `oven complexity`):

1. **Static Symbolic Cost Inference & Big-$O$ Simplification:**
   - Walks any `.oven` function, subcomponent, or multi-party protocol in `TypedIR`, extracting exact `CostExpr` cost recurrences across loops (`for i in 0..n`, `while cond @ expected_iters(e)`), calls, and divide-and-conquer recursion (solving standard Master-Theorem recurrences $T(n) = a T(n/b) + f(n)$ such as NTT / Bulletproofs IPA / Merkle trees and linear recurrences $T(n) = T(n-1) + f(n)$).
   - Normalizes exact `CostExpr` terms into canonical **Big-$O$ / $\Theta$** expressions over declared symbolic parameters (`λ`, `δ`, `n`, `m`, `k`, `|X|`) across **all crypto resource axes**:
     - *Compute Time* (and per-op breakdown: field muls, group exps, pairings, hashes, S-boxes)
     - *Sequential Depth vs. Parallel Width* (e.g., `seq_depth = Θ(T)` for RSW VDFs)
     - *Communication & Proof Size* (e.g., `O(log n)` group elements for Bulletproofs, `O(1)` for Groth16)
     - *Round Complexity*, *Oracle Queries*, *Space / State*, and *Qubits / T-Depth*.
2. **Empirical Scaling Cross-Check (`oven bigo --empirical`):**
   - Runs `proofoven-eval` across a parameterized size sweep (e.g., $n \in \{8, 16, 32, 64, 128, 256\}$), counting exact deterministic IR primitive operations (zero CPU-jitter noise!), fits empirical scaling ($O(1), O(\log n), O(n), O(n \log n), O(n^2), O(2^n)$), and emits **`W_BIGO_MISMATCH`** if a declared `@ Cost { time: O(...) }` disagrees with static inference or observed op-count scaling.
3. **Zero-Drift Paper Table Export:** Feeds directly into `proofoven-latex` (`oven latex --complexity-table`) to generate publication-ready Prover / Verifier / Communication / Round complexity tables synchronized with the `.oven` source.

---

## 5. End-to-End Walkthrough: Stateful Multi-Round `PSI-CA` (Classical vs. Post-Quantum)

To make the architecture concrete, consider verifying a **Stateful Multi-Round Private Set Intersection Cardinality (`PSI-CA`)** protocol $\Pi_{\text{PSI-CA}}$ with a persistent server dataset $Y$, repeated client updates (`Insert`, `Delete`) and cardinality queries (`Query`) over $\delta = 2^{20}$ rounds:

1. **Anti-Shortcut Gate (Model Adequacy Checker):**
   - Inspects $\Pi_{\text{PSI-CA}}$ and $\mathcal{F}_{\text{PSI-CA}}$: detects persistent server state `DB` and 3 reactive entrypoints (`Setup`, `Update`, `Query`).
   - **Blocks** any attempt to verify a single-round stateless `PSI-CA` experiment (`AdequacyError::StatefulProtocolRequiresMultiRound`).
   - Verifies `Real_Π` hashes identically to `H(Π_PSI_CA)`.
   - Under `MaliciousClient`, checks that if the client sends blinded group elements $H(x)^r$ with a ZK proof of well-formedness, plain `Soundness` is **blocked** unless `KnowledgeSoundness` (`Extract`) is provided so the simulator can extract $\hat{x}$ to feed $\mathcal{F}_{\text{PSI-CA}}$.
2. **Scenario Matrix Generation:**
   - Automatically generates 4 cells: `(Honest, Honest)` [Correctness], `(SemiHonest Client, Honest Server)`, `(Malicious Client, Honest Server)`, `(Honest Client, SemiHonest Server)`, across both `Classical (ROM)` and `Quantum (QROM)` threat models.
3. **Deterministic Rust Proof Search (e.g., Semi-Honest Client, Classical ROM):**
   - CEGIS synthesizes simulator `S_client` using `OutputBackpatchBlinding`: tracks round-by-round cardinality deltas from $\mathcal{F}_{\text{PSI-CA}}$ and serves fresh random group elements for unmatched items while keeping persistent handles for matched items across updates.
   - `egg` applies lazy-RO, state-framing, and bijective exponent-blinding rewrites.
   - Pattern matcher applies **OPRF / One-More-DDH** (or **DDH + ROM**) via **$\delta$-Round Hybrid Lifting** across $\delta$ rounds, exporting exact reduction bound:
     $$\text{Adv}^{\text{PSI-CA}}(\mathcal{A}) \le \delta \cdot \text{Adv}^{\text{DDH}}(\mathcal{B}) + \frac{(q_H + \delta |X|)^2}{2^{\ell+1}}$$
     with reduction overhead $t' = t + O(\delta \cdot |X| \cdot t_{\text{exp}})$.
4. **Lean 4 Kernel Certification:**
   - Rust emits `PSI_CA_Security.lean` targeting `ProofOven.Kernel`. Lean checks all e-graph rewrite lemmas, `Hybrid.delta_round_lift`, `Real_Π` definitional equality, simulator interface isolation, and `ResourceGrade` overhead proof.
5. **Concrete Complexity & Break-Cost Output (Example Report):**

| Deployment Profile ($\delta = 2^{20}, |X| = 2^{12}, q_H = 2^{40}$) | Classical Bit-Security ($\lambda_{\text{prov}}$ / $\lambda_{\text{direct}}$) | Quantum Bit-Security | Bottleneck & Tightest Attack | Recommended 128-bit Params |
| :--- | :--- | :--- | :--- | :--- |
| **EC-OPRF Instantiation** (Curve25519 + SHA-256) | **106.0 bits** / 126.0 bits *(Gap: −20.0 bits from $\delta$-hybrid)* | **0 bits (Quantum-Broken)** | Classical: `DDH` via Pollard-$\rho$ ($-20$b hybrid loss); Quantum: `Shor_ECDLP` (~2,330 logical qubits) | Classical tight-128b: **P-384 / Curve448** ($\ge 300$-bit prime order) + 256-bit hash. Post-Quantum: **Switch primitive**. |
| **PQ Lattice-OPRF Instantiation** (MLWE + SHA3-256, QROM SC-O2H) | **131.4 bits** / 151.4 bits *(Gap: −20.0 bits from $\delta$-hybrid)* | **114.2 bits** / 137.8 bits *(Quantum sieving + SC-O2H)* | Quantum: `MLWE` via `Dual_Hybrid_MATZOV` ($\beta = 518$, $2^{0.265\beta}$) + $\delta$-hybrid | PQ tight-128b (NIST L1+): bump MLWE rank $k \to k+1$ (or $n=1024, \beta_{\text{req}} \ge 588$), hash $\ell = 384$ bits (BHT/collision margin). |

---

## 6. Software Architecture, Module Layout & Integration Contracts

### 6.1 Repository & Crate Structure (Aligned with Module 06 Canonical Workspace)

```text
proofoven/
├── crates/
│   ├── proofoven-ir/              # Shared typed ProtocolIr, Assumption, ThreatModel, BLAKE3 hashing
│   ├── proofoven-rewrite/         # Section 2.1: egg/egglog CryptoLang, CryptoAnalysis, sound rewrite bank
│   ├── proofoven-prover/          # Sections 1, 2 & 4: Deterministic Rust prover & complexity engine
│   │   ├── src/adequacy/          # Section 1.4: Deterministic Model Adequacy Checker (Anti-Shortcut Gate)
│   │   ├── src/scenarios/         # Section 1.2–1.3: Scenario Matrix & Proof Obligation DAG Generator
│   │   ├── src/matcher/           # CryptoVerif-style pattern matching, secrecy flow, reduction factoring
│   │   ├── src/hybrid/            # δ-round & multi-user hybrid lifter
│   │   ├── src/cegis/             # Simulator template grammar + z3/cvc5 CEGIS loop
│   │   ├── src/hints/             # Tier-2 .pohint parser & validator
│   │   └── src/complexity/        # Section 4: Tightness engine + native & IPC estimator adapters + synth
│   └── proofoven-lean-bridge/     # ProofCertificateV1 -> Lean 4 emitter, persistent LSP worker, LRAT/AxiomAudit
└── lean/
    └── ProofOven/
        ├── Kernel/
        │   ├── CostPoly.lean      # Symbolic cost/query polynomials + ring normalizer
        │   ├── Dist.lean          # Discrete SPMF, TVD, Rényi divergence
        │   ├── Interface.lean     # Interface, ResourceGrade, DomainTag
        │   ├── GradedComp.lean    # GradedComp monad, SPMF evalDist, cost soundness
        │   ├── StatePkg.lean      # SSP reactive packages, comp/par, disjoint state framing
        │   ├── Rewrites.lean      # 1-to-1 @[proofoven_rewrite_sound] lemmas for every egg RuleId
        │   ├── Meta.lean          # Triangle ineq, Fundamental Lemma, δ-hybrid, Forking, UC composition
        │   ├── Adequacy.lean      # Kernel-level protocol-identity & simulator-isolation types
        │   └── BoundNorm.lean     # Certified non-negative real bound normalizer
        ├── Quantum/
        │   ├── QOracle.lean       # Superposition oracle model & query-depth grading
        │   ├── QromLifting.lean   # EasyPQC classical lifting, O2H, SC-O2H, DS-O2H, M&R
        │   └── DensitySem.lean    # Phase-5 finite-dim cq-state / Kraus semantics for proving O2H
        └── Interop/
            └── VCVioBridge.lean   # Optional adapter to/from Verified-zkEVM/VCVio & ArkLib
```

### 6.2 Inter-Module Integration Contracts
- **From Module 1 (DSL/IR) & Module 2 (Correctness):** Consumes canonical `ProtocolIr` + content digest `H(Π)` + decryption-failure / correctness parameter constraints (so Module 4's parameter synthesizer never recommends lattice parameters that violate correctness!).
- **To Module 3 (Codegen):** Emits a machine-readable `CertifiedParameterProfile.json` containing the verified parameter sets (128/192/256-bit classical & PQ), Lean 4 proof artifact hash, and `#print axioms` audit log so generated code embeds *only* certified parameters.
- **To Module 5 (UI / Proof Explorer):** Streams the Scenario Matrix, interactive Proof Obligation / Game-Hop DAG (with hop-by-hop tightness deltas), Anti-Shortcut diagnostics, and Concrete Break-Cost breakdown as structured JSON.

---

## 7. Verification Strategy, Phased Roadmap & Risk Mitigation

### 7.1 Verification & Benchmark Suite
1. **Anti-Shortcut Adversarial Test Suite (Must-Reject Corpus):** 25+ crafted "cheating" specs—single-round collapse of reactive `PSI-CA`, silently edited `Π_toy` missing domain tags, malicious-client proof using plain `Soundness`, classical ROM proof claimed under `Quantum` threat model, simulator peeking at honest state—all **must** be rejected deterministically by `proofoven-adequacy` and by the Lean 4 typechecker.
2. **End-to-End Certified Benchmark Suite:**
   - *IT / Statistical:* One-Time Pad, Shamir Secret Sharing, Statistical Blinding.
   - *Classical Game-Based:* ElGamal IND-CPA, Hashed ElGamal / Fujisaki–Okamoto IND-CCA, Schnorr EUF-CMA (with Forking Lemma tightness tracking).
   - *Reactive Simulation:* 2-party OT, EC-OPRF, Stateful Multi-Round **`PSI-CA` / `PSI-SUM`** (semi-honest & malicious-client with NIZK-KS).
   - *Post-Quantum / QROM:* ML-KEM (FO implicit rejection via Double-Sided / SC-O2H + `lattice-estimator`), PQ-OPRF / Lattice-PSI.
3. **Estimator Cross-Validation:** Pin regression tests verifying `proofoven-complexity` matches published NIST FIPS 203 (ML-KEM-512/768/1024), FIPS 204 (ML-DSA), NIST SP 800-57 (RSA/ECC), and `malb/lattice-estimator` reference vectors within $\pm 0.5$ bits.

### 7.2 Phased Delivery Plan (Aligned with `ROADMAP.md` Phases 0–5)
See [`lean-kernel-plan.md`](lean-kernel-plan.md#7-phased-implementation-plan-aligned-with-roadmapmd-phases-05) for exact exit gates:
- **Phase 0–1 (Foundations & Fast Falsification):** Sliced `ProofOven.Kernel` (`Dist`, `CostPoly`, `Interface`, `GradedComp`, `AxiomAudit`), warning-mode adequacy checks, and `ReductionFalsifier` (catching reactive `PSI-CA` `1/4` reduction bugs in `< 2 s`).
- **Phase 2 (V1.0 — Full Adequacy, Deterministic Prover & Lean Core):** Full Anti-Shortcut Gate (Gates 1–4), Scenario Matrix, 4-stratum `egg` saturation + secret-isolation factoring, $\delta$-round hybrid lifter, `ProofCertificateV1` + warm Lean 4 LSP worker, `.pohint` support, and native Pollard-$\rho$/GNFS tightness accounting.
- **Phase 3a (V1.3 — Clean-Room Estimators, Lattice & LRAT Bounds):** Tier 0 pure-Rust **`proofoven-estimators`** (replacing Python/Sage IPC for `lattice-estimator` & `CryptographicEstimators`), **`proofoven-lattice`**, default-bundled `HiGHS`/`CaDiCaL` LRAT bounds, and 128/192/256-bit parameter synthesis.
- **Phase 3b (V1.5 — CEGIS, `proofoven-solver` `QF_BV` & Lean Bridges):** Canonical 2PC/PSI/ZK CEGIS synthesizer, pure-Rust **`proofoven-solver`** (`QF_BV` CDCL SAT+LRAT), optional `@pack/smt`, and Tier 1 Lean bridges (**`VCVio`**, **`SampCert`**, **`CompPoly`**, **`ArkLib`**).
- **Phase 4 (V2.0 — QROM Layer 1, `egglog` 120+ & Solver Theories):** `ProofOven.Quantum.QOracle` & `QromLifting` (`AuditedQromLayer1`: O2H, SC-O2H, DS-O2H, M&R) certifying ML-KEM FO transform under `--quantum`; `egglog` 33 → 65 → 120+ rule rollout; `proofoven-solver` `QF_UFLIA`/`QF_LRA`/`QF_FF`.
- **Phase 5 (V3.0+ — Layer-2 Quantum Metatheory):** `DensitySem.lean` first-principles discharge of Phase-4 QROM axioms from finite-dimensional cq-state / Kraus semantics.

### 7.3 Key Technical Risks & Mitigations

| Risk | Impact | Concrete Mitigation |
| :--- | :--- | :--- |
| **E-graph state explosion on large protocols** | Saturation timeout / OOM | Stratified rewrite phases, strict deterministic node/iteration budgets, package-level modularity (saturate one sub-package/oracle at a time via SSP `whiskering`). |
| **CEGIS simulator search failing on novel protocols** | Tier-1 timeout | Hard time/candidate budget with graceful degradation to Tier-2 (emits partial counterexample trace + skeleton `.pohint` for user guidance) or Tier-3 Lean export. |
| **SageMath / Python estimator version drift** | Non-reproducible bit-security numbers | Pinned commit hashes + containerized/vendored estimator workers + recording exact `(estimator_name, commit_sha, cost_model_id)` inside every certified dossier; native Rust fallback for fast interactive sweeps. |
| **QROM axiom soundness gap in Phase 1** | Unchecked quantum axioms | Every Lean certificate runs `#print axioms` and visibly tags Layer-1 QROM axioms as `AUDITED_LITERATURE_AXIOM (AHU19)` until Phase 4's `DensitySem.lean` discharges them from linear algebra. |
| **Reduction tightness misinterpretation** | Users over- or under-sizing parameters | Always display both $\lambda_{\text{prov}}$ and $\lambda_{\text{direct}}$, explicit tightness gap attribution per hop, and Micciancio–Walter search-vs-decision work-factor distinction. |
