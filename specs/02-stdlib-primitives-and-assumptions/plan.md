# Module 2: Standard Library, Primitives, and Hardness Assumptions — Architecture & Plan

> **Module ID:** `02-stdlib-primitives-and-assumptions`  
> **Status:** Draft Specification (v0.1)  
> **Related Docs:** [`../../docs/architecture.md`](../../docs/architecture.md) · [`../../docs/alternatives.md`](../../docs/alternatives.md) · [`../../docs/reference/case-study-psi-ca.md`](../../docs/reference/case-study-psi-ca.md) · [`catalog.md`](catalog.md)

---

## 1. Goals & Scope

ProofOven unifies **specification**, **simulation/execution**, **game-based & simulation-based (UC/CC) formal verification**, **adequacy checking**, and **symmetric/protocol cryptanalysis** under a single Rust compiler/engine backed by a Lean 4 + Mathlib certifying core.

This specification defines **Module 2**, which turns that architecture into a concrete, extensible, researcher-friendly standard library (`proofoven-std`):

1. **Circuit-builder style composability:** Users can build primitives and protocols from scratch (gates, S-boxes, field ops, reactive handlers) **or** snap together versioned built-in subcomponents, primitives, protocols, ideal functionalities, and assumptions via typed ports.
2. **The 4-Representation Primitive Contract:** Every stdlib primitive binds together (a) executable Rust code, (b) solver/cryptanalysis encodings (DDT/LAT/MILP/SAT/CP/SMT), (c) E-graph rewrite rules, and (d) a Lean 4 formal security interface with certified lemmas.
3. **First-class typed Hardness Assumptions:** Assumptions (`DDH`, `LWE`, `MLWE`, `SXDH`, `RSA`, `RSW`, `iO`, etc.) are typed declarations carrying explicit concrete time budgets `t`, query vectors `q`, classical/quantum/idealized-model flags, advantage functions `Adv(t, q)`, falsifiability classes, and reduction edges. Declaring `uses assumption DDH, LWE` wires directly into typechecking, adequacy checks, reduction synthesis, concrete bound calculation, and Lean 4 theorem generation.
4. **Modularity, Versioning, and Package Registry:** A security-aware package format, content-addressed lockfile, SemVer-with-security-semantics, transitive assumption auditing, and federated registry allowing researchers to publish, fork, and deprecate primitives and assumptions safely.

### Non-Goals
- Constant-time production assembly generation (delegated to Jasmin / Vale / Fiat-Crypto / HACL\*, per [`alternatives.md`](../../docs/alternatives.md)).
- Replacing Lean 4's kernel with heuristic or LLM-generated proofs.
- Re-implementing SAT/MILP/SMT solvers (ProofOven emits standard CNF/LP/SMT-LIB2/MiniZinc artifacts and checks solver certificates where supported).

---

## 2. Circuit-Builder Style Standard Library Architecture

ProofOven treats every cryptographic artifact—from an 8-bit S-box to a multi-round reactive MPC functionality—as a **typed, composable component node** with explicit ports, state, randomness, oracle dependencies, cost grades, and assumption requirements.

### 2.1 Dual-Mode Authoring: Visual Canvas ↔ `.oven` DSL

The visual circuit/protocol builder (Module 07 Visual Studio) and the textbook-style `.oven` language share **one canonical Typed IR (`proofoven-ir`)**. Every visual drag/drop/wire operation serializes losslessly to `.oven` source, and every `.oven` module renders directly as a block diagram with live port types, assumption badges, and security-bound overlays.

```text
  Visual Circuit / Protocol Builder           Textual .oven DSL
  (drag blocks, wire typed ports,    ◄────►   (component / primitive /
   inspect Adv(t, q) per edge)                 protocol / functionality)
                │                                        │
                └──────────────┬─────────────────────────┘
                               ▼
              Canonical Typed IR (Rust crate: proofoven-ir)
              ├── BitWordIR   (S-boxes, ARX, rounds, GF(2ⁿ))
              ├── AlgLatQIR   (Z_p, F_q, G, pairings, R_q, lattices, qubits)
              └── ProtoIR     (reactive packages, state, F, Π, ThreatModel)
                               │
         ┌─────────────────────┼─────────────────────┬────────────────────┐
         ▼                     ▼                     ▼                    ▼
  (a) Exec Rust         (b) Solver Enc.       (c) E-Graph Rules    (d) Lean 4 Core
  (KATs, sweeps)       (DDT/LAT/MILP/SMT)    (certified rewrites)  (StatePkg/VCVio)
```

Users may freely mix **white-box** custom blocks (authored from scratch in Bit/Word, Algebraic, or Protocol IR) with **black-box** stdlib components (whose internal construction is either expanded for cryptanalysis/code-gen or abstracted behind their security interface for game hopping).

### 2.2 Four-Tier Abstraction Hierarchy

| Layer | Name | Examples | Primary IR Stratum | Typical Consumers |
| :--- | :--- | :--- | :--- | :--- |
| **L0** | **Micro-Blocks & Codecs** | S-boxes (`aes_sbox`, `present_sbox`), Feistel/SPN/ARX round, `keccak_f1600`, `ntt_step`, `gadget_decomp`, `pairing_map`, `discrete_gauss`, `std.text.Alpha26` (`A..Z` ↔ `Z_26[*]`) / `Utf8` / `Hex` | Bit/Word & Algebraic | Custom cipher designers, classical textbook ciphers, MILP/SAT trail search, arithmetic circuits |
| **L1** | **Abstract Primitives & Models** | `OWF`, `PRG`, `PRF`, `PRP`, `CRHF`, `MAC`, `AEAD`, `PKE`, `KEM`, `Sig`, `Commit`, `SigmaProtocol`, `ZKP`, `OT`, `SecretShare`, `FHE`, `VDF`, `ROM`, `QROM`, `AGM` | Algebraic & Protocol | Reduction proofs, generic constructions (`PRF → IND-CPA`, `FO`), adequacy checker |
| **L2** | **Concrete Instantiations** | `AES-128`, `ChaCha20`, `SPECK-64/128`, `SHA-256`, `Poseidon`, `ElGamal`, `ML-KEM-768`, `ML-DSA-65`, `SLH-DSA`, `Groth16`, `PLONK`, `Nova`, `CKKS`, `TFHE` | All 3 | Executable specs, KAT verification, concrete bit-security sizing, real protocol instantiation |
| **L3** | **Protocols & Ideal Functionalities** | `F_AUTH`, `F_KEYEX`, `F_COM`, `F_ZK`, `F_OT`, `F_PSI`, `F_PSI_CA`, `F_PSI_SUM`, `PSI-CA`, `PSI-SUM`, `BGW`, `SPDZ`, `BB84` | Protocol | Multi-round reactive simulation, UC/CC composition, paper auditing |

Orthogonal to L0–L3 sits **Layer A (`Assumptions`)**: first-class computational, algebraic, and idealized-model assumptions (Section 4).

### 2.3 Component Port & Interface Type System

Every component node exposes a typed signature partitioned into **seven port kinds**:

| Port Kind | Syntax / Marker | Meaning | Example |
| :--- | :--- | :--- | :--- |
| **Data Port (In/Out)** | `in`, `out` | Pure typed values (length-indexed bitvectors, field/group/ring elements, structs) | `in pt: Bits[128]`, `out ct: Group[G] × Group[G]` |
| **Parameter Slot** | `param` | Compile-time structural/security parameters (dimensions, modulus, rounds, `λ`) | `param λ: SecParam = 128`, `param rounds: Nat = 10` |
| **Generic Subcomponent Slot** | `slot` | Higher-order interface hole accepting any component implementing a trait | `slot H: CRHF`, `slot zkp: SigmaProtocol + KnowledgeSoundness` |
| **Oracle / Channel Port** | `oracle`, `uses oracle` | Reactive bidirectional oracle interface (enforces domain separation & query counting) | `uses oracle H: ROM[Domain<"PSI-CA">, Bits[256], Zp]` |
| **State Handle** | `state` | Persistent private memory (disjointness checked for SSProve-style framing) | `state db: Map<Sid, (Scalar, Vec<Elem>)>` |
| **Randomness / Noise Port** | `rand` | Explicitly typed sampling distribution (uniform, discrete Gaussian, Bernoulli) | `rand e: DiscreteGauss[σ = 3.2]` |
| **Assumption & Cost Effect** | `uses assumption`, `cost` | Required hardness assumptions, runtime/query budgets, and concrete advantage output | `uses assumption DDH[G]`, `cost q_ro ≤ q` |

#### Example: Composing a Protocol with Both Built-In & Custom Blocks (`.oven`)

```oven
use std::pk::ElGamal;
use std::zk::SigmaBullets;
use std::oracle::ROM;
use std::assump::{DDH, DLOG};

protocol MyThresholdPsiCa<
    secparam λ = 128,
    δ: Nat,                           // adaptive round budget
    G: PrimeOrderGroup<λ>,
    H: ROM::Oracle<Domain<"psi_ca/w">, Bits<*>, G::Scalar>,
    ZKP: SigmaBullets::Relation       // required trait: HVZK + KnowledgeSoundness
>
  realizes F_PSI_CA<δ>
  requires ZKP::KnowledgeSoundness    // adequacy gate: bare Soundness rejected!
  uses assumption DDH<G>, DLOG<G>
  threat MaliciousStatic(corrupt in {S, L})
{
    component enc = ElGamal::ThresholdExp<G>(n = 2, t = 2);
    component pf  = ZKP::instantiate(enc.rel_reenc_mul);

    // Wire ports; compiler verifies group match G, domain separation of H,
    // and enforces zkpVfy on every state transition.
    oracle round_step(sid: Sid, msg: enc::Ciphertext, π: pf::Proof) -> Response ! Abort {
        verify pf.verify(sid, msg, π) else abort;
        let w = H.query(tag("psi_ca/w"), msg.nonce);
        state[sid].acc = enc.hom_add(state[sid].acc, enc.scalar_mul(msg, w));
        enc.partial_dec(state[sid].acc)
    }
}
```

### 2.4 Static Composition & Adequacy Gates

When components are wired together (visually or textually), `proofoven-ir` (type/effect checking) and `proofoven-prover` (adequacy gate) enforce six invariants before any proof or simulation runs:

1. **Trait & Security-Property Subsumption:** Filling a `slot` requiring `KnowledgeSoundness` (with `Extract`) with a primitive that only declares `Soundness` is a hard compile error—directly preventing the reactive PSI-CA Def. 3 bug ([`case-study-psi-ca.md`](../../docs/reference/case-study-psi-ca.md)).
2. **Algebraic & Domain Compatibility:** Incompatible groups (e.g., wiring a `HiddenOrderGroup` into a `PrimeOrderGroup` slot, or pairing `G₁` with `G₂` in an asymmetric Type-3 pairing without a homomorphism), mismatched moduli/NTT dimensions, or wrong bit widths are rejected statically.
3. **State Disjointness & Framing:** Two reactive packages composed in parallel must have disjoint private `state` namespaces unless explicitly mediated via a shared channel/oracle port.
4. **Domain Separation for Idealized Oracles:** Every call site sharing a `ROM` or `QROM` instance must declare a distinct compile-time `Domain<...>` prefix tag (or pass an explicit `unseparated_ro` opt-in lint warning), blocking cross-protocol oracle collisions and accidental omission of RO weights like `H(β, j')`.
5. **Exact Protocol-to-Experiment Sharing:** Security experiments reference the *same* `ComponentIR` handler functions as the protocol; duplicating/hand-copying protocol logic into a reduction (`zkpVfy` omission bug) is forbidden unless proven equivalent via the E-graph / Lean 4 core.
6. **Threat-Model & Quantum Consistency:** Compiling with `model = PostQuantum` rejects any transitive `uses assumption` marked `quantum_status = Broken` (e.g., `DLOG`, `DDH`, `RSA`, `Factoring`). Compiling a reactive stateful `F` forces multi-round simulation rather than single-round IND games.

---

## 3. The 4-Representation Primitive Contract

Every built-in stdlib primitive (and any third-party package claiming `VerifiedSpec` or higher) implements the **4-Representation Primitive Contract**. All four artifacts are anchored to a single **canonical specification hash** (`spec_digest`) inside the package manifest.

### 3.1 Core Rust Contract (`po-stdlib-contract`)

```rust
pub struct PrimitiveBundle {
    pub id: ComponentId,                // e.g. "sym.cipher.aes"
    pub version: SecSemVer,             // e.g. 1.2.0
    pub spec_digest: [u8; 32],          // BLAKE3 of canonical TypedIR
    pub maturity: MaturityTier,         // Experimental | VerifiedSpec | Audited | Certified
    pub interface: InterfaceDecl,       // Typed ports, traits, params, assumptions

    // The 4 Required Representations:
    pub exec: Option<ExecutableRep>,          // (a) Rust execution / simulation / KATs
    pub solver: Option<SolverEncodingRep>,    // (b) DDT/LAT/MILP/SAT/CP/SMT encodings
    pub rewrites: Option<RewriteRuleRep>,     // (c) E-graph rewrite rules + bounds
    pub lean: Option<LeanInterfaceRep>,       // (d) Lean 4 formal interface & lemmas
}
```

### 3.2 Maturity Tiers (Honest Staged Onboarding)

Researchers should not be blocked from prototyping a brand-new primitive while its Lean 4 proof or MILP encoding is still in progress. ProofOven tracks explicit maturity tiers, and **never** reports a theorem as `Certified` if any dependency in its transitive closure is below `Certified`:

| Tier | (a) Exec Rust | (b) Solver Enc. | (c) Rewrite Rules | (d) Lean 4 Core | Cross-Rep Checks Required |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`Experimental`** | Optional | Optional | Optional | Stub/Spec | Typecheck + adequacy lints |
| **`VerifiedSpec`** | Required | Recommended | Optional | Interface + axioms | KAT vectors pass; differential test vs. IR interpreter |
| **`Audited`** | Required | Required (where applicable) | Required | Interface + main lemmas (no unproven local rewrites) | KATs + DDT/LAT consistency + E-graph rule check |
| **`Certified`** | Required | Required (with certified table check) | Required (all rules Lean-proved) | Complete zero-`sorry` Lean 4 proofs | Full Lean kernel check + Aeneas (or fuzz+SMT) exec equivalence |

> **Rule:** A `Certified` protocol may assume explicit **Layer-A hardness assumptions** (rendered as theorem hypotheses in Lean 4), **never** unproven `sorry`s, unverified rewrite rules, or ad-hoc Rust-only formulas.
>
> **Zero-Boilerplate Auto-Derivation Rule (Preventing the `hacspec` Cliff):** The 4-Representation Contract applies automatically to user-authored `.oven` primitives without forcing researchers to write 4 separate files! Any primitive written in `.oven` (`BitWordIR` / `AlgLatQIR`) **auto-compiles** from its single `.oven` body into: (a) executable evaluation in `proofoven-eval`, (b) DDT/LAT/MILP/SAT/SMT encodings, and (d) its functional Lean 4 definition. Manual `@kernel(rust = ..., lean = ...)` overrides are strictly optional performance/library bindings used by curated stdlib bundles (e.g., SIMD `arkworks`/`dalek`).

### 3.3 Representation (a): Fast Executable Rust (`ExecutableRep`)

Purpose: deterministic simulation, fuzzing, parameter sweeps, concrete benchmarking, KAT validation, and interactive stepping in the circuit builder.

- **Traits:** `ExecComponent` (pure functional evaluation for L0/L2 primitives) and `ReactiveHandler` (stateful step function for L3 protocols & oracles).
- **Determinism:** All randomness flows through an explicit `RngHandle` (default `ChaCha20Rng` seeded from a reproducible 32-byte seed); no hidden OS entropy calls inside core eval.
- **Two Profiles:**
  - `reference`: readable, panic-free, Aeneas-compatible safe Rust subset (no `unsafe`, minimal allocation) suitable for Charon/LLBC → Lean 4 functional extraction (see [`alternatives.md`](../../docs/alternatives.md)).
  - `fast`: SIMD / table-driven / NTT-accelerated implementation for large parameter sweeps, fuzzing, and trail-verification Monte Carlo runs; continuously cross-checked against `reference`.
- **Mandatory Vectors:** Every concrete primitive bundles standardized KATs (NIST CAVP/ACVP, RFC 8439/9180, Wycheproof negative test vectors, Fiat-Shamir transcripts) executed by `proofoven test --kat`.
- **Failure Modes:** Distinguishes `Abort` (protocol abort), `InvalidInput` (type/range check failure), and `BadEvent(EventId)` (instrumented hook used to empirically estimate bad-event probabilities during simulation sweeps).

### 3.4 Representation (b): Solver & Cryptanalysis Encoding (`SolverEncodingRep`)

Purpose: automated symmetric trail search (MILP/SAT/CP), SMT-based protocol attack finding / falsification, and bounded verification of algebraic relations.

| Stratum | Encodings Exported | Standard Formats | Concrete Metadata Carried |
| :--- | :--- | :--- | :--- |
| **Bit/Word (S-boxes, ARX, SPN, Feistel)** | Differential (`DDT`), Linear (`LAT`), Boomerang (`BCT`), Differential-Linear (`DLCT`), ANF algebraic degree, branch number (`B_d`, `B_l`) | LP/MPS (Gurobi, HiGHS, CBC, SCIP), DIMACS CNF (Kissat, CaDiCaL, CryptoMiniSat), MiniZinc (CP) | Exact convex-hull H-representation inequalities (minimized via Espresso/Sun et al. method); XOR/modular-addition constraints (Lipmaa–Moriai for ARX); probability weight scaling (`-log₂ p` integers) |
| **Algebraic (Fields, Groups, Lattices, Polynomials)** | R1CS / PLONKish constraint view, polynomial identities, linear-in-exponent matrix form, modular arithmetic bounds | SMT-LIB2 (`QF_BV`, `QF_FF`, `QF_NIA`, `QF_LIA`), JSON circuit IR | Field prime `p`, group order `q`, noise-growth bound formulas (for FHE/LWE), degree bounds |
| **Protocol (Stateful Interactive)** | Bounded unrolling (`k` rounds) into symbolic/SMT transition systems, Dolev–Yao + equational theory rules, bad-state reachability assertions | SMT-LIB2, Tier 0 clean-room Rust Horn/MSR engine *(Tamarin/ProVerif used strictly in dev/CI as benchmarks)* | Reachability queries for replay, reflection, cross-round state corruption, missing `verify`, malleability, reduction-branch mismatch |

**Exactness & Certification:**
- For small S-boxes (`n ≤ 8`), `po-solver-gen` computes DDT/LAT/BCT **directly from the canonical IR** and verifies that any precomputed minimized MILP inequality set accepts *exactly* the valid nonzero entries of DDT/LAT (zero missed differentials, zero infeasible phantoms).
- Symmetric trail results emitted by external solvers are **independently replayed** through `ExecutableRep` (empirical differential check on reduced rounds when feasible) and recorded with exact probability product `∏ p_i`, noting independent-round / Markov-cipher assumptions explicitly.
- Protocol counterexample traces emitted by SMT are **re-executed concretely** inside `ExecutableRep` to confirm they represent genuine attacks (eliminating false positives from over-approximations).

### 3.5 Representation (c): E-Graph Rewrite Rules (`RewriteRuleRep`)

Purpose: deterministic, LLM-free game hopping, simulator synthesis, algebraic simplification, and assumption-pattern matching (generalizing CryptoVerif, SSProve framing, and IPDL channel rewriting with Lean certification).

Each rewrite rule is a typed record:

```rust
pub struct RewriteRule {
    pub id: RuleId,                        // e.g. "elgamal.blind_dh_share"
    pub lhs: PatternExpr,                  // e.g. "sample r : Zp; (g^r, pk^r * m)"
    pub rhs: PatternExpr,                  // e.g. "sample u, v : Zp; (g^u, g^v * m)"
    pub side_conditions: Vec<Predicate>,   // e.g. [Independent(r, m), PrimeOrder(G)]
    pub effect: RewriteEffect,             // Exact | PerfectIT | Statistical(Expr) | Computational(AssumptionUse)
    pub direction: RuleDirection,          // Bidir | ForwardOnly | Simplifying
    pub lean_theorem: LeanName,            // e.g. "ProofOven.Std.ElGamal.ddh_hop"
}
```

**Rewrite Effect Classes:**
1. **`Exact` (`=`, cost `0`):** Pure algebraic/bitwise identities (field laws, `XOR` involution, dead-code elimination, group associativity).
2. **`PerfectIT` (`≡₀`, cost `0`):** Information-theoretic equivalences valid against unbounded adversaries (`runtime = ⊤`), e.g., OTP masking `m ⊕ k ≡₀ k`, Shamir `t`-of-`n` share independence, independent sampling commutation, lazy ↔ eager `ROM` sampling.
3. **`Statistical` (`≈_ε`, cost `ε(q, n)`):** Bad-event / Difference Lemma transitions (e.g., collision bound `q(q-1)/(2|S|)`, birthday bound, abort-on-bad-randomness, O2H reprogramming term in `QROM`, statistical flooding/smudging in LWE/FHE).
4. **`Computational` (`≈_{Adv}`, cost `c · Adv_A(t', q')`):** Pattern-matches a reduction context against a declared `Assumption` (e.g., `PRF → URF`, `DDH`, `LWE`, `CRHF` collision-free step, `IND-CPA` hybrid step, `KZG` binding). Records exact wrapper overhead `(Δt, Δq)`.

**Anti-Bug Rule:** Every `RewriteRule` used in a proof emits an explicit **Rewrite Certificate** node `(rule_id, pre_eclass, post_eclass, subst, side_cond_witness, delta_bound)`. The E-graph engine **cannot** silently drop a cost term or apply a heuristic factor like `1/4`—if the reduction context does not match the exact `lean_theorem` premises (e.g., aborting on wrong guess vs. continuing), the rewrite fails to fire.

### 3.6 Representation (d): Lean 4 Formal Security Interface & Lemmas (`LeanInterfaceRep`)

Purpose: the tiny trusted referee. No proof claim is accepted until Lean 4 + Mathlib typechecks the emitted certificate.

Each primitive supplies a Lean 4 module under `ProofOven.Std.<Family>.<Name>`:

- **Functional Spec:** Pure Lean 4 definition (matching `ComponentIR` and, for `Certified` primitives, linked to `exec.reference` via Aeneas or verified translation).
- **Reactive Package Encoding:** Built on VCVio-inspired free-monad `OracleComp` + SSProve-inspired stateful `Package`:
  - `Package (S : Type) (I_in I_out : Interface)`
  - Sequential (`∘`) and parallel (`‖` with disjoint state) composition
  - Cost/query grading monad tracking `(time, oracle_queries)` alongside probability mass (`PMF` / `SPMF` / `ENNReal` measures from Mathlib)
- **Security Property Typeclasses:**
  - `Correctness`, `Completeness`
  - `Soundness`, `SpecialSoundness`, `KnowledgeSoundness` (requires explicit `Extractor` witness!)
  - `HVZK`, `ZK` (requires explicit `Simulator`!)
  - `IND_CPA`, `IND_CCA2`, `OW_CPA`, `EUF_CMA`, `sUF_CMA`, `PRG_Sec`, `PRF_Sec`, `PRP_Sec`, `CRHF_Sec`, `Hiding`, `Binding`, `SimulationSec (F Π ThreatModel)`
- **Certified Rewrite Lemmas:** For every rule in `rewrites`, a Lean theorem proving the exact coupling/pRHL/TVD/reduction bound—verified once in CI and reused across all downstream proofs.
- **Concrete Bound Algebra:** Uses non-negative extended reals (`ℝ≥0∞`) or rationals with verified `triangle_ineq`, `hybrid_lifting`, `difference_lemma`, `forking_lemma`, and `o2h_semiclassical` combinators.

```lean
-- Illustrative Lean 4 interface emitted/supplied for a primitive bundle
structure SigmaProtocol (Stmt Wit Comm Chal Resp : Type) where
  commit  : Stmt → Wit → OracleComp RO (Comm × State)
  respond : State → Chal → Resp
  verify  : Stmt → Comm → Chal → Resp → Bool

class KnowledgeSound (P : SigmaProtocol S W C Ch R) (Rel : S → W → Prop) where
  k       : ℕ                                -- required accepting transcripts
  extract : S → Vector (C × Ch × R) k → Option W
  sound_err : ℕ → ℝ≥0                        -- e.g. (k - 1) / |Ch|
  extract_spec : ∀ x transcripts,
    distinct_challenges transcripts →
    all_accept P.verify x transcripts →
    ∃ w, extract x transcripts = some w ∧ Rel x w
```

---

## 4. First-Class Typed Hardness Assumptions

In ProofOven, hardness assumptions are **not** prose comments or bare Lean axioms—they are **first-class typed objects** stored in `std.assump.*` (and extensible by users/packages).

### 4.1 Anatomy of an `AssumptionDecl`

```oven
assumption DDH<secparam λ, G: PrimeOrderGroup<λ>> {
    family:       GroupBased
    class:        Decisional
    model:        Classical                 // Classical | Quantum | PostQuantum
    idealized:    StandardModel             // StandardModel | ROM | QROM | AGM | GGM
    falsifiable:  EfficientlyFalsifiable    // Naor 2003 taxonomy
    status:       Standard                  // Standard | Conservative | Modern | Evolving | Heuristic | Deprecated | Broken
    quantum_status: Broken(by: "Shor 1994", complexity: "O(λ³)")

    experiment Real(A, t, q) {
        sample a, b : G.Scalar
        return A(G.gen, G.pow(a), G.pow(b), G.pow(a * b))
    }
    experiment Ideal(A, t, q) {
        sample a, b, c : G.Scalar
        return A(G.gen, G.pow(a), G.pow(b), G.pow(c))
    }

    advantage Adv(t: Time, q: QueryVec<>) -> BoundExpr {
        // |Pr[Real(A) = 1] - Pr[Ideal(A) = 1]|
        default_profile: generic_group_bound(t, G.order)  // Θ(t² / |G|)
    }

    implies: [CDH[G] (tight: true, t_delta: 0), DLOG[G] (tight: false)]
    textbook: { katz_lindell: "Def. 9.64", boneh_shoup: "Def. 10.6" }
}
```

#### Core Schema Fields (`po-assump`)

| Field | Type / Enum | Purpose |
| :--- | :--- | :--- |
| **`id` & `params`** | `AssumptionId`, typed `param` list | Uniquely identifies assumption + structural parameterization (e.g., `LWE(n, q, χ)`, `MLWE(n, k, q, η)`, `q-SDH(G, q_deg)`) |
| **`family`** | `Symmetric`, `Hash`, `Group`, `Pairing`, `HiddenOrder`, `Lattice`, `Code`, `Isogeny`, `LPN`, `Circuit`, `Obfuscation`, `Oracle`, `GenericModel` | Drives grouping, diversity checks (e.g., "avoid single-family dependency"), and estimator dispatch |
| **`class`** | `Search`, `Decisional`, `Interactive`, `Knowledge`, `q-Type`, `Subexponential` | Flags non-static/interactive/q-type assumptions for strict policy checks |
| **`model` & `idealized`** | `Classical \| Quantum \| PostQuantum`; `StandardModel \| ROM \| QROM \| AGM \| GGM` (bitflags) | Tracks exact computational & idealized-oracle model; propagated transitively |
| **`falsifiable`** | `EfficientlyFalsifiable \| Falsifiable \| NonFalsifiable \| KnowledgeAssumption` | Implements Naor (2003) taxonomy so reviewers can enforce `--only-falsifiable` |
| **`time` (`t`) & `queries` (`q`)** | `TimeExpr`, `QueryVec<OracleTag → Nat>` | Explicit concrete resource parameters (supports per-oracle budgets like `(q_enc, q_dec, q_ro, q_sign, q_corrupt)`) |
| **`Adv(t, q)`** | Symbolic `BoundExpr` + Lean `ℝ≥0` term | Exact advantage expression; carries optional **asymptotic** profile (`negl(λ)`, `2^{-λ^ε}`) and **concrete** security-estimator profile (e.g., BKZ core-SVP, NFS, Pollard-ρ, Grover) |
| **`status` & `quantum_status`** | `Standard \| Conservative \| Modern \| Evolving \| Heuristic \| Deprecated \| Broken(ref)` | Triggers compiler warnings/errors on broken (e.g., `SIKE`, `Rainbow`, `MD5`, `SHA-1` collisions) or quantum-broken assumptions under PQ targets |
| **`implies` / `implied_by`** | Directed typed edge list with `(tight, loss_factor, t_overhead, q_map, required_model)` | Forms the **Assumption Reduction Graph** for auto-weakening, equivalence checks, and minimal-assumption reporting |

### 4.2 How `uses assumption DDH, LWE` Wires Through the Entire Pipeline

Declaring `uses assumption DDH[G], LWE[n, q, χ]` on a protocol, lemma, or proof is **not** passive metadata. It triggers four deterministic compiler passes:

```text
  protocol P ... uses assumption DDH[G], LWE[n, q, χ] { ... }
                            │
        ┌───────────────────┼───────────────────┬────────────────────┐
        ▼                   ▼                   ▼                    ▼
  1. Static Policy    2. Reduction       3. Complexity &      4. Lean 4 Theorem
     & Cone Check        Synthesis          Parameter Calc       Generation
  ──────────────────  ─────────────────  ───────────────────  ──────────────────
  • Closed assumption • E-graph collects • Accumulates:       • Emits explicit
    cone: no hidden     every Comp-hop     t_i = t + Δt_i       hypotheses:
    assumptions/ROM     matched to an      q_i = f_i(q)         ∀ A (t, q),
    /AGM allowed        assumption in      ε = Σ c_i Adv_i      Adv_P(A) ≤
  • Checks quantum &    the declared set   + Σ stat_j           c₁ Adv_DDH(...)
    falsifiability    • Rejects unused   • Evaluates λ_eff      + c₂ Adv_LWE(...)
    policies            or unmatched       via estimator        + stat_terms
  • Warns on Broken/    assumptions        hooks & prints     • Zero hidden
    Evolving status   • Computes exact     Security Budget      axioms in Lean!
                        loss factors       breakdown
```

#### Step 1: Assumption-Cone Checking (Zero Hidden Assumptions)
- Every component carries its **declared assumption set** `A_decl`.
- The compiler computes the **required transitive set** `A_req = ⋃_{child} A_req(child) ∪ A_hops`.
- Rules:
  - `A_req ⊈ A_decl` → **Compile Error** (`undeclared_assumption`), preventing proofs that silently sneak in `ROM`, `AGM`, `KnowledgeSoundness`, or an extra hardness assumption.
  - `A_decl \ A_req ≠ ∅` → **Warning** (`unused_assumption`), helping researchers tighten theorems to minimal assumptions.
  - **Idealized-Model Escalation:** If any step uses `ROM`, `QROM`, `AGM`, or `GGM`, the theorem header *must* surface that model flag (e.g., `in ROM + AGM`), never masquerading as `StandardModel`.
  - **Quantum Policy Gate:** Under `#[require(post_quantum)]`, any transitive edge to a `quantum_status = Broken` or `SubexpBroken` assumption fails unless an explicit hybrid/fallback combiner (e.g., `KEM-Combiner(ECDH, ML-KEM)`) proves security as long as *at least one* branch holds (`AND` vs. `OR` assumption logic!).

#### Step 2: Reduction Synthesis & Game-Hop Accounting
ProofOven supports **Boolean assumption combinators** in `uses assumption`:
- **Conjunction (`A, B`):** Security requires *both* `A` and `B`; final bound sums their advantages `c₁ · Adv_A(t₁, q₁) + c₂ · Adv_B(t₂, q₂)`.
- **Disjunction (`A ∨ B`):** Used for dual/hybrid combiners (e.g., `X25519 + ML-KEM-768`, dual-mode commitments, `CRS`-or-`ROM`); final bound is `min(Adv_A, Adv_B)` (or product bound depending on combiner theorem).
- **Parameterized Families (`∃ p, ...`):** Supports sub-exponential or `q`-dependent instantiations (e.g., `SubexpLWE(ε)`, `q-SDH(d)` where `d` is bound dynamically to circuit degree `|C|`).

During E-graph / proof checking, each `Computational` hop supplies:
1. A reduction wrapper `R` around adversary `A` (verified to call `A` faithfully—catching protocol-to-experiment mismatches like missing `zkpVfy`).
2. Measured/derived runtime overhead `t_R = t_A + Σ cost(oracle_sim)`.
3. Derived oracle-query map `q_R = map_queries(q_A)` (e.g., `δ` hybrid steps multiply advantage by `δ` while keeping single-challenge query count bounded, OR for multi-instance reductions scale `q_R = δ · q_A`).
4. Explicit tightness factor `c` (e.g., Forking Lemma gives `ε' ≥ ε(ε/q - 1/|Ch|)` and doubles runtime `t' ≈ 2t + O(1)`, NOT `c = 1`!).

#### Step 3: Concrete Complexity & Security Budget Calculator
For every proved theorem, `oven estimate <Target> --target-bits 128 --t 2^80 --q-ro 2^64` evaluates the symbolic `BoundExpr` AST and emits a structured breakdown:

```text
Security Budget: MyThresholdPsiCa (λ = 128, δ = 2^16 rounds, t = 2^80, q_ro = 2^64)
Model: Classical + ROM
──────────────────────────────────────────────────────────────────────────────────
Term                       Origin                     Formula                          Value (log₂)
──────────────────────────────────────────────────────────────────────────────────
DDH[G] (P-256)             ElGamal re-enc hybrid      δ · Adv_DDH(t + 4δ·t_exp)        2^-112.0
DLOG[G] (P-256)            Σ-Bullets extract (fork)   √(q_ro · Adv_DLOG(2t + ...))     2^-56.0  ⚠ BOTTLENECK
RO collision               Domain "psi_ca/w"          q_ro² / 2^256                    2^-128.0
Statistical blinding       HVZK transcript            0 (PerfectIT)                    0
──────────────────────────────────────────────────────────────────────────────────
Effective security: ~56.0 bits (tightness loss from non-tight Forking Lemma + δ).
Recommendation: Upgrade curve/order or use tighter straight-line extractable ZKP.
```

> **Estimator Hooks:** Concrete values for `Adv_X(t, q)` plug in transparent, citable estimator profiles (e.g., Pollard-ρ `t²/|G|` for `DLOG`/`DDH`, BKZ core-SVP / lattice-estimator JSON hook for `LWE`/`MLWE`, GNFS for `Factoring`/`RSA`, Grover `q_ro/√2^n` for `OWF`/`PRG`, birthday `q²/2^n` for `CRHF`). Estimators are **strictly advisory** for concrete parameter sizing—Lean 4 certifies the **symbolic reduction inequality** itself without trusting heuristic attack estimates.

#### Step 4: Lean 4 Theorem Signature Generation
The Rust compiler lowers `uses assumption` directly into Lean 4 theorem arguments—never global `axiom` declarations:

```lean
-- Generated theorem skeleton checked by Lean 4 kernel:
theorem my_threshold_psi_ca_secure
    (G : PrimeOrderGroup λ) (δ : ℕ) (t : Time) (q : QueryVec)
    -- Every declared assumption is an explicit theorem hypothesis:
    (h_ddh  : ∀ (B : Adv), B.time ≤ t + 4 * δ * G.expCost → Adv_DDH G B ≤ ε_ddh)
    (h_dlog : ∀ (B : Adv), B.time ≤ 2 * t + forkCost δ → Adv_DLOG G B ≤ ε_dlog)
    : ∃ Sim : Simulator,
        IsSimBound (Real MyThresholdPsiCa) (Ideal F_PSI_CA Sim)
                   (δ * ε_ddh + Real.sqrt (q.ro * ε_dlog) + (q.ro : ℝ)^2 / 2^256) := by
  ... -- certified replay of E-graph & manual proof steps
```

This guarantees **soundness by construction**: inspecting the Lean proof's `#print axioms` shows only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)—zero hidden cryptographic axioms!

---

## 5. Modularity, Versioning & Package Registry

To grow into a living ecosystem where cryptographers publish new ciphers, PQ schemes, ZKP gadgets, FHE layers, and assumption reductions, ProofOven adopts a Cargo/Mathlib-hybrid package architecture.

### 5.1 Package Structure & Manifest (`ProofOven.kitchen`)

```toml
[package]
name = "std-pk-elgamal"
version = "1.2.0"
edition = "2026"
license = "Apache-2.0 OR MIT"
authors = ["ProofOven Core Contributors"]
maturity = "Certified"
repository = "https://github.com/proofoven/std"

[security]
models = ["Classical", "StandardModel"]
falsifiable_only = true
assumptions = [
  "std-assump-group:DDH@1.0",
  "std-assump-group:DLOG@1.0",
]

[representations]
exec = { path = "rust/", profile = ["reference", "fast"], kat = "vectors/kat.json" }
solver = { path = "solver/", formats = ["smt2"] }
rewrites = { path = "rewrites/elgamal.rules" }
lean = { path = "lean/", root = "ProofOven.Std.PK.ElGamal" }

[dependencies]
std-assump-group = "^1.0.0"
std-algebra-group = "^1.1.0"
```

Every workspace pins exact dependencies and **content-addressed specification digests** (`spec_digest`, Lean toolchain version, Mathlib commit, Rust crate hash, KAT digest) in `proofoven.lock` for bit-for-bit reproducible proof checking.

### 5.2 Security-Aware Semantic Versioning (`SecSemVer`)

Standard SemVer is extended with **security-semantics rules** enforced automatically by `oven pantry publish --check-semver`:

| Bump | Allowed Changes | Example |
| :--- | :--- | :--- |
| **`MAJOR`** (`X.0.0`) | Changes wire format / functional spec; **weakens** a security property; **adds** a new hardness assumption or idealized model (`ROM`, `AGM`); **loosens/increases** a concrete advantage bound; removes a trait (e.g., `KnowledgeSoundness`) | Switching `P-256` to a new curve; adding `ROM` dependency; loosening bound from `ε` to `4ε` |
| **`MINOR`** (`0.Y.0`) | Adds new primitives/variants/solver encodings/rewrite rules; **tightens** a concrete advantage bound; **removes** an assumption dependency; raises `maturity` tier (e.g., `Audited → Certified`) | Tightening Forking Lemma bound; adding `MILP` DDT encoding; upgrading `ML-KEM` Lean proof |
| **`PATCH`** (`0.0.Z`) | Internal `fast` Rust optimization (KAT + equivalence verified); cleaner Lean proof script (identical theorem type); documentation & comments | SIMD NTT speedup; shorter Lean tactic script |

Breaking an assumption (e.g., a cryptanalytic break paper published against `SIKE` or `evasive LWE` candidate parameters) does **not** require mutating historical versions—instead, the registry publishes a signed **Security Advisory** (`advisory/*.toml`).

### 5.3 Federated Registry & Transparency Architecture

1. **Core Stdlib Monorepo (`proofoven-std`):** Curated canonical primitives covering [`catalog.md`](catalog.md), built in modular sub-packages so users only pull the families they need (e.g., `std-sym`, `std-pk`, `std-pq`, `std-zk`, `std-mpc`, `std-fhe`, `std-quantum`, `std-advanced`, `std-assump-*`).
2. **Community & Research Registry:** Git-backed index + content-addressed tarball mirror (inspired by Rust `crates.io` + Lean `Reservoir`), verified via **append-only signed transparency log** so maliciously swapped KATs, solver tables, or weakened Lean definitions cannot slip in silently.
3. **Offline & Air-Gapped Support:** Full vendoring (`oven pantry vendor`) and local filesystem registries for high-assurance government/enterprise audit environments.
4. **Security Advisories & Break Propagation:**
   - Advisories carry `affected_id`, `affected_range`, `severity` (`TotalBreak`, `ParameterDegradation`, `QuantumBreak`, `ImplementationBug`, `ProofBug`), `paper_doi`/`eprint_id`, and `replacement`.
   - Running `oven pantry audit` across any project immediately highlights every theorem, protocol, and subcomponent whose **transitive assumption cone** intersects an active advisory.

### 5.4 Researcher Publishing Workflow

```text
1. oven init my-scheme --template primitive
2. Author .oven spec + fill L0/L1 slots + declare `uses assumption`
3. Add (a) exec/reference + KATs, (b) solver encodings, (c) rewrites, (d) Lean 4 proof
4. oven bake --level L3 && oven test --tier pr:
     ├── Typecheck + Adequacy check + Assumption-cone lint
     ├── Exec KATs + differential fuzz (reference vs. fast)
     ├── Solver consistency check (DDT/LAT/SMT vs. exec)
     ├── E-graph rewrite soundness cross-check
     └── Lean 4 zero-sorry + `#print axioms` audit
5. oven pantry publish (signs manifest + spec_digest + uploads to registry)
```

---

## 6. Staged Implementation Plan & Acceptance Criteria

Aligned with the master execution timeline in [`../ROADMAP.md`](../ROADMAP.md) (Phases 0–5):

| Phase | Target `ROADMAP.md` Phase | Concrete Deliverables | Acceptance Criteria |
| :--- | :--- | :--- | :--- |
| **M2.1: Contract & Assumption Core** | Phase 0 (Months 1–2) | `proofoven-ir` component ports, `po-assump` schema + reduction graph, stdlib manifest parser, `std.text.Alpha26` / `Utf8` / `Hex` codecs, initial Lean 4 `StatePkg`/`Assumption` defs | Compiles `PRF`, `ElGamal`, `DDH`, `DLOG`, `OTP`, `Shamir`, and from-scratch Caesar/Vigenère with assumption-cone checking & Lean theorem generation |
| **M2.2: MVP Benchmark Primitives** | Phases 1–2 (Months 3–9, V1.0) | Full `Certified` 4-rep bundles for V1.0 benchmarks: `PRF`/`IND-CPA`, `ElGamal`/`DDH`, `Schnorr`/`Fiat–Shamir`/`ROM`, `Threshold Exp-ElGamal` + `Σ-Bullets` (`PSI-CA` / `PSI-SUM`), `OTP`/`Shamir` | All V1.0 proofs `✓ BAKED` in Lean 4 with zero extra axioms; reactive `PSI-CA` `KnowledgeSoundness` & dropped-term checks trigger as designed |
| **M2.3: Symmetric & Solver Expansion** | Phase 3a–3b (Months 10–14, V1.3–V1.5) | `po-solver-gen` for DDT/LAT/BCT → MILP/SAT/CP; `AES`, `DES`, `ChaCha20`, `SPECK`, `SHA-2/3`, `Ascon`, `Poseidon2`, `Poly1305`, `AEAD`, `ML-KEM`/`ML-DSA`/`SLH-DSA`, `LWE`/`MLWE`/`SIS`/`RSA` | Reduced-round `DES`/`ChaCha20`/`SPECK` differential trails reproduced & verified; AES-4r LRAT bound certified; Tier 0 pure-Rust `proofoven-estimators` PQC budgets green |
| **M2.4: QROM, ZKP & MPC/FHE** | Phase 4 (Months 15–19, V2.0) | `QROM` Layer-1 Unruh & semi-classical `O2H`, `Groth16`/`PLONK`/`STARK`, `BGW`/`GMW`/`SPDZ`/`PSI`, `BFV`/`CKKS`/`TFHE` (`VerifiedSpec` → `Audited`) | Concrete parameter calculator produces accurate BKZ/Grover/O2H budgets; `post_quantum` lint rejects classical-only protocols |
| **M2.5: Registry & Advanced Frontiers** | Phase 5 (Months 20–30+, V3.0+) | Federated registry + `SecSemVer` checker + advisory engine + `oven pantry audit`; `VerifiedSpec` interfaces for `iO`/`FE`/`ABE`/`VDF`/`TLP`/`WE`/`Nova` + JLS21 assumption graph; **Post-Quantum Lattice/SIS TLP** (`PQTLP`: Lai–Malavolta / Shweta et al., circular small-secret `LWE` / `SIS`-sequential function); **Mahadev `TCF` / `QPIP₀` `CVQC`** (`(V1, P, Vout)` 2-round privately verifiable interface in `QROM`) | Third-party researcher can publish a custom primitive via `oven pantry publish`, pass CI gates, and receive automated advisory alerts when a mocked assumption is broken; `PQTLP` & `CVQC` interfaces support black-box composition proofs in `QROM + CRS` |

---

## 7. Open Design Questions

1. **Lean 4 Base Alignment (`VCVio` vs. custom thin core):** Resolved in [Module 04](../04-security-prover-and-complexity/plan.md) — minimal custom `ProofOven.Kernel` reactive core + bidirectional `ProofOven.Interop.VCVio` adapter.
2. **Rust Verification Coverage:** Dual strategy — **Tier 0** `oven cook --to rust --certify` (direct Rust + Lean 4 translation validation for ProofOven-generated code) covers core L0/L2 primitives; **Tier 2** `@pack/verify-rust` (`Charon`+`Aeneas`, `--verify-aeneas`) audits external/hand-written Rust crates in Phase 5.
3. **Concrete Estimator Source of Truth:** Resolved in Modules 04/06 — Tier 0 pure-Rust **`proofoven-estimators`** (Phase 3a) replaces default Python/Sage IPC for `lattice-estimator` and `CryptographicEstimators`.
4. **Visual Circuit Builder Format:** Resolved in Module 07 — layout coordinates live in a sidecar `.oven.layout.json` file so textual diffs of `.oven` specs remain clean for Git/paper-audit workflows.
5. **Solver Certificate Verification:** Resolved in Modules 05 & 08 — `HiGHS` MILP discovers the tight active S-box bound $B$, and `CaDiCaL` SAT certifies `< B` UNSAT via an integer LRAT proof checked in Lean 4 (`Std.Tactic.BVDecide.LRAT`, theorem `MinTrailActiveSBoxes ≥ B`).
