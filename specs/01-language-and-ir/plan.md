# ProofOven — Module 1: Language Design & Unified Typed IR Specification

**Status:** Architectural Specification (v1.0)  
**Target Stack:** Rust Compiler / Simulation / Cryptanalysis Engine + Lean 4 Certifying Core  
**File Extension:** `.oven`  
**Companion Sub-Plans:** [`grammar-and-proof-dsl.md`](grammar-and-proof-dsl.md) *(Complete Unambiguous EBNF, Operator Precedence, L0–L3 Proof/Scenario/Hint DSL & Diagnostic Code Registry)* · [`textbook-and-research-coverage.md`](textbook-and-research-coverage.md)

---

## 1. Design Philosophy & Architectural Goals

**ProofOven** is a unified cryptographic engineering, simulation, cryptanalysis, and mechanized verification platform. Today, a cryptographer designing and analyzing a new scheme must fragment their specification across incompatible ecosystems: Cryptol/Jasmin for bit-level symmetric rounds, EasyCrypt/CryptHOL/SSProve for game-based reductions, EasyUC/ILC/Squirrel for reactive multi-party protocols, EasyPQC/qRHL for post-quantum and quantum protocols, and bespoke Python/C++/Sage scripts for concrete simulation and cryptanalysis.

Module 1 defines the **ProofOven Surface Language (`.oven`)** and its **Stratified 3-Layer Unified Typed Intermediate Representation (IR)**. Together, they provide a single source of truth from which all downstream engines—Rust native execution, SAT/MILP/SMT cryptanalysis, lattice/quantum simulation, interactive game-hopping, UC simulation checking, and Lean 4 kernel certification—consume exact semantics.

### Core Design Pillars

1. **Abstract, Keyboard-First, Turing-Complete Math Syntax**: `.oven` reads like clean IACR textbook / `cryptocode` notation fused with Cryptol's bitvector ergonomics—no low-level Rust boilerplate (indentation-based blocks with optional `{}`, `let`/`mut`/`lin`/`;` optional, effects & costs inferred, dot notation, inline `L -> S:` arrows, comprehensions, **manual `round 1:` and loop-driven `round r in 1..=delta:`** multi-round execution, and full **Turing completeness** via unrestricted `while`/`loop`/general recursion lowered soundly to Lean 4 via `SPMF` fuel-limits). **Plain keyboard ASCII is the canonical on-disk syntax** (`xor`, `<-$`, `->`, `<<<`, `>>>`, `inter`, `in`, `lambda`, `delta`, `Z_p`, `F_q`), while `oven lsp` can visually render them as `⊕`, `←$`, `→`, `λ`, `δ` in the editor without changing the file on disk, and `oven latex` always emits textbook LaTeX. See [`grammar-and-proof-dsl.md`](grammar-and-proof-dsl.md) for the complete v2 EBNF.
2. **Decidable Dependent-Lite Type System**: Length-indexed bitvectors (`Bits<n>`), dimension-indexed matrices/lattices (`Matrix<R, m, n>`), modulus-parameterized rings (`PolyRing<Zq<q>, X^n + 1>`), and symbolic security parameter expressions (`secparam λ`) are type-checked automatically in Rust via a Presburger/NIA arithmetic constraint solver, emitting explicit proof obligations to Lean 4 when non-linear algebraic identities are required.
3. **Graded Algebraic Effect, Linearity, and Cost System**: Every expression carries a static **effect row** (probabilistic sampling, stateful oracles, ROM/QROM, quantum CPTP operations, reactive network I/O, explicit aborts, side-channel leakage) and a **resource cost grade** (time, sequential depth vs. parallel width, oracle query counts, communication bits, qubit count, gate depth). Quantum registers obey a strict **linear/affine ownership discipline** enforcing no-cloning at compile time.
4. **Stratified 3-Layer Unified Typed IR**:
   - **Layer 1 (`BitWordIR`)**: Bit-accurate SSA/DAG IR for bitvectors, S-boxes, ARX, $\mathbb{F}_{2^n}$, permutations, and constant-time/masking annotations.
   - **Layer 2 (`AlgLatQIR`)**: Structured algebraic, lattice, and quantum SSA IR for fields, polynomial rings, groups, pairings, elliptic curves, modules/lattices, discrete noise distributions, and quantum circuits/superposition oracles.
   - **Layer 3 (`ProtoIR`)**: Reactive protocol, ideal functionality, and game-based security IR for interactive Turing machines (ITMs), multi-party sessions, subcomponent composition, corruption models, adversaries, environments, and simulators.
5. **Open-World Extensibility**: No cryptographic scheme, hardness assumption, algebraic structure, or oracle model is privileged inside the compiler core. Standard libraries (`std::sym`, `std::alg`, `std::pqc`, `std::zk`, `std::mpc`, `std::quantum`, `std::ppml`) are written in `.oven` itself; researchers can declare new algebras, assumptions, oracle models, and proof schemes directly in user code.
6. **Small TCB via Rust-to-Lean 4 Certification**: Rust owns parsing, elaboration, type/effect/linearity checking, optimization, simulation, cryptanalysis lowering, and proof search. Every certified theorem lowers deterministically from the Typed IR into a minimal Lean 4 kernel artifact whose soundness rests solely on Lean 4's type checker and a compact, auditable axiomatization of the core probability/quantum/ITM semantics.

```mermaid
flowchart TD
    SRC["ProofOven Source (.oven)"] --> PARSE["Rust Lexer & Parser (CST -> AST)"]
    PARSE --> ELAB["Type, Effect, Linearity & Cost Elaborator"]
    ELAB --> HIR["Typed HIR + Arithmetic Obligations"]
    HIR --> L3["Layer 3: ProtoIR (Games, ITMs, Ideal Functionalities F, Corruption)"]
    L3 --> L2["Layer 2: AlgLatQIR (Fields, Rings, Curves, Lattices, Quantum)"]
    L2 --> L1["Layer 1: BitWordIR (BitVecs, S-Boxes, ARX, GF(2^n))"]

    L1 --> B_SIM["Rust Native / SIMD Simulator"]
    L1 --> B_CA["Cryptanalysis Engine (SAT / MILP / SMT / DDT / LAT)"]
    L2 --> B_ALG["Algebraic / NTT / Lattice / Quantum Tensor Sim"]
    L3 --> B_PROTO["Multi-Party Event Sim & Game-Hopping Engine"]
    L1 & L2 & L3 --> B_LEAN["Lean 4 Certifying Core Emitter (Small TCB)"]
```

---

## 2. Surface Language Specification (`.oven`)

### 2.1 Lexical Structure & ASCII/Unicode Equivalence

ProofOven supports dual math/ASCII notation so files can be authored in any IDE while rendering cleanly in notebooks and papers:

| Concept | Canonical ASCII | Unicode Alias | Semantics |
| :--- | :--- | :--- | :--- |
| Uniform / Distribution Sample | `x <-$ D` | `x ←$ D` | Probabilistic draw from `Dist<T>` |
| Bitvector Concatenation | `a \|\| b` | `a ‖ b` | Concatenates `Bits<m>` and `Bits<n>` into `Bits<m+n>` |
| Bitwise XOR / Direct Sum | `a xor b` / `a ^^ b` | `a ⊕ b` | XOR on `Bits<n>` / `Word<w>` *(note: `^` is strictly exponentiation `g^a`, `2^λ`, `X^n` — see [`grammar-and-proof-dsl.md`](grammar-and-proof-dsl.md#23-resolving-the-classic-crypto--ambiguity-precedence-table))* |
| Rotate Left / Right | `x <<< k`, `x >>> k` | `x ⋘ k`, `x ⋙ k` | Cyclic bit rotation |
| Tensor Product | `a tensor b` | `a ⊗ b` | Quantum state/unitary or vector tensor product |
| Adjoint / Dagger | `adjoint(U)` | `U†` | Conjugate transpose of a unitary |
| Universal / Existential | `forall`, `exists` | `∀`, `∃` | Logical quantifiers in specs & theorems |
| Security Parameter | `secparam lambda` | `secparam λ` | Asymptotic/concrete security parameter |
| Bottom / Abort | `abort` / `bot` | `⊥` | Explicit failure value in `Abort` effect |
| Negligible Function | `negl(lambda)` | `negl(λ)` | Standard negligible bound in $\lambda$ |

### 2.2 Top-Level Declarations

A `.oven` module is a parameterized compilation unit that may contain:

- `secparam λ;` — Declares the ambient security parameter (supports both symbolic asymptotic reasoning and concrete instantiation, e.g., `λ = 128`).
- `algebra Name<Params> : SuperTrait { ... }` — User-defined algebraic structures (fields, rings, groups, pairings, curves, modules, isogeny graphs, linear codes).
- `table Name : SBox<in, out> = [ ... ];` — First-class lookup tables / S-boxes / MDS matrices with automatic cryptanalytic metadata extraction.
- `fn name<Generics>(args) -> Ret ! Effects @ Cost { ... }` — Pure, probabilistic, stateful, algebraic, or quantum computations.
- `oracle Name<Params> : Mode { ... }` — Stateful classical, ROM, QROM, or ideal-cipher oracles.
- `oracle_model Name { ... }` — Custom idealized model semantics (ROM, ProgROM, QROM, AGM, GGM, ICM, RPM).
- `assumption Name<Params> { game ...; bound ...; }` — Falsifiable, interactive, or non-falsifiable cryptographic hardness assumptions.
- `scheme TraitName<Params> { ... }` and `impl TraitName for MyScheme { ... }` — Abstract cryptographic interfaces (PKE, KEM, SIG, AEAD, SNARK, FHE, MPC, VDF, iO) and concrete realizations.
- `functionality F_Name<Params> { ... }` — Ideal UC / reactive functionalities with explicit party I/O ports and leakage interfaces.
- `protocol P_Name<Params> realizes F_Name { ... }` — Multi-party interactive/reactive protocols with explicit party state machines, subcomponent instantiation (`uses`), rounds/message handlers, and channels.
- `game G_Name<Params>(adv: Adversary) -> Bool { ... }` — Indistinguishability, unforgeability, knowledge-soundness, or simulation security experiments.
- `theorem Name { ... } proof { ... }` — Formal claims (indistinguishability, UC realization, differential/linear bounds, soundness/ZK) and structured proof scripts lowered to Lean 4.

### 2.3 Core Grammar (EBNF Sketch)

```ebnf
Module      ::= 'module' Ident GenericParams? '{' Decl* '}'
Decl        ::= SecParamDecl | ImportDecl | TypeDecl | AlgebraDecl | TableDecl
              | FnDecl | OracleDecl | OracleModelDecl | AssumptionDecl
              | SchemeDecl | ImplDecl | FunctionalityDecl | ProtocolDecl
              | GameDecl | TheoremDecl

GenericParams ::= '<' GenericParam (',' GenericParam)* '>'
GenericParam  ::= Ident ':' Kind ('=' TypeOrNat)? | 'secparam' Ident

FnDecl      ::= Attr* 'fn' Ident GenericParams? '(' ParamList? ')'
                ('->' Type)? ('!' EffectRow)? ('@' CostExpr)? Block

EffectRow   ::= Effect (',' Effect)* ('|' Ident)?
Effect      ::= 'Pure' | 'Prob' | 'Quantum' | 'Abort'
              | 'State' '<' Type '>'
              | 'Oracle' '<' Ident (',' OracleMode)? '>'
              | 'Net' '<' ChannelList '>'
              | 'Leak' '<' Type '>'
              | 'DP' '<' Expr ',' Expr '>'

Stmt        ::= 'let' ('mut' | 'lin')? Pattern (':' Type)? '=' Expr ';'
              | Pattern '<-$' Expr ';'                       (* probabilistic sample *)
              | Pattern '<-' 'measure' Expr ('in' Basis)? ';' (* quantum measurement *)
              | 'apply' UnitaryExpr 'to' QExpr ';'           (* linear unitary update *)
              | 'ctrl' '(' QExpr ')' Block                   (* quantum-controlled block *)
              | 'send' ChannelExpr ',' Expr ';'              (* protocol message send *)
              | Pattern '<-' 'recv' ChannelExpr ';'          (* protocol message recv *)
              | 'for' Ident 'in' RangeExpr Block
              | 'if' Expr Block ('else' Block)?
              | 'match' Expr '{' MatchArm* '}'
              | 'assert' Expr ('else' 'abort')? ';'
              | Expr ';'?
```

---

## 3. Type, Kind, Linearity, and Graded Effect System

### 3.1 Kind System & Symbolic Naturals

ProofOven avoids full undecidable dependent type theory in the surface elaborator by stratifying kinds cleanly:

- `Type` — Classical value types (copiable by default unless marked `affine`/`secret`).
- `QType` — Quantum linear types (`Qubit`, `QReg<n>`, `QPair<A, B>`). Never implicitly copied; cloning is a compile-time type error.
- `Nat` — Index expressions over compile-time constants, module parameters, and `secparam λ` (`SymNat`: affine expressions, powers of 2, `log2`, `ceil`, polynomial bounds).
- `Alg` — Algebraic structures (fields, rings, groups, curves, pairings, lattices).
- `Eff` — Extensible row-polymorphic effect labels.
- `Role` — Protocol participant identities (`Party`, `Adversary`, `Environment`, `Simulator`, `Functionality`).

### 3.2 Layer 1 Types: Bit-Level, S-Boxes, ARX, and $\mathbb{F}_{2^n}$

Inspired by Cryptol and Jasmin, Layer 1 provides zero-overhead bit-accurate primitives:

- **`Bits<n: Nat>`**: Fixed or symbolically length-indexed bitvectors.
  - Slicing & indexing: `x[i]` (`Bit`), `x[lo..hi]` (`Bits<hi - lo>`), `x[i : k]` (slice of length `k`).
  - Structural reshapes: `split::<m, w>(x: Bits<m * w>) -> Array<Bits<w>, m>`, `join(xs: Array<Bits<w>, m>) -> Bits<m * w>`, `transpose`.
  - Bitwise ops: `&`, `|`, `^`, `~`, `<<<`, `>>>`, `<<`, `>>`, `clmul` (carry-less multiplication), `popcount`, `parity`.
- **`Word<w: Nat>`**: Unsigned modular integers $\mathbb{Z}_{2^w}$ for ARX ciphers (ChaCha20, Blake3, Speck, SHA-256), with explicit modular `+`, `-`, `*`, and zero-cost view casts to/from `Bits<w>`.
- **`GF2<n: Nat, const POLY: Bits<n + 1>>`**: Binary extension field $\mathbb{F}_2[X]/(P(X))$.
  - Compiler statically checks irreducibility of `POLY` (via Rabin's test in Rust + certificate in Lean 4).
  - Supports `+` (XOR), `*` (polynomial mul mod `POLY`), `inv` (extended Euclidean / Itoh-Tsujii), `pow`, and `gf_cast` to `Bits<n>`.
- **`SBox<in_b: Nat, out_b: Nat>`**: First-class lookup tables.
  - Supports direct indexing `S[x]`, inverse derivation `S.inverse()` (verified bijective), and compiler-intrinsic cryptanalysis extraction: Differential Distribution Table (DDT), Linear Approximation Table (LAT), Algebraic Normal Form (ANF), algebraic degree, and Boomerang Connectivity Table (BCT).
- **Side-Channel / Constant-Time Qualifiers**:
  - `secret<T>` vs `public<T>`: information-flow type qualifier preventing secret-dependent branches or secret-dependent memory indexing unless explicitly lowered through constant-time bit-slicing or masking (`Mask<T, d>` for $d$-th order Boolean/arithmetic masking).

### 3.3 Layer 2 Types: Algebraic Structures, Lattices & Quantum Types

#### Algebraic & Lattice Structures

Algebraic structures are first-class `algebra` items with carrier types, distinguished elements, operations, and algebraic laws:

- **Prime & Extension Fields**: `Zq<q>` (prime field $\mathbb{F}_q$ when `prime(q)` holds, or residue ring $\mathbb{Z}_q$ in general), `ExtField<F, d, mod_poly>`.
- **Polynomial & Cyclotomic Rings**: `PolyRing<R, mod_poly>`, e.g.:
  - `Rq = PolyRing<Zq<3329>, X^256 + 1>` (ML-KEM / Kyber)
  - `Rq_dil = PolyRing<Zq<8380417>, X^256 + 1>` (ML-DSA / Dilithium)
  - Supports native `ntt` / `inv_ntt` domain views (`NttView<Rq>`), coefficient norm bounds (`inf_norm(p)`, `l2_norm(p)`), `compress::<d>`, `decompress::<d>`.
- **Cyclic Groups, Elliptic Curves & Pairings**:
  - `CyclicGroup<G, order = p, gen = g>` with multiplicative (`g^a * h^b`) or additive (`[a]G + [b]H`) notation configurable per algebra.
  - `EllipticCurve<F, curve_eq>` (Short Weierstrass, Montgomery, Twisted Edwards) with subgroup cofactor, point compression, and hash-to-curve (`MapToGroup`).
  - `BilinearPairing<G1, G2, GT, e>` supporting Type I (symmetric), Type II, and Type III (asymmetric, e.g., BLS12-381, BN254) pairings with bilinearity and non-degeneracy axioms.
- **Lattices, Modules & Error Distributions**:
  - `Module<R, k>` (rank-$k$ module $R^k$), `Matrix<R, m, n>` with inner product `<a, b>`, matrix-vector multiply `A * s`, transpose `A^T`.
  - `Lattice<dim, basis>` with Gram-Schmidt, shortest vector / Hermite factor metadata, and trapdoor types (`Trapdoor<A>` for GPV/MP12/Falcon).
  - First-class `Dist<T>` samplers: `Uniform<S>`, `CBD<eta>` (centered binomial), `DiscreteGaussian<sigma, center>`, `UniformBounded<beta>`, `Rényi` divergence annotations for noise flooding / smudging.

#### Quantum Linear Type System

To safely model QROM reductions, BB84/QKD, quantum money, and post-quantum adversaries without violating quantum mechanics:

- **Typing Judgment**: $\Gamma ; \Delta \vdash e : \tau \mathbin{!} \varepsilon \mathbin{@} c$, where $\Gamma$ is the unrestricted classical context and $\Delta$ is the **linear quantum context**.
- **Linear Quantum Types (`QType`)**:
  - `Qubit`: single two-level system $\mathcal{H}_2$.
  - `QReg<n: Nat>`: $n$-qubit register $\mathcal{H}_2^{\otimes n}$ with linear splitting `qsplit::<a, b>(r: QReg<a+b>) -> (QReg<a>, QReg<b>)` and joining `qjoin`.
  - `Unitary<n: Nat>`: reversible quantum transformation (either built-in gates `H, X, Y, Z, S, T, CNOT, CZ, Toffoli, Rz(θ), QFT<n>` or user-defined reversible/ancilla-clean circuits verified unitary).
  - `QOracle<In, Out>`: superposition oracle $U_O : |x\rangle|y\rangle \mapsto |x\rangle|y \oplus O(x)\rangle$ (XOR oracle) or phase oracle $|x\rangle \mapsto (-1)^{O(x)}|x\rangle$.
- **Ownership Rules**:
  - **No-Cloning**: A `Qubit` or `QReg<n>` variable in $\Delta$ cannot appear twice in non-mutually-exclusive branches.
  - **Explicit Destruction (Partial Trace)**: Dropping a `Qubit` without `measure` requires explicit `discard(q)` (which introduces the `Quantum` mixed-state CPTP effect, tracing out the subsystem $\mathrm{Tr}_q(\rho)$). Pure unitary circuits (`QuantumPure`) forbid `discard` and `measure`.
  - **Quantum Control (`ctrl`)**: `ctrl(c) { apply U to t; }` enforces disjointness ($c \notin \mathrm{fv}(t)$) statically via linear context splitting $\Delta = \Delta_c, \Delta_t$.
  - **Adjointability (`adjoint`)**: Any `QuantumPure` block without measurements automatically derives its inverse unitary `adjoint(f)`.

### 3.4 Graded Effect & Cost System

Every computation tracks **what computational capabilities it uses** (`EffectRow`) and **how much resource it consumes** (`CostGrade`):

| Effect | Mathematical Semantics | Purpose |
| :--- | :--- | :--- |
| `Pure` | Deterministic total function | S-boxes, polynomial math, verification predicates |
| `Prob` | Sub-probability distribution monad (Giry / discrete sub-dist) | KeyGen, Enc, randomized algorithms, game experiments |
| `State<S>` | State transformer $S \to \mathcal{D}(A \times S)$ | Stateful PRNGs, counters, replay caches, lazy-sampled oracles |
| `Oracle<O, M>` | Parameterized oracle call in model `M ∈ {Classic, ROM, ProgROM, QROM, GGM, AGM, ICM, Ideal(F)}` | Captures exact oracle access; prevents classical-only reductions from silently handling QROM queries |
| `Quantum` / `QuantumPure` | CPTP superoperator on density matrices / unitary on Hilbert space | QKD, quantum money, QPT adversaries, QROM |
| `Net<Ch>` | Asynchronous/synchronous ITM message passing | Multi-party protocols, AKE, MPC, UC environments |
| `Abort` | Explicit option / $\bot$ error monad | CCA decryption failures, MAC checks, malicious protocol aborts |
| `Leak<L>` | Side-channel or ideal-functionality leakage trace | Constant-time proofs, UC leakage functions $\mathcal{L}(x)$ |
| `DP<ε, δ>` | Graded Rényi / $(\varepsilon, \delta)$-differential privacy divergence | PPML, DP-SGD, differentially private PSI/analytics |

**Cost Grading (`@ Cost`)**:
```oven
type Cost = {
    time:      SymNat,               // Total gate / RAM steps (for PPT / QPT / concrete bounds)
    seq_depth: SymNat,               // Sequential circuit depth (critical for VDFs & Time-Lock Puzzles)
    par_width: SymNat,               // Parallel processor width
    queries:   Map<OracleId, SymNat>,// Per-oracle query budget (e.g., { H: q_H, Dec: q_D })
    comm_bits: SymNat,               // Total communication complexity in bits
    rounds:    SymNat,               // Interaction round complexity
    qubits:    SymNat,               // Peak quantum register width
    t_depth:   SymNat,               // Quantum T-gate depth (for concrete quantum cost estimation)
};
```
Cost grades compose algebraically across sequential composition (`time` adds, `seq_depth` adds, `queries` merge-add, `qubits` takes max), parallel composition (`par_width` adds, `seq_depth` takes max), and loops (`* N`). This lets the compiler automatically derive tight concrete security bounds (e.g., $\mathrm{Adv}_{\text{IND-CCA}}(\mathcal{A}) \le \mathrm{Adv}_{\text{MLWE}}(\mathcal{B}) + \frac{2 q_H}{\sqrt{2^\lambda}}$).

**Planned Phase 4–5 Extension — Two-Stage Depth-Bounded Adversaries & Timestamp Oracles:**
To natively formalize time-delayed cryptography (e.g., Time-Lock Puzzles and Time-Delayed PV-CVQC, [arXiv:2604.23516](https://arxiv.org/abs/2604.23516)):
- Extend the `threat` clause with optional two-stage adversary syntax `(A1, A2)` carrying separate total-time and parallel-depth budgets (`seq_depth(A2) = δ(Δ) < Δ`, `par_width(A2) = poly(Δ)`), wired into Adequacy Gate 3/4 and game-hop reduction synthesis.
- Add a built-in idealized `TimestampOracle` (`B(msg) -> (msg, τ)`) interface for deadline checks (`verify τ <= Δ`) without requiring a trusted key-escrow party.

### 3.5 Layer 3 Types: Multi-Party Reactive Protocols, Functionalities & Corruption Models

ProofOven natively unifies **game-based (SSP/EasyCrypt)** and **simulation-based (UC/Canetti & standalone MPC)** modeling:

- **Ideal Functionalities (`functionality F`)**:
  - Declares `parties` (fixed set or dynamic indexed family `P[1..n]`), `state`, `leakage` ports to simulator `S`, and reactive `on (party, msg)` handlers.
  - Supports **delayed outputs** (modeling UC adversary scheduling control: `delay_deliver(to: P_i, val: out)`), **abortable delivery** (`F_with_abort`), and **guaranteed output delivery (GOD)**.
- **Protocols (`protocol Π realizes F`)**:
  - **Subcomponent Nesting (`uses`)**: Protocols run in the $\mathcal{F}$-hybrid model by instantiating arbitrary sub-functionalities or sub-protocols (e.g., `uses ro: F_RO, ot: F_OT, zk: F_NIZK`). Subcomponents are isolated by session ID (`sid`) and cannot access caller state directly.
  - **Communication Channels**: First-class typed channels: `PlainChan`, `AuthChan` ($\mathcal{F}_{\text{AUTH}}$), `SecChan` ($\mathcal{F}_{\text{SMT}}$), `BroadcastChan` ($\mathcal{F}_{\text{BC}}$), `QuantumChan` (noisy/adversarial CPTP channel).
  - **Round & Event Semantics**: Supports both structured synchronous rounds (`round 1 { ... } round 2 { ... }`) and fully asynchronous reactive state machines (`on recv(ch, msg) { ... }`).
- **Corruption Models (`corruption_model`)**:
  - **Behavior**: `SemiHonest` (honest-but-curious, view-only), `Malicious` (arbitrary deviation, arbitrary message injection), `Covert(deterrence = ε)`, `FailStop`, `Rational(utility)`.
  - **Timing**: `Static` (corrupted set $C$ fixed before execution) or `Adaptive(erasure = true | false)` (adversary issues `corrupt(P_i)` dynamically, receiving `P_i`'s internal state and random tape).
  - **Threshold / Access Structure**: `|C| <= t` (e.g., $t < n/2$ honest majority, $t < n/3$ Byzantine, $t < n$ dishonest majority) or arbitrary monotone adversary structure `AdversaryStruct`.
  - **Computational Class**: `PPT`, `QPT`, `NonUniformPPT`, `DepthBounded(T)` (for VDFs/TLPs), or `Unbounded` (information-theoretic / statistical).

---

## 4. Extensibility Mechanism (Future-Proofing for Research)

Because cryptographic research continuously invents new mathematical objects (e.g., rank-metric codes, supersingular isogeny endomorphism rings, algebraic group variants, new IOP folding schemes, quantum money primitives), ProofOven separates **core language mechanics** from **cryptographic domain libraries**:

1. **User-Defined Algebras (`algebra`)**:
   - Any researcher can declare a new mathematical structure by listing carrier types, operations, and algebraic axioms (`axiom assoc: forall a b c, ...`).
   - Optionally attach `@kernel(rust = "path::to::impl", lean = "Mathlib.Module.Name")` so both the fast Rust simulator and the Lean 4 certifier know how to execute/verify it without touching the ProofOven compiler.
2. **User-Defined Assumptions (`assumption`)**:
   - Any new hardness assumption (decisional, search, interactive, falsifiable, or knowledge-type like KoE/AGM) is declared as a parameterized game pair `(G_real, G_ideal)` or single winning game `G_win` with a declared adversary class (`PPT`, `QPT`, `DepthBounded`).
   - Example: a researcher inventing a new "Structured-LWR over Cyclotomic Fields" assumption writes a 15-line `assumption` block and immediately uses it in reductions and security bounds.
3. **User-Defined Oracle Models (`oracle_model`)**:
   - Researchers define how an oracle responds, what state/transcript it exposes to a reduction (programmability, observability, compressed-oracle database representation for QROM, linear-representation extraction for AGM), and what query cost model applies.
4. **User-Defined Schemes (`scheme`) & Generic Reductions**:
   - Standard primitives (`PKE`, `KEM`, `SIG`, `SNARK`, `FHE`, `iO`, `VDF`, `PSI`) are simply `scheme` trait definitions in `std`. New primitives (e.g., *Witness Encryption with Designated Verifier* or *Quantum Copy-Protection*) are first-class user `scheme` traits with associated correctness and security `game` predicates.
5. **Pluggable Cryptanalysis & Backend Attributes (`@attr`)**:
   - `@cryptanalysis(ddt, lat, milp_sbox = "hull")`, `@constant_time`, `@lean_tactic("aesop")`, `@sim_strategy("ntt_avx2")` pass domain hints through the Typed IR to backend plugins without changing language semantics.

---

## 5. Stratified 3-Layer Unified Typed IR (Rust Specification)

The compiler lowers validated `.oven` ASTs into a **3-Layer Unified Typed IR** implemented in Rust (`proofoven-ir`). Higher layers reference lower layers via typed cross-layer handles (`AlgFnId`, `BitWordFnId`), preserving full provenance (`Span`, source names, security parameter bindings, proof obligations) so that:
- Cryptanalysis tools inspect `BitWordIR` directly without touching protocol state machines.
- Algebraic / PQC / Quantum simulators and proof tactics operate on `AlgLatQIR` without bit-blasting polynomial rings or Hilbert spaces.
- UC / game-hopping / multi-party simulators operate on `ProtoIR` while delegating local cryptographic computations to `AlgLatQIR` and `BitWordIR`.
- The Lean 4 emitter traverses all three layers uniformly to emit a single cohesive Lean 4 proof artifact.

### 5.1 Shared Core Types (`proofoven-ir/src/core.rs`)

```rust
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SymbolId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TypeId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AlgebraId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BitWordFnId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AlgFnId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ValueId(pub u32);

/// Symbolic natural / resource expression (supports concrete & asymptotic secparam λ).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SymNat {
    Const(u128),
    SecParam(SymbolId),
    Param(SymbolId),
    Add(Box<SymNat>, Box<SymNat>),
    Sub(Box<SymNat>, Box<SymNat>),
    Mul(Box<SymNat>, Box<SymNat>),
    Div(Box<SymNat>, Box<SymNat>),
    Pow(Box<SymNat>, Box<SymNat>),
    Log2Ceil(Box<SymNat>),
    Poly(SymbolId, Box<SymNat>), // Abstract poly(λ)
}

/// Information-flow / linearity qualifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Qualifier {
    Public,
    Secret,          // Constant-time enforcement
    LinearQuantum,   // No-cloning, must be consumed or explicitly discarded
    AffineClassical, // Single-use secret key / one-time pad
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleMode {
    Classical,
    Rom,
    ProgRom,
    Qrom { compressed: bool },
    GenericGroup,
    AlgebraicGroup,
    IdealCipher,
    IdealFunctionality(SymbolId),
    Custom(SymbolId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Effect {
    Pure,
    Prob,
    QuantumPure,
    QuantumMixed,
    Abort,
    State(TypeId),
    Oracle { oracle: SymbolId, mode: OracleMode },
    Net(Vec<SymbolId>),
    Leak(TypeId),
    DiffPrivacy { epsilon: String, delta: String },
    Custom(SymbolId, Vec<TypeId>),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EffectRow {
    pub effects: Vec<Effect>,
    pub row_var: Option<SymbolId>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CostGrade {
    pub time: Option<SymNat>,
    pub seq_depth: Option<SymNat>,
    pub par_width: Option<SymNat>,
    pub queries: BTreeMap<SymbolId, SymNat>,
    pub max_concurrency: BTreeMap<SymbolId, SymNat>, // concurrent open oracle sessions (Blind Schnorr / FROST)
    pub comm_bits: Option<SymNat>,
    pub rounds: Option<SymNat>,
    pub qubits: Option<SymNat>,
    pub t_depth: Option<SymNat>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrType {
    Unit,
    Bool,
    // Layer 1: Bit/Word types
    Bits(SymNat),
    DynamicBits,                                     // Bits<*> (streaming AEAD, sponges, FPE)
    Word(SymNat),
    Gf2 { deg: SymNat, poly: Vec<u8> },
    SBox { in_bits: u16, out_bits: u16 },
    Share { inner: Box<IrType>, order: SymNat, domain: Option<SymbolId> }, // masked shares
    // Layer 2: Algebraic / Continuous / Lattice / Quantum / Circuit types
    Real,
    Complex,
    Float { exp_bits: u8, mant_bits: u8 },
    FixedPoint { int_bits: u16, frac_bits: u16 },
    AlgElem(AlgebraId),
    PolyRing { base: AlgebraId, deg: SymNat, modulus_desc: String },
    Module { ring: AlgebraId, rank: SymNat },
    Matrix { ring: AlgebraId, rows: SymNat, cols: SymNat },
    Dist(Box<IrType>),
    Circuit { input: Box<IrType>, output: Box<IrType> }, // reified circuits (iO, FE, WE, white-box)
    Qubit,
    QReg(SymNat),
    Unitary(SymNat),
    // Composite & Qualified
    Array(Box<IrType>, SymNat),
    Tuple(Vec<IrType>),
    Struct(SymbolId, Vec<IrType>),
    Enum(SymbolId, Vec<IrType>),
    Qualified(Qualifier, Box<IrType>),
}
```

### 5.2 Layer 1: `BitWordIR` (`proofoven-ir/src/bitword.rs`)

Designed as a pure/constant-time SSA DAG ideal for SAT/SMT/MILP encoding (differential, linear, boomerang, algebraic cryptanalysis), bit-sliced Rust/SIMD codegen, and Lean 4 `BitVec` translation.

```rust
#[derive(Clone, Debug)]
pub struct BitWordModule {
    pub name: SymbolId,
    pub sboxes: Vec<SBoxTable>,
    pub funcs: Vec<BitWordFunc>,
}

#[derive(Clone, Debug)]
pub struct SBoxTable {
    pub id: SymbolId,
    pub in_bits: u16,
    pub out_bits: u16,
    pub entries: Vec<u64>,
    pub bijective: bool,
    pub cryptanalysis_hints: Vec<String>, // e.g., ["ddt", "lat", "milp_ineq"]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputRole { Plaintext, Key, Tweak, Nonce, Const }

#[derive(Clone, Debug)]
pub struct BitWordFunc {
    pub id: BitWordFnId,
    pub name: SymbolId,
    pub params: Vec<(ValueId, IrType, InputRole)>,
    pub key_schedule: Option<BitWordFnId>,           // enables related-key / related-tweakey analysis
    pub ret_ty: IrType,
    pub constant_time: bool,
    pub instructions: Vec<BitWordInstr>,
    pub ret_val: ValueId,
}

#[derive(Clone, Debug)]
pub struct BitWordInstr {
    pub dst: ValueId,
    pub ty: IrType,
    pub op: BitWordOp,
}

#[derive(Clone, Debug)]
pub enum BitWordOp {
    ConstBits { width: SymNat, bytes: Vec<u8> },
    // Bitwise & ARX
    Xor(ValueId, ValueId),
    And(ValueId, ValueId),
    Or(ValueId, ValueId),
    Not(ValueId),
    AddMod { width: SymNat, lhs: ValueId, rhs: ValueId },
    SubMod { width: SymNat, lhs: ValueId, rhs: ValueId },
    MulMod { width: SymNat, lhs: ValueId, rhs: ValueId },
    RotL { val: ValueId, shift: SymNat },
    RotR { val: ValueId, shift: SymNat },
    ShL { val: ValueId, shift: SymNat },
    ShR { val: ValueId, shift: SymNat },
    // Structural bitvector ops
    Concat(Vec<ValueId>),
    Slice { val: ValueId, lo: SymNat, width: SymNat },
    Split { val: ValueId, chunks: SymNat, chunk_width: SymNat },
    Join(ValueId),
    // Finite field GF(2^n) & S-box primitives
    Gf2Mul { deg: SymNat, poly: Vec<u8>, lhs: ValueId, rhs: ValueId },
    Gf2Inv { deg: SymNat, poly: Vec<u8>, val: ValueId },
    ClMul(ValueId, ValueId),
    SBoxLookup { table: SymbolId, input: ValueId },
    LinearLayer { matrix_id: SymbolId, input: ValueId }, // MDS / P-box
    // Constant-time select & subcomponent nesting
    CtSelect { cond: ValueId, when_true: ValueId, when_false: ValueId },
    CallBitWord { callee: BitWordFnId, args: Vec<ValueId> },
    UnrollLoop { count: SymNat, init: ValueId, body_fn: BitWordFnId },
}
```

### 5.3 Layer 2: `AlgLatQIR` (`proofoven-ir/src/alglatq.rs`)

Structured SSA with nested regions (`CtrlRegion`, `AdjointRegion`, `LoopRegion`) supporting exact algebraic operations, lattice/NTT primitives, probabilistic sampling, oracle queries, and linear quantum circuits.

```rust
#[derive(Clone, Debug)]
pub struct AlgLatQModule {
    pub name: SymbolId,
    pub algebras: Vec<AlgebraDef>,
    pub funcs: Vec<AlgFunc>,
}

#[derive(Clone, Debug)]
pub struct AlgebraDef {
    pub id: AlgebraId,
    pub name: SymbolId,
    pub kind: AlgebraKind,
    pub axioms: Vec<SymbolId>,
    pub lean_binding: Option<String>,
    pub rust_kernel: Option<String>,
}

#[derive(Clone, Debug)]
pub enum AlgebraKind {
    PrimeField { modulus: SymNat },
    ResidueRing { modulus: SymNat },
    ExtensionField { base: AlgebraId, deg: SymNat, irred_poly: String },
    PolyRing { base: AlgebraId, deg: SymNat, modulus_poly: String },
    CyclicGroup { order: SymNat, additive_notation: bool },
    EllipticCurve { field: AlgebraId, model: String },
    BilinearPairing { g1: AlgebraId, g2: AlgebraId, gt: AlgebraId, pairing_type: u8 },
    LatticeModule { ring: AlgebraId, rank: SymNat },
    LinearCode { field: AlgebraId, n: SymNat, k: SymNat, metric: String },
    IsogenyGraph { field: AlgebraId },
    Custom { descriptor: String },
}

#[derive(Clone, Debug)]
pub struct AlgFunc {
    pub id: AlgFnId,
    pub name: SymbolId,
    pub params: Vec<(ValueId, IrType)>,
    pub ret_ty: IrType,
    pub effects: EffectRow,
    pub cost: CostGrade,
    pub body: Vec<AlgStmt>,
    pub ret_val: ValueId,
}

#[derive(Clone, Debug)]
pub enum DistSpec {
    Uniform(IrType),
    UniformBounded { algebra: AlgebraId, bound: SymNat },
    CenteredBinomial { eta: SymNat, poly_ring: AlgebraId },
    DiscreteGaussian { sigma: String, center: Option<ValueId>, alg: AlgebraId },
    Bernoulli { num: SymNat, den: SymNat },
    CustomDist { name: SymbolId, args: Vec<ValueId> },
}

#[derive(Clone, Debug)]
pub enum QuantumGate {
    H, X, Y, Z, S, T, Cnot, Cz, Swap, Toffoli,
    Rx(ValueId), Ry(ValueId), Rz(ValueId),
    Qft(SymNat),
    NamedUnitary(AlgFnId),
}

#[derive(Clone, Debug)]
pub enum AlgStmt {
    // Pure algebraic ops
    AlgBinOp { dst: ValueId, alg: AlgebraId, op: AlgBinOpKind, lhs: ValueId, rhs: ValueId },
    AlgUnaryOp { dst: ValueId, alg: AlgebraId, op: AlgUnaryOpKind, val: ValueId },
    GroupExp { dst: ValueId, group: AlgebraId, base: ValueId, scalar: ValueId },
    MultiExp { dst: ValueId, group: AlgebraId, bases: ValueId, scalars: ValueId },
    PairingEval { dst: ValueId, pairing: AlgebraId, p1: ValueId, p2: ValueId },
    // Lattice & polynomial ring ops
    MatVecMul { dst: ValueId, ring: AlgebraId, mat: ValueId, vec: ValueId },
    InnerProd { dst: ValueId, ring: AlgebraId, lhs: ValueId, rhs: ValueId },
    NttTransform { dst: ValueId, ring: AlgebraId, poly: ValueId, inverse: bool },
    Compress { dst: ValueId, bits: SymNat, val: ValueId },
    Decompress { dst: ValueId, bits: SymNat, val: ValueId },
    NormCheck { dst: ValueId, norm: String, val: ValueId, bound: SymNat },
    // Probability, State & Oracles
    Sample { dst: ValueId, dist: DistSpec },
    OracleCall { dst: ValueId, oracle: SymbolId, mode: OracleMode, args: Vec<ValueId> },
    StateRead { dst: ValueId, slot: SymbolId },
    StateWrite { slot: SymbolId, val: ValueId },
    AssertOrAbort { cond: ValueId },
    // Linear Quantum ops (checked for no-cloning / disjointness)
    QAllocZero { dst: ValueId, width: SymNat },
    QSplit { dst_lo: ValueId, dst_hi: ValueId, reg: ValueId, split_at: SymNat },
    QJoin { dst: ValueId, lo: ValueId, hi: ValueId },
    QApplyGate { dst: ValueId, gate: QuantumGate, targets: Vec<ValueId> },
    QCtrl { dst_ctrl: ValueId, dst_target: ValueId, ctrl: ValueId, body: Vec<AlgStmt> },
    QAdjoint { dst: ValueId, body: Vec<AlgStmt> },
    QOracleApply { dst_x: ValueId, dst_y: ValueId, oracle: SymbolId, x: ValueId, y: ValueId },
    QMeasure { dst_classical: ValueId, reg: ValueId, basis: String },
    QDiscard { reg: ValueId }, // Explicit partial trace (requires QuantumMixed)
    // Cross-layer bridges & control flow
    CallBitWord { dst: ValueId, callee: BitWordFnId, args: Vec<ValueId> },
    CallAlg { dst: ValueId, callee: AlgFnId, args: Vec<ValueId> },
    ForLoop { var: ValueId, start: SymNat, end: SymNat, body: Vec<AlgStmt> },
    IfBranch { cond: ValueId, then_body: Vec<AlgStmt>, else_body: Vec<AlgStmt> },
}

#[derive(Clone, Copy, Debug)]
pub enum AlgBinOpKind { Add, Sub, Mul, Div, Pow, Eq, Lt }

#[derive(Clone, Copy, Debug)]
pub enum AlgUnaryOpKind { Neg, Inv, HashToAlg, EncodeBits, DecodeBits }
```

### 5.4 Layer 3: `ProtoIR` (`proofoven-ir/src/proto.rs`)

Models multi-party reactive protocols, UC ideal functionalities, game-based security experiments, reductions, and corruption specifications.

```rust
#[derive(Clone, Debug)]
pub struct ProtoModule {
    pub name: SymbolId,
    pub functionalities: Vec<FunctionalityIr>,
    pub protocols: Vec<ProtocolIr>,
    pub games: Vec<GameIr>,
    pub assumptions: Vec<AssumptionIr>,
    pub theorems: Vec<TheoremIr>,
}

#[derive(Clone, Debug)]
pub enum CorruptionBehavior {
    SemiHonest,
    Malicious,
    Covert { deterrence: String },
    FailStop,
}

#[derive(Clone, Debug)]
pub enum CorruptionTiming {
    Static,
    Adaptive { erasures: bool },
    Mobile { per_epoch_budget: SymNat },             // healing / uncorruption (MLS PCS, DPSS)
}

#[derive(Clone, Debug)]
pub enum AdversaryClass {
    Ppt,
    Qpt,
    DepthBounded { seq_depth: SymNat, par_width: SymNat },
    Unbounded,
}

#[derive(Clone, Debug)]
pub struct CorruptionSpec {
    pub behavior: CorruptionBehavior,
    pub timing: CorruptionTiming,
    pub threshold: Option<SymNat>,
    pub adversary_class: AdversaryClass,
}

#[derive(Clone, Debug)]
pub enum ChannelKind {
    Plain,
    Authenticated,
    Secure,
    Broadcast,
    Quantum { noise_model: Option<SymbolId> },
}

#[derive(Clone, Debug)]
pub struct ChannelSpec {
    pub id: SymbolId,
    pub from: SymbolId,
    pub to: SymbolId,
    pub kind: ChannelKind,
    pub msg_ty: IrType,
}

#[derive(Clone, Debug)]
pub struct FunctionalityIr {
    pub id: SymbolId,
    pub parties: Vec<SymbolId>,
    pub state_fields: Vec<(SymbolId, IrType)>,
    pub leakage_ty: IrType,
    pub handlers: Vec<ReactiveHandler>,
}

#[derive(Clone, Debug)]
pub struct ProtocolIr {
    pub id: SymbolId,
    pub realizes: Option<SymbolId>, // Target FunctionalityIr
    pub corruption: CorruptionSpec,
    pub subcomponents: Vec<(SymbolId, SymbolId)>, // (instance_name, FunctionalityIr | ProtocolIr)
    pub channels: Vec<ChannelSpec>,
    pub party_machines: Vec<PartyMachine>,
}

#[derive(Clone, Debug)]
pub struct PartyMachine {
    pub role: SymbolId,
    pub state_fields: Vec<(SymbolId, IrType)>,
    pub handlers: Vec<ReactiveHandler>,
}

#[derive(Clone, Debug)]
pub struct ReactiveHandler {
    pub trigger: TriggerEvent,
    pub guard: Option<AlgFnId>,
    pub actions: Vec<ProtoAction>,
}

#[derive(Clone, Debug)]
pub enum TriggerEvent {
    OnInput { port: SymbolId, param: ValueId },
    OnRecv { channel: SymbolId, msg: ValueId },
    OnRound { round_idx: u32 },
    OnCorrupt { party: SymbolId },
    OnHeal { party: SymbolId },                      // mobile adversary / PCS epoch healing
    OnSimulatorMsg { param: ValueId },
}

#[derive(Clone, Debug)]
pub enum ProtoAction {
    InvokeAlg { dst: Option<ValueId>, func: AlgFnId, args: Vec<ValueId> },
    CallSubcomponent { dst: Option<ValueId>, sub_id: SymbolId, port: SymbolId, arg: ValueId },
    Send { channel: SymbolId, payload: ValueId },
    EmitOutput { port: SymbolId, payload: ValueId, delayed: bool },
    EmitLeakage { payload: ValueId },
    UpdateState { field: SymbolId, val: ValueId },
    JoinCohort { cohort: SymbolId, party: ValueId },
    LeaveCohort { cohort: SymbolId, party: ValueId },
    Declassify { val: ValueId, obligation_id: SymbolId },
    AbortProtocol { reason: String },
}

#[derive(Clone, Debug)]
pub struct GameIr {
    pub id: SymbolId,
    pub oracles: Vec<(SymbolId, AlgFnId, OracleMode)>,
    pub interactive_oracles: Vec<SymbolId>,          // multi-step concurrent session oracles (Blind Schnorr / FROST)
    pub adversaries: Vec<(SymbolId, AdversaryClass)>,// supports single & tripartite split games (Copy-Protection)
    pub main_fn: AlgFnId,
    pub cost_budget: CostGrade,
}

#[derive(Clone, Debug)]
pub struct AssumptionIr {
    pub id: SymbolId,
    pub kind: AssumptionKind,
    pub adversary_class: AdversaryClass,
}

#[derive(Clone, Debug)]
pub enum AssumptionKind {
    Indistinguishability { left: SymbolId, right: SymbolId }, // Game IDs
    Search { game: SymbolId, trivial_prob: String },
    Knowledge { game: SymbolId, extractor_sig: SymbolId },
}

#[derive(Clone, Debug)]
pub struct TheoremIr {
    pub id: SymbolId,
    pub claim: SecurityClaim,
    pub proof_script: Vec<SymbolId>, // Lowered to Module 3 Proof Engine & Lean 4
}

#[derive(Clone, Debug)]
pub enum SecurityClaim {
    GameIndist { left: SymbolId, right: SymbolId, bound: String },
    UcRealizes { protocol: SymbolId, ideal: SymbolId, simulator: SymbolId, corruption: CorruptionSpec },
    CryptanalyticBound { target: BitWordFnId, metric: String, bound: String },
}
```

### 5.5 Lean 4 Certifying Core Lowering Contract

Every IR layer compiles cleanly into Lean 4 (`ProofOven.Core`):
- **`BitWordIR` → Lean 4**: `Bits<n>` maps to `BitVec n`, `GF2<n, P>` maps to quotient polynomial rings over `ZMod 2` (or executable `BitVec` polynomial arithmetic proven isomorphic to `Polynomial (ZMod 2) ⧸ Ideal.span {P}`), and `SBox` maps to `Fin (2^in) → BitVec out`.
- **`AlgLatQIR` → Lean 4**: Algebraic structures map to Mathlib typeclasses (`Field`, `CommRing`, `AddCommGroup`, `Module`), `Prob` maps to `PMF` / `MeasureTheory.Measure` sub-distributions, `Quantum` maps to finite-dimensional Hilbert space operators (`Matrix (Fin (2^n)) (Fin (2^n)) ℂ`) with CPTP Kraus representations.
- **`ProtoIR` → Lean 4**: Games and ITMs map to stateful interactive probabilistic transition systems (following SSProve / EasyUC / ILC monadic ITM semantics), enabling machine-checked game hops, hybrid arguments, and UC composition theorems.

---

## 6. Concrete `.oven` Language Examples

### Example (a): Nested Symmetric Component — AES-128 S-Box & Round

Demonstrates Layer 1 ergonomics: length-indexed `Bits<n>`, binary extension field `GF2<8, 0x11B>`, first-class `SBox`, nested component composition (`SubBytes` → `ShiftRows` → `MixColumns` → `AESRound` → `AES128`), constant-time `secret` typing, and cryptanalysis directives.

```oven
module AES128:
  type State = Byte[4][4]   // 4x4 column-major byte state
  type Block = Bits(128)
  algebra F256 = GF(2^8, X^8 + X^4 + X^3 + X + 1)

  // Algebraic S-box definition; compiler synthesizes LUT + DDT/LAT/MILP models
  sbox AesSBox(x: Byte) -> Byte  [constant_time, ddt, lat, milp_sbox = "convex_hull"]
    inv = if x == 0 then 0 else (x : F256)^-1
    inv xor (inv <<< 1) xor (inv <<< 2) xor (inv <<< 3) xor (inv <<< 4) xor 0x63

  fn sub_bytes(s: secret(State)) -> secret(State):
    [[ AesSBox(s[c][r]) | r in 0..4 ] | c in 0..4]

  fn shift_rows(s: secret(State)) -> secret(State):
    [[ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4]

  fn mix_column(col: secret(Byte[4])) -> secret(Byte[4]):
    a = col : F256[4]
    [
      2 * a[0] + 3 * a[1] + a[2] + a[3],
      a[0] + 2 * a[1] + 3 * a[2] + a[3],
      a[0] + a[1] + 2 * a[2] + 3 * a[3],
      3 * a[0] + a[1] + a[2] + 2 * a[3],
    ]

  fn mix_columns(s: secret(State)) -> secret(State):
    [ mix_column(s[c]) | c in 0..4 ]

  fn add_round_key(s: secret(State), rk: secret(State)) -> secret(State):
    [[ s[c][r] xor rk[c][r] | r in 0..4 ] | c in 0..4]

  fn aes_round(s: secret(State), rk: secret(State), is_final: public(Bool)) -> secret(State):
    s1 = shift_rows(sub_bytes(s))
    s2 = if is_final then s1 else mix_columns(s1)
    add_round_key(s2, rk)

  fn encrypt_rounds(Nr, pt: secret(Block), rks: secret(State[Nr + 1])) -> secret(Block):
    st = add_round_key(split_2d(pt, 4, 4), rks[0])
    for r in 1..=Nr:
      st = aes_round(st, rks[r], r == Nr)
    join_2d(st)

  // Native cryptanalysis property checked by HiGHS/CaDiCaL & certified in Lean 4 LRAT
  theorem four_round_active_sboxes
    claim: min_differential_active_sboxes(encrypt_rounds(4), AesSBox) >= 25
```

---

### Example (b): Multi-Round Protocol & Ideal Functionality — Semi-Honest Imbalanced PSI-CA Variant

> **Note:** Below is a compact semi-honest variant illustrating Layer 3 (`ProtoIR`) + Layer 2 (`AlgLatQIR`) composition. For the **canonical reactive $\delta$-round malicious `PSI-CA` benchmark** (matching `docs/reference/case-study-psi-ca.md` with threshold Exp-ElGamal, $\Sigma$-Bullets `KnowledgeSoundness`, `verify zkpVfy`, `scenario`, and L2→L3 `proof`/`refine` blocks), see [`grammar-and-proof-dsl.md`](grammar-and-proof-dsl.md#6-canonical-paper-scale-flagship-example-full-malicious-reactive-psi-ca-100-keyboard-ascii).

Demonstrates Layer 3 (`ProtoIR`) composing with Layer 2 (`AlgLatQIR`): **Private Set Intersection Cardinality with Encrypted Output (`PSI-CA`, extending naturally to `PSI-SUM`)**. A Client with small set $X$ ($|X| = m$) and a Server with large set $Y$ ($|Y| = n \gg m$) interact over authenticated channels using a Random Oracle (`F_RO`), Diffie-Hellman blinding, and additive/exponential ElGamal encryption over a prime-order cyclic group $\mathbb{G}$ so the Client learns only an ElGamal ciphertext encrypting $|X \cap Y|$ (decryptable jointly or by a designated evaluator) while leaking only $(m, n)$.

```oven
module PSI_CA_Encrypted<secparam λ, G: CyclicGroup<order = p, gen = g>> {
    use std::alg::ElGamal<G>;
    use std::ideal::F_RO;

    type Elem = Bits<256>;
    type Ct   = ElGamal::Ciphertext; // (c1: G, c2: G)

    // 1. Ideal Functionality for PSI-CA with Encrypted Output
    functionality F_PSI_CA<m: Nat, n: Nat> {
        parties { Client, Server, Evaluator };
        state {
            pk: Option<ElGamal::PubKey> = None,
            set_x: Option<Set<Elem, m>> = None,
            set_y: Option<Set<Elem, n>> = None,
        };
        leakage { sizes: (Nat, Nat) };

        on input(Evaluator, Init(pk_in: ElGamal::PubKey)) {
            state.pk = Some(pk_in);
            leak(sizes = (m, n));
            delay_deliver(Client, Ready(pk_in));
            delay_deliver(Server, Ready(pk_in));
        }

        on input(Client, InputX(X: Set<Elem, m>)) {
            state.set_x = Some(X);
            try_compute();
        }

        on input(Server, InputY(Y: Set<Elem, n>)) {
            state.set_y = Some(Y);
            try_compute();
        }

        fn try_compute() ! Prob, Net<Client> {
            if let (Some(pk), Some(X), Some(Y)) = (state.pk, state.set_x, state.set_y) {
                let card: Zq<p> = cast(|X ∩ Y|);
                // Exponential ElGamal encryption of cardinality: (g^r, pk^r * g^card)
                let ct: Ct <-$ ElGamal::enc_exp(pk, card);
                delay_deliver(Client, OutputCt(ct));
            }
        }
    }

    // 2. Concrete Multi-Round Protocol in the F_RO-Hybrid Model
    protocol PSI_CA<m: Nat, n: Nat> realizes F_PSI_CA<m, n> {
        corruption_model {
            behavior: SemiHonest,
            timing: Static,
            threshold: 1,
            adversary_class: PPT,
        };

        uses H: F_RO<Elem, G>; // Subcomponent nesting (programmable RO)

        channels {
            c2s: AuthChan<Client -> Server, Array<G, m>>,
            s2c: AuthChan<Server -> Client, (Array<G, m>, Set<G, n>)>,
        };

        party Client {
            state { pk: ElGamal::PubKey, alpha: Zq<p>, blinded: Array<G, m> };

            // Round 1: Client blinds its smaller set X with secret exponent alpha
            on input(InputX(X: Set<Elem, m>)) ! Prob, Oracle<H, ROM>, Net<c2s> {
                alpha <-$ Uniform<Zq<p>*>;
                let mut A: Array<G, m> = [];
                for i in 0..m {
                    let h_x: G = H.query(X[i]);
                    A[i] = h_x ^ alpha;
                };
                blinded = shuffle(A);
                send c2s, blinded;
            }

            // Round 3: Client unblinds A^beta, homomorphically tallies encrypted intersection
            on recv(s2c, (A_beta, B_set)) ! Prob, Net<Client> @ Cost { rounds: 2 } {
                let inv_alpha: Zq<p> = alpha^-1;
                let mut enc_count: Ct <-$ ElGamal::enc_exp(pk, 0);

                for i in 0..m {
                    let tag: G = A_beta[i] ^ inv_alpha; // H(x)^beta
                    let bit: Zq<p> = if B_set.contains(tag) { 1 } else { 0 };
                    let enc_bit: Ct <-$ ElGamal::enc_exp(pk, bit);
                    // Additive homomorphism in exponent + fresh rerandomization
                    enc_count = ElGamal::rerand(pk, ElGamal::hom_add(enc_count, enc_bit));
                };
                output(Client, OutputCt(enc_count));
            }
        }

        party Server {
            state { beta: Zq<p> };

            // Round 2: Server applies secret exponent beta to both Client's tags and Server's set Y
            on recv(c2s, A_in) ! Prob, Oracle<H, ROM>, Net<s2c> {
                beta <-$ Uniform<Zq<p>*>;
                let A_beta: Array<G, m> = shuffle(map(A_in, |a| a ^ beta));
                let mut B: Array<G, n> = [];
                for j in 0..n {
                    B[j] = H.query(Y[j]) ^ beta;
                };
                send s2c, (A_beta, shuffle(B));
            }
        }
    }

    theorem psi_ca_uc_secure {
        exists sim: Simulator<PPT>,
            UC_Realizes(PSI_CA<m, n>, F_PSI_CA<m, n>, sim)
            assuming (DDH<G>, ROM<H>)
    }
}
```

---

### Example (c): Post-Quantum Module-LWE (ML-KEM) & Bulletproofs IPA

Demonstrates Layer 2 algebraic/lattice rings (`PolyRing<Zq<q>, X^n + 1>`, `Module`, `Matrix`, `CBD`, `NTT`, `Compress`) alongside a recursive Zero-Knowledge Bulletproofs Inner-Product Argument (IPA) over a cyclic group with Fiat-Shamir `ROM` and explicit logarithmic cost grading.

```oven
module PQC_And_ZKP {
    // ------------------------------------------------------------------
    // Part 1: ML-KEM-768 (Kyber) IND-CPA PKE Core over R_q = Z_3329[X]/(X^256+1)
    // ------------------------------------------------------------------
    algebra Rq = PolyRing<Zq<3329>, poly(X^256 + 1)>;

    const K: Nat = 3;
    const ETA1: Nat = 2;
    const ETA2: Nat = 2;

    type PolyVec = Module<Rq, K>;
    type PolyMat = Matrix<Rq, K, K>;

    fn mlkem_pke_keygen() -> (pk: (PolyMat, PolyVec), sk: PolyVec)
        ! Prob @ Cost { time: O(K^2 * 256 * log2(256)) }
    {
        let A: PolyMat <-$ Uniform<PolyMat>; // In practice expanded via XOF(rho)
        let s: PolyVec <-$ CBD<ETA1, PolyVec>;
        let e: PolyVec <-$ CBD<ETA1, PolyVec>;
        let t: PolyVec = inv_ntt(ntt(A) * ntt(s)) + e;
        ((A, t), s)
    }

    fn mlkem_pke_enc(pk: (PolyMat, PolyVec), msg: Bits<256>) -> (PolyVec, Rq) ! Prob {
        let (A, t) = pk;
        let r:  PolyVec <-$ CBD<ETA1, PolyVec>;
        let e1: PolyVec <-$ CBD<ETA2, PolyVec>;
        let e2: Rq      <-$ CBD<ETA2, Rq>;

        let u: PolyVec = inv_ntt(ntt(A^T) * ntt(r)) + e1;
        let v: Rq      = inv_ntt(<ntt(t), ntt(r)>) + e2 + decompress::<1>(msg);
        (compress::<10>(u), compress::<4>(v))
    }

    // ------------------------------------------------------------------
    // Part 2: Bulletproofs Recursive Inner-Product Argument (IPA)
    // ------------------------------------------------------------------
    fn ipa_prove<G: CyclicGroup<order = p>, n: Nat>(
        g_vec: Array<G, n>, h_vec: Array<G, n>, u: G,
        a: Array<Zq<p>, n>, b: Array<Zq<p>, n>,
        transcript: mut Transcript
    ) -> IpaProof<G, log2(n)>
        ! Oracle<FS_Hash, ROM>
        @ Cost { comm_bits: 2 * log2(n) * bitsize(G) + 2 * bitsize(Zq<p>) }
        where power_of_two(n)
    {
        if n == 1 {
            return IpaProof::Base(a[0], b[0]);
        }
        let half = n / 2;
        let (a_L, a_R) = split_half(a);
        let (b_L, b_R) = split_half(b);
        let (g_L, g_R) = split_half(g_vec);
        let (h_L, h_R) = split_half(h_vec);

        let c_L: Zq<p> = <a_L, b_R>;
        let c_R: Zq<p> = <a_R, b_L>;
        let L: G = multiexp(g_R, a_L) * multiexp(h_L, b_R) * (u ^ c_L);
        let R: G = multiexp(g_L, a_R) * multiexp(h_R, b_L) * (u ^ c_R);

        transcript.absorb(L, R);
        let x: Zq<p> = FS_Hash.query(transcript.digest()); // Fiat-Shamir challenge
        let x_inv = x^-1;

        let g_prime = zip_with(g_L, g_R, |gl, gr| (gl ^ x_inv) * (gr ^ x));
        let h_prime = zip_with(h_L, h_R, |hl, hr| (hl ^ x) * (hr ^ x_inv));
        let a_prime = zip_with(a_L, a_R, |al, ar| al * x + ar * x_inv);
        let b_prime = zip_with(b_L, b_R, |bl, br| bl * x_inv + br * x);

        IpaProof::Step(L, R, ipa_prove::<G, half>(g_prime, h_prime, u, a_prime, b_prime, transcript))
    }
}
```

---

### Example (d): Quantum Cryptography — BB84 QKD & QROM Superposition Oracle

Demonstrates ProofOven's linear quantum types (`Qubit`, `QReg<n>`, `QOracle`), no-cloning enforcement, quantum channels, and QROM superposition query semantics.

```oven
module QuantumCrypto<secparam λ> {
    // ------------------------------------------------------------------
    // Part 1: BB84 Prepare-and-Measure Quantum Key Distribution
    // ------------------------------------------------------------------
    enum Basis { Comp, Hadamard } // Z-basis {|0>, |1>} vs X-basis {|+>, |->}

    fn prepare_bb84_qubit(bit: Bit, basis: Basis) -> Qubit ! QuantumPure {
        let lin q: Qubit = qalloc_zero();
        if bit == 1 { apply X to q; }
        if basis == Basis::Hadamard { apply H to q; }
        q // Linear ownership transferred to caller (cannot be cloned!)
    }

    fn measure_bb84_qubit(lin q: Qubit, basis: Basis) -> Bit ! Quantum {
        if basis == Basis::Hadamard { apply H to q; }
        let b <- measure q in Basis::Comp; // Consumes linear qubit q
        b
    }

    protocol BB84<n: Nat, delta_max: Real> {
        corruption_model {
            behavior: Malicious,
            timing: Static,
            adversary_class: Unbounded, // Information-theoretic security!
        };

        channels {
            qchan: QuantumChan<Alice -> Bob, Qubit>,
            achan: AuthChan<Alice <-> Bob, Bits<*>>,
        };

        party Alice {
            round 1 ! Prob, QuantumPure, Net<qchan> {
                let bits:  Bits<n>          <-$ Uniform<Bits<n>>;
                let bases: Array<Basis, n>  <-$ Uniform<Array<Basis, n>>;
                for i in 0..n {
                    let lin q = prepare_bb84_qubit(bits[i], bases[i]);
                    send qchan, q; // Ownership moves onto quantum channel
                };
            }
            round 2 ! Net<achan>, Abort {
                send achan, bases;
                let bob_bases <- recv achan;
                let sifted = sift(bits, bases, bob_bases);
                // Parameter estimation (QBER <= delta_max) + error correction + privacy amplification
                let key = privacy_amplify(reconcile(sifted, delta_max));
                output(Alice, Key(key));
            }
        }

        party Bob {
            round 1 ! Prob, Quantum, Net<qchan> {
                let bob_bases: Array<Basis, n> <-$ Uniform<Array<Basis, n>>;
                let mut meas: Bits<n> = 0;
                for i in 0..n {
                    let lin q <- recv qchan;
                    meas[i] = measure_bb84_qubit(q, bob_bases[i]);
                };
            }
            round 2 ! Net<achan>, Abort {
                let alice_bases <- recv achan;
                send achan, bob_bases;
                let sifted = sift(meas, bob_bases, alice_bases);
                let key = privacy_amplify(reconcile(sifted, delta_max));
                output(Bob, Key(key));
            }
        }
    }

    // ------------------------------------------------------------------
    // Part 2: QROM One-Way-to-Hiding (O2H) Superposition Search Game
    // ------------------------------------------------------------------
    oracle H_QROM : QROM<Bits<λ>, Bits<λ>> {
        // Semantics: U_H |x>|y> = |x>|y ^ H(x)>, backed by Zhandry compressed oracle in Lean 4
        compressed_oracle: true,
    }

    game QROM_Preimage_Search<q_H: SymNat>(
        adv: Adversary<QPT> ! Oracle<H_QROM, QROM>, Quantum @ Cost { queries: { H_QROM: q_H } }
    ) -> Bool ! Prob, Quantum, Oracle<H_QROM, QROM> {
        let x_star: Bits<λ> <-$ Uniform<Bits<λ>>;
        // Classical query by challenger to define target y* = H(x*)
        let y_star: Bits<λ> = H_QROM.classical_query(x_star);

        // Adversary receives superposition oracle handle U_H and target y*
        let x_guess: Bits<λ> = adv.run(y_star, qoracle(H_QROM));
        x_guess == x_star
    }

    theorem grover_tight_qrom_bound {
        forall adv: Adversary<QPT> @ Cost { queries: { H_QROM: q_H } },
            Pr[QROM_Preimage_Search<q_H>(adv) == true] <= (2 * q_H + 1)^2 / 2^λ
    }
}
```
