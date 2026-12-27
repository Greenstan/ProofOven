# Module 5: ProofOven Cryptanalysis & Attack Engine (`proofoven-cryptanalysis`)

## 1. Executive Summary & Architectural Role

Module 5 is ProofOven’s **falsification, concrete cryptanalysis, and certified-bound engine**. While ProofOven’s proof modules attempt to construct machine-checked security proofs in Lean 4, Module 5 operates as the adversarial counterpart: it systematically attempts to **break concrete keys and parameter sets**, **discover symmetric distinguishers and trails**, **certify tight cryptanalytic lower bounds in Lean 4**, and **synthesize protocol-level attacks and counterexamples to flawed security reductions**.

Module 5 is orchestrated in **Rust** (`proofoven-cryptanalysis`) and unifies three pillars under a single portfolio scheduler, common IR interfaces, and strict **witness-verification discipline**:

1. **Pillar 1 — Number-Theoretic, Algebraic & Key/Value Cryptanalysis (`po-nt-algebra`):** Concrete key, plaintext, and secret recovery against weak asymmetric/algebraic parameter sets (RSA, DL/EC, ECDSA/DSA, LWE/NTRU, Knapsack, Arithmetization-Oriented hashes) backed by Tier 0 pure-Rust **`proofoven-lattice`** (`L²`/LLL/BKZ/Babai CVP/Coppersmith), with optional Tier-2 IPC packs **`@pack/groebner`** (`msolve`) and **`@pack/sieving`** (`G6K`).
2. **Pillar 2 — Automated Symmetric Cryptanalysis (`po-sym-search`):** Automatic compilation of ProofOven’s Bit/Word IR into MILP (**`HiGHS`**, bundled default; optional BYOL Gurobi), SAT (**`CaDiCaL`**, bundled default; `Kissat`), pure-Rust **`proofoven-solver`** (`QF_BV` CDCL SAT+LRAT), optional **`@pack/smt`** (`Bitwuzla`/`Z3`/`cvc5`), and CP models (inspired by `CLAASP`, `CASCADA`, `CryptoSMT`, and `YAARX`), paired with NIST SP 800-22 statistical testing and **Lean 4 LRAT-certified `MinTrailActiveSBoxes` / `MaxMarkovTrailWeight` lower bounds**.
3. **Pillar 3 — Protocol-Level Falsification & Attack Synthesis (`po-proto-falsify`):** Bounded Model Checking + SMT (pure-Rust `proofoven-solver` / optional `@pack/smt` `Z3`/`cvc5`) and a **Tier 0 clean-room Rust Horn-Clause + stateful MSR symbolic engine** (Phase 5: Horn-clause first, then stateful MSR — **no user-facing Tamarin/ProVerif runtime IPC**; Tamarin and ProVerif are used strictly in dev/CI as differential accuracy & speed benchmarks) with dedicated detectors for replay, reflection, Frozen Heart (weak Fiat–Shamir), malleability, nonce reuse, missing `zkpVfy`, and broken reduction lemmas (e.g., reactive `PSI-CA` `1/4` guessing bug).

> **Zero False-Positive Contract:** Every synthesized attack (`AttackWitness`, `DifferentialTrail`, `CounterexampleTrace`) is independently re-executed by a minimal Rust verifier against the target primitive or protocol semantics before being reported. Conversely, every negative claim ("no single-characteristic trail of weight $< W$") is backed by a machine-checkable integer **LRAT** proof verified in Lean 4 (`Std.Tactic.BVDecide.LRAT`), with Markov / independent-round assumptions explicitly tagged in the theorem statement.

---

## 2. System Architecture & Rust Crate Layout

```mermaid
flowchart TD
    subgraph Inputs["ProofOven IR & Concrete Inputs"]
        I1["Concrete Artifacts<br/>(Keys, Ciphertexts, Sigs, Nonces)"]
        I2["Bit/Word IR<br/>(SPN, Feistel, ARX, Sponge)"]
        I3["Algebraic / Group IR<br/>(AO Hashes, Poly Systems)"]
        I4["Protocol & Game IR<br/>(Roles, Oracles, Reductions)"]
    end

    subgraph Core["proofoven-cryptanalysis (Rust Orchestrator)"]
        SCHED["Portfolio Scheduler & Resource Budgets<br/>(Tokio + Rayon, Deterministic Seeds)"]
        P1["Pillar 1: po-nt-algebra<br/>NT, Lattice & Algebraic Suite"]
        P2["Pillar 2: po-sym-search<br/>Bit/Word IR → MILP/SAT/SMT/CP"]
        P3["Pillar 3: po-proto-falsify<br/>BMC+SMT & Horn/MSR Falsifier"]
    end

    subgraph Backends["Native Solver & CAS Backends (FFI / IPC)"]
        B1["flatter / fplll<br/>(LLL, BKZ, CVP, SVP)"]
        B2["msolve<br/>(F4 / FGLM Gröbner)"]
        B3["HiGHS / Gurobi<br/>(MILP)"]
        B4["CaDiCaL / Kissat<br/>(CDCL SAT + LRAT)"]
        B5["Bitwuzla / Z3 / cvc5<br/>(QF_BV & Protocol SMT)"]
    end

    subgraph Outputs["Verified Artifacts"]
        O1["AttackWitness<br/>(Re-executed & Confirmed)"]
        O2["Lean 4 Bound Theorem<br/>(Std.Tactic.BVDecide.LRAT)"]
        O3["CounterexampleTrace<br/>(Replayable Protocol/Game Trace)"]
    end

    I1 & I3 --> SCHED
    I2 --> SCHED
    I4 --> SCHED
    SCHED --> P1 & P2 & P3

    P1 --> B1 & B2
    P2 --> B3 & B4 & B5
    P3 --> B5
    P3 -. "Nonce Reuse / Weak Params" .-> P1

    P1 --> O1
    P2 --> O1 & O2
    P3 --> O3
```

### Workspace Module Structure (Inside `proofoven-cryptanalysis` & `proofoven-lean-bridge`)

To keep the workspace strictly **MIT/Apache-2.0** (Module 06 Green License Tier, enforced by `cargo deny`), all four pillars live as internal modules of workspace crate **`proofoven-cryptanalysis`** (with Lean certification routed through **`proofoven-lean-bridge`**), using permissive Rust arithmetic crates in-process and isolating LGPL/GPL libraries (`flatter`, `fplll`, `msolve`, `FLINT`) strictly behind supervised IPC worker processes:

| Module | Workspace Crate | Responsibility | Key Dependencies / Isolated IPC Backends |
| :--- | :--- | :--- | :--- |
| `po-cryptanalysis-core` | `proofoven-cryptanalysis::core` | Common traits (`AttackStrategy`, `Witness`, `SolverBudget`), IR adapters, portfolio runner, witness verifier, JSON/SARIF report emitter. | `tokio`, `rayon`, `serde`, `crypto-bigint`, `num-bigint` *(MIT/Apache-2.0)* |
| `po-nt-algebra` | `proofoven-cryptanalysis::nt_algebra` | Pillar 1: RSA/CRT/Coppersmith/Wiener, DL (Pohlig–Hellman, BSGS, Pollard-rho/Kangaroo, NFS estimator), Lattice HNP/Knapsack/LWE, Gröbner/XL/Interpolation. | Tier 0 pure-Rust **`proofoven-lattice`**, `crypto-bigint`, `num-bigint`, `ark-ff`, `ark-poly`; optional Tier-2 IPC: **`@pack/groebner`** (`msolve`), **`@pack/sieving`** (`G6K`), `FLINT` |
| `po-sym-search` | `proofoven-cryptanalysis::sym_search` | Pillar 2: Bit/Word IR compiler to MILP, SAT, SMT, CP; trail/hull/boomerang/RX/division-property search; NIST SP 800-22 stats; Lean 4 LRAT exporter. | Default-bundled **`highs`**/`good_lp`, **`rustsat-cadical`**; pure-Rust **`proofoven-solver`** (`QF_BV`); optional **`@pack/smt`** (`Bitwuzla`, `Z3`) *(opt. BYOL Gurobi `.mps`)* |
| `po-proto-falsify` | `proofoven-cryptanalysis::proto_falsify` | Pillar 3: Protocol/Game IR unroller (BMC+SMT), **Tier 0 clean-room Rust Horn-clause & stateful MSR engine** (Phase 5; Tamarin/ProVerif dev/CI benchmarks only), vulnerability detectors, reduction counterexample finder. | Pure-Rust **`proofoven-solver`** + native Horn/MSR engine; optional **`@pack/smt`** (`Z3`, `cvc5`) |
| `po-lean-cert` | `proofoven-lean-bridge::lrat_cert` | Generates Lean 4 `MinTrailActiveSBoxes` proof scripts and invokes Lean 4’s verified LRAT checker (`Std.Tactic.BVDecide.LRAT`). | Lean 4 toolchain (`lake`, `lean`) via persistent LSP worker |

---

## 3. Pillar 1: Number-Theoretic, Algebraic & Key/Value Cryptanalysis (`po-nt-algebra`)

Designed for direct use by researchers and cryptographic auditors against concrete keys, ciphertexts, signature transcripts, and proposed parameter sets.

### 3.1 Input Model & Arbitrary-Precision Arithmetic
All in-process big-integer and finite-field operations use **permissive MIT/Apache-2.0 Rust crates** (`crypto-bigint`, `num-bigint`, `ark-ff`, `ark-poly` — keeping the core binary 100% free of LGPL `rug`/GMP static linkage, per Module 06) with modular polynomial arithmetic over $\mathbb{Z}[x]$, $\mathbb{Z}_N[x]$, and $\mathbb{F}_p[x]$ (fast NTT/Karatsuba multiplication and Half-GCD). When extreme multi-thousand-bit polynomial factorization or root-finding benefits from C speed, `po-nt-algebra` optionally dispatches over the Tier-2 IPC worker boundary to `FLINT` or `msolve`. Concrete inputs are parsed into typed `ConcreteTarget` variants (`RsaInstance`, `RsaBroadcastSet`, `DiscreteLogInstance`, `EcdsaSignatureBatch`, `LweInstance`, `KnapsackInstance`, `PolySystemFp`).

### 3.2 RSA & Modular Polynomial Attacks

1. **CRT / Håstad Broadcast Attack (Low Public Exponent $e$):**
   - **Plain broadcast:** Given $k \ge e$ pairs $(c_i, N_i)$ with $c_i \equiv m^e \pmod{N_i}$ and $\gcd(N_i, N_j) = 1$ (if $\gcd(N_i, N_j) > 1$, immediately trigger batch-GCD factor recovery), compute $C \equiv m^e \pmod{\prod N_i}$ via Garner’s CRT and extract the exact integer $e$-th root $m = \lfloor C^{1/e} \rfloor$.
   - **Linearly padded broadcast:** For $c_i \equiv (a_i m + b_i)^e \pmod{N_i}$, combine via CRT into a monic univariate polynomial $g(x) \equiv 0 \pmod{\prod N_i}$ of degree $e$ and delegate to the Coppersmith engine.

2. **Coppersmith’s Method (Univariate & Multivariate Small Roots + `cuso`):**
   - Implements **Howgrave–Graham’s** lattice reformulation: given monic $f(x) \in \mathbb{Z}_N[x]$ of degree $\delta$ and root bound $X \approx N^{1/\delta - \epsilon}$, construct shift polynomials
     $$g_{u,v}(x) = N^{m-v} x^u f(x)^v \quad (0 \le v < m,\; 0 \le u < \delta) \quad \text{and} \quad h_i(x) = x^i f(x)^m \quad (0 \le i < t)$$
     scaled by $X^j$ in column $j$, plus optional Tier-2 IPC dispatch to **`cuso`** (Ryan–Heninger, CRYPTO 2023) for automated **multivariate Coppersmith** shift-polynomial lattice synthesis over arbitrary modular polynomial relations.
   - **Lattice Reduction Strategy:** Dispatch the resulting integer basis in FPLLL format to **`flatter`** first (Ryan & Heninger’s iterated compression excels on high-dimension, huge-entry Coppersmith lattices), automatically escalating to **`fplll` BKZ-$\beta$** ($\beta \in \{20, 30, 40\}$) if the shortest vector exceeds the Howgrave–Graham norm bound $N^m / \sqrt{\dim}$.
   - **Root Extraction:** Extract exact integer roots of the shortest vector polynomial $h(x) \in \mathbb{Z}[x]$ via native Rust (`num-bigint`) / optional `FLINT` IPC root-finding; for bivariate/multivariate variants (e.g., partial key exposure, Boneh–Durfee), collect algebraically independent short polynomials and solve via resultant elimination or **`msolve`** IPC.
   - **Built-in Recipes:**
     - *Stereotyped Messages:* Known prefix/suffix of $m$ with small $e$.
     - *Partial Key Exposure:* Given $\ge \frac{1}{4}\log_2 N$ MSBs or LSBs of prime factor $p$ (or partial bits of $d$), recover full factorization $(p, q)$.
     - *Franklin–Reiter Related-Message Attack:* Given $c_1 \equiv m^e \pmod N$, $c_2 \equiv (am+b)^e \pmod N$, compute $\gcd(x^e - c_1, (ax+b)^e - c_2) \in \mathbb{Z}_N[x]$ using subquadratic Half-GCD.

3. **Wiener & Boneh–Durfee Small Private Exponent Attacks:**
   - **Wiener ($d < \frac{1}{3} N^{1/4}$):** Exact continued-fraction expansion of $e/N$; each convergent $k/d$ is tested by checking whether $\phi(N) = (ed - 1)/k$ yields integer roots to $x^2 - (N - \phi(N) + 1)x + N = 0$. Includes Verheul–van Tilborg extension for slightly larger $d$.
   - **Boneh–Durfee ($d < N^{0.292}$):** Automatically formulates the bivariate modular equation $x(A + y) + 1 \equiv 0 \pmod e$ (where $A = N + 1$), builds the Herrmann–May / Boneh–Durfee sublattice (with geometrically progressive $x$- and $y$-shifts), reduces via `flatter`/`fplll`, and solves the bivariate system over $\mathbb{Z}[x, y]$ via resultant / `msolve`.

### 3.3 Discrete Logarithm Attacks & Asymptotic Cost Modeling
All DL algorithms operate over a generic Rust `GroupTrait` supporting $\mathbb{Z}_p^*$, prime-order and twisted Edwards elliptic curves, and finite-field multiplicative subgroups:
- **Pohlig–Hellman:** Factors group order $n = \prod p_i^{e_i}$ (trial division + Pollard-rho + ECM), projects $g, h$ into prime-power subgroups of order $p_i^{e_i}$, solves each sub-DLP via BSGS/Pollard-rho, and lifts via Hensel/CRT.
- **Baby-Step Giant-Step (BSGS):** Memory-bounded $O(\sqrt{n})$ implementation with compact open-addressing hash tables (storing truncated 64-bit group-element tags + collision verification).
- **Pollard’s Rho & Pollard’s Kangaroo (Lambda):** Multi-threaded via `rayon` using **distinguished points** (trailing zero bits) and Brent’s cycle detection; Kangaroo mode targets bounded-interval DLPs $x \in [a, b]$ (e.g., short exponents, small-value Pedersen commitments) in $O(\sqrt{b - a})$ group operations.
- **Index Calculus & NFS/TNFS Cost Modeling:** For large prime fields $\mathbb{F}_p^*$ and pairing-friendly curves (BN, BLS12, BW6), implements concrete bit-security estimators using $L_N[1/3, c]$ GNFS, Special NFS, and Tower NFS (Kim–Barbulescu) complexity models to flag under-sized group parameters during audits.

### 3.4 Lattice Cryptanalysis (`proofoven-lattice` & Optional `@pack/sieving`)

| Backend | Role in `po-nt-algebra` | Integration Mechanism |
| :--- | :--- | :--- |
| **`proofoven-lattice`** *(Tier 0 default)* | Clean-room pure-Rust **`L²` / recursive LLL / BKZ / Babai CVP / Coppersmith** lattice reducer replacing default `flatter`/`fplll` IPC for HNP, Coppersmith, and Knapsack. | Direct in-process Cargo crate (MIT/Apache-2.0, zero LGPL/GMP linkage). |
| **`G6K`** (`fplll/g6k`, optional **`@pack/sieving`**) | Stateful pump-and-sieve lattice reduction (`bgj1`/`bdgl`/`3-sieve`) for harder concrete LWE/NTRU/HNP instances where $\beta > 60$ exceeds enumeration limits. | Optional Tier-2 GPL-2.0 IPC pack (`oven pantry install @pack/sieving`). |

**Concrete Lattice Attack Modules:**
- **Hidden Number Problem (HNP) for Biased / Leaked ECDSA & DSA Nonces:**
  - Given $m$ signatures $(r_i, s_i, h_i)$ over curve order $n$ where nonces $k_i$ leak $\ell$ known bits (MSB, LSB, or contiguous middle bits, or biased $k_i < B < n$), rewrite each signature as $k_i \equiv t_i d + u_i \pmod n$.
  - Construct the Kannan-embedding lattice (with centering shift $B/2$ to halve the target vector norm) and run a progressive reduction schedule (`flatter` $\to$ `fplll` BKZ-20 $\to$ BKZ-30 $\to$ BKZ-40).
  - Automatically check candidate short vectors against the public key $Q = dG$ (also handles implicit-elimination variants for 2-bit/3-bit bias with large $m$).
- **Knapsack / Subset-Sum:** Implements the CJLOSS (Coster–Joux–LaMacchia–Odlyzko–Schnorr–Stern) lattice formulation for low-density subset-sum instances ($d < 0.9408$), using `flatter` + BKZ to recover binary solution vectors.
- **Weak LWE / NTRU Instances:** Implements Primal uSVP (Kannan embedding) and Dual lattice attacks on concrete small/medium LWE $(A, b = As + e \bmod q)$ and NTRU $(h = g/f \bmod q)$ instances, paired with a Rust port of core Lattice Estimator cost formulas (BKZ core-SVP sieving costs) for auditing production parameter sets.

### 3.5 Algebraic & Polynomial Attacks (`msolve` Integration)
- **`msolve` Backend (`algebraic-solving/msolve`):** Interfaces with `msolve`’s `neogb` (matrix-based F4 algorithm in `degrevlex` order), FGLM basis conversion, and zero-dimensional root isolation over $\mathbb{F}_p$ and $\mathbb{Q}$. ProofOven serializes polynomial ideals directly into `msolve`’s native input format and parses rational/prime-field solutions back into `AttackWitness` records.
- **Linearization & XL (eXtended Linearization):** Native Rust sparse linear algebra engine over $\mathbb{F}_p$ (structured Gaussian elimination + Block Wiedemann) for overdefined multivariate quadratic (MQ) systems.
- **Arithmetization-Oriented (AO) Hash & Cipher Attacks (Poseidon, Poseidon2, MiMC, Rescue-Prime):**
  - Compiles ProofOven’s Algebraic IR directly into symbolic polynomial systems over $\mathbb{F}_p$ (introducing intermediate state variables per S-box $x^\alpha$ to keep degree low, or univariate elimination for MiMC).
  - **Interpolation Attack:** Tracks algebraic degree growth $d(r)$ across rounds; when $d(r) < p$, runs fast NTT-based Lagrange interpolation over $\mathbb{F}_p$ to recover the univariate polynomial representation and invert/distinguish reduced-round instances.
  - **Gröbner Basis Attack, CICO FreeLunch & Complexity Modeling:** Runs concrete reduced-round solving via `msolve` using **CICO (Constrained-Input Constrained-Output) subspace linearizations & first-round S-box skipping** (*Bariant et al., CRYPTO 2024 "Algebraic FreeLunch"*, `PESSCY` style) with weighted monomial orders (avoiding naive `degrevlex` Macaulay $D_{\text{reg}}$ overestimation) to audit ZK-friendly hash parameters accurately.

---

## 4. Pillar 2: Automated Symmetric Cryptanalysis (`po-sym-search`)

Draws directly on the design lessons of **`CLAASP`** (`Crypto-TII/claasp`), **`CASCADA`** (`ranea/CASCADA`), **`CryptoSMT`** (`kste/cryptosmt`), and **`YAARX`** (`vesselinux/yaarx`), re-architected in Rust for high-throughput model generation and formal Lean 4 certification.

### 4.1 Bit/Word IR Ingestion
ProofOven’s Bit/Word IR represents any symmetric primitive (SPN: AES, PRESENT, SKINNY, GIFT; Feistel: DES, SIMON; ARX: ChaCha, Salsa20, SPECK; Sponge/Permutation: Keccak, Ascon) as a typed SSA DAG of round components:
- `SBox { width, lut }` (4-bit to 8-bit lookup tables)
- `LinearLayer { matrix_gf2, branch_number }` (bit permutations, MixColumns/MDS matrices, LFSRs)
- `ModAdd { width }`, `Xor { width }`, `And { width }`, `RotL/RotR { width, amount }`, `Shift`, `ConstAdd`
- `KeySchedule` (enabling both single-key and related-key models).

### 4.2 Automatic IR-to-Solver Compilers

| Backend | Rust Crate / Interface | Encoding Strategy | Best-Fit Attack Families |
| :--- | :--- | :--- | :--- |
| **MILP** | `highs` / `good_lp` (+ optional `gurobi` feature) | Convex-hull H-representation of S-box DDT/LAT minimized via greedy inequality selection (Sun et al. / Boura–Coggia); MDS branch-number cuts; dummy-variable XOR constraints; objective minimizes active S-boxes or $-\log_2 p$ weight. | Active S-box bounds, truncated differentials, division-property integrals, boomerang BCT. |
| **SAT** | `rustsat-cadical`, `rustsat-kissat` | Espresso / Quine–McCluskey prime-implicant CNF for S-boxes; exact Lipmaa–Moriai `xdp+` bit-level CNF for modular addition; sequential-counter / totalizer cardinality constraints (Sinz) for weight $\sum w_i \le k$. | Bit-level differential/linear trails, ARX trails, **Lean 4 LRAT certified lower bounds**. |
| **SMT** | `bitwuzla-sys`, `z3` | `QF_BV` bit-vector models (CASCADA / CryptoSMT style) for exact `xdp+`, `lm+`, and Rotational-XOR `rx_dp+` without manual bit-blasting. | ARX differential/linear/RX trails, impossible differentials, zero-correlation hulls. |
| **CP** | OR-Tools CP-SAT / MiniZinc IPC | Table constraints for 4/8-bit S-boxes and global constraints for word-level truncated propagation. | Word-level truncated trails, boomerang switching layers. |

### 4.3 Automated Cryptanalytic Attack Families

1. **Differential & Truncated Differential Trails:**
   - Single-trail optimal search (iterative weight tightening $W = 1, 2, \dots$ until SAT, or MILP minimization).
   - **Differential Effect / Trail Clustering:** Once an optimal trail $(\Delta_{\text{in}} \to \Delta_{\text{out}})$ is found, fix endpoints and enumerate additional high-probability trails via blocking clauses to compute the true differential probability $\sum_i 2^{-w_i}$.
2. **Linear & Zero-Correlation Hulls:**
   - LAT-based linear trail search minimizing correlation weight $-\log_2 |\text{cor}|^2$.
   - **Zero-Correlation Linear Hulls:** Miss-in-the-middle UNSAT check proving that no valid linear trail connects input mask $\Gamma_{\text{in}}$ to output mask $\Gamma_{\text{out}}$ (CASCADA-style `QF_BV` / SAT UNSAT query).
3. **Impossible Differential & Boomerang / Rectangle Distinguishers:**
   - **Impossible Differentials:** Automated search over unit/truncated input-output pairs $(\Delta_{\text{in}}, \Delta_{\text{out}})$ where forward and backward propagation yield `UNSAT` in SAT/SMT/MILP, confirming probability $0$.
   - **Boomerang & Sandwich Attacks:** Models $E = E_1 \circ E_m \circ E_0$ using the **Boomerang Connectivity Table (BCT)** (Cid et al.) for the middle switching layer $E_m$, preventing incompatible boomerang trails and optimizing combined probability $p^2 q^2 r$.
4. **Rotational-XOR (RX) Cryptanalysis for ARX:**
   - Encodes the Ashur–Liu RX-differential probability formula through modular addition (`rx_dp+`) in `Bitwuzla` (`QF_BV`) and SAT, accounting for rotation-invariant differences and round-constant injection corrections for SPECK, ChaCha, and SipHash.
5. **Integral / Division-Property Trails:**
   - Implements bit-based **Division Property** (Todo / Xiang et al. MILP encoding) modeling `COPY`, `XOR`, `AND`, and S-box ANF propagation to automatically detect balanced output bits (integral distinguishers) after $r$ rounds.
6. **Statistical & Avalanche Battery (NIST SP 800-22 Style):**
   - Pure-Rust, SIMD-friendly implementation of core NIST SP 800-22 tests (Frequency/Monobit, Block Frequency, Runs, Longest Run of Ones, Binary Matrix Rank, Spectral/DFT, Non-Overlapping Template, Linear Complexity, Serial, Approximate Entropy, Cumulative Sums) plus **Strict Avalanche Criterion (SAC)** and **Bit Independence Criterion (BIC)** heatmaps across reduced rounds.
7. **Outer Key-Recovery, Key-Bridging & Invariant Screening *(Phase 3–5)*:**
   - Extends bare inner distinguishers with **`Autoguess`**-style Guess-and-Determine / key-bridging reachability graphs and **`Zero`**-style unified outer key-recovery + inner distinguisher COP optimization ($E_{\text{before}} \circ E_{\text{dist}} \circ E_{\text{after}}$), plus fast **linear/quadratic invariant & subspace-trail screening** (catching Midori/PRINCE/CRAFT-class invariant collapses missed by single-trail active S-box bounds).

### 4.4 Lean 4 Certified Active S-Box & Trail Lower Bounds

A defining capability of ProofOven is turning solver UNSAT results into **machine-checked Lean 4 theorems** rather than trusting unverified solver logs:

```mermaid
flowchart LR
    IR["Bit/Word IR<br/>(R-round Cipher)"] --> ENC["Verified Encoder<br/>(CNF + Cardinality W < B)"]
    ENC --> CAD["CaDiCaL<br/>(--lrat proof output)"]
    CAD -- "SAT" --> WIT["Concrete Trail Witness<br/>(Re-verified on Cipher)"]
    CAD -- "UNSAT + .lrat" --> LEAN["Lean 4 Kernel<br/>(Std.Tactic.BVDecide.LRAT)"]
    LEAN --> THM["Machine-Checked Theorem<br/>(Active S-Boxes >= B)"]
```

- **SAT-to-LRAT Pipeline:** To certify "every non-zero $R$-round differential trail has $\ge B$ active S-boxes" (or weight $\ge W$), `po-sym-search` emits a DIMACS CNF instance together with a Lean 4 specification proving that any valid Bit/Word IR trail with $< B$ active S-boxes satisfies the CNF. **CaDiCaL** solves the CNF with native **LRAT** proof logging enabled. On `UNSAT`, `po-lean-cert` invokes Lean 4’s kernel-verified LRAT checker (`Std.Tactic.BVDecide.LRAT` / `bv_decide` reflection) to discharge the theorem with zero trusted solver TCB.
- **MILP Search → SAT-LRAT Certification Pipeline:** Because `HiGHS` uses floating-point (`f64`) simplex and branch-and-bound trees do not reduce to single exact rational Farkas duals without fragile rationalization, ProofOven uses a clean two-step architecture: **`HiGHS` MILP** rapidly discovers the tight minimum active S-box count $B$ (and upper-bound trail witness), and **`CaDiCaL` SAT (`--lrat`)** certifies `UNSAT` for weight $< B$, checked directly in Lean 4 via `Std.Tactic.BVDecide.LRAT` (`theorem MinTrailActiveSBoxes ≥ B`). This keeps floating-point tolerances completely out of the TCB while clearly labeling the theorem as a single-characteristic / Markov trail bound.

---

## 5. Pillar 3: Protocol-Level Falsification & Attack Synthesis (`po-proto-falsify`)

Targets multi-round cryptographic protocols, zero-knowledge proofs, MPC/PSI protocols, and claimed security reductions before or alongside formal proof attempts.

### 5.1 Dual Verification & Falsification Architecture

1. **Bounded Model Checking (BMC) + SMT (`Z3` / `cvc5`):**
   - Unrolls $k$ concurrent sessions of a Protocol IR specification with a symbolic Dolev–Yao network adversary, fresh nonce/key generation, and algebraic equational theories (DH commutativity, XOR, homomorphic/malleable ciphertexts, bilinear pairings).
   - Encodes security properties (secrecy, injective agreement/authentication, soundness, replay resistance) as negated reachability assertions.
   - When `SAT`, extracts a **concrete minimal attack trace** (exact message interleaving, adversary substitutions, and term derivations) and re-simulates it against the protocol executable semantics.

2. **Unbounded Symbolic Trace Search (Tier 0 Clean-Room Rust Horn-Clause & Stateful MSR Engine — Phase 5):**
   - **No User-Facing Tamarin / ProVerif Runtime IPC:** ProofOven implements its own clean-room pure-Rust symbolic engine (Horn-clause saturation first, then stateful MSR). Tamarin and ProVerif are used **strictly in dev/CI** as differential accuracy & speed benchmarks.
   - **Horn Clause Engine (Phase 5a):** Compiles Protocol IR to first-order Horn clauses over attacker knowledge `attacker(M)` and protocol events `event(e)`, running ordered resolution with saturation to detect unbounded-session secrecy/correspondence violations.
   - **Stateful Multiset Rewriting (MSR) Engine (Phase 5b):** Compiles stateful protocols (mutable replay caches, counters, epoch keys, multi-round PSI/MPC state machines) to labeled MSR rules `[L] --[A]-> [R]` with backward constraint solving and induction heuristics, enabling exact reasoning over **stateful replay** and **freshness** across arbitrary session counts.

### 5.2 Concrete Automated Vulnerability Detectors

| Detector | Target Bug Class | Detection Mechanism & Synthesized Artifact |
| :--- | :--- | :--- |
| **`ReplayDetector`** | Replay attacks (e.g., **non-replay-resistant PSI-CA**) | Multi-session MSR / BMC unrolling with persistent server state: checks whether replaying a previously observed client message $m_1$ into session $s_2$ (after server set update $S_1 \to S_2$) is accepted and leaks $\Delta|X \cap S|$ or bypasses authentication. Emits a 2-session replay trace. |
| **`ReflectionDetector`** | Reflection & oracle-mirroring attacks | Symmetric-role BMC search testing if outbound challenge/message from initiator $A$ in session $s_1$ can be fed back to $A$ acting as responder in concurrent session $s_2$ to forge authentication. |
| **`FrozenHeartDetector`** | **Frozen Heart** (weak Fiat–Shamir transform) | Static dataflow + symbolic soundness check over ZKP / Sigma-protocol IR: verifies that the Fiat–Shamir hash transcript absorbs *all* public statement inputs $x$, CRS/parameters, and prover first-round commitments $a$ prior to challenge $c = H(\dots)$. If any public input or commitment is omitted, synthesizes an explicit forging adversary trace (e.g., choosing $c, z$ first and solving for $a$ or choosing malicious $x$ post-challenge). |
| **`MalleabilityDetector`** | Ciphertext / signature / commitment malleability | Equational theory rewrite rules for textbook RSA, ElGamal, unauthenticated CBC/CTR, ECDSA $(r, -s \bmod n)$, and homomorphic commitments; checks if adversary can derive a distinct valid message $m' \neq m$ accepted by honest verifier without knowing secrets. |
| **`NonceReuseDetector`** | Nonce reuse, missing domain separation, biased nonces | Symbolic freshness & taint analysis verifying every signature/AEAD/ZKP invocation uses a distinct, freshly sampled nonce bound to session context. On detection, **hands off** to Pillar 1 (`po-nt-algebra`) to demonstrate concrete secret-key recovery via HNP/algebraic elimination. |
| **`MissingVerifyDetector`** | Missing `zkpVfy`, MAC/sig verification, or subgroup checks | Control-flow dominance + symbolic reachability checking that every untrusted proof/group element is dominated by `zkpVfy(vk, x, \pi) = \top` and prime-order subgroup validation before state update or output release. Synthesizes a malformed-proof acceptance trace. |
| **`ReductionFalsifier`** | **Broken security reductions & probability-bound bugs** (e.g., **reactive `PSI-CA` `1/4` guessing bug**) | Translates a claimed game-hop or reduction lemma from ProofOven’s Game IR into a finite-domain / small-parameter probabilistic model (exact rational probability via weighted model counting / SMT over finite sets). Searches for an adversarial strategy $\mathcal{A}$ and input distribution where the concrete distinguishing/guessing advantage strictly violates the claimed bound (e.g., $\Pr[\text{Guess}] = 1/4$ contradicting a claimed negligible bound or misstated $1/2$-vs-$1/4$ hybrid transition), returning a concrete counterexample adversary and exact rational probability witness before Lean 4 proof effort is wasted. |
| **`UnderConstrainedCircuitDetector`** *(Phase 3)* | **Under-constrained ZK circuits** (>70% of real `zkbugs` exploits) | **`Picus`-style** signal-determinism / weak-uniqueness verifier over `AlgLatQIR` R1CS/PLONKish relations using **`cvc5` `QF_FF`** finite-field SMT: searches for $(x, w_1 \neq w_2)$ with $C(x, w_1) = C(x, w_2) = 0$ and differing public/output wires, emitting a verified witness-collision counterexample (`E_ZK_UNDERCONSTRAINED`). |
| **`ConcurrentRosDetector`** *(Phase 3)* | **Concurrent linear-challenge / ROS attacks** (Blind Schnorr, naive 1-nonce MuSig2/FROST) | Checks multi-step `interactive oracle` protocols with `max_concurrency > 1` for linear challenge-response relations over $\mathbb{Z}_q$ lacking 2-nonce binding factors $\rho_i$, flagging **`E_PROTO_ROS_CONCURRENT_LINEAR`** and synthesizing a concrete small-$\ell$ Wagner $k$-sum forgery witness. |

---

## 6. Cross-Pillar Synergies & Verification Pipeline

Module 5’s three pillars are orchestrated as a closed-loop pipeline rather than isolated utilities:
- **Protocol $\to$ Number-Theoretic Handoff:** When `po-proto-falsify` detects nonce reuse, low-entropy nonces, small-subgroup elements, or textbook RSA in a protocol spec, it automatically instantiates a concrete target for `po-nt-algebra` (e.g., HNP lattice attack via `flatter`/`fplll` or Pohlig–Hellman) to produce an end-to-end key-recovery witness.
- **Symmetric $\to$ Algebraic Handoff:** For arithmetization-oriented primitives (Poseidon/MiMC), `po-sym-search` checks differential/linear/integral properties while `po-nt-algebra` runs interpolation and `msolve` Gröbner basis attacks on the same IR.
- **Falsification $\to$ Lean 4 Proof Loop:** Before ProofOven’s proof-synthesis module attempts a costly formal proof of a protocol or cipher bound, Module 5 runs a fast bounded falsification pass (configurable budget, e.g., 30–300 s). If a bug is found (e.g., missing `zkpVfy` or the reactive `PSI-CA` `1/4` reduction bug), the proof attempt aborts immediately with a concrete counterexample; if UNSAT is proven for a cipher bound, the LRAT/Farkas certificate feeds directly into Lean 4.

### 6.1 Open-World Extensibility: Modeling New Attacks & Detectors Without Forking the Compiler

Because cryptography constantly discovers *new* attack families, Module 5 exposes a **two-tier extensibility mechanism** mirroring `.oven`'s open-world `algebra` and `assumption` design:

1. **Tier 1 — Declarative User-Space `.oven` `detector` & `attack_model` Blocks *(Phase 3+)*:**
   - Researchers write custom static/SMT detectors and solver-backed attack templates directly in `.oven` (and share them via packages!) over `BitWordIR`, `AlgLatQIR`, or `ProtoIR`:
     ```oven
     detector NoSubgroupCheck on ProtoIR {
         match recv(_, elem: G) where !dominated_by(verify(in_prime_subgroup(elem))) =>
             emit E_PROTO_UNVALIDATED_GROUP_ELEM("Unvalidated group element accepted")
             with falsify_smt(elem.order == G::cofactor);
     }

     attack_model CicoFreeLunch on AlgLatQIR {
         target: SpongePermutation<Fq>;
         encode: polynomial_system(order = weighted_cico, skip_rounds = 1);
         solve:  backend("msolve");
         verify: reexecute_cico_preimage();
     }
     ```
2. **Tier 2 — Pluggable `AttackStrategy` & `DetectorPlugin` Registry *(Phase 3+)*:**
   - For novel heavy cryptanalytic algorithms (e.g., a new isogeny, lattice, or algebraic attack published in a future IACR paper), researchers register a Rust crate or sandboxed WASM/IPC plugin in `ProofOven.kitchen` (`[plugins.attacks]`) implementing `trait AttackStrategy` / `trait DetectorPlugin`. Plugins receive canonical `TypedIR`, may invoke any supervised Tier-1/2 solver (`Z3`, `cvc5`, `Bitwuzla`, `CaDiCaL`, `HiGHS`, `flatter`, `msolve`), and are automatically selectable via `oven attack --attack <name>` and `oven bake`.
   - **Invariant:** Every witness emitted by a custom `detector`, `attack_model`, or plugin still passes the **Zero-False-Positive Witness Re-Execution Gate** against `proofoven-eval` before a `🔥 BURNT` verdict is emitted.

### 6.2 Unified Output Schema & Strict Epistemic Horizon Receipts (`CryptanalysisReport`)
Every run emits a deterministic JSON/SARIF report and terminal receipt that **never** claims `"Secure"` from bounded cryptanalysis:
- `status`: `Broken { witness } | BoundCertified { theorem: MinTrailActiveSBoxes, assumptions: [MarkovSingleTrail, IndependentRoundKeys], lean_theorem, certificate_path } | NoAttackFoundWithinModel { model_horizon, searched_families, unmodeled_attack_classes, budget_exhausted }`
- `epistemic_disclaimer`: Explicitly lists searched round/session horizons (e.g., `r ≤ 6/20 rounds`, `k ≤ 3 sessions`) and unmodeled threat classes (e.g., nonlinear invariants, weak-key subspace trails, novel algebraic geometry breaks) to prevent false confidence.
- `verification`: Independent re-execution checksum confirming the witness reproduces on the target primitive/protocol.
- `repro_seed` & `solver_versions`: Exact versions of `flatter`, `fplll`, `G6K`, `cuso`, `msolve`, `HiGHS`, `CaDiCaL`, `Bitwuzla`, `Z3`, `cvc5`, and `Lean 4`.

### 6.3 Two-Mode `oven attack` Architecture — Structural vs. Targeted Concrete Instance Auditing *(Phase 3.5 / V1.6)*
To bridge design-time verification with concrete parameter and transcript auditing, `proofoven-cryptanalysis::targeted` (`#![forbid(unsafe_code)]`, `wasm32`-compatible) organizes `oven attack` into two complementary modes sharing the same `AttackWitness` and `EpistemicHorizonReceipt` contract:

- **Mode A — Spec & Structural Auditing (Phase 1–3b, Shipped):** Audits `.oven` protocols, `zk_tx`/circuits, ciphers, and reduction proofs before deployment (replay, missing `zkpVfy`, Frozen Heart, concurrent ROS, $\text{AC}^4$ $\mathbb{F}_p$/SAT under-constrained ZK, bad reductions, weak S-boxes, legacy primitives). Static AST heuristics honestly emit `reexecuted_verified: false`.
- **Mode B — Targeted Concrete Parameter & Trace Auditing (Phase 3.5):** Audits concrete instances (`RsaKey`, `RsaBroadcast`, `DiscreteLog`, `EcdsaHnp`, `SmallLwe`, `CustomSBox`, `CipherOracle`) extracted from:
  1. `.oven` constants, `sbox` tables, or `scenario` bindings via `--target <symbol>`,
  2. recorded `PartyView` simulation transcripts via `--from-trace <run.oventrace.jsonl>`,
  3. inline `--param <k=v>` overrides or a schema-validated `target.json` bundle (plus optional inline `.oven` `attack_target` blocks).
- **Dispatch & Zero-False-Positive Re-Verification:** Routes each `ConcreteTarget` to the existing pure-Rust `proofoven-lattice`, `proofoven-solver`, and `symmetric_trails` engines, requiring independent mathematical re-verification (`reexecuted_verified: true`) before emitting `BRK-RSA-WIENER`, `BRK-RSA-HASTAD`, `BRK-RSA-COPPERSMITH`, `BRK-RSA-GCD`, `BRK-DLP-SMALL`, `BRK-ECDSA-HNP`, `BRK-LWE-LATTICE`, `W_SYM_WEAK_SBOX`, or `CERT-LRAT`. Unbroken targets return exit `0` with dynamically populated `EpistemicHorizonReceipt` bounds reflecting the exact searched parameters.

### 6.4 Late-Horizon Concrete Cryptanalysis Backlog (Post-Phase-5 / Deferred; No Syntax Expansion)

These larger scopes are explicitly planned as pure-Rust library/engine extensions over the existing `ConcreteTarget`, witness, and horizon contracts; none requires new `.oven` grammar or additional mandatory build dependencies:

1. **Generic Multivariate Coppersmith Engine (`proofoven-lattice`, planned):**
   - Generalize the current univariate/bivariate small-root helpers into a parameterized multivariate small-root driver over `Z_N[x_1,...,x_k]` (monomial collection, shift-polynomial lattice construction, scaling, LLL/BKZ drivers, resultant/subresultant or linear-algebra root extraction).
   - Unlock full Ernst/Blomer–May partial-`d` families (beyond bounded MSB/LSB residue search), higher-degree affine linear-padded broadcast (`e > 9`), partial-`dp`/`dq` regimes for larger `e`, and structured-prime/Coppersmith variants.
   - **Verification gate:** every recovered root/candidate must pass independent exact modular equations; deterministic lattice-dimension/operation budgets; positive fixture matrix from constructed weak keys plus strong/negative controls whose horizons honestly record skipped bounds.

2. **Bounded Protocol/Spec Symbolic Checker (`proofoven-cryptanalysis`, planned):**
   - Add a bounded finite-session symbolic reachability checker over existing `.oven` `protocol`/`scenario` semantics and saved traces (no new syntax): Dolev–Yao term derivation, honest-party event traces, secrecy, authentication/injective agreement, replay, and correspondence queries.
   - Distinct from the Phase-5 Horn/MSR engine: this milestone is bounded and test-oriented, emitting concrete replayable counterexample traces and explicit bounded horizons; the Phase-5 engine remains the route to unbounded clean-room symbolic reasoning.
   - **Verification gate:** every emitted protocol witness is replayed through `proofoven-eval`/trace semantics; small-model exhaustive fixtures and cross-tool differential checks against Tamarin/ProVerif in dev/CI only; no “secure/unbounded” claim when no counterexample is found.

3. **Generic Symmetric Cipher Front-End (`proofoven-cryptanalysis`, planned):**
   - Lift the existing cipher-specific models into a generic SPN/Feistel/ARX/Sponge structure parser that lowers into the existing Bit/Word IR or SAT/MILP/QF_BV encoders. Reusable primitive definitions live in normal stdlib/JSON/`.oven` maps rather than new grammar.
   - Trails, boomerang/RX/division-property searches, and optimality certificates continue to use existing direct evaluation + SAT/LRAT verification paths.
   - **Verification gate:** model-translation differential tests against direct `.oven` cipher execution, published trail fixtures, LRAT-certified optimality tests, and mutation tests for malformed/unsupported structures.

4. **Moderate Factoring and External GNFS Boundary (planned):**
   - Add pure-Rust SIQS (self-initializing quadratic sieve) alongside shipped CFRAC/SQUFOF/ECM/Pollard-rho under deterministic operation and factor-base caps, with `BRK-RSA-SIQS` witness verification.
   - **GNFS is not planned as an internal core module:** it is a large, slow, hard-to-verify subsystem; keep it an explicit `unmodeled_attack_classes` entry or an optional isolated external-tool plugin/pack if future demand justifies it.

### 6.5 Verification Contract for Late-Horizon Scopes

- **Soundness:** every emitted attack witness is independently re-executed (`reexecuted_verified: true`), and every certified trail bound is checked by direct trail evaluation and/or Lean 4 LRAT verification.
- **Completeness/confidence:** failure to find a break reports deterministic searched/skipped bounds and unmodeled classes; no general completeness claim is made for lattice/Coppersmith/heuristic search.
- **Compatibility:** `#![forbid(unsafe_code)]`, `wasm32` compatibility, zero new mandatory crates/syntax, and deterministic seeds/operation budgets remain invariants.
- **Benchmark discipline:** SageMath, SymPy, OpenSSL, Tamarin, ProVerif, and other external tools are used only in dev/CI differential tests, never as runtime dependencies.

---

## 7. Implementation Roadmap & Benchmark Suite (Re-Synced with `ROADMAP.md`)

### Phase 2.5 — Hygiene & Legal Baseline
- Enforce `default = ["bundled-cadical", "bundled-highs"]` (`--no-default-features` = 100% pure Rust) and green `deny.toml` + `ACKNOWLEDGMENTS.md` + `THIRD_PARTY_NOTICES/`.

### Phase 3a — Clean-Room Estimators, Lattice Reduction & Symmetric Trail Engine (V1.3)
- Ship Tier 0 pure-Rust **`proofoven-estimators`** and **`proofoven-lattice`** (`L²` / recursive LLL / BKZ / Babai CVP / Coppersmith) inside `po-nt-algebra` (Håstad, Coppersmith, Franklin–Reiter, Wiener, Boneh–Durfee, Pohlig–Hellman, BSGS, Pollard-rho/Kangaroo, ECDSA HNP, Knapsack, LWE/NTRU).
- Build Bit/Word IR $\to$ MILP (bundled `highs`/`good_lp`) and SAT (bundled `rustsat-cadical`) compilers + `po-lean-cert` exporting `CaDiCaL` LRAT proofs to Lean 4 (`Std.Tactic.BVDecide.LRAT`).

### Phase 3b — Pure-Rust `proofoven-solver` (`QF_BV`), ZK/ROS Detectors & Extensible Plugins (V1.5 — Shipped)
- Ship pure-Rust **`proofoven-solver`** (`QF_BV` CDCL SAT+LRAT + bundled `CaDiCaL`/`HiGHS`) and optional **`@pack/smt`** (`Z3`/`cvc5`/`Bitwuzla`) IPC pack.
- Ship 3-tier $\text{AC}^4$ $\mathbb{F}_p$ + SAT `UnderConstrainedCircuitDetector`, `ConcurrentRosDetector`, and open-world `.oven` `detector`/`attack_model` & `AttackStrategy` plugin registry.

### Phase 3.5 — Targeted Concrete Instance & Trace Auditing + Docs/Website Sync (V1.6)
- Ship `proofoven-cryptanalysis::targeted` (`ConcreteTarget` extraction from `--target <symbol>`, `--from-trace <run.oventrace.jsonl>`, `--param <k=v>`, and `target.json`), independent witness re-verification (`reexecuted_verified: true`), dynamic `EpistemicHorizonReceipt` searched-bound reporting, new `BRK-*` diagnostic codes, and synced `docs/` + `website/` documentation.

### Phase 4 — Solver Theory Expansion & Cross-Tool Benchmarks (V2.0)
- Extend pure-Rust **`proofoven-solver`** to `QF_UFLIA` / `QF_LRA` / `QF_FF`.
- Run reproducible Nix+Docker cross-tool benchmarks (using `Tamarin` and `ProVerif` **strictly in dev/CI** as differential benchmarks).

### Phase 5 — Tier 0 Clean-Room Horn/MSR Engine & Optional Heavy Packs (V3.0+)
- Implement **Tier 0 clean-room Rust Horn-Clause + stateful MSR symbolic engine** (Horn-clause first, then stateful MSR; zero user-facing Tamarin/ProVerif runtime IPC).
- Enable optional Tier-2 IPC packs **`@pack/groebner`** (`msolve` CICO FreeLunch) and **`@pack/sieving`** (`G6K`, $\beta > 60$), plus `Autoguess`/`Zero` outer key-recovery & invariant screening.

### Phase 6 — Late-Horizon Concrete Cryptanalysis Extensions (Post-Phase-5 / Deferred, No Syntax Expansion)
- Implement the §6.4 late-horizon tracks after Phases 4–5: generic multivariate Coppersmith engine for full Ernst/Blomer–May partial-key-exposure and higher-degree broadcast families; bounded protocol symbolic checker (as a bounded precursor that can later feed the unbounded Phase-5 Horn/MSR engine); generic SPN/Feistel/ARX/Sponge cipher front-end over existing IR/stdlib paths; and pure-Rust SIQS with GNFS left as an explicit unmodeled/external boundary.
- Preserve the §6.5 verification contract and all core invariants (`#![forbid(unsafe_code)]`, `wasm32`, deterministic budgets, witness re-verification, no syntax/build bloat).

### End-to-End Validation Benchmark Suite
Every pillar is gated by automated regression tests against known cryptographic benchmarks:
- **Pillar 1:** Concrete Håstad ($e=3$), Coppersmith partial-$p$ (50% MSBs), Wiener ($d < N^{0.24}$), Boneh–Durfee ($d \approx N^{0.28}$), ECDSA HNP (4-bit MSB nonce leak over P-256 via pure-Rust `proofoven-lattice`), reduced-round MiMC/Poseidon interpolation & `@pack/groebner` (`msolve`) key recovery.
- **Pillar 2:** AES 4-round $\ge 25$ active S-boxes (Lean 4 certified), PRESENT/SKINNY/SPECK-32 optimal differential & linear trails matching published literature, ChaCha RX trails, Keccak/Ascon division-property integral distinguishers.
- **Pillar 3:** Needham–Schroeder-Lowe reflection/MITM, Frozen Heart weak Fiat–Shamir Schnorr/Plonk forgery, non-replay-resistant PSI-CA 2-session replay leak, missing `zkpVfy` acceptance trace, and automated falsification of the reactive `PSI-CA` `1/4` reduction guessing bug.
