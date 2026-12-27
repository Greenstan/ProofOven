# 05 — Security Proofs & Baking (`oven bake`)

ProofOven is designed so you can start with a fast whiteboard sketch and refine it all the way to a **Lean 4 kernel-certified, concrete bit-security proof** — without rewriting your protocol or silently introducing modeling gaps.

---

## 1. Progressive Formalization Levels (`L0` to `L3`)

Declare a file's rigor level with `level L0`..`level L3` (or override on the command line via `oven bake --level L3`):

| Level | Name | Permitted Constructs | What `oven bake` Checks |
| :---: | :--- | :--- | :--- |
| **L0** | **Sketch** | `sketch` opaque ops, opaque `type T`, asymptotic `negl(lambda)`, omitted `threat` | Syntax, basic types, mock execution, draft Overleaf LaTeX (`\PODraft`) |
| **L1** | **Runnable** | Concrete algebras/params, `threat`, `functionality`, `scenario` | Full `roast`/`sweep`/`trace`/`bigo`, Adequacy Gate warnings, bounded SMT + `ReductionFalsifier` (`🔥 BURNT` on attacks) |
| **L2** | **Outline** | `lemma`, `game H2 = H1 with:`, multi-case `proof`, `by admit(...)`, `by lean(...)` | Adequacy Gates 1–6, structural proof & bound ledger -> **`◐ PAR-BAKED`** if any `admit` remains, **`🔥 BURNT`** on broken hops |
| **L3** | **Certified** | Zero `sketch`, zero `admit`, zero `sorry`, concrete `refine` bounds, proven termination | Full Lean 4 kernel certificate + `#print axioms` audit + concrete bit-security -> **`✓ BAKED`** or **`⚠ BURNT (WEAK)`** |

---

## 2. Writing Paper-Scale Proofs: `lemma`, `game ... with:`, Multi-Case `proof`, `~>` Chains & `refine`

To keep multi-hop interactive proofs concise and readable, `.oven` provides five dedicated proof structuring tools:

1. **Reusable `lemma` declarations** — Factor out birthday bounds, single-round DDH re-randomization, or statistical TVD lemmas once and reuse them across hops.
2. **Incremental game-diff patching (`game H2 = H1 with:`)** — Express each hybrid game as a 2–5 line diff (`replace ... by ...` or `on recv(...)`) instead of copy-pasting the entire protocol.
3. **Multi-case `proof` blocks (`case honest:`, `case corrupt(C):`, `case corrupt(S):`)** — Cover completeness and every corruption scenario cleanly inside one theorem.
4. **Inline `~>` hop chains with `| loss:`** — Chain games visually with explicit proof strategies and explicit per-hop advantage loss.
5. **Automatic `check_bound` & concrete `refine`** — Verify the combined bound algebra against the theorem's `bound:` claim, then instantiate concrete parameters and security estimators.

### Proof Strategies (`by <tactic>`) & Arguments

| Strategy | Syntax & Arguments | When to Use |
| :--- | :--- | :--- |
| **`egg`** | `by egg (rule1, rule2, ...)` | Algebraic / structural equivalence discharged by `proofoven-rewrite` equality saturation (e.g., `group_exp_comm`, `bijective_reparam`, `rw_ro_lazy_eager`) |
| **`reduce`** | `by reduce Assump(args) using RedName \| loss: Adv(...)` | Computational game hop reduced to a declared assumption via reduction wrapper `RedName` |
| **`hybrid`** | `by hybrid r in 1..=N using lemma_or_prop \| loss: N * eps` | Multi-round or multi-instance hybrid argument lifting a single-step lemma across `N` iterations |
| **`bad_event`** | `by bad_event(flag) using bound_lemma \| loss: eps` | Identical-until-bad coupling (`prhl_identical_until_bad`); charges `Pr[flag]` via `bound_lemma` |
| **`stat_tvd`** / **`renyi`** | `by stat_tvd (lemma)` / `by renyi (alpha = 2)` | Statistical indistinguishability (birthday bounds, leftover hash lemma, lattice Rényi divergence) |
| **`qrom_o2h`** | `by qrom_o2h (punctured_set) \| loss: 2 * q_H * sqrt(p)` | Quantum Random Oracle One-Way-to-Hiding reprogramming bound under `QPT` |
| **`forking`** / **`tree_forking`** | `by forking (q_H)` / `by tree_forking (k)` | Rewinding / Forking Lemma extraction for Fiat-Shamir Sigma protocols and Bulletproofs |
| **`induct`** | `by induct r in 1..=delta` | Inductive invariant across stateful reactive rounds |
| **`sim_synth`** | `by sim_synth` | Delegates simulator construction to the CEGIS synthesizer (`--synthesize-sim`) |
| **`admit`** | `by admit("TODO: reason")` | Temporary L2 proof placeholder (produces `◐ PAR-BAKED`; forbidden at `L3` via `E_L3_ADMIT_FORBIDDEN`) |
| **`lean`** | `by lean("ProofOven.MyCustomTheorem")` | Escape hatch referencing a hand-proved Lean 4 theorem checked by `oven audit-axioms` |

### `refine` Block Parameters

| Field | Accepted Values | Purpose |
| :--- | :--- | :--- |
| **`profile:`** | Workload parameters (`delta = 1024, q_H = 2^40`) + `metric = br-fixed \| mw-workfactor` | Sets adversary query/round budget and concrete security accounting metric |
| **`target:`** | `classical <N> bits` and/or `quantum <N> bits` | Minimum provable bit-security (`lambda_prov < target` triggers `⚠ BURNT (WEAK)`) |
| **`params:`** | Concrete group/lattice/field bindings (`G = Curve.P384`, `MLKEM = 768`) | Instantiates symbolic `secparam` / `algebra` parameters |
| **`estimators:`** | Assumption-to-estimator mapping (`DDH(G) = PollardRho`, `MLWE(...) = CoreSVP`) | Selects the concrete cost model evaluated by `oven estimate` / `oven bake` |

### Complete Multi-Case Proof Example

```oven
lemma ro_collision_bound(q_H: Nat, delta: Nat, lambda: Nat)
  bound: Pr[RO_Collision(H, q_H + delta)] <= (q_H + delta)^2 / 2^(lambda + 1)
proof:
  by stat_tvd (birthday_bound)

lemma single_round_ddh_rerand
  assuming DDH(G)
  claim:   Real_Rerand(enc) ~= Ideal_DummyCt(enc)
  bound:   Adv(DDH(G))
proof:
  Real_Rerand
    ~> H_blind       by egg (group_exp_comm, bijective_reparam)
    ~> Ideal_DummyCt by reduce DDH(G) using Red_ElGamalRerand

theorem psica_malicious_security
  requires ZKP.KnowledgeSoundness, ZKP.HVZK
  assuming DDH(G), DLOG(G)
  threat   malicious static (1-of-2, PPT) in ROM(H)
  claim:   MultiRound_PSICA realizes F_MultiRound_PSI_CA
  bound:   delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda
proof:
  // Gate 5: Completeness / Non-Vacuity
  case honest(S, C):
    by egg (elgamal_hom_correct, zkp_complete)

  // Case 1: Malicious Client C
  case corrupt(C) using Sim_C:
    game H1 = Real(MultiRound_PSICA) with:
      replace H by LazyRO(H)
    game H2 = H1 with:
      on recv(c2s, (r, C_r, pi_C)):
        X_hat = ZKP.extract(pi_C)
        if not valid_witness(C_r, X_hat): bad_extract = true
    game H3 = H2 with:
      on query H(r, C_r):
        if (r, C_r) in ro_tab: bad_coll = true

    Real(MultiRound_PSICA)
      ~> H1            by egg (rw_ro_lazy_eager)
      ~> H2            by reduce ZKP.KnowledgeSoundness using Extract_C        | loss: Adv(DLOG(G))
      ~> H3            by bad_event(bad_coll) using ro_collision_bound         | loss: (q_H + delta)^2 / 2^(lambda + 1)
      ~> Ideal(Sim_C)  by hybrid r in 1..=delta using single_round_ddh_rerand  | loss: delta * Adv(DDH(G))

  // Case 2: Malicious Server S
  case corrupt(S) using Sim_S:
    game G1 = Real(MultiRound_PSICA) with:
      replace C.prove by ZKP.sim_prove
    game G2 = G1 with:
      replace C.encrypt_batch(X_r) by [ enc.encrypt(pk, 0) | _ in 1..=|X_r| ]

    Real(MultiRound_PSICA)
      ~> G1            by hybrid r in 1..=delta using ZKP.HVZK                 | loss: 0
      ~> G2            by hybrid r in 1..=delta using single_round_ddh_rerand  | loss: delta * Adv(DDH(G))
      ~> Ideal(Sim_S)  by reduce ZKP.KnowledgeSoundness using Extract_S        | loss: Adv(DLOG(G))

  check_bound max(case corrupt(C), case corrupt(S)) <= claimed_bound

refine psica_malicious_security:
  profile: delta = 1024, m_max = 64, q_H = 2^40, metric = br-fixed
  target:  classical 128 bits
  params:  G = Curve.P384
  estimators:
    DDH(G)  = PollardRho
    DLOG(G) = PollardRho
```

---

## 3. Model Adequacy Gates 1–6 (Anti-Shortcut Engine)

Before any proof search or Lean 4 certification runs, `oven bake` enforces **six mandatory Model Adequacy Gates** so proofs cannot cheat by proving the wrong theorem (see [Diagnostics Reference](../reference/diagnostics.md) and [Case Study: Multi-Round PSI-CA](../reference/case-study-psi-ca.md)):

| Gate | Name | What It Prevents | Diagnostic Code |
| :---: | :--- | :--- | :--- |
| **Gate 1** | **Stateful / Multi-Round Fidelity** | Collapsing a stateful multi-round reactive functionality `F` into a single-round stateless IND game | `E_ADEQ_STATEFUL_COLLAPSE` |
| **Gate 2** | **Protocol-to-Experiment Identity** | Hand-copying a simplified `Pi_toy` (dropping `zkpVfy`, domain tags, or checks) into the security experiment; enforces identical `BLAKE3(TypedIR)` digest | `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH` |
| **Gate 3** | **Primitive Capability & Oracle Hygiene** | Using `Soundness` when `Sim` calls `Extract` (`KnowledgeSoundness`), using classical `ROM` under `QPT`, inspecting `RO.query_list` in `QROM`, or colliding domain tags | `E_ADEQ_WEAK_PRIMITIVE`, `E_ADEQ_QUANTUM_RO_MISMATCH`, `E_ADEQ_QROM_CLASSICAL_INSPECT`, `E_ADEQ_DOMAIN_SEP_COLLISION` |
| **Gate 4** | **Simulator Isolation & Assumption Cone** | Simulator reading honest private inputs/randomness, undeclared transitive assumptions, or quantum-broken assumptions (`DDH`/`RSA`) under PQ threat without a hybrid `\|` combiner | `E_ADEQ_SIM_ISOLATION_VIOLATION`, `E_ADEQ_UNDECLARED_ASSUMPTION`, `E_ADEQ_QUANTUM_BROKEN_ASSUMP` |
| **Gate 5** | **Non-Vacuity & Completeness** | Trivially secure protocols that always abort (`abort`) or never deliver valid `F` outputs in honest execution; also checks termination of Las Vegas loops at L3 | `E_ADEQ_VACUOUS_PROTOCOL`, `E_LEAN_TERMINATION_UNPROVED` |
| **Gate 6** | **Cohort Thresholds & Mobile Corruption** | Declaring a `cohort` corruption `threshold >= size`, or declaring a `Mobile(...)` adversary threat without a proactive `on_heal(...):` epoch-refresh hook (and warns when `on_heal` performs no fresh randomness or resharing) | `E_COHORT_THRESHOLD_EXCEEDS_SIZE`, `E_ADEQ_MOBILE_MISSING_ON_HEAL`, `W_MOBILE_ON_HEAL_NO_REFRESH` |

---

## 4. `oven bake` Verdicts & Exit Codes

Every `oven bake` invocation terminates in one of seven deterministic, formal verdicts (consistent across terminal cards, `--format json`, `--format sarif`, and CI exit codes):

| Verdict | Badge | Formal Meaning | Exit Code |
| :--- | :--- | :--- | :---: |
| **`BAKED`** | `✓ BAKED` | **L3 Certified Secure:** zero `admit`, Lean 4 kernel verified, `#print axioms` clean, Gate 5 non-vacuity passed, and either IT (`eps = 0` / stat `>= target`) or Computational with `lambda_prov >= target` (classical & quantum when `--quantum`) | `0` |
| **`PROOFED`** | `◌ PROOFED` | **Runs Clean, Not Certified:** no attack, broken hop, or adequacy failure found, but the run is not an L3 bake with a verified Lean 4 certificate (L0–L2 file, `--no-lean`, or no Lean workspace). The JSON `uncertified_reason` field says why | `0` (`2` with `--strict`) |
| **`PAR-BAKED`** | `◐ PAR-BAKED` | **Valid L2 Outline:** Adequacy Gates 1–6 passed, checked hops & bound algebra valid, zero attacks found, but `>= 1` open `admit` remains | `0` (`2` with `--strict`) |
| **`UNDERBAKED`** | `◔ UNDERBAKED` | **Inadequate Model or Budget Exhausted:** Blocked by Adequacy Gates 1–6, missing assumption, or solver budget timeout (`Inconclusive`) | `3` |
| **`BURNT (WEAK)`** | `⚠ BURNT (WEAK)` | **Weak / Marginal Bit-Security:** Proof is valid, but concrete classical or quantum `lambda_prov < target` (e.g., under-sized parameters or non-tight `q_H`/`delta`/forking tightness collapse) | `4` |
| **`BURNT`** | `🔥 BURNT` | **Broken Protocol or Falsified Reduction:** Independently re-executed concrete `AttackWitness`, `ReductionFalsifier` counterexample (e.g., invalid `1/4` guessing reduction), failing reduction hop, or Lean kernel rejection | `5` |
| **`RAW`** | `✗ RAW` | **Compilation / Static Typing Error:** Syntax error, type mismatch, linear qubit cloning, constant-time violation, or `E_PROOF_IMPURE_IO` | `1` |

When a protocol is **`BURNT`** or **`UNDERBAKED`**, `oven bake` prints a full **Burnt Forensics** report showing the exact failing game-hop edge, the root cause (capability gap, secret escape, falsified inequality, or attack witness), a one-line `oven trace ... --tui` replay command, and a concrete cryptographic repair recipe.

---

## 5. `Owl`-Style Info-Flow Pre-Pass, CEGIS Simulator Synthesis & Lean 4 Certifying Core

### 5.1 Fast `Owl`-Style Information-Flow Pre-Pass (`E_INFOFLOW_SECRET_LEAK`)

Before invoking heavy game-hop rewrites or Lean 4 certification, `oven bake` runs a fast static security-label / taint pre-pass modeled on `Owl` (tracking `Secret`, `Public`, and `Declassified` labels across protocol state, transcripts, and `send`/`output` channels). Any un-blinded or un-declassified secret flowing to a public channel or adversary-observable output is rejected immediately with **`E_INFOFLOW_SECRET_LEAK`** along with the taint path and a `declassify(...)` or blinding repair hint.

### 5.2 Automated CEGIS Simulator Synthesis (`oven bake --synthesize-sim`)

For simulation-based theorems (`claim: Pi realizes F`) where an explicit `simulator` block has not yet been written, pass **`--synthesize-sim`** to invoke ProofOven's Counterexample-Guided Inductive Synthesis (CEGIS) loop:

```bash
oven bake protocol.oven --synthesize-sim
```

The synthesizer generates candidate simulator skeletons matching the adversary's interface and oracle views, checks simulator isolation (Gate 4) and transcript indistinguishability against counterexample traces, and emits a ready-to-audit `.oven` `simulator` block.

### 5.3 Lean 4 Kernel, 120-Rule Rewrite Soundness, Isolated `ProofOven.Quantum` & Pure-Rust Solvers

ProofOven's pure-`Init`, zero-`sorry` Lean 4 kernel (`lean/ProofOven/`) ships with zero Mathlib build dependency and is audited by `oven audit-axioms`:

- **`ProofOven.Metatheory.RewriteSoundness`** ([`lean/ProofOven/Metatheory/RewriteSoundness.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Metatheory/RewriteSoundness.lean)): Verified **120/120 Lean-verified rewrite rules** (1-to-1 bijection between `proofoven-rewrite` and Lean 4 soundness lemmas), **230 theorems**, **0 `sorry`**, and **0 custom axioms** audited clean under `oven audit-axioms` (only `propext`, `Classical.choice`, and `Quot.sound`), with **~15 ms** E-graph equality saturation.
- **`ProofOven.Kernel.PRHL`** ([`lean/ProofOven/Kernel/PRHL.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/PRHL.lean)): pRHL coupling combinators over `FinSPMF` discrete sub-distributions (`Coupling`, `prhl_refl`, `prhl_symm`, `prhl_trans`, `prhl_seq`, `prhl_bijection`, `prhl_identical_until_bad`, `prhl_frame`).
- **`ProofOven.Kernel.HopProof` (Structured Certificate Hop Evidence)** ([`lean/ProofOven/Kernel/HopProof.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/HopProof.lean)): Pure-`Init` Tier-A mechanized certificate verifier (`checkHopChain`, `hop_chain_bound_sound`) checking exact rational + symbolic bound dominance (`RatBound`) and deep-embedded `CryptoStep` traces against the 120-rule manifest. Every non-rewrite hop carries a typed `HopEvidence` payload validated by `HopEvidence.isValidFor`:
  - **`BadEventEvidence`** — records `badFlag`, `identicalOutside`, and exact `prBadBound ≤ hopLoss` for identical-until-bad couplings.
  - **`StatisticalEvidence`** — records a machine-checkable `StatMethod` (`totalVariation`, `leftoverHashLemma`, `schwartzZippel`, `birthdayBound`, `lagrangeInterp`, `smearing`, or `custom`), `detail`, and `distanceMax ≤ hopLoss`.
  - **`ReductionEvidence`** — records `assumptionName`, `adversaryName`, positive `advantageFactor`, and `reductionLossTerm ≤ hopLoss`.
  - **`QromO2hEvidence`** — records `O2hVariant` (`standardO2h`, `semiClassicalO2h`, `doubleSidedO2h`, `measureAndReprogram`), `queryCount > 0`, `detail`, and `extractBound ≤ hopLoss`.
- **`ProofOven.Kernel.AsyncUC` (Tier-A Re-Entrant Asynchronous UC)** ([`lean/ProofOven/Kernel/AsyncUC.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/AsyncUC.lean)): Pure-`Init` Tier-A kernel module with **24 theorems**, **0 `sorry`**, and **0 custom axioms**. Formalizes session-multiplexed asynchronous reactive machines (`SessionId`, `PartyId`, `ActivationToken`, `CoinTape`, `Sched`, `AsyncMachine`, `AsyncEnv`, `AsyncUC_Realizes`) with mechanized proofs of reflexivity (`async_uc_refl`), transitivity (`async_uc_trans`), **Canetti's dummy-adversary equivalence (`async_uc_dummy_adversary`)**, the **Universal Composition theorem (`async_uc_composition_theorem`, `ε₁ + ε₂`)**, and **multi-session concurrent hybrid composition (`async_uc_multi_session_hybrid`, `m * ε`)**.
- **`ProofOven.Kernel.TreeForking`** ([`lean/ProofOven/Kernel/TreeForking.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Kernel/TreeForking.lean)): General forking and multi-way tree-forking extraction lemmas (AFK21 / BN06) for Fiat-Shamir Sigma protocols, multi-signatures, and Bulletproofs.
- **`ProofOven.DensitySem` (Layer-2 Finite-Dimensional Density-Operator Semantics, Isolated Tier-B)** ([`lean/ProofOven/DensitySem.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/DensitySem.lean)): Strictly isolated from `ProofOven.Kernel` (zero Mathlib imports), proving **97 theorems** with **0 `sorry`** and **0 custom axioms** (standard Lean 4 axioms only). Formalizes exact signed/non-negative rational density states (`DensityState d`), square matrices (`SqMatrix d`), trace-preserving `KrausChannel d` superoperators, exact $L_1$ trace distance (`traceDist`) metric laws and post-processing contractivity (`cq_post_processing_non_expansive`), and pure-state/cq Gentle-Measurement lemmas — completely discharging **Semi-Classical O2H (`sc_o2h_density_sound`)**, **Unruh O2H (`unruh_o2h_density_sound`)**, Fujisaki–Okamoto KEM IND-CCA (`fo_kem_cca_density_discharge`), and the finite-key **BB84 composable trace-distance bound (`bb84_composable_trace_dist_bound`)**.
- **`ProofOven.Quantum` (Isolated Tier-B)** ([`lean/ProofOven/Quantum.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Quantum.lean)): Strictly isolated from `ProofOven.Kernel` (never imported by the classical kernel; zero Mathlib imports, zero `sorry`). Models discrete `QReg n` linear registers and projective measurement probability conservation, Layer-1 QROM One-Way-to-Hiding interfaces (`qrom_semiclassical_o2h_axiom`, `qrom_unruh_o2h_axiom`, discharged axiom-free in Layer-2 `ProofOven.DensitySem`) with certified Fujisaki–Okamoto (FO) implicit-rejection KEM IND-CCA bounds (`fo_qrom_ind_cca_bound`, `mlkem_fo_qrom_depth_monotone`), and well-founded induction for Nova / IVC recursive folding soundness (`ivc_folding_inductive_sound`, `ivc_check_bound_sound`) with **0 `sorry`** and **0 custom axioms**.
- **Static Linear Quantum No-Cloning Check (`E_TYPE_LINEAR_USE_AFTER_MOVE`):** Before proof search or evaluation, `proofoven-ir` enforces linear ownership on `Qubit`, `QReg`, and linear `Note` variables — rejecting any attempt to clone, double-measure, `copy(reg)`, pass `(q, q)` / `CNOT(q, q)`, or send the same quantum state to multiple parties with **`E_TYPE_LINEAR_USE_AFTER_MOVE`** (`✗ RAW`).
- **`ProofOven.Measure` (Isolated Tier-B)** ([`lean/ProofOven/Measure.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Measure.lean)): Strictly isolated Tier-B measure-theoretic library (never imported by `ProofOven.Kernel`) supporting Differential Privacy (DP) composition and CKKS approximate-arithmetic noise bounds.
- **`ProofOven.Interop.EcosystemBridges`** ([`lean/ProofOven/Interop/EcosystemBridges.lean`](https://github.com/Greenstan/ProofOven/blob/main/lean/ProofOven/Interop/EcosystemBridges.lean)): Typed zero-`sorry` interop interfaces connecting ProofOven certificates to the broader Lean 4 cryptographic verification ecosystem:
  - **`VCVio`** ([`Verified-zkEVM/VCVio`](https://github.com/Verified-zkEVM/VCVio), `OracleCompBridge` / `VCVioOracleSpec`) — Projects `Interface` + `GradedComp` into oracle-query-bounded VCVio specs.
  - **`SampCert`** ([`leanprover/SampCert`](https://github.com/leanprover/SampCert), `DiscreteGaussBound`) — Composable discrete Gaussian sampling and additive TVD bounds.
  - **`CompPoly`** (`PolyEvalBridge`) — Univariate polynomial evaluation over `Z / pZ`.
  - **`ArkLib`** ([`Verified-zkEVM/ArkLib`](https://github.com/Verified-zkEVM/ArkLib), `R1csSoundnessBridge`) — Typed R1CS / arithmetization soundness bridge for ZK circuits.
- **Pure-Rust `proofoven-solver` & Bundled Backends:** Built-in Tier-0 solver theories covering **`QF_BV`** (bitvectors), **`QF_LRA`** (linear real arithmetic), **`QF_UFLIA`** (uninterpreted functions + linear integer arithmetic), and **`QF_FF`** (finite fields), alongside bundled permissive **`CaDiCaL`** (SAT/LRAT) and **`HiGHS`** (MILP/LP) engines.

## Further Reading

- [Victor Shoup — Sequences of Games: A Tool for Taming Complexity in Security Proofs (ePrint 2004/332)](https://eprint.iacr.org/2004/332)
- [Bellare & Rogaway — Code-Based Game-Playing Proofs and the Security of Triple Encryption (ePrint 2004/331)](https://eprint.iacr.org/2004/331)
- [Brzuska et al. — State Separation for Code-Based Game-Playing Proofs (ASIACRYPT 2018 / ePrint 2018/306)](https://eprint.iacr.org/2018/306)
- [Willsey et al. — egg: Fast and Extensible Equality Saturation (POPL 2021)](https://egraphs-good.github.io/)
- [Gancher et al. — Owl: Compositional Verification of Security Protocols via an Information-Flow Type System (IEEE S&P 2023)](https://github.com/secure-foundations/owl)
- [Lean 4 Theorem Prover](https://lean-lang.org/)

Next: [06 — Cryptanalysis & Benchmarking](06-cryptanalysis-and-bench.md).
