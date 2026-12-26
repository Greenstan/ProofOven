# ProofOven — Long-Vision Plan, Priority Tiers & Execution Timeline

> **Guiding Principle:** Build the full, open-world architecture cleanly on paper (Modules 01–08), **but execute by nailing the Researcher Daily-Driver Loop first**—shipping real value to cryptographers in Months 1–9 before expanding into symmetric cryptanalysis, PQC/QROM, the Visual Studio GUI, and exotic frontier primitives.

---

## 1. Researcher-First Workflow: Progressive Formalization (L0 → L3)

To ensure cryptographers actually *use* ProofOven during active paper design—rather than avoiding it until after submission—every `.oven` project moves smoothly through four opt-in rigor levels:

| Level | Mode | What the Researcher Writes | What ProofOven Gives Back Immediately |
| :--- | :--- | :--- | :--- |
| **L0** | **Whiteboard Sketch** | Rough multi-party pseudocode, opaque `sketch_op` boxes, asymptotic `negl(λ)` placeholders | Instant mock execution, per-party view trace, and clean **Overleaf-ready draft LaTeX** (`\input{oven_gen/...}`, marked `\PODraft`) |
| **L1** | **Runnable & Sanity-Checked** | Concrete algebra/parameters + corruption model + ideal functionality `F` | Deterministic & Rayon parameter sweeps, subcomponent step-by-step trace, **warning-mode** Adequacy Lints + bounded SMT falsifier (replay, Frozen Heart, missing `zkpVfy`) |
| **L2** | **Proof Outline (Top-Down)** | Hybrid sequence `Real (H₀) ~ H₁ ~ ... ~ Ideal` with `admit_hop` allowed on standard steps | Validates global reduction structure, checks asymptotic or concrete bound algebra (catches dropped terms & broken `1/4` reductions in seconds), emits **crypto-native repair diagnostics** |
| **L3** | **Fully Certified** | Zero `admit_hop`; all hops discharged by `egg` rewrites, CEGIS, or Lean 4 tactics | Machine-checked **Lean 4 certificate**, concrete classical/quantum bit-security & tightness gap, and camera-ready verified LaTeX |

### Four Adoption Accelerators Built Into the Core Loop
1. **Asymptotic-to-Concrete Refinement:** Start with `PPT` / `negl(λ)` (CRYPTO/EUROCRYPT style) and refine to concrete `(t, q, ε)` bounds (CCS/USENIX style) only when sizing parameters.
2. **Cryptographic Repair Diagnostics:** Diagnostics speak crypto, not raw type theory (e.g., *"Simulator `Sim_L` needs `β` to invoke `F.Report(β)`, but `Ψ_L` only proves `Soundness`—upgrade to `KnowledgeSoundness`?"*).
3. **Overleaf-First LaTeX Fragments:** Emit clean, human-readable `\input{oven_gen/fig4_protocol.tex}` files so co-authors who never install ProofOven can still compile the paper in Overleaf.
4. **Zero False Positives from Day 1:** Every release must hold a 100% kill-rate on the soundness mutation suite (`MUT-*`) so a broken protocol/proof can never receive an L3 certificate.

---

## 2. Priority Split: Core Loop Essentials vs. Phase 2 vs. Nice-to-Haves

| Dimension | **Tier 1: Core Loop & Essentials (V0.1–V1.0)** | **Tier 2: Phase 2 Platform (V1.5–V2.0)** | **Tier 3: Long-Term Vision & Nice-to-Haves (V2.5–V3.0+)** |
| :--- | :--- | :--- | :--- |
| **Language & IR (M01)** | `.oven` parser/CST, `ProtoIR` + core `AlgLatQIR` (fields, groups, polynomials), Progressive L0–L3, asymptotic & concrete bounds | Full `BitWordIR` (S-boxes, ARX, `GF(2^n)`), Lattice/Module ring types (`ML-KEM`), linear quantum types (`QReg`, `QROM`) | Open-world macro/plugin DSL, full `DP<ε,δ>` PPML tensors, reified circuits for `iO`, exotic cost grades (`DepthBounded` VDFs) |
| **Stdlib & Assumptions (M02)** | OTP, Shamir SS, PRF/PRP, Hash/RO, ElGamal, Threshold Exp-ElGamal, Pedersen, Σ-Protocols, Fiat–Shamir, Bulletproofs/Σ-Bullets interface, `F_I-PSI-CA`, `F_OT`, core assumptions (`DDH`, `DLOG`, `IND-CPA`, `ZK`, `KnowledgeSoundness`) | AES, DES, ChaCha20, SPECK, SHA-2/3, Ascon, Poseidon2 (with DDT/LAT/MILP encodings), RSA-OAEP/PSS, BLS12-381, ML-KEM/ML-DSA/SLH-DSA, `LWE`/`MLWE`/`SIS`/`RSA` assumptions | Full 34+ assumption implication graph, TFHE/BFV/CKKS, Groth16/PLONK/STARKs/Nova, RSW TLP, VDFs, `iO`/FE/ABE, federated signed `SecSemVer` package registry |
| **Execution & LaTeX (M03)** | Multi-party runner (Honest, Semi-Honest, Malicious; Static), seeded RNG, Rayon sweeps, full `PartyView` + RO transcript, CLI step-through trace, clean Overleaf `cryptocode` fragments | Covert/Fail-Stop/Adaptive corruptions, checkpointed time-travel debugger (Arrow/Parquet), S-box/round trace zoom, TikZ sequence & dataflow diagrams, CI lockfile check | Compressed-oracle QROM simulator, live trace-overlaid TikZ attack figures, multi-session concurrent UC scheduler |
| **Prover & Complexity (M04)** | Model Adequacy Gate (anti-shortcut), Scenario Matrix, `egg` E-graph rewrites (IT blinding, framing, lazy RO, assumption matching), $\delta$-round hybrid lifter, minimal Lean 4 reactive core, concrete tightness algebra + Pollard-$\rho$/GNFS estimators | CEGIS simulator synthesis, bidirectional `VCVio` bridge, `lattice-estimator` (`RC.BDGL16` & quantum Core-SVP), QROM Layer 1 (Unruh & Semi-Classical O2H), automated 128/192/256-bit parameter synthesis | Layer-2 `DensitySem.lean` quantum cq-state/Kraus metatheory discharging O2H axioms, `CryptographicEstimators` (SD/LPN/MQ), Rényi divergence bounds |
| **Cryptanalysis (M05)** | Protocol Falsifier (Bounded SMT for replay, missing `zkpVfy`, Frozen Heart, nonce reuse, finite-domain `ReductionFalsifier` catching I-PSI-CA `1/4` bug) | Symmetric MILP/SAT/SMT trail engine (`HiGHS`, `CaDiCaL`, `Bitwuzla`) + Lean 4 LRAT active S-box lower bounds; Key/Value suite (CRT/Håstad, Coppersmith, Wiener, DLOG, `flatter`/`fplll` HNP) | Unbounded Horn/MSR engine (ProVerif/Tamarin parity), `msolve` Gröbner/XL attacks on Poseidon/MiMC, boomerang/BCT/RX/division-property trails, NIST SP 800-22 battery |
| **Runtime & Interop (M06)** | Core Rust workspace (`syntax`, `ir`, `eval`, `rewrite`, `prover`, `lean-bridge`, `latex`, `cli`), `salsa` incremental queries, `Z3` + Lean 4 bridge, `deny.toml` MIT/Apache-2.0 hygiene | Supervised IPC worker pools for Tier-2 LGPL/GPL tools (`flatter`, `fplll`, `lattice-estimator`, `HiGHS`/`CaDiCaL`), `pulp` SIMD sweep kernels, `rtrb` trace rings | Optional Rust codegen → `Charon` → `Aeneas` → Lean 4 implementation verification, BYOL Gurobi `.mps` export, VS Code LSP extension |
| **Rich CLI & TUI (M06 · `oven`)** | Rich TrueColor `oven` (`proofoven`) CLI (`miette`/`ariadne`/`comfy-table`/`indicatif` + `ratatui` `--tui`): `init`, `compile` (IR/Lean), `check` (`--watch`), `fmt`, `lint`, `run`, `sweep`, `trace --tui`, `latex --check`, flagship **`oven bake`** (`✓ BAKED` / `◐ PAR-BAKED` / `◔ UNDERBAKED` / `⚠ BURNT (WEAK)` / `🔥 BURNT` / `✗ RAW` + hop/assumption autopsy & repair recipes), `test`, `mutate`, `audit-axioms`, `doctor`, JSON/SARIF | Full **`oven attack`/`burn`** (symmetric color-block S-box heatmaps + Pillar 1 key/lattice recovery), **`oven estimate --synthesize-params --plot`** (PQC Braille bit-security curves), `oven workers` pool control, `oven bench`, `oven studio` GUI launcher | **`oven compile --emit rust --verify-aeneas`** (verified Rust codegen), **`oven exotic-scorecard`**, and **`oven verify-artifact`** (conference artifact reviewer CLI & verification badges) |
| **GUI Studio (M07)** | *Rich `oven` CLI + `ratatui` `--tui` + VS Code syntax highlighting (desktop GUI deferred to Phase 4 to protect core velocity)* | **Tauri 2 Desktop Studio:** Library Browser, Time-Travel Subcomponent/Party View Debugger, Proof DAG & Game-Hop Diff Viewer, Bit-Security Curve Plotter, Live LaTeX Preview | Full 2-way CST-synced Circuit & Protocol Node Composer (React Flow), clickable Active S-Box Cryptanalysis Heatmap, collaborative web/review artifact viewer |
| **Test & Benchmark Suite (M08)** | Lean 4 `RewriteSoundness` + `AxiomAudit`, 14 mandatory mutation operators (100% kill-rate), core KATs, Broken/Weak/Strong core pack (incl. I-PSI-CA, OTP, Shamir, ElGamal, Schnorr) | Full 56-case Broken/Weak/Strong suite (DES/AES/ChaCha/RSA/ECDSA/ML-KEM), Nix+Docker cross-tool benchmark harness vs. EasyCrypt/SSProve/VCVio/Cryptol/CLAASP/Tamarin | Full 24-protocol Exotic Completeness Suite (0–20 scorecard: VDFs, QKD, Quantum Money, Mahadev CVQC, iO, Path ORAM, Double Ratchet, MLS, FROST, PPML, Nova) |

---

## 3. Multi-Year Execution Timeline

```mermaid
flowchart LR
    P0["Phase 0\nMonths 1–2\nSkeleton & .oven L0–L1"] --> P1["Phase 1\nMonths 3–5\nCore Exec, Views,\nOverleaf LaTeX & Falsifier"]
    P1 --> P2["Phase 2 (V1.0)\nMonths 6–9\nAdequacy Gate, L2–L3 Prover,\nLean Core & I-PSI-CA Certified"]
    P2 --> P3["Phase 3 (V1.5)\nMonths 10–14\nSymmetric MILP/SAT,\nKey/Lattice Cryptanalysis &\nPQC Complexity"]
    P3 --> P4["Phase 4 (V2.0)\nMonths 15–19\nTauri 2 Visual Studio,\nQROM/O2H & Cross-Tool\nBenchmarks"]
    P4 --> P5["Phase 5 (V3.0)\nMonths 20–30+\nExotic 24-Protocol Suite,\nAeneas Codegen, Registry &\nConference Review Hub"]
```

### Phase 0 — Core Skeleton, Rich `oven` CLI & L0 Sketch Mode *(Months 1–2 | Essential)*
* **Build:** Rust workspace (`proofoven-syntax`, `proofoven-ir`, `proofoven-cli`), Lean 4 Lake project, `.oven` CST parser, `ProtoIR` + basic `AlgLatQIR`, `salsa` incremental DB, L0 `sketch_op` support, and the rich **`oven`** CLI foundation (`clap`, `miette`/`ariadne`, `owo-colors`, `comfy-table`: `oven init`, `oven compile --emit ir`, `oven check --watch`, `oven fmt`, `oven lint`, `oven doctor`, `--format json`).
* **Go/No-Go Gate:** `oven compile` parses and typechecks `OTP`, `Shamir`, `ElGamal`, `Schnorr`, and `I-PSI-CA-E` into BLAKE3-hashed `TypedIR` in `< 50 ms` with rich annotated IR cards and `✗ RAW` diagnostics.

### Phase 1 — Daily-Driver Execution, Views, Overleaf LaTeX & `oven bake` L1 Falsifier *(Months 3–5 | Essential)*
* **Build:** `proofoven-eval` (`exec`/`adv`/`trace`: multi-party Honest/Semi-Honest/Malicious runner, deterministic RNG, Rayon sweeps, full `PartyView` + RO transcript), `proofoven-latex` (clean Overleaf `cryptocode` fragments with SHA-256 provenance), `proofoven-cryptanalysis::proto_falsify` (bounded SMT replay, missing `zkpVfy`, Frozen Heart, and `ReductionFalsifier`), and rich CLI/TUI workflows: `oven run` (styled `PartyView` tables), `oven sweep` (multi-bar progress + CI stats), `oven trace --tui` (initial `ratatui` time-travel debugger), `oven latex --check`, and **`oven bake --level L1`** (first **`🔥 BURNT`** forensics reports with annotated source spans, re-executed witness replay links, and repair recipes).
* **Go/No-Go Gate:** A researcher can design `I-PSI-CA-E` in `.oven`, inspect every party's coins/messages/state across $\delta$ rounds via `oven run`/`trace --tui`, export compiling Overleaf Fig. 4 LaTeX via `oven latex`, and watch **`oven bake`** automatically **`🔥 BURNT`**-flag replay bugs on non-replay-resistant PSI-CA plus the Appendix A `1/4` guessing bug & missing `zkpVfy`.

### Phase 2 — V1.0 Flagship Release: Full `oven bake` (L2–L3), Adequacy Gate & Lean 4 Core *(Months 6–9 | Essential)*
* **Build:** Model Adequacy Gate (with crypto-native repair diagnostics), Scenario Matrix & Proof DAG, `egg` E-graph rewriter (IT blinding, framing, lazy RO, assumption matching), $\delta$-round hybrid lifter, Asymptotic (`negl(λ)`) → Concrete (`t, q, ε`) refinement, minimal Lean 4 reactive package + graded-cost kernel, `RewriteSoundness` + `AxiomAudit`, 14 mutation operators (100% kill-rate), and full **`oven bake`** (`✓ BAKED` / `◐ PAR-BAKED` / `◔ UNDERBAKED` / `⚠ BURNT (WEAK)` / `🔥 BURNT` verdicts, failing game-hop & assumption-mismatch autopsy, `oven bake --tui` interactive DAG/diff explorer, `oven compile --emit lean`, `oven estimate`, `oven test`/`mutate`/`audit-axioms`, `--format sarif` & shell completions).
* **Go/No-Go Gate (V1.0 Public Alpha):**
  1. `oven bake` marks I-PSI-CA's weak single-round games as `◔ UNDERBAKED` and broken Appendix A proofs as `🔥 BURNT` with exact assumption/hop mismatch autopsies and actionable repair hints.
  2. `oven bake` emits `✓ BAKED` Lean 4 certificates (zero `sorry`) for **Perfect IT** (`OTP`, `Shamir`), **Game-Based** (`PRF → IND-CPA`, `ElGamal/DDH`, `Schnorr/FS`), and **Full Multi-Round Reactive Simulation** (`I-PSI-CA-E`).
  3. Outputs concrete classical bit-security & tightness gaps via Pollard-$\rho$/GNFS estimators (flagging sub-threshold schemes as `⚠ BURNT (WEAK)`).

### Phase 3 — V1.5 Platform Expansion: Cryptanalysis (`oven attack`/`burn`) & PQC Complexity *(Months 10–14 | Phase 2)*
* **Build:** Full `BitWordIR` (S-boxes, ARX, `GF(2^n)`), MILP/SAT/SMT symmetric trail engine (`HiGHS`, `CaDiCaL`, `Bitwuzla`) + Lean 4 LRAT active S-box lower-bound certification; Pillar 1 Key/Value attacks (CRT/Håstad, Coppersmith, Wiener, DLOG, `flatter`/`fplll` HNP); `lattice-estimator` integration + ML-KEM/ML-DSA/SLH-DSA stdlib; CEGIS simulator templates; bidirectional `VCVio` interop bridge; full 56-case Broken/Weak/Strong test suite; rich **`oven attack` (`burn`)** with terminal color-block active S-box heatmaps & `--tui`, **`oven estimate --synthesize-params --plot`** with Braille bit-security curves, and `oven workers` pool management.
* **Go/No-Go Gate:** `oven attack` finds reduced-round DES/SPECK/ChaCha differential trails, certifies AES/Ascon active S-box lower bounds in Lean 4, and recovers biased ECDSA keys via `flatter`; `oven bake` / `oven estimate` computes ML-KEM classical (`2^{0.292\beta}`) & quantum (`2^{0.265\beta}`) bit-security and flags under-sized parameters as `⚠ BURNT (WEAK)` with synthesis recommendations.

### Phase 4 — V2.0 Visual Studio (`oven studio`), QROM & Cross-Tool Benchmarks *(Months 15–19 | Phase 2)*
* **Build:** Tauri 2 ProofOven Studio (Library Browser, Time-Travel Subcomponent/S-box & Party View Debugger, Proof DAG & Game-Hop Diff Viewer, Live Bit-Security Plotter, Live LaTeX Preview) + **`oven studio`** CLI launcher + VS Code LSP; Two-Layer Quantum Core (linear `QReg`, QROM Layer-1 Unruh & Semi-Classical O2H for FO transform, with QROM `MAXDEPTH` curves in `oven bake`/`estimate`); reproducible Nix+Docker cross-tool benchmark suite (`oven bench`) comparing against EasyCrypt, SSProve, VCVio, Cryptol, CLAASP, and Tamarin.
* **Go/No-Go Gate:** End-to-end visual design, step-by-step execution, QROM FO-transform `✓ BAKED` certification, bit-security estimation, and Overleaf LaTeX export inside ProofOven Studio; published reproducible benchmark report from `oven bench` showing competitive or superior ergonomics/throughput vs. peer tools.

### Phase 5 — V3.0+ Long-Term Vision & Ecosystem *(Months 20–30+ | Nice-to-Have / Frontier)*
* **Build:** 2-way CST-synced Visual Node Composer (React Flow), clickable Active S-Box Cryptanalysis Heatmap, Layer-2 `DensitySem.lean` quantum metatheory, `msolve` Gröbner/XL attacks on arithmetization-oriented hashes, unbounded Horn/MSR engine, full 24-protocol Exotic Completeness Suite (`oven exotic-scorecard`: VDFs, QKD, Quantum Money, Mahadev CVQC, Sahai–Waters iO, Path ORAM, Double Ratchet, MLS TreeKEM, FROST, Hybrid FHE+MPC+DP PPML, Nova/HyperNova), optional Rust codegen (`oven compile --emit rust --verify-aeneas`) → `Charon` → `Aeneas` → Lean 4 bridge, federated signed `SecSemVer` package registry, and **`oven verify-artifact`** (Conference Artifact Verification CLI/Badge for CRYPTO/CCS/S&P/USENIX reviewers).

---

## 4. Risk Controls & Discipline Rules

1. **No GUI Before V1.0 CLI Proves Out:** Do not spend Months 1–9 debugging WebViews before the `.oven` language, execution engine, adequacy gate, and Lean 4 core prove themselves on real papers.
2. **Never Bypass the Lean 4 Kernel for L3:** External solvers (`egg`, `Z3`, `CaDiCaL`, `HiGHS`, `flatter`) are untrusted search oracles; L3 proofs and negative cryptanalytic bounds must always be kernel-checked (or re-executed for attack witnesses).
3. **Strict Anti-Scope-Creep Gate per Phase:** Exotic primitives (iO, Quantum Money, Mahadev CVQC, PPML) inform the *extensibility hooks* of `proofoven-ir` in Phase 0, but their stdlib implementations stay strictly in Phase 5 until Phases 1–4 hit every exit gate.
