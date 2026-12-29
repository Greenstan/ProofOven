# S33: Dziembowski et al. (2026) — HOPSCOTCH: Game Hopping in Lean 4

## Reference
- **Authors:** Stefan Dziembowski, Grzegorz Fabiański, Daniele Micciancio, Rafał Stefański
- **Title:** Game Hopping in Lean (*HOPSCOTCH*)
- **Venue / Year:** arXiv preprint, August 2026 (MIT-licensed Lean 4 library at `https://github.com/ravst/Hopscotch`)
- **Verifiable Identifier:** `arXiv:2608.06261` (local PDF verified directly: `research/dziembowski2026_hopscotch_game_hopping_lean4.pdf`)

## Object & Formal Definition
- **Object:** **HOPSCOTCH** (*Hybrid Oracle Proofs of Security via a Calculus of Optimized Tactics for Cryptographic Hopping*), a **Lean 4** framework for mechanizing computationally sound game-based cryptographic proofs via a **shallow embedding** built atop Lean 4, Mathlib, and VCVio (`ePrint:2024/1819`).
- **Mechanized Standing Proofs:**
  1. **Encrypt-then-MAC (EtM) IND-CCA** (§3.1, matching `S17`).
  2. **ElGamal IND-CPA from DDH** (§3.2).
  3. **One-time secrecy $\implies$ multi-message public-key IND-CPA** (§3.3, parameter-dependent hybrid).
  4. **GGM Pseudorandom Function (PRF) construction for non-constant depth** (§3.4 — first mechanized proof of GGM at arbitrary parameter-dependent depth!).

## Security Notion & Model
- **Notion:** Security definitions expressed directly as **indistinguishability of stateful probabilistic oracles**.
- **Model:** Computational game-based model in Lean 4; concrete advantage bounds are checked completely by Lean 4's kernel, while polynomial-time complexity of reductions is verified externally ("semi-formal" asymptotics explicitly disclosed in §1.2 / §2.4).

## Assumptions & Parameters
- **Trusted Computing Base (TCB):** Lean 4 kernel + Mathlib + explicit cryptographic assumptions (DDH, PRF, IND-CPA, SUF-CMA) + external PPT verification of constructed reductions.
- **Parameter-dependent hybrids:** Explicitly supports hybrid sequences whose length depends on the security parameter $\lambda$ or on an explicit query-budget bound $q$.

## Proof Technique
1. **Explicit formal game-hopping proof objects:** A proof is a Lean inductive data structure whose constructors correspond directly to reflexivity, symmetry, transitivity, observational equivalence, reduction hops, and parameterized hybrid sequences (independent of any concrete adversary!).
2. **General Computational Soundness Theorem:** Interprets any formal proof object into a concrete advantage inequality: for *each* cryptographic assumption used, constructs a *single* distinguisher adversary against that assumption regardless of how many times the assumption appears in the proof, multiplying by the usage/hybrid count automatically!
3. **Logic-free State-Abstraction Equivalence:** Proves observational equivalence of stateful oracles by supplying a (deterministic or randomized) abstraction function mapping one oracle's state to another's that preserves initial states and commutes with every query—handling state addition/forgetting, state reshuffling, and **eager-to-lazy random sampling** cleanly without heavy pRHL boilerplate!
4. **Domain-specific Lean tactics:** Automate recurring boilerplate over the structured proof object while allowing fallback to arbitrary Lean/Mathlib proofs.

## Claimed Bound & Tightness
- Produces kernel-checked concrete bounds automatically aggregating assumption advantages with exact hybrid multipliers (e.g., depth $d(\lambda)$ for GGM, query count $q$ for OTS $\to$ PKE IND-CPA) and zero loss on state-abstraction equivalence hops.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (fully kernel-checked in Lean 4; directly inspected in `research/dziembowski2026_hopscotch_game_hopping_lean4.pdf`).
- **Why it is a model standing reference:**
  1. **Direct blueprint for ProofOven's Lean 4 kernel (`lean/`):** Explicit proof-object representation + general soundness theorem + Lean kernel checking directly parallels ProofOven's V3 certificate & Lean kernel architecture (noting ProofOven's Lean kernel intentionally avoids Mathlib dependency per §3!).
  2. **Solves eager/lazy sampling & parameter-dependent hybrids cleanly:** State-abstraction equivalence and parameterized hybrid constructors address two of the hardest engineering bottlenecks in mechanized game hopping.
  3. **Honest scope disclosure:** Explicitly flags that PPT runtime checking is external rather than silently pretending complexity is checked.

## Modelling Target for ProofOven
- **Kernel & Metatheory Reference (Wave W1, Oracle O8):** Directly informs ProofOven's explicit game-hopping certificate soundness theorem in `lean/` (without Mathlib) and state-abstraction equivalence rules.
- **Corpus Category G:** All four HOPSCOTCH benchmarks (EtM IND-CCA, ElGamal DDH, OTS $\to$ PKE IND-CPA, GGM PRF) are prime Category G targets for ProofOven!
