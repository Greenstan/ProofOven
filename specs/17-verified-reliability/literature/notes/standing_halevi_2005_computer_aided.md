# S10: Halevi (ePrint 2005/181) — A Plausible Approach to Computer-Aided Cryptographic Proofs

## Reference
- **Author:** Shai Halevi
- **Title:** A Plausible Approach to Computer-Aided Cryptographic Proofs
- **Venue / Year:** IACR Cryptology ePrint Archive, June 2005
- **Verifiable Identifier:** `ePrint:2005/181`

## Object & Formal Definition
- **Object:** Foundational architectural position paper proposing a practical design for **computer-aided verification of game-based cryptographic proofs**.
- **Core Thesis:** Rather than formalizing all of complexity theory from scratch inside a monolithic theorem prover, a verification tool can check human-authored sequences of games by verifying that each individual game hop preserves (or bounds the change in) the output distribution over observable variables.

## Security Notion & Model
- **Notion:** Game-based computational security proofs structured as sequences of probabilistic programs (games) with explicit advantage bounds.
- **Model:** Computational (both standard model and Random Oracle Model).

## Assumptions & Parameters
- **Architectural vision:** Parameterized by the underlying cryptographic game assumptions (PRFs, DDH, OWP, RO) assumed as typed axioms/hypotheses, while the tool checks every bridging, rewriting, bad-event, and reduction hop between them.

## Proof Technique
- **Decomposed game-hop checking:** Breaks verification into:
  1. Syntactic/semantic program-equivalence checks (dead-code elimination, variable renaming, expression substitution, eager/lazy sampling equivalence) using compiler-style static analysis and dataflow reasoning.
  2. Probabilistic failure-event bounds (identical-until-bad / Difference Lemma) and algebraic probability inequalities.
  3. Reduction interface checks (verifying that wrapping a hard-problem challenger with the reduction reproduces the exact game distribution).

## Claimed Bound & Tightness
- Vision/methodology paper (no single scheme bound); argues that computer-aided tools can track exact concrete advantage losses across every hop, eliminating silent dropped terms and subtle state-aliasing bugs common in pen-and-paper proofs.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (seminal vision paper that catalyzed CertiCrypt `S27`, EasyCrypt `S28`, CryptoVerif `S29`, SSProve `S32`, and HOPSCOTCH `S33`).
- **Why it is a model foundational reference:**
  1. **Pinpoints the real error source in crypto proofs:** Observes that most published cryptographic proof flaws occur in "obvious" game-equivalence hops, state-aliasing, or unverified reduction interfaces—not deep mathematics.
  2. **Separation of proposer and checker:** Anticipates ProofOven's Principle 2 (untrusted proof search / human tactics vs. a small, sound, mechanized kernel checker).
  3. **Concrete case-study motivation:** Grounds the design in real proof patterns (e.g., game hopping for encryption/signatures) rather than toy examples.

## Modelling Target for ProofOven
- **Architectural Alignment:** Directly mirrors ProofOven's core design (§1, §2, §9): human/LLM-authored game-hopping proofs checked step-by-step by a minimal Lean-verified kernel, with static dataflow/type analysis backing equivalence side conditions rather than unverified syntactic heuristics.
- **Corpus Category G / D:** Validates ProofOven's invariance suite (Category D: dead code, renaming, reordering, helper extraction) as sound zero-loss bridging hops.
