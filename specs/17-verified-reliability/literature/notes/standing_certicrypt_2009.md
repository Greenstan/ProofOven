# S27: Barthe–Grégoire–Zanella-Béguelin (POPL 2009) — CertiCrypt

## Reference
- **Authors:** Gilles Barthe, Benjamin Grégoire, Santiago Zanella-Béguelin
- **Title:** Formal Certification of Code-Based Cryptographic Proofs
- **Venue / Year:** *Proceedings of the 36th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages* (POPL 2009), pp. 90–101, ACM, January 2009
- **Verifiable Identifier:** `DOI:10.1145/1480881.1480894`

## Object & Formal Definition
- **Object:** **CertiCrypt**, the first foundational, machine-checked framework built completely inside the **Coq** (Rocq) proof assistant for verifying code-based game-playing cryptographic proofs (following Bellare–Rogaway `S05` and Shoup `S04`).
- **Demonstrated Proofs:** Machine-checked proofs of semantic security of ElGamal / Hashed ElGamal, Full-Domain Hash (FDH) signatures, and (in follow-up work) OAEP IND-CCA2.

## Security Notion & Model
- **Notion:** Computational game-based security expressed over imperative probabilistic programs in `pWhile` (with explicit distribution semantics via the ALEA monad in Coq).
- **Model:** Computational (both standard model and ROM, with random oracles modeled as stateful lazy-sampling procedures).

## Assumptions & Parameters
- **Trusted Computing Base (TCB):** Only the **Coq kernel** (Calculus of Inductive Constructions) and the formal problem/scheme definitions—every game-transformation rule, every static analysis (dead code, slicing, variable independence), and the Fundamental Lemma of Game Playing are *proved sound in Coq* rather than axiomatized!

## Proof Technique
- **Probabilistic Relational Hoare Logic (pRHL):** Judgments $\models c_1 \sim c_2 : \Psi \Rightarrow \Phi$ asserting the existence of a probabilistic **coupling** (lifting of relation $\Phi$ to distributions) between the output distributions of programs $c_1$ and $c_2$ from $\Psi$-related initial memories.
- **Verified program transformations:** Proves Coq soundness theorems for equivalence-preserving optimizations (dead code elimination, expression propagation, loop unrolling, eager/lazy sampling swap) and the Fundamental Lemma (`up-to-bad` reasoning).

## Claimed Bound & Tightness
- Produces fully kernel-checked concrete probability inequalities (e.g., exact query-dependent bounds for FDH and ElGamal) with zero unverified side conditions or external oracle trust.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (foundational milestone of foundational computer-aided cryptography; its pRHL core directly spawned EasyCrypt `S28` and influenced SSProve `S32` and ProofOven's Lean kernel).
- **Why it is a model standing reference:**
  1. **Zero self-certifying tactics:** Every automated simplification or program rewrite emits a Coq proof term checked by the minimal kernel (matching ProofOven §2 Principle 2 & 4).
  2. **Coupling-based pRHL soundness:** Provides a mathematically rock-solid semantic basis for relational equivalence and failure-event bounds.
  3. **Concrete proof-size benchmark:** Demonstrated feasibility of foundational certification while highlighting the automation gap that later motivated EasyCrypt.

## Modelling Target for ProofOven
- **Kernel Metatheory (Wave W1, Oracle O8):** ProofOven's Lean 4 kernel (`lean/`) follows CertiCrypt's foundational philosophy—proving every game-hop rule, equivalence rewrite, and bad-event rule sound inside a minimal proof-assistant kernel rather than trusting an unverified checker.
- **Corpus Category G:** CertiCrypt's ElGamal and FDH proofs serve as canonical kernel benchmarks.
