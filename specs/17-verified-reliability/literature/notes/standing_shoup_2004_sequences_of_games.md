# S04: Shoup (ePrint 2004/332) — Sequences of Games

## Reference
- **Author:** Victor Shoup
- **Title:** Sequences of Games: A Tool for Taming Complexity in Security Proofs
- **Venue / Year:** IACR Cryptology ePrint Archive, 2004 (revised 2006)
- **Verifiable Identifier:** `ePrint:2004/332`

## Object & Formal Definition
- **Object:** The **sequence-of-games (game-hopping)** proof methodology, systematized as a rigorous tutorial and illustrated on concrete schemes (including Hashed ElGamal / DHIES-style encryption and Diffie–Hellman key agreement).
- **Structure:** A security proof constructs a chain of probabilistic attack games $G_0, G_1, \dots, G_n$ interacting with a fixed adversary $\mathcal{A}$, where $G_0$ is the real security experiment, $G_n$ has trivially bounded winning probability, and each adjacent pair $(G_i, G_{i+1})$ differs by a single small justified transformation.

## Security Notion & Model
- **Notion:** Any computational game-based security notion expressible via a target event $S_i$ (e.g., adversary wins IND-CPA/CCA, forges a signature, breaks key indistinguishability).
- **Model:** Computational, applicable in both standard model and ROM.

## Assumptions & Parameters
- **Methodology-level:** No single fixed assumption; case studies use DDH, CDH, hash-function entropy/RO assumptions, and query bounds $q$.

## Proof Technique
Shoup classifies every valid hop $G_i \leadsto G_{i+1}$ into three canonical transition types:
1. **Bridging steps:** Purely syntactic/semantic reformulations of the same probability distribution ($\Pr[S_i] = \Pr[S_{i+1}]$, loss $= 0$), e.g., algebraic rewrites, eager-to-lazy sampling, reorganizing state.
2. **Transitions based on indistinguishability:** Exhibiting an explicit efficient distinguisher $\mathcal{B}$ against a hard problem $P$ such that $|\Pr[S_i] - \Pr[S_{i+1}]| \le \text{Adv}_P(\mathcal{B})$.
3. **Transitions based on failure events (Difference Lemma):** Defining a failure event $F$ such that $S_i \land \neg F \iff S_{i+1} \land \neg F$ (on a shared probability space), yielding $|\Pr[S_i] - \Pr[S_{i+1}]| \le \Pr[F]$.

## Claimed Bound & Tightness
- **Triangle inequality over hops:** $|\Pr[S_0] - \Pr[S_n]| \le \sum_{i=0}^{n-1} |\Pr[S_i] - \Pr[S_{i+1}]|$, where every hop's exact loss (0, reduction advantage, or $\Pr[F]$) is summed without omission.
- **Difference Lemma (Lemma 1):** If events $A, B, F$ on a probability space satisfy $A \land \neg F \iff B \land \neg F$, then $|\Pr[A] - \Pr[B]| \le \Pr[F]$.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (foundational methodological reference cited across modern cryptography and formal verification).
- **Why it is a model standing reference:**
  1. **Explicit probability-space coupling:** Warns carefully that the Difference Lemma requires $G_i$ and $G_{i+1}$ to be coupled on the *same* probability space until $F$ occurs (a frequent source of bugs in informal proofs).
  2. **Modularity:** Isolates algebraic/probabilistic equivalences from computational reductions, making every assumption and loss auditable.
  3. **Blueprint for mechanization:** Directly underlies ProofOven's `hop G_i ~> G_{i+1}` game-hopping architecture as well as CertiCrypt, EasyCrypt, and HOPSCOTCH.

## Modelling Target for ProofOven
- **Core Kernel Architecture:** ProofOven's V3 certificate format and Lean 4 soundness metatheory directly implement Shoup's three hop classes (exact equivalence `===`, statistical/Difference-Lemma hop `~=_s` with verified failure bound, and computational reduction hop).
- **Corpus Categories E & G:** Category E tests catch invalid Difference Lemma uses (unjustified failure bound, non-coupled games, omitted hop losses); Category G models Shoup's Hashed ElGamal sequence of games.
