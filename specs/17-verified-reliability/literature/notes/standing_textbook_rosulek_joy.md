# S13: Rosulek — The Joy of Cryptography

## Reference
- **Author:** Mike Rosulek
- **Title:** *The Joy of Cryptography: An Undergraduate Course in Provable Security*
- **Venue / Year:** MIT Press (print edition) / Open-Access Textbook (continuously maintained at Oregon State University)
- **Verifiable Identifiers:** `ISBN:978-0262049979` (`ISBN-10:026204997X`); `URL:https://joyofcryptography.com/`

## Object & Formal Definition
- **Object:** Provable security textbook presenting **every** security definition and proof using **interchangeable code libraries** ($\mathcal{L}_{\text{left}} \equiv \mathcal{L}_{\text{right}}$ or $\mathcal{L}_{\text{left}} \approx \mathcal{L}_{\text{right}}$):
  - OTP, secret sharing, PRGs, PRFs, CPA/CCA encryption (CTR, CBC, EtM), MACs, collision-resistant hashes, RSA, Diffie–Hellman / ElGamal, digital signatures, and basic protocols.

## Security Notion & Model
- **Notion:** Security is uniformly defined as **stateful library indistinguishability**: an adversary calling exported subroutines cannot distinguish $\mathcal{L}_{\text{real}}$ from $\mathcal{L}_{\text{ideal}}$ (exact $\equiv$, statistical, or computational $\approx$).
- **Model:** Computational (and information-theoretic exact equivalence), primarily standard model with ROM chapter.

## Assumptions & Parameters
- PRG, PRF, PRP, CRHF, DDH, RSA; security parameter $\lambda$, query counts, block/key bit-lengths.

## Proof Technique
- **Modular library linking (compositional game hopping):** Mirrors State-Separating Proofs (`S32` SSProve / Brzuska et al.) in an accessible pedagogical form:
  - Factor a game as $\mathcal{L}_{\text{outer}} \diamond \mathcal{L}_{\text{inner}}$.
  - Replace $\mathcal{L}_{\text{inner}}$ by an indistinguishable $\mathcal{L}'_{\text{inner}}$ in one step without rewriting the reduction wrapper from scratch; the outer library *is* the reduction.
  - Chain hybrid steps via transitivity of $\equiv$ and $\approx$.

## Claimed Bound & Tightness
- Clean additive accumulation of distinguishing advantages across library hops; explicitly distinguishes zero-loss exact library equivalences ($\equiv$) from computational/statistical hops ($\approx$).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (widely adopted open textbook published by MIT Press; zero known foundational proof flaws).
- **Why it is a model standing reference:**
  1. **Zero-ambiguity state encapsulation:** Each library owns private state inaccessible to callers, eliminating accidental state-aliasing or secret-leakage bugs in reductions.
  2. **Reductions are literally programs (wrapper libraries):** Directly aligns with code-based mechanized verification (SSProve, HOPSCOTCH, ProofOven).
  3. **Explicit syntactic transformations:** Teaches dead-code removal, eager/lazy sampling, subroutine inlining, and hybrid factoring as explicit equational steps.

## Modelling Target for ProofOven
- **Language & Kernel Design:** Rosulek's library-linking style maps almost 1-to-1 to ProofOven's stateful oracle/game composition and HOPSCOTCH (`S33`) / SSProve (`S32`) abstractions.
- **Corpus Category G & D:** Source of clean multi-hop library-equivalence proofs (OTP, PRF-CTR IND-CPA, EtM IND-CCA, ElGamal IND-CPA) and zero-loss equivalence transformations (Category D).
