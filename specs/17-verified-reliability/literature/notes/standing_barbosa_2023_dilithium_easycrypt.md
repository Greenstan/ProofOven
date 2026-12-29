# S40: Barbosa et al. (CRYPTO 2023) — Fixing and Mechanizing Fiat–Shamir with Aborts and Dilithium

## Reference
- **Authors:** Manuel Barbosa, Gilles Barthe, Christian Doczkal, Jelle Don, Serge Fehr, Benjamin Grégoire, Yu-Hsuan Huang, Andreas Hülsing, Yi Lee, Xiaodi Wu
- **Title:** Fixing and Mechanizing the Security Proof of Fiat-Shamir with Aborts and Dilithium
- **Venue / Year:** *Advances in Cryptology – CRYPTO 2023*, LNCS Vol. 14085, pp. 358–389, Springer, 2023 (IACR ePrint 2023/246)
- **Verifiable Identifiers:** `DOI:10.1007/978-3-031-38554-4_12`; `ePrint:2023/246`

## Object & Formal Definition
- **Object:** The **Fiat–Shamir with Aborts (FSwA)** paradigm (Lyubashevsky) and its flagship standardized instantiation **CRYSTALS-Dilithium / NIST FIPS 204 ML-DSA** — where the signing algorithm runs a **probabilistic rejection-sampling loop** (aborting and restarting until the masked response $z = y + c s_1$ lies in a safe norm box that hides the secret key $s_1$).

## Security Notion & Model
- **Notion:** **EUF-CMA** (existential unforgeability under chosen-message attacks) via a **CMA-to-NMA** (chosen-message to no-message attack) reduction, plus **SUF-CMA** analysis for Dilithium.
- **Model:** Both computational **ROM** (completely **mechanized in EasyCrypt**) and computational **QROM** (pen-and-paper repaired reduction).

## Assumptions & Parameters
- **Assumptions:** **Module-LWE (MLWE)** and **Module-SIS (MSIS) / SelfTargetMSIS**, plus ROM / QROM for the challenge hash function $H$.
- **Parameters:** Rejection-sampling acceptance probability $\alpha$ per loop iteration (leading to unbounded/variable-length signing loops with geometric iteration counts), signing queries $q_S$, hash queries $q_H$, commitment min-entropy.

## Proof Technique
1. **Why prior pen-and-paper proofs had a subtle gap:** Prior FSwA CMA-to-NMA proofs analyzed the signing-oracle simulation (HVZK + RO programming) under simplified fixed-iteration or naive union-bound reasoning that failed to rigorously handle the **unbounded variable-length rejection-sampling loop** (where the number of RO-programming attempts per signature is itself a random variable correlated with abort events!).
2. **Repaired proof & EasyCrypt mechanization:**
   - Proves a rigorous, general CMA-to-NMA reduction properly tracking the *expected* number of loop iterations and abort-induced RO programming collisions in both ROM and QROM.
   - Mechanizes the complete classical ROM proof in **EasyCrypt** using probabilistic **expectation logic** to bound the failure probability over unbounded rejection-sampling loops (open-source artifact at `github.com/formosa-crypto/dilithium`).
   - Shows that the repaired concrete bounds preserve Dilithium's security margin *without* requiring any parameter changes to FIPS 204 ML-DSA.

## Claimed Bound & Tightness
- Explicit repaired concrete bounds cleanly incorporating the rejection-sampling loop acceptance rate $\alpha$ (so the collision loss scales with the expected iterations $q_S / \alpha$, not just $q_S$) without degrading Dilithium's target NIST security categories.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (landmark 2023 CRYPTO paper that both *caught* a subtle gap in a widely deployed NIST PQC standard's pen-and-paper proof via mechanization and *proved* the repaired theorem mechanically in EasyCrypt!).
- **Why it is a model standing proof:**
  1. **Poster child for computer-aided cryptography:** Attempting to mechanize the existing pen-and-paper proof in EasyCrypt exposed a real analytical gap in unbounded rejection-sampling loops that human peer reviewers missed for years!
  2. **Rigorous probabilistic loop reasoning:** Replaces informal "average-case" hand-waving with verified expectation-logic invariants over unbounded loops (complementing ITree rejection sampling in `S26`).
  3. **Zero wasted panic:** Properly repairs the proof and confirms the standardized parameters remain sound.

## Modelling Target for ProofOven
- **Corpus Category G & E:**
  - Category G: Highlights why ProofOven's game language and kernel MUST explicitly model probabilistic loops / almost-sure termination (like rejection sampling in ML-KEM `S26` and ML-DSA `S40`) rather than silently assuming fixed 1-iteration signing.
  - Category E: Negative proof perturbation modeling a rejection-sampling signing oracle that undercounts RO-programming collision probability by $q_S$ instead of $q_S / \alpha$ (missing the abort-loop multiplier!).
