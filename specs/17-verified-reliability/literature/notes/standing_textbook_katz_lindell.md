# S12: Katz–Lindell (3rd ed. 2021 / rev. 2025) — Introduction to Modern Cryptography

## Reference
- **Authors:** Jonathan Katz, Yehuda Lindell
- **Title:** *Introduction to Modern Cryptography* (3rd Edition, 2021; Revised 3rd Edition, August 2025)
- **Venue / Year:** CRC Press / Chapman & Hall, 2021 (rev. 2025)
- **Verifiable Identifiers:** `ISBN:978-0815354369` (3rd ed., 2021); `ISBN:978-1032496795` (Revised 3rd ed., 2025)

## Object & Formal Definition
- **Object:** Widely adopted rigorous textbook establishing standard asymptotic (and concrete) formal definitions and reductions across symmetric and public-key cryptography:
  - Perfect secrecy (OTP, Shannon's theorem), PRGs, EAV/CPA/CCA symmetric encryption (`PrivK^{eav}`, `PrivK^{cpa}`, `PrivK^{cca}`), PRFs/PRPs (GGM, Luby–Rackoff), MACs (`Mac-forge`, `Mac-sforge`), Authenticated Encryption (EtM, E&M, MtE), collision-resistant hashes (Merkle–Damgård, HMAC), number-theoretic assumptions, public-key encryption (ElGamal, RSA, hybrid KEM/DEM), digital signatures (Lamport, Merkle, RSA-FDH, Schnorr), and post-quantum/LWE foundations (added in 3rd ed.).

## Security Notion & Model
- **Notions:** Formal experiment-based asymptotic security ($\Pr[\text{Exp}_{\mathcal{A},\Pi}(n) = 1] \le \frac{1}{2} + \text{negl}(n)$ or $\le \text{negl}(n)$).
- **Model:** Computational; primarily standard model, with dedicated ROM chapters clearly demarcated.

## Assumptions & Parameters
- OWF, PRG, PRF, PRP, CRHF, Factoring, RSA, DL/CDH/DDH (explicitly in prime-order subgroups), and LWE (3rd edition).

## Proof Technique
- Explicit reductions constructing PPT distinguishers/inverters from hypothetical scheme adversaries, hybrid arguments, explicit counterexamples demonstrating why weak constructions (ECB, deterministic encryption, predictable-IV CBC, raw CBC-MAC on variable-length messages, E&M, MtE) fail definitions.

## Claimed Bound & Tightness
- Primarily asymptotic ($\text{negl}(n)$) with explicit polynomial factors derived step-by-step (e.g., $q(n)^2 / 2^n$ for randomized CTR/CBC, $m$-step hybrid loss for multi-message CPA, exact $1/2 + \text{negl}(n)$ vs $\text{negl}(n)$ game thresholds).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (standard university textbook through three editions with published errata lists and wide pedagogical scrutiny).
- **Why it is a model standing reference:**
  1. **Exact negative counterexamples alongside positive proofs:** Pairs every theorem with explicit attacks when hypotheses are weakened (e.g., why CBC-MAC fails without length prefixing or fixed-length domain, why EtM needs strong MAC unforgeability for CCA).
  2. **Explicit negligible-function and PPT quantification:** Avoids sloppy existential/universal quantifier swaps over keys, messages, and adversaries.
  3. **Canonical experiment naming:** Defines the standard `PrivK`, `Mac-forge`, `Sig-forge`, `Hash-coll` experiments widely used as reference specifications.

## Modelling Target for ProofOven
- **Standard Library Ground Truth (`std.notions`):** Reference for checking ProofOven's IND-EAV, IND-CPA, IND-CCA, EUF-CMA, SUF-CMA, and AE definitions (O11).
- **Corpus Categories C & G:** Provides both standing positive proofs (OTP perfect secrecy, PRF-based CPA, EtM, ElGamal IND-CPA) and paired structural counterexamples (CBC predictable IV, variable-length CBC-MAC, E&M, OTP reuse).
