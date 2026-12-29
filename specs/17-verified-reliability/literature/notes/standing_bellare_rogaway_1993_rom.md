# S03: Bellare–Rogaway (CCS 1993) — Random Oracles Are Practical

## Reference
- **Authors:** Mihir Bellare, Phillip Rogaway
- **Title:** Random Oracles are Practical: A Paradigm for Designing Efficient Protocols
- **Venue / Year:** *Proceedings of the 1st ACM Conference on Computer and Communications Security* (CCS '93), pp. 62–73, 1993
- **Verifiable Identifier:** `DOI:10.1145/168588.168596`

## Object & Formal Definition
- **Object:** Formalization of the **Random Oracle Model (ROM)** design paradigm, demonstrated via concrete, efficient schemes:
  - Simple ROM-based public-key encryption: $\text{Enc}(pk, x) = (f(r), G(r) \oplus x)$ (IND-CPA) and its CCA-secure extension $(f(r), G(r) \oplus x, H(r \| x))$ (IND-CCA2) from a trapdoor one-way permutation $f$.
  - Full-Domain Hash (FDH) digital signature paradigm $\sigma = f^{-1}(H(m))$.
  - Zero-knowledge / key-distribution protocols in ROM.

## Security Notion & Model
- **Notions:** IND-CPA, IND-CCA2 (public-key encryption), EUF-CMA (digital signatures).
- **Model:** Computational **Random Oracle Model (ROM)** — all parties and the adversary have black-box query access to publicly available truly random functions $H, G$ sampled uniformly at the start of the security experiment.

## Assumptions & Parameters
- **Assumptions:** Trapdoor one-way permutation (e.g., RSA) + ideal random oracles $G, H$ (modeled as independent uniform functions via domain separation).
- **Parameters:** Adversarial query counts $q_G, q_H$ to the random oracles, signing/decryption queries $q_S, q_D$, security parameter $k$, output lengths of $G, H$.

## Proof Technique
- **Random-oracle observability & programming:** The reduction simulates $G$ and $H$ lazily, recording a table of all adversary queries $(x, H(x))$.
- **Extraction without trapdoor:** For CCA encryption, the reduction answers decryption queries $(y, c, t)$ by scanning its $H$-query table for $(r, x)$ with $f(r)=y$ and $H(r\|x)=t$, rejecting otherwise (valid only up to negligible guessing probability $q_D / 2^{|t|}$).
- **Domain separation:** Explicitly instructs instantiating distinct independent random oracles from one hash function via unambiguous prefix/domain separation.

## Claimed Bound & Tightness
- Concrete reductions track $q_G, q_H, q_D$ explicitly; the basic PKE-to-OW-TDP reduction is tight in query count for single-challenge IND-CPA/CCA2 (unlike plain FDH which loses a factor $q_H$ unless Coron's 2000 tightening is used).
- **Important model caveat (well-established in later literature):** Canetti–Goldreich–Halevi (STOC 1998 / JACM 2004) showed contrived schemes secure in the ROM that are insecure under *any* concrete hash instantiation. Thus ROM proofs are **standing relative to the stated ROM**, not standard-model proofs.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (within the explicitly stated Random Oracle Model).
- **Why it is a model standing proof:**
  1. **Explicit model boundary:** Clearly separates the idealized ROM proof from the heuristic instantiation step (replacing the RO with a concrete hash function like SHA-256/SHA-3).
  2. **Explicit query-budget accounting:** Tracks $q_H, q_G, q_D$ directly in concrete advantage bounds rather than hiding them in asymptotics.
  3. **Domain separation discipline:** Highlights why reusing a single oracle across distinct roles breaks independence in ROM proofs.

## Modelling Target for ProofOven
- **Model discipline (§1):** ProofOven MUST require `model = ROM` to be explicitly declared whenever RO programming/observability rules are used, and MUST flag missing domain separation or unaccounted RO collision terms (Category E proof perturbations).
- **Corpus Category G:** Standing BR93 encryption (`(f(r), G(r) xor m)`) IND-CPA proof in ROM via ProofOven V3 kernel / Lean 4.
