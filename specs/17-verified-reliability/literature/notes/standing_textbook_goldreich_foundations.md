# S14: Goldreich (2001/2004) — Foundations of Cryptography (Vols. 1 & 2)

## Reference
- **Author:** Oded Goldreich
- **Title:** *Foundations of Cryptography* — Volume 1: *Basic Tools* (2001); Volume 2: *Basic Applications* (2004)
- **Venue / Year:** Cambridge University Press, 2001 (Vol. 1) & 2004 (Vol. 2)
- **Verifiable Identifiers:** `ISBN:978-0521791724` (Vol. 1 Hardcover; Paperback `ISBN:978-0521035361`); `ISBN:978-0521830842` (Vol. 2 Hardcover; Paperback `ISBN:978-0521119917`)

## Object & Formal Definition
- **Object:** Definitive theoretical monograph establishing the complexity-theoretic foundations of modern cryptography:
  - **Vol. 1 (Basic Tools):** Computational indistinguishability, one-way functions (weak/strong), Goldreich–Levin hard-core predicates, pseudorandom generators (Blum–Micali, Yao, HILL), pseudorandom functions (GGM), pseudorandom permutations (Luby–Rackoff), interactive proofs, zero-knowledge proofs (GMW 3-coloring, parallel/sequential composition, proofs of knowledge).
  - **Vol. 2 (Basic Applications):** Symmetric & public-key encryption (semantic security $\iff$ indistinguishability, single-message $\implies$ multi-message for PKE, CCA1/CCA2, non-malleability), digital signatures (universal one-way hash functions, tree-based signatures from OWFs), and general secure multi-party computation (semi-honest & malicious definitions, OT, GMW compiler).

## Security Notion & Model
- **Notions:** Asymptotic computational indistinguishability (uniform and non-uniform PPT ensembles), semantic security, ZK/WITNESS-indistinguishability, EUF-CMA, real/ideal standalone MPC.
- **Model:** Computational standard model (no Random Oracle Model).

## Assumptions & Parameters
- Minimal complexity-theoretic assumptions: one-way functions (OWFs), one-way permutations (OWPs), trapdoor permutations, enhanced trapdoor permutations (explicitly addressing the subtlety of oblivious domain sampling in OT/MPC).

## Proof Technique
- Complexity-theoretic reductions, hybrid method (including polynomial-length hybrids parameterized by $n$), Goldreich–Levin list decoding, black-box rewinding zero-knowledge simulators, GMW compiler (ZK + commitments to lift semi-honest to malicious MPC).

## Claimed Bound & Tightness
- Asymptotic polynomial-time reducibility (polynomial overhead in security parameter $n$, negligible error $\mu(n) < 1/p(n)$). Emphasizes *minimal assumptions* and *definitional rigor* rather than concrete tightness.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (the authoritative theoretical reference for complexity-theoretic cryptography; errata carefully maintained by the author on his Weizmann page).
- **Why it is a model standing reference:**
  1. **Uncompromising definitional precision:** Distinguishes uniform vs. non-uniform adversaries, auxiliary inputs in ZK composition, and standard vs. enhanced trapdoor permutations (closing subtle definitional gaps in earlier literature).
  2. **Canonical equivalence theorems:** Proves semantic security $\iff$ indistinguishability and single-to-multi-message PKE security with complete hybrid bookkeeping.
  3. **Minimal-assumption hierarchy:** Grounds the entire dependency graph of cryptographic primitives (`OWF -> PRG -> PRF -> PRP -> CPA/MAC`).

## Modelling Target for ProofOven
- **Registry & Assumption Hierarchy:** Defines the ground-truth implication lattice among `std.assump` and `std.notions` (e.g., OWF $\to$ PRG $\to$ PRF $\to$ PRP; one-time secrecy $\to$ multi-message PKE IND-CPA, matching HOPSCOTCH `S33`).
- **Corpus Category G:** Standing GGM PRF (parameter-dependent hybrid) and single-to-multi-message PKE IND-CPA proofs.
