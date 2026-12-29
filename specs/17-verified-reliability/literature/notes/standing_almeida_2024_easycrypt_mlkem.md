# S25: Almeida et al. (TCHES 2023 / CRYPTO 2024) — Machine-Checked ML-KEM in EasyCrypt & Jasmin

## Reference
- **Authors:** José Bacelar Almeida, Santiago Arranz-Olmos, Manuel Barbosa, Gilles Barthe, François Dupressoir, Benjamin Grégoire, Vincent Laporte, Jean-Christophe Léchenet, Cameron Low, Tiago Oliveira, Hugo Pacheco, Miguel Quaresma, Peter Schwabe, Pierre-Yves Strub
- **Title:** Formally Verifying Kyber – Episode V: Machine-Checked IND-CCA Security and Correctness of ML-KEM in EasyCrypt (together with *Episode IV: Implementation Correctness*, TCHES 2023)
- **Venue / Year:** *Advances in Cryptology – CRYPTO 2024*, LNCS Vol. 14921, pp. 384–421, Springer, 2024; precursor *IACR Transactions on Cryptographic Hardware and Embedded Systems* (TCHES), Vol. 2023, Issue 3, pp. 164–193, 2023
- **Verifiable Identifiers:** `DOI:10.1007/978-3-031-68379-4_12` (CRYPTO 2024, Episode V); `DOI:10.46586/TCHES.V2023.I3.164-193` (TCHES 2023, Episode IV)

## Object & Formal Definition
- **Object:** Full **NIST FIPS 203 ML-KEM (CRYSTALS-Kyber)** specification and high-speed **Jasmin** implementations (reference and AVX2 vectorized), verified end-to-end at the source level in **EasyCrypt**:
  - Functional equivalence between the high-level mathematical specification, the FIPS 203 algorithmic specification, and the Jasmin implementation (Episode IV).
  - Probabilistic correctness (machine-checked concrete decryption failure bound $\delta$) and **KEM-IND-CCA** security reduced to **Module-LWE (MLWE)** (Episode V).

## Security Notion & Model
- **Notions:**
  - **KEM-IND-CCA** (implicit-rejection Fujisaki–Okamoto KEM).
  - **Probabilistic correctness** (bounding decryption failure probability $\delta$ over key generation and encapsulation randomness, including compression/decompression rounding noise).
  - **Functional equivalence** (Jasmin source $\equiv$ EasyCrypt mathematical specification).
- **Model:** Computational **Random Oracle Model (ROM)** (instantiating SHA3/SHAKE as random oracles), mechanized in EasyCrypt's pRHL.

## Assumptions & Parameters
- **Assumptions:** Module-LWE (**MLWE**) over $R_q = \mathbb{Z}_q[X]/(X^{256}+1)$ with $q = 3329$, centered binomial noise $\eta_1, \eta_2$, rank $k \in \{2, 3, 4\}$ (ML-KEM-512/768/1024), plus ROM for SHA3/SHAKE.
- **Parameters:** Exact FIPS 203 polynomial ring parameters, compression bit-widths $(d_u, d_v)$, query bounds $q_G, q_H, q_D$, and decryption failure probability $\delta$.

## Proof Technique
1. **Modular EasyCrypt proof architecture:**
   - Proves IND-CPA security of the underlying K-PKE scheme directly from MLWE via pRHL game hops (replacing matrix-vector products with uniform ring elements, accounting for binomial sampling and NTT/algebraic isomorphisms).
   - Mechanizes the Hofheinz–Hövelmanns–Kiltz (`S20`) modular FO ($U^{\not\perp}$) ROM proof in EasyCrypt to lift $\delta$-correct IND-CPA K-PKE to IND-CCA ML-KEM.
   - Mechanizes the probabilistic correctness bound $\delta$ by bounding the tail of the decryption noise distribution.
   - Uses EasyCrypt's Jasmin extraction (`jasmin2ec`) to prove behavioral equivalence between the Jasmin C-like/assembly-level implementation and the verified EasyCrypt spec.

## Claimed Bound & Tightness
- Machine-checked concrete KEM-IND-CCA bound in EasyCrypt parameterized by $\text{Adv}^{\text{MLWE}}$, RO/decapsulation query counts, and the machine-checked decryption failure bound $\delta$ (no manual/paper-only gaps in the ROM reduction).
- **End-to-end continuation:** Source-to-assembly preservation of this exact KEM-IND-CCA theorem across the Jasmin compiler is proved in Rocq by Arranz-Olmos et al. (`S26`).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (landmark milestone in computer-aided post-quantum cryptography; the Formosa ML-KEM Jasmin code is deployed in Signal as documented in `research/arranzolmos2025_jasmin_mlkem.pdf`).
- **Why it is a model standing proof:**
  1. **Zero specification-to-code gap at source level:** Proves the *actual* vectorized Jasmin implementation (including NTT and compression) equivalent to the spec whose IND-CCA theorem is checked.
  2. **Machine-checked concrete noise/correctness bound:** Eliminates hand-waved tail approximations in decryption-failure probabilities.
  3. **Composable verification pipeline:** Cleanly interfaces EasyCrypt (cryptographic game hopping) with Rocq/Jasmin (`S26`, compiler preservation).

## Modelling Target for ProofOven
- **Benchmark & Architecture Target:** Demonstrates the gold standard for ProofOven's planned EasyCrypt export + LWE/MLWE parameter estimator integration (linking `std.assump.MLWE` and `lattice-estimator` tables to a checked FO KEM proof).
- **Corpus Category G & B:** Simplified LWE-PKE + modular FO KEM proof in Category G; MLWE parameter perturbations ($n, q, \eta$) in Category B.
