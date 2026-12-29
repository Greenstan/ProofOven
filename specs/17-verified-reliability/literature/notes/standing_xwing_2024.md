# S37: Barbosa et al. (IACR CiC 2024 / ePrint 2024/039) — X-Wing Hybrid Post-Quantum KEM

## Reference
- **Authors:** Manuel Barbosa, Deirdre Connolly, João Diogo Duarte, Aaron Kaiser, Peter Schwabe, Karolin Varner, Bas Westerbaan
- **Title:** X-Wing: The Hybrid KEM You've Been Looking For
- **Venue / Year:** *IACR Communications in Cryptology* (CiC), Vol. 1, No. 1, 2024 (IACR ePrint 2024/039)
- **Verifiable Identifiers:** `DOI:10.62056/a3qj89n4e`; `ePrint:2024/039`

## Object & Formal Definition
- **Object:** **X-Wing**, a concrete, general-purpose **post-quantum / traditional (PQ/T) hybrid Key Encapsulation Mechanism (KEM)** combining **ML-KEM-768** (FIPS 203) and **X25519** (Curve25519 ECDH) with an optimized **SHA3-256** combiner:
  - Encapsulation outputs $ct = (ct_M, ct_X)$ and shared key:
    $$ss = \text{SHA3-256}(\texttt{"\textbackslash./\textasciicircum\textbackslash"} \| ss_M \| ss_X \| ct_X \| pk_X)$$
  - Crucially *omits* hashing the large 1088-byte ML-KEM ciphertext $ct_M$ and 1184-byte public key $pk_M$, saving substantial hashing overhead while remaining IND-CCA secure!

## Security Notion & Model
- **Notion:** **Hybrid KEM-IND-CCA** ("all-or-nothing" / robust combiner security: X-Wing is IND-CCA secure if **either** ML-KEM-768 is IND-CCA secure **or** X25519 is classically secure).
- **Model:** Dual-branch model carefully matching each threat regime:
  - **Post-quantum branch:** Computational **standard model** (assuming ML-KEM-768 IND-CCA + SHA3-256 PRF; no ROM needed!).
  - **Classical branch:** Computational **Random Oracle Model (ROM)** (assuming Strong Diffie–Hellman / Gap-DH in X25519 nominal group + SHA3-256 as RO).

## Assumptions & Parameters
- **PQ branch:** ML-KEM-768 is IND-CCA secure (with ciphertext/key binding already built into FIPS 203's FO transform) and SHA3-256 is a PRF (keyed by $ss_M$).
- **Classical branch:** Strong Diffie–Hellman (Gap-DH) holds on X25519 (carefully accounting for X25519's cofactor-8 nominal-group / clamping subtleties!) and SHA3-256 behaves as a RO.
- **Domain separation:** Explicit 6-byte label `\./^\` prevents cross-protocol hash collisions.

## Proof Technique
- **Two independent modular game-hopping proofs:**
  1. *PQ branch (standard model):* Hop 1 replaces challenge $ss_M^*$ with uniform random via ML-KEM-768 IND-CCA (using ML-KEM's decapsulation oracle for $ct_M \ne ct_M^*$, and noting that if $ct_M = ct_M^*$ with $ct_X \ne ct_X^*$ the distinct $ct_X$ domain-separates the PRF input!). Hop 2 replaces $\text{SHA3-256}(\cdot)$ with uniform random via PRF security of SHA3-256 keyed on $ss_M^*$.
  2. *Classical branch (ROM):* Replaces the X25519 DH shared secret via Strong DH (using the DDH oracle to stay consistent with RO queries on $ss_X = \text{DH}(sk_X, ct_X)$ for decapsulation queries where $ct_X \ne ct_X^*$), while relying on $ct_X, pk_X$ being hashed into the combiner to prevent re-encapsulation/malleability attacks!
  - Crucially explains why $ct_M$ does *not* need to be hashed: ML-KEM-768 already satisfies **ciphertext-to-shared-secret binding** (`C2K` / `MAL-BIND` property inside FIPS 203 FO), so changing $ct_M$ cannot leave $ss_M$ unchanged (except with negligible probability).

## Claimed Bound & Tightness
- **Tight bounds in both branches:**
  - PQ branch: $\text{Adv}^{\text{IND-CCA}}_{\text{X-Wing}} \le \text{Adv}^{\text{IND-CCA}}_{\text{ML-KEM-768}} + \text{Adv}^{\text{PRF}}_{\text{SHA3-256}}$ (tight, no $q_D$ loss!).
  - Classical branch: Tight reduction to Strong DH in X25519 + RO collision terms.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (peer-reviewed in *IACR Communications in Cryptology* 2024; candidate IETF hybrid KEM standard; directly connected to the Formosa Crypto verification effort `S25`).
- **Why it is a model standing proof:**
  1. **Tight & minimal combiner:** Proves *why* hashing $ct_X, pk_X$ is necessary while hashing $ct_M$ is safely avoidable specifically for ML-KEM-768 (thanks to explicit KEM binding properties—the exact same insight discovered independently for PQXDH `S38`!).
  2. **Explicit X25519 nominal-group modeling:** Does not falsely pretend X25519 is an ideal prime-order group; explicitly handles clamping and cofactor-8 group behavior!
  3. **Clean dual-model transparency:** Clearly states standard model for the PQ branch and ROM for the classical branch.

## Modelling Target for ProofOven
- **Corpus Category G:** Standing two-branch hybrid KEM combiner proof (`HybridKEM` IND-CCA from `KEM_1 IND-CCA + PRF` in standard model, and `Gap-DH + ROM` in classical branch).
- **Corpus Category C/F:** Perturbing X-Wing to drop $ct_X$ from the combiner hash (allows trivial CCA malleability on $ct_X$ when ML-KEM is broken!) or dropping the KEM binding property for a generic non-binding KEM (breaks the optimization!).
