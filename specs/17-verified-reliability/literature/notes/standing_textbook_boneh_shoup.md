# S11: Boneh–Shoup (v0.6) — A Graduate Course in Applied Cryptography

## Reference
- **Authors:** Dan Boneh, Victor Shoup
- **Title:** *A Graduate Course in Applied Cryptography* (Version 0.6, January 2023)
- **Venue / Year:** Open-access graduate textbook (continuously updated; no commercial print ISBN assigned)
- **Verifiable Identifier:** `URL:https://crypto.stanford.edu/~dabo/cryptobook/` (mirror `https://toc.cryptobook.us/`; no print ISBN)

## Object & Formal Definition
- **Object:** Comprehensive graduate textbook defining and proving the core primitives of modern applied cryptography in a unified **concrete attack-game** notation:
  - Stream ciphers, block ciphers (PRP/SPRP, Feistel), PRGs, PRFs, MACs (CBC-MAC, PMAC, Carter–Wegman), collision-resistant hashes (Merkle–Damgård, sponge/Keccak), authenticated encryption (AE, AEAD, EtM, SIV, GCM), public-key encryption (ElGamal, Cramer–Shoup, RSA-OAEP), KEM/DEM hybrid encryption, digital signatures (FDH, Schnorr, BLS, Schnorr/Okamoto ID), key exchange, and zero-knowledge proofs.

## Security Notion & Model
- **Notions:** Attack-game formulations (`Attack Game X.Y`) for semantic security, CPA, CCA, AE, UF-CMA / SUF-CMA, PRF/PRP, CR, IND-CCA KEM, EUF-CMA signatures, and AKE.
- **Model:** Computational concrete security (standard model, ROM, and Ideal Cipher Model clearly separated by chapter).

## Assumptions & Parameters
- Standard assumptions with explicit parameter domains: PRG, PRF, PRP, CRHF, DDH/CDH/DL in prime-order cyclic groups, RSA/factoring, pairings (BDH), LWE.

## Proof Technique
- Systematic use of **Shoup-style sequences of attack games**, concrete reductions (`Wrapper` / `Challenger` diagrams), hybrid arguments, Difference Lemma, and exact query/message-length bookkeeping.

## Claimed Bound & Tightness
- Every theorem gives explicit concrete advantage inequalities (e.g., $\text{Adv}_{\text{AE}}[A, \mathcal{E}] \le \text{Adv}_{\text{CPA}}[B_1, \mathcal{E}_e] + \text{Adv}_{\text{MAC}}[B_2, \mathcal{I}]$ for EtM, exact PRP/PRF switching $\frac{Q^2}{2|\mathcal{X}|}$, exact birthday bounds for CBC/CTR modes), explicitly commenting on tightness and parameter implications.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (gold-standard graduate reference actively maintained with public errata fixes across v0.1–v0.6).
- **Why it is a model standing reference:**
  1. **Uniform attack-game formalism:** Every security notion has a single unambiguous challenger pseudocode definition (`Game 0` vs `Game 1`), ideal for translating directly into `std.notions`.
  2. **Explicit domain/type discipline:** Distinguishes message spaces, nonce spaces, tag spaces, key spaces, and prime-order subgroups vs. $\mathbb{Z}_p^*$ (explicitly warning about Legendre-symbol attacks on DDH in $\mathbb{Z}_p^*$).
  3. **Concrete bounds everywhere:** Tracks query counts $Q$, block lengths $\ell$, and key/nonce widths without hiding losses in `negl(λ)`.

## Modelling Target for ProofOven
- **Standard Library Ground Truth (`std.notions`, `std.assump`):** Primary reference for reviewing ProofOven's built-in definitions (O11) and concrete mode bounds (CTR, CBC, EtM, ElGamal, KEM/DEM, Cramer–Shoup).
- **Corpus Category G:** Source of canonical standing proofs for CTR/CBC IND-CPA, EtM AE, and Hashed ElGamal KEM.
