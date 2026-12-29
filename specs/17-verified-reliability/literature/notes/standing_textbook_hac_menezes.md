# S15: Menezes–van Oorschot–Vanstone (1996) — Handbook of Applied Cryptography

## Reference
- **Authors:** Alfred J. Menezes, Paul C. van Oorschot, Scott A. Vanstone
- **Title:** *Handbook of Applied Cryptography* (HAC)
- **Venue / Year:** CRC Press, October 1996 (freely available electronically via authors' Waterloo archive)
- **Verifiable Identifier:** `ISBN:978-0849385230`

## Object & Formal Definition
- **Object:** Comprehensive algorithmic and cryptanalytic reference covering mathematical preliminaries, number-theoretic algorithms, symmetric ciphers (DES, Feistel, modes of operation), public-key encryption (RSA, Rabin, ElGamal), hash functions and MACs, digital signatures (RSA, DSA, ElGamal, Schnorr), identification protocols, key establishment, and efficient arithmetic implementations.

## Security Notion & Model
- **Notions:** Primarily concrete algorithmic/cryptanalytic security (key-search complexity, collision/preimage/second-preimage resistance, discrete logarithm and integer factorization complexity, generic attack bounds) alongside classical protocol attack catalogs.
- **Model:** Concrete algorithmic complexity models (generic group/black-box attacks, number-theoretic sub-exponential algorithms, classical protocol threat models).

## Assumptions & Parameters
- Concrete hardness estimates and algorithmic complexity for:
  - Integer Factorization (Trial division, Pollard $\rho$, ECM, Quadratic Sieve, General Number Field Sieve $L_N[1/3, (64/9)^{1/3}]$).
  - Discrete Logarithm in $\mathbb{Z}_p^*$ and elliptic curves (Baby-step Giant-step, Pollard $\rho$ / $\lambda$ at $O(\sqrt{q})$, Pohlig–Hellman for smooth group orders, index calculus in finite fields).
  - Generic symmetric attacks (exhaustive key search $2^k$, birthday collision $2^{n/2}$, meet-in-the-middle on double/triple encryption).

## Proof Technique
- Algorithmic correctness and complexity-bound derivations (exact/asymptotic operation counts, probability of collision/birthday success, Pohlig–Hellman CRT decomposition) rather than modern game-hopping proofs.

## Claimed Bound & Tightness
- Reference concrete complexity formulas (e.g., Pohlig–Hellman reduces DLP to largest prime factor $p_{\max}$ of group order in $O(\sqrt{p_{\max}})$; birthday collision probability $\approx 1 - e^{-q(q-1)/(2N)}$). Note: concrete bit-length recommendations from 1996 are historical and superseded by NIST SP 800-57 / modern record computations, while the *algorithmic complexity formulas* remain standing.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (timeless algorithmic reference with maintained official errata; modern parameter recommendations must be cross-checked against current NIST/estimator standards).
- **Why it is a model standing reference:**
  1. **Exact algorithmic complexity provenance:** Gives explicit, verifiable cost formulas for generic attacks (exhaustive search, birthday, Pollard $\rho$, Pohlig–Hellman, meet-in-the-middle).
  2. **Highlights structural parameter pitfalls:** Explicitly documents small-subgroup / smooth-order DLP attacks (Pohlig–Hellman), small-exponent RSA pitfalls, and deterministic/key-reuse vulnerabilities.

## Modelling Target for ProofOven
- **Estimator & Cryptanalysis Provenance (Wave W3 & W4, §2 Principle 6):** Provides verifiable citations for ProofOven's classical cost-model formulas (key-space cap, birthday bound on truncated hashes, Pollard $\rho$ on prime-order groups, Pohlig–Hellman on composite/smooth group orders).
- **Corpus Category B:** Validates parameter-perturbation estimator tests (group order smoothness, RSA modulus size, hash truncation birthday bound, key length scaling).
