# S21: Bellare (CRYPTO 2006 / J. Cryptology 2015) — NMAC and HMAC without Collision Resistance

## Reference
- **Author:** Mihir Bellare
- **Title:** New Proofs for NMAC and HMAC: Security without Collision-Resistance
- **Venue / Year:** *Advances in Cryptology – CRYPTO 2006*, LNCS Vol. 4117, pp. 602–619, Springer, 2006 (IACR ePrint 2006/043); journal version *Journal of Cryptology*, Vol. 28, No. 4, pp. 844–878, October 2015
- **Verifiable Identifiers:** `DOI:10.1007/11818175_36` (CRYPTO 2006); `ePrint:2006/043`; `DOI:10.1007/s00145-014-9185-x` (J. Cryptology 2015)
- **Tightening / Uniform Follow-Up:** Peter Gaži, Krzysztof Pietrzak, Michal Rybár, *The Exact PRF-Security of NMAC and HMAC*, CRYPTO 2014, LNCS 8616, pp. 113–130 (`DOI:10.1007/978-3-662-44381-1_7`)

## Object & Formal Definition
- **Object:**
  - **NMAC** ($\text{NMAC}_{K_1, K_2}(M) = f(K_1, f^*(K_2, M))$): two-key nested MAC over Merkle–Damgård iterated compression function $f : \{0,1\}^c \times \{0,1\}^b \to \{0,1\}^c$.
  - **HMAC** ($\text{HMAC}_K(M) = H((K \oplus \text{opad}) \| H((K \oplus \text{ipad}) \| M))$): single-key instantiation deriving $K_1 = f(\text{IV}, K \oplus \text{opad})$ and $K_2 = f(\text{IV}, K \oplus \text{ipad})$.

## Security Notion & Model
- **Notion:** **PRF security** (pseudorandom function indistinguishability, which implies UF-CMA MAC security and key-derivation suitability as in HKDF).
- **Model:** Computational **standard model** (no Random Oracle Model).

## Assumptions & Parameters
- **NMAC:** Sole assumption that the underlying compression function $f$ is a **PRF** (keyed via its chaining-value input). Crucially removes the 1996 Bellare–Canetti–Krawczyk weak collision-resistance assumption that had been invalidated for MD5 and SHA-1 by Wang et al.'s collision attacks!
- **HMAC:** PRF security of $f$ plus a mild related-key / dual-PRF assumption on $f(\text{IV}, K \oplus \text{ipad})$ and $f(\text{IV}, K \oplus \text{opad})$ (keyed via message block).
- **Parameters:** Chaining width $c$ (e.g., 160 for SHA-1, 256 for SHA-256), block width $b$, query count $q$, maximum message length $\ell$ blocks.

## Proof Technique
- **Bellare (2006 / 2015):** Proves that the keyed iterated cascade $f^*(K_2, \cdot)$ is **privacy-preserving / computationally almost universal (cAU)** assuming $f$ is a PRF, via a hybrid over message blocks; composes this with the outer PRF $f(K_1, \cdot)$ via the PRF-of-cAU lemma.
- **Critique & Tightening (important historical check):**
  - Koblitz & Menezes (*Another Look at HMAC*, 2012/2013) critiqued Bellare's 2006 proof for relying on a **non-uniform** reduction and non-tight factors.
  - Gaži, Pietrzak, & Rybár (CRYPTO 2014, `DOI:10.1007/978-3-662-44381-1_7`) gave a **simpler, uniform proof** establishing the exact PRF bound $\varepsilon + \ell q \delta$ (for $f$ an $\varepsilon$-PRF and $\delta$-non-adaptive PRF) and proved this bound is essentially tight via a matching compression-function attack.

## Claimed Bound & Tightness
- **Bellare (2006/2015):** Proves NMAC PRF advantage bounded by outer PRF advantage plus birthday/cascade terms (non-uniform in 2006, cleaned up in 2015 journal version).
- **Gaži–Pietrzak–Rybár (CRYPTO 2014):** Exact uniform bound $\text{Adv}^{\text{PRF}}_{\text{NMAC}} \le \varepsilon + \ell q \delta$ (plus birthday collision term $O(q^2 \ell / 2^c)$ in standard instantiations), shown essentially tight.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (statement fully standing; non-uniformity of the 2006 reduction was critiqued and resolved with a uniform, exact-tight proof by Gaži–Pietrzak–Rybár 2014, while Bellare's 2015 J. Cryptology paper finalized the archival version).
- **Why it is a model standing proof:**
  1. **Survives collision attacks on MD5/SHA-1:** Explains rigorously why HMAC-MD5 and HMAC-SHA1 did not collapse when MD5/SHA-1 collision resistance fell.
  2. **Illustrates uniformity & tightness tracking:** Demonstrates why ProofOven must track exact block-length factors ($\ell$), query counts ($q$), and uniform vs. non-uniform reductions explicitly.

## Modelling Target for ProofOven
- **Corpus Category G & B:**
  - Category G: Standing NMAC/HMAC PRF proof (following the clean uniform Gaži–Pietrzak–Rybár / Bellare structure) and PRF-of-cAU composition lemma.
  - Category B/C: Truncated HMAC keys / truncated tag output perturbation (verifying key-space cap and tag-guessing bound).
