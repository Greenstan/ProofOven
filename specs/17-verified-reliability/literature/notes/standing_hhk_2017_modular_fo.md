# S20: Hofheinz–Hövelmanns–Kiltz (TCC 2017) — Modular Analysis of Fujisaki–Okamoto

## Reference
- **Authors:** Dennis Hofheinz, Kathrin Hövelmanns, Eike Kiltz
- **Title:** A Modular Analysis of the Fujisaki-Okamoto Transformation
- **Venue / Year:** *Theory of Cryptography Conference (TCC 2017)*, LNCS Vol. 10677, pp. 341–371, Springer, 2017 (IACR ePrint 2017/604)
- **Verifiable Identifiers:** `DOI:10.1007/978-3-319-70500-2_12`; `ePrint:2017/604`

## Object & Formal Definition
- **Object:** A **modular decomposition** of the Fujisaki–Okamoto transformation turning a $\delta$-correct IND-CPA or OW-CPA public-key encryption scheme $\text{PKE}$ into an IND-CCA secure Key Encapsulation Mechanism ($\text{KEM}$), factored into two independent composable transforms:
  1. **Derandomization + re-encryption transform $T$:** Turns $\text{PKE}$ into deterministic PKE $T[\text{PKE}, G]$ with $\text{Enc}'(\text{pk}, m) = \text{Enc}(\text{pk}, m; G(m))$ and re-encryption check on decryption, achieving **OW-PCVA** (one-wayness under plaintext-checking and validity-checking attacks).
  2. **KEM extraction transforms $U^\perp$ (explicit rejection) and $U^{\not\perp}$ (implicit rejection):** Derive shared key $K = H(m, c)$ (or $K = H(m)$); on re-encryption failure, $U^\perp$ returns $\perp$ whereas $U^{\not\perp}$ returns a pseudorandom key $H(s, c)$ using a secret seed $s \in \text{sk}$ (the variant adopted by NIST FIPS 203 ML-KEM / Kyber!).

## Security Notion & Model
- **Notions:** Intermediate notions **OW-CPA**, **IND-CPA**, **OW-PCVA**, **OW-VA**, and target **KEM-IND-CCA**.
- **Model:** Both **classical ROM** and **Quantum Random Oracle Model (QROM)**, with explicit **$\delta$-correctness** (worst-case / expected decryption failure probability $\delta$ over key generation and encryption randomness).

## Assumptions & Parameters
- **Assumptions:** Base PKE is IND-CPA (for tight ROM reduction) or OW-CPA (with non-tight loss), $\delta$-correct, and $\gamma$-spread; random oracles $G, H$ (classical or quantum-accessible).
- **Parameters:** Decryption failure probability $\delta$, spread $\gamma$, message space size $|\mathcal{M}|$, RO query bounds $q_G, q_H$, decapsulation query bound $q_D$.

## Proof Technique
- **Modular two-stage game hopping:**
  - Stage 1 ($T$): Reduces OW-PCVA / OW-VA of $T[\text{PKE}, G]$ to IND-CPA (tight in ROM!) or OW-CPA of $\text{PKE}$, explicitly bounding decryption-failure-induced bad events using $\delta$-correctness.
  - Stage 2 ($U^\perp$ / $U^{\not\perp}$): Reduces KEM-IND-CCA to OW-PCVA / OW-VA via RO programming (ROM) or Zhandry/Unruh O2H techniques (QROM).
  - Subsequent QROM improvements (e.g., Ambainis–Hamburg–Unruh `S39`, Jiang et al. CRYPTO 2018, Bindel et al. TCC 2019) tightened the QROM reduction while preserving HHK's modular architecture.

## Claimed Bound & Tightness
- **Classical ROM (from IND-CPA with $U^{\not\perp}$):** Tight in $\text{Adv}^{\text{IND-CPA}}$ (no multiplicative $q_H$ loss), plus explicit correctness-error loss $O((q_G + q_H + q_D)\cdot \delta)$ and spread/guessing terms $O(q_D \gamma + (q_G+q_H)/|\mathcal{M}|)$.
- **QROM:** Explicitly accounts for quantum query depth $q$ (quadratic/quartic bounds in TCC 2017; later tightened via semi-classical O2H `S39`).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (the foundational blueprint for NIST PQC KEM security proofs, including ML-KEM / Kyber `S25`, and mechanized directly in EasyCrypt).
- **Why it is a model standing proof:**
  1. **Explicit imperfect-correctness accounting ($\delta$):** Closes the critical gap in classical FO (`S19`) where lattice/code PKEs have nonzero decryption failure probability $\delta > 0$ (which enables decryption-failure attacks if $\delta$ is too large).
  2. **Clean modularity:** Separating $T$ and $U^{\perp}/U^{\not\perp}$ lets designers analyze explicit vs. implicit rejection and $H(m, c)$ vs. $H(m)$ variants independently.
  3. **Explicit ROM vs. QROM separation:** Never conflates classical RO list-recording with quantum superposition queries.

## Modelling Target for ProofOven
- **Corpus Category G:** Standing modular FO ($T$ + $U^{\not\perp}$) ROM proof (and link to EasyCrypt ML-KEM `S25`).
- **Corpus Categories B & C:** Perturbing $\delta$ (high decryption failure rate weakens the bound) or dropping the re-encryption check / implicit rejection seed $s$.
