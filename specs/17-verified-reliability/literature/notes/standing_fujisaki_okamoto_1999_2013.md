# S19: Fujisaki–Okamoto (CRYPTO 1999 / J. Cryptology 2013) — Fujisaki–Okamoto Transformation

## Reference
- **Authors:** Eiichiro Fujisaki, Tatsuaki Okamoto
- **Title:** Secure Integration of Asymmetric and Symmetric Encryption Schemes
- **Venue / Year:** *Advances in Cryptology – CRYPTO '99*, LNCS Vol. 1666, pp. 537–554, Springer, 1999; extended journal version *Journal of Cryptology*, Vol. 26, No. 1, pp. 80–101, 2013
- **Verifiable Identifiers:** `DOI:10.1007/3-540-48405-1_34` (CRYPTO 1999); `DOI:10.1007/s00145-011-9114-1` (J. Cryptology 2013)

## Object & Formal Definition
- **Object:** The **Fujisaki–Okamoto (FO) hybrid encryption transformation** combining a weakly secure asymmetric PKE scheme $\mathcal{E}^{\text{asym}} = (\mathcal{K}, \mathcal{E}, \mathcal{D})$ with a symmetric encryption scheme $\mathcal{E}^{\text{sym}}$ and two random oracles $G, H$:
  - $\text{Enc}^{\text{hy}}(\text{pk}, m)$: Sample random $\sigma$, derive coins $r = H(\sigma, m)$ and symmetric key $k = G(\sigma)$; output $(c_1, c_2) = (\mathcal{E}_{\text{pk}}(\sigma; r), \mathcal{E}^{\text{sym}}_k(m))$.
  - $\text{Dec}^{\text{hy}}(\text{sk}, (c_1, c_2))$: Decrypt $\hat{\sigma} = \mathcal{D}_{\text{sk}}(c_1)$, compute $\hat{k} = G(\hat{\sigma})$, $\hat{m} = \mathcal{D}^{\text{sym}}_{\hat{k}}(c_2)$, and **re-encrypt** to check $\mathcal{E}_{\text{pk}}(\hat{\sigma}; H(\hat{\sigma}, \hat{m})) \stackrel{?}{=} c_1$; return $\hat{m}$ if equal, else $\perp$.

## Security Notion & Model
- **Notion:** **IND-CCA2** for the resulting hybrid public-key encryption scheme.
- **Model:** Computational **Random Oracle Model (ROM)**.

## Assumptions & Parameters
- **Assumptions:**
  1. Asymmetric PKE is **OW-CPA** (one-way under chosen-plaintext attack) and **$\gamma$-uniform** (for any pk, $\sigma$, and ciphertext $y$, $\Pr_r[\mathcal{E}_{\text{pk}}(\sigma; r) = y] \le \gamma$), with **perfect correctness** (zero decryption error).
  2. Symmetric scheme is one-time **FG-secure** (find-guess / IND-OT).
  3. Random oracles $G, H$.
- **Parameters:** Oracle query budgets $q_G, q_H, q_D$, uniformity parameter $\gamma$, seed length $|\sigma|$.

## Proof Technique
- **Re-encryption validity check + RO-list decryption simulation:** Because valid ciphertexts must use deterministic coins $r = H(\sigma, m)$ derived from the random oracle, any adversary producing a valid ciphertext without querying $H(\sigma, m)$ succeeds with probability at most $\gamma$ per decryption query. Thus the reduction simulates $\text{Dec}^{\text{hy}}$ *without* the secret key $\text{sk}$ by scanning its recorded $H$-query table for $(\sigma, m)$ matching $c_1 = \mathcal{E}_{\text{pk}}(\sigma; H(\sigma, m))$ and $c_2 = \mathcal{E}^{\text{sym}}_{G(\sigma)}(m)$.
- **Challenge extraction:** If the adversary distinguishes $m_0$ from $m_1$, it must either break the symmetric scheme or query $G(\sigma^*)$ or $H(\sigma^*, \cdot)$, revealing $\sigma^*$ in the RO query list and inverting $\mathcal{E}_{\text{pk}}(\sigma^*)$.

## Claimed Bound & Tightness
- **Tight ROM reduction** (from OW-CPA + FG-secure DEM):
  - Advantage loss is linear/constant in $\text{Adv}^{\text{OW-CPA}}$ and $\text{Adv}^{\text{FG-sym}}$ plus additive statistical terms $O(q_D \gamma + q_H / 2^{|\sigma|})$.
  - **Key limitation addressed later:** Assumes *perfect correctness* of the base PKE and classical ROM only; imperfect-decryption post-quantum schemes (lattice KEMs) and QROM require the modular Hofheinz–Hövelmanns–Kiltz analysis (`S20`).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (classic landmark proof in classical ROM for perfectly correct base PKEs; journal version 2013 clarified minor technical details from 1999).
- **Why it is a model standing proof:**
  1. **Explicit $\gamma$-uniformity hypothesis:** Identifies the exact ciphertext-entropy condition needed to prevent the adversary from guessing a valid ciphertext without querying $H$.
  2. **Clean decryption simulation via re-encryption:** Demonstrates why the re-encryption check is *essential* for IND-CCA2 (dropping it immediately breaks CCA2).
  3. **Tightness in classical ROM:** Avoids multiplicative $q_H$ losses on the base PKE hardness.

## Modelling Target for ProofOven
- **Corpus Categories C & G:**
  - Category G: Standing classical ROM FO proof (`S19`) for perfectly correct PKE.
  - Category C: KEM/PKE omitting the FO re-encryption check (explicitly listed in §8 Category C of `orchestrator_prompt.md`).
  - Category E: Applying classical FO (`S19`) to an imperfectly correct ($\delta > 0$) lattice PKE without accounting for decryption errors (requiring `S20`).
