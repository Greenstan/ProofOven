# S35: Komlo–Goldberg (SAC 2020) & Bellare et al. (CRYPTO 2022) — FROST & Threshold Signature Security

## Reference
- **Authors & Titles:**
  1. Chelsea Komlo, Ian Goldberg — *FROST: Flexible Round-Optimized Schnorr Threshold Signatures*, SAC 2020, LNCS Vol. 12804, pp. 34–65, Springer, 2021 (IACR ePrint 2020/852)
  2. Mihir Bellare, Elizabeth C. Crites, Chelsea Komlo, Mary Maller, Stefano Tessaro, Chenzhi Zhu — *Better than Advertised Security for Non-interactive Threshold Signatures*, CRYPTO 2022, LNCS Vol. 13510, pp. 517–550, Springer, 2022 (IACR ePrint 2022/833)
- **Verifiable Identifiers:** `DOI:10.1007/978-3-030-81652-0_2` & `ePrint:2020/852` (FROST); `DOI:10.1007/978-3-031-15985-5_18` & `ePrint:2022/833` (CRYPTO 2022)

## Object & Formal Definition
- **Object:**
  - **FROST** (standardized in **RFC 9591**): $t$-of-$n$ two-round (or 1-round with preprocessed commitments) threshold Schnorr signature protocol outputting standard Schnorr signatures $(R, z)$, using a per-signer **binding factor** $\rho_i = H_1(i, m, B)$ over the full commitment list $B = \{(j, D_j, E_j)\}$ to combine two nonce commitments $R_i = D_i \cdot E_i^{\rho_i}$ per signer.
  - **TS-UF Hierarchy (CRYPTO 2022):** Fine-grained hierarchy of threshold unforgeability notions **TS-UF-0** through **TS-UF-4** capturing different strengths of adversarial control over corrupted signers, key-generation / DKG transcripts, and concurrent signing queries—proving that FROST (specifically FROST2 / single-binding-factor variant) and BLS threshold signatures achieve *stronger* notions than originally claimed.

## Security Notion & Model
- **Notions:** Hierarchical threshold unforgeability (**TS-UF-0**..**TS-UF-4** / **EUF-CMA** for $t$-of-$n$ threshold signing) under concurrent signing sessions with up to $t-1$ corrupted signers and identifiable abort.
- **Model:** Computational **ROM** (and **AGM + ROM** for tighter/stronger variants), explicitly separating static vs. adaptive corruptions and trusted-dealer vs. DKG setup.

## Assumptions & Parameters
- **Assumptions:** **One-More Discrete Logarithm (OMDL)** (and DL / AGM for specific variants) in prime-order group $\mathbb{G}$ of order $q$, plus domain-separated random oracles $H_1, H_2$.
- **Parameters:** Threshold $t$, total signers $n$ ($1 \le t \le n$), corrupted signers $t_c < t$, concurrent signing sessions $q_S$, hash queries $q_H$.

## Proof Technique
1. **Binding-factor defense against ROS:** Analogous to MuSig2 (`S34`), binding every signer's second nonce commitment $E_i$ via $\rho_i = H_1(i, m, B)$ ties each signing share to the exact message $m$ and full participating commitment set $B$, blocking concurrent ROS linear-combination attacks.
2. **Modular TS-UF reductions (Bellare et al. CRYPTO 2022):** Carefully formalizes the exact threshold signing oracle, proves implications/separations across TS-UF-0..4, and constructs an explicit OMDL reduction using Shamir polynomial interpolation on honest vs. corrupted shares plus the General Forking Lemma (`S07`).

## Claimed Bound & Tightness
- Explicit concrete bounds parameterized by $(t, n, q_S, q_H)$ and $\text{Adv}^{\text{OMDL}}$ (non-tight due to forking-lemma square-root loss, explicitly tracked without hiding $(t, n)$ factors); proves FROST achieves stronger unforgeability (even against adversaries choosing messages/signer sets adaptively across concurrent sessions) than initially advertised in SAC 2020.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (foundational security analysis underpinning IETF RFC 9591 FROST).
- **Why it is a model standing proof:**
  1. **Precision in threshold definitions:** Resolves ambiguities in earlier threshold-signature literature by defining TS-UF-0..4 explicitly so subtle corruption/concurrency capabilities are never silently omitted.
  2. **Rigorous concurrent-session OMDL reduction:** Avoids the concurrent rewinding pitfalls that broke pre-2020 2-round threshold/multi-signature proofs.
  3. **Direct standardization impact:** Informed RFC 9591's exact binding-factor and domain-separation rules.

## Modelling Target for ProofOven
- **Corpus Category G:** Standing threshold-signature notion hierarchy (`TS-UF`) and FROST binding-factor mechanism (paired with MuSig2 `S34` and flawed 2-round multi-signatures).
- **Corpus Category C:** Perturbing FROST to omit the binding factor $\rho_i$ or omit $B$ from $H_1$ (exposing concurrent ROS forgery).
