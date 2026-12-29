# S34: Nick–Ruffing–Seurin (CRYPTO 2021) — MuSig2 Two-Round Schnorr Multi-Signatures

## Reference
- **Authors:** Jonas Nick, Tim Ruffing, Yannick Seurin
- **Title:** MuSig2: Simple Two-Round Schnorr Multi-Signatures
- **Venue / Year:** *Advances in Cryptology – CRYPTO 2021*, LNCS Vol. 12825, pp. 189–221, Springer, 2021 (IACR ePrint 2020/1261)
- **Verifiable Identifiers:** `DOI:10.1007/978-3-030-84242-0_8`; `ePrint:2020/1261`

## Object & Formal Definition
- **Object:** **MuSig2** (standardized as **BIP-327** for Bitcoin Taproot), a **two-round** (and effectively single-round with message-independent nonce preprocessing) Schnorr multi-signature scheme outputting standard single-key-indistinguishable Schnorr signatures $(R, s)$ under an aggregated public key $\tilde{X} = \prod_i X_i^{a_i}$.
- **Key Design Mechanism:** Instead of 1 nonce per signer (which was broken in concurrent two-round Schnorr multi-signatures by Drijvers et al., IEEE S&P 2019 via Wagner's k-sum / ROS attack), each signer generates a vector of $\nu \ge 2$ random nonce commitments $(R_{i,1}, \dots, R_{i,\nu})$ in Round 1 and linearly combines them in Round 2 using a hash-derived binding coefficient $b = H_{\text{non}}(\tilde{X}, (R_1, \dots, R_\nu), m)$ as $R = \prod_{j=1}^\nu R_j^{b^{j-1}}$.

## Security Notion & Model
- **Notion:** Multi-signature **EUF-CMA** in the **plain public-key model** (no proofs of possession; adversary controls all rogue co-signer keys) under **arbitrary concurrent signing sessions**.
- **Model:**
  - For $\nu \ge 4$: Computational **Random Oracle Model (ROM)** (under OMDL).
  - For $\nu = 2$ (the deployed BIP-327 variant): Computational **Algebraic Group Model + Random Oracle Model (AGM + ROM)** (under OMDL; later follow-up work also analyzed tight/ROM trade-offs).

## Assumptions & Parameters
- **Assumptions:** **One-More Discrete Logarithm (OMDL)** assumption in prime-order group $\mathbb{G}$ of order $p$ (plus AGM for $\nu = 2$, and domain-separated random oracles $H_{\text{agg}}, H_{\text{non}}, H_{\text{sig}}$).
- **Parameters:** Number of nonces per session $\nu \in \{2, 4\}$, concurrent signing sessions $q_S$, hash query budgets $q_H$, group order $p$.

## Proof Technique
1. **Defeating concurrent ROS/Wagner attacks:** The random linear combination with $b = H_{\text{non}}(\tilde{X}, (R_1,\dots,R_\nu), m)$ prevents an adversary from solving a linear system across concurrent sessions to forge a signature without solving OMDL.
2. **OMDL + General Forking Lemma (`S07`) reduction:** The reduction embeds OMDL challenge group elements into the honest signer's public key and Round-1 nonce vectors, answers concurrent Round-2 signing queries using the OMDL discrete-log oracle (consuming *strictly fewer* DL oracle queries than total OMDL challenges thanks to the $\nu$-dimensional linear combination!), and applies the General Forking Lemma on $H_{\text{sig}}$ (and $H_{\text{agg}}$ for rogue-key extraction) to extract the honest secret key.

## Claimed Bound & Tightness
- Explicit non-tight concrete bounds inheriting the General Forking Lemma square-root loss ($\sqrt{q_H \cdot \text{Adv}^{\text{OMDL}}}$) plus explicit RO collision and bad-event terms; carefully accounts for concurrent session queries $q_S$ and nonce dimension $\nu$.
- **Important practical note (later erratum/refinement):** A subtle vulnerability in *nested* / specific edge-case key-aggregation or nonce-reuse misuse was carefully guarded in BIP-327 (`KeyAgg` coefficient sorting/second-key optimization), while the core MuSig2 CRYPTO 2021 concurrent-signing proof stands.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (landmark recent paper that cleanly solved the two-round concurrent Schnorr multi-signature problem broken by Drijvers et al. 2019 and Benhamouda et al. ROS 2021).
- **Why it is a model standing proof:**
  1. **Explicitly models concurrency:** Unlike earlier flawed 2-round multi-signature proofs that implicitly assumed sequential signing, MuSig2 handles arbitrary interleaving of Round-1 and Round-2 queries.
  2. **Honest model trade-off ($\nu=4$ ROM vs. $\nu=2$ AGM+ROM):** Explicitly states when AGM is required rather than hiding algebraic extraction assumptions.
  3. **Domain separation across three hash roles:** Keeps $H_{\text{agg}}, H_{\text{non}}, H_{\text{sig}}$ strictly separated.

## Modelling Target for ProofOven
- **Corpus Category G & C:**
  - Category G: Standing contrast to the flawed two-round multi-signature proofs in `catalog_flawed.tsv` (Drijvers et al. 2019 / ROS 2021), explicitly tracking `model = ROM` vs. `AGM+ROM` and `assump = OMDL`.
  - Category C: Perturbing MuSig2 to $\nu = 1$ (collapses back to vulnerable 2-round scheme) or omitting message $m$ from $H_{\text{non}}$ (allows ROS attack / forgery).
