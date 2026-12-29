# S06: Pointcheval–Stern (EUROCRYPT 1996 / J. Cryptology 2000) — Forking Lemma

## Reference
- **Authors:** David Pointcheval, Jacques Stern
- **Title:** Security Arguments for Digital Signatures and Blind Signatures (conference precursor: *Security Proofs for Signature Schemes*)
- **Venue / Year:** *Journal of Cryptology*, Vol. 13, No. 3, pp. 361–396, 2000; precursor *EUROCRYPT '96*, LNCS Vol. 1070, pp. 387–398, 1996
- **Verifiable Identifiers:** `DOI:10.1007/s001450010003` (journal); `DOI:10.1007/3-540-68339-9_33` (EUROCRYPT 1996)

## Object & Formal Definition
- **Object:**
  1. The **Forking Lemma** for generic three-move ($\Sigma$-protocol / Fiat–Shamir) signature schemes outputting transcripts $(\sigma_1, h, \sigma_2)$ where $h = H(m, \sigma_1)$.
  2. Security proofs for **Schnorr signatures**, the **Pointcheval–Stern ElGamal signature variant**, and **Okamoto–Schnorr / Schnorr blind signatures** (introducing *one-more unforgeability*).

## Security Notion & Model
- **Notions:**
  - Existential Unforgeability under Adaptive Chosen-Message Attacks (**EUF-CMA**) for standard signatures.
  - **One-more unforgeability** (producing $\ell+1$ valid signatures after $\ell$ blind-signing interactions) for blind signatures.
- **Model:** Computational **Random Oracle Model (ROM)**.

## Assumptions & Parameters
- **Assumptions:** Discrete Logarithm (DL) problem in prime-order subgroup $G$ of order $q$ (or factoring/RSA for Guillou–Quisquater / Fiat–Shamir variants) + ROM.
- **Parameters:** Hash query count $q_H$, signing query count $q_S$, challenge space size $|C| = q$, adversary runtime $T$ and forging advantage $\varepsilon$.

## Proof Technique
1. **Signing-oracle simulation via HVZK + RO programming:** To answer signing queries without the secret key, the reduction picks challenge $h$ and response $s$ uniformly, computes commitment $R$, and programs $H(m, R) := h$, aborting only on an RO collision (bounded by $q_S(q_H + q_S)/|R|$).
2. **Rewinding / Forking Lemma:** Given a forger producing a valid forgery $(m, \sigma_1, h, \sigma_2)$ on the $i$-th RO query with non-negligible probability, rewind the adversary with the *exact same random tape* and identical RO answers up to query $i-1$, then supply fresh independent RO answers from query $i$ onward. With non-negligible probability, a second forgery $(m, \sigma_1, h', \sigma_2')$ with $h' \ne h$ is produced on the same commitment $\sigma_1$, allowing algebraic extraction of the discrete log $x = (s - s')/(h - h') \bmod q$.

## Claimed Bound & Tightness
- **Non-tight rewinding loss:** Extracting two forgeries incurs roughly a factor $q_H$ loss in probability (or $\sqrt{q_H \cdot \text{Adv}_{\text{DL}}}$ when inverted to bound $\text{Adv}_{\text{EUF-CMA}}$), plus signing-simulation RO programming collision loss $O(q_S(q_H+q_S)/q)$.
- Later work (Seurin, EUROCRYPT 2012) proved that for algebraic/generic reductions, the $\sqrt{q_H}$ loss for Schnorr signatures is essentially inherent, confirming the tightness of the Pointcheval–Stern / Bellare–Neven analysis modulo small constants.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (classic standing proof; later cleaned up and generalized by Bellare–Neven CCS 2006 `S07`, which avoided subtle splitting-lemma bookkeeping).
- **Why it is a model standing proof:**
  1. **Honest naming ("Security Arguments"):** Explicitly acknowledges reliance on the ROM heuristic.
  2. **Explicit RO collision accounting:** Tracks the probability that programming $H(m, R)$ collides with an already-queried input.
  3. **Exact commitment-binding requirement:** Requires the hash $H(m, \sigma_1)$ to include *both* the message $m$ and commitment $\sigma_1$ so the second run forks on the same $\sigma_1$.

## Modelling Target for ProofOven
- **Corpus Category G:** Standing Schnorr EUF-CMA proof in ROM (with explicit rewinding loss and RO-collision loss).
- **Corpus Categories C & E:** Contrasted directly against Category C perturbations (Schnorr omitting commitment or message from hash, reused nonce) and Category E perturbations (omitting the forking-lemma loss or ignoring RO-programming collisions).
