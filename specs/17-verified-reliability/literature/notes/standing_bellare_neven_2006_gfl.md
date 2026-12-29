# S07: Bellare–Neven (CCS 2006) — Multi-Signatures & General Forking Lemma

## Reference
- **Authors:** Mihir Bellare, Gregory Neven
- **Title:** Multi-Signatures in the Plain Public-Key Model and a General Forking Lemma
- **Venue / Year:** *Proceedings of the 13th ACM Conference on Computer and Communications Security* (CCS '06), pp. 390–399, 2006
- **Verifiable Identifier:** `DOI:10.1145/1180405.1180453`

## Object & Formal Definition
- **Object:**
  1. The **General Forking Lemma (GFL)**: a standalone, application-agnostic probabilistic lemma about running a randomized algorithm $A(x, h_1, \dots, h_q)$ twice with shared coins and fresh suffixes $(h_I', \dots, h_q')$ from its chosen index $I \in \{1, \dots, q\}$.
  2. The **BN three-round Schnorr multi-signature scheme** secure in the **plain public-key model** (no Key Registration / Proof-of-Possession PKI required, resisting rogue-key attacks).

## Security Notion & Model
- **Notion:** Multi-signature unforgeability (**MS-UF-CMA**) in the plain public-key model: an adversary controls all co-signers' public keys arbitrarily (without proving knowledge of their secret keys) and wins by forging a valid multi-signature for a multiset of keys containing the honest signer's key $pk^*$ on an unsigned message $m$.
- **Model:** Computational **Random Oracle Model (ROM)**.

## Assumptions & Parameters
- **Assumptions:** Discrete Logarithm (DL) in prime-order cyclic group $\mathbb{G}$ of order $p$ + three domain-separated random oracles $H_0, H_1, H_2$.
- **Parameters:** Hash query bound $q = q_H$, challenge codomain size $h = |H|$, accepting probability $\text{acc}$ of wrapper algorithm $A$, signing queries $q_S$, maximum signers $N$.

## Proof Technique
- **General Forking Lemma (Lemma 1):** Decouples the probabilistic rewinding calculation entirely from cryptographic schemes. Defines explicit forking algorithm $F_A(x)$ that runs $A(x, h_1, \dots, h_q; \rho) \to (I, \sigma)$ and, if $I \ge 1$, re-runs $A(x, h_1, \dots, h_{I-1}, h_I', \dots, h_q'; \rho) \to (I', \sigma')$, outputting $(1, \sigma, \sigma')$ iff $I = I'$ and $h_I \ne h_I'$.
- **Rogue-key resistance:** Each signer's challenge $c_i = H_1(pk_i, L, R, m)$ binds the full list of participating public keys $L$, and a 3-round commit-then-open nonce phase ($t_i = H_0(R_i)$ before revealing $R_i$) allows the simulator to extract/program commitments safely in concurrent sessions.

## Claimed Bound & Tightness
- **Exact GFL Bound (Lemma 1):**
  $$\text{frk} \ge \text{acc} \cdot \left(\frac{\text{acc}}{q} - \frac{1}{h}\right) = \frac{\text{acc}^2}{q} - \frac{\text{acc}}{h}$$
  equivalently $\text{acc} \le \frac{q}{h} + \sqrt{q \cdot \text{frk}}$.
- **Tightness:** The GFL bound itself is sharp (tight up to small constants via Cauchy–Schwarz / Jensen's inequality); the resulting BN multi-signature reduction is non-tight ($\sqrt{q_H}$ loss), with all RO-collision and commit-opening terms explicitly bounded.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (the canonical form of the Forking Lemma used in virtually all modern Schnorr, multi-signature, and threshold-signature proofs, and mechanized in EasyCrypt and Lean/VCVio).
- **Why it is a model standing proof:**
  1. **Clean modularity:** Separating the GFL from the scheme proof prevents ad-hoc rewinding bugs (such as the flawed concurrent-rewinding arguments later broken by Drijvers et al., S&P 2019).
  2. **Exact elementary proof:** Lemma 1 is proved in ~15 lines using Jensen's inequality with zero hand-waving and exact constants.
  3. **Three-round commitment discipline:** The commit round $t_i = H_0(R_i)$ prevents adaptive Wagner/ROS algebraic attacks on concurrent multi-signing (whereas naive 2-round variants failed until MuSig2 `S34`).

## Modelling Target for ProofOven
- **Core Kernel Library:** ProofOven's standard library (`std.lemmas.GeneralForkingLemma`) should encode Bellare–Neven's exact $\text{frk} \ge \text{acc}(\text{acc}/q - 1/h)$ bound as a Lean-proved theorem rather than an ad-hoc rule.
- **Corpus Categories E & G:** Standing GFL application (Schnorr + BN multi-sig); Category E negative tests omitting the $1/h$ term or the $\sqrt{q}$ factor.
