# S05: Bellare–Rogaway (EUROCRYPT 2006) — Code-Based Game-Playing Proofs

## Reference
- **Authors:** Mihir Bellare, Phillip Rogaway
- **Title:** The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs
- **Venue / Year:** *Advances in Cryptology – EUROCRYPT 2006*, LNCS Vol. 4004, pp. 409–426, Springer, 2006 (extended preprint: IACR ePrint 2004/331)
- **Verifiable Identifiers:** `DOI:10.1007/11761679_25`; `ePrint:2004/331`

## Object & Formal Definition
- **Object:**
  1. A formal **code-based game-playing framework** where games are explicit probabilistic pseudocode programs (`Initialize`, oracle procedures, `Finalize`) with boolean flag `bad`.
  2. Concrete security analysis of **three-key Triple Encryption (3EDE)** ($E_{K_3}(E^{-1}_{K_2}(E_{K_1}(X)))$) in the Ideal Cipher Model, plus clean code-based proofs of the **PRP/PRF Switching Lemma**, **CBC-MAC**, and **OAEP IND-CPA**.

## Security Notion & Model
- **Notions:** PRP/SPRP security (for 3EDE), PRP/PRF indistinguishability, PRF security (CBC-MAC), IND-CPA (OAEP).
- **Model:** Computational; standard model for PRP/PRF switching, CBC-MAC; ROM for OAEP; **Ideal Cipher Model (ICM)** for 3EDE.

## Assumptions & Parameters
- **3EDE:** Ideal block cipher $E : \{0,1\}^k \times \{0,1\}^n \to \{0,1\}^n$; DES parameters $k = 56, n = 64$.
- **PRP/PRF Switching Lemma:** Information-theoretic, parameterized by query count $q$ and block domain size $N = 2^n$.

## Proof Technique
- **Identical-until-bad:** Two code-based games $G$ and $H$ are *syntactically identical* except in statements executed *after* a monotone boolean flag `bad` is set to `true`.
- **Fundamental Lemma of Game Playing (Lemma 2):** If $G$ and $H$ are identical-until-bad, then for every adversary $A$:
  $$|\Pr[G^A \Rightarrow 1] - \Pr[H^A \Rightarrow 1]| \le \Pr[G^A \text{ sets } \mathsf{bad}]$$
  (and likewise $\le \Pr[H^A \text{ sets } \mathsf{bad}]$).
- **Lazy sampling & coin-fixing:** Replaces eager random-table sampling with lazy sampling inside oracle code, and bounds $\Pr[H^A \text{ sets } \mathsf{bad}]$ via non-adaptive / worst-case coin-fixing once `bad` no longer affects oracle outputs in $H$.

## Claimed Bound & Tightness
- **PRP/PRF Switching Lemma:** $|\Pr[A^{\text{Perm}} \Rightarrow 1] - \Pr[A^{\text{Func}} \Rightarrow 1]| \le \frac{q(q-1)}{2 \cdot 2^n}$ (tight up to constant factor).
- **3EDE in ICM:** Security holds up to roughly $2^{78}$ queries for DES parameters ($k=56, n=64$), rigorously quantifying 3DES's security margin beyond $2^{56}$ against meet-in-the-middle attacks.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (widely recognized as the direct syntactic foundation of CertiCrypt, EasyCrypt, SSProve, and ProofOven's code-based games).
- **Why it is a model standing proof:**
  1. **Syntactic checkability:** Making identical-until-bad a *program-level* property eliminates hand-waving about probability spaces and enables mechanical verification (directly realized in EasyCrypt's `up-to-bad` pRHL rule).
  2. **Explicit termination/state discipline:** Requires `bad` to be monotone (never reset to `false`) and separates oracle execution from `Finalize`.
  3. **Canonical reusable lemmas:** The code-based PRP/PRF switching proof is concise, exact, and completely free of hand-waved conditioning.

## Modelling Target for ProofOven
- **Core Kernel Rule:** ProofOven's `bad_event` / up-to-bad tactic MUST be backed by a kernel-checked syntactic identical-until-bad + monotonicity side condition (never an unchecked tactic; see §1.1 example in `orchestrator_prompt.md`).
- **Corpus Category G:** Standing PRP/PRF Switching Lemma proof and basic CBC-MAC proof via identical-until-bad; Category E negative tests where code differs *before* `bad` is set or resets `bad := false`.
