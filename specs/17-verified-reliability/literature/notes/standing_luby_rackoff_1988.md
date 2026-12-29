# S02: Luby–Rackoff (1988) — Feistel PRP / SPRP Construction

## Reference
- **Authors:** Michael Luby, Charles Rackoff
- **Title:** How to Construct Pseudorandom Permutations from Pseudorandom Functions
- **Venue / Year:** *SIAM Journal on Computing*, Vol. 17, No. 2, pp. 373–386, April 1988 (conference precursor: STOC 1986)
- **Verifiable Identifier:** `DOI:10.1137/0217022`

## Object & Formal Definition
- **Object:** Balanced $r$-round Feistel permutation $\Psi(f_1, \dots, f_r)$ on $\{0,1\}^{2n}$ built from round functions $f_i : \{0,1\}^n \to \{0,1\}^n$.
- **Construction:** Each round maps $(L_{i-1}, R_{i-1}) \mapsto (R_{i-1}, L_{i-1} \oplus f_i(R_{i-1}))$.
  - 3-round Feistel $\Psi(f_1, f_2, f_3)$: targets PRP (chosen-plaintext permutation indistinguishability).
  - 4-round Feistel $\Psi(f_1, f_2, f_3, f_4)$: targets SPRP / super-PRP (chosen-plaintext and chosen-ciphertext permutation indistinguishability).

## Security Notion & Model
- **Notions:**
  - **PRP (CPA):** Indistinguishability from a uniformly random permutation $\Pi \xleftarrow{\$} \text{Perm}(\{0,1\}^{2n})$ with forward oracle access only.
  - **SPRP / Super-PRP (CCA):** Indistinguishability from $\Pi$ with both forward ($\Pi$) and inverse ($\Pi^{-1}$) oracle access.
- **Model:** Computational standard model (split cleanly into a computational hybrid step and an information-theoretic game analysis).

## Assumptions & Parameters
- **Assumptions:** Independent pseudorandom functions $f_1, \dots, f_r$ (each keyed independently over $\{0,1\}^n \to \{0,1\}^n$).
- **Parameters:** Half-block width $n$ (block width $2n$), query budget $q$, round count $r \in \{3, 4\}$. (1- and 2-round Feistel are provably insecure as PRPs; 3-round Feistel is provably insecure as an SPRP.)

## Proof Technique
1. **Computational hybrid:** Replace the $r$ independent PRFs $f_1, \dots, f_r$ one by one with truly random functions $R_1, \dots, R_r$, paying $\sum_{i=1}^r \text{Adv}^{\text{PRF}}(B_i)$.
2. **Information-theoretic bad-event analysis:** Bound the distinguishing advantage between $\Psi(R_1, \dots, R_r)$ and a random permutation $\Pi$ (or random function + PRP/PRF switching) by the probability of internal input collisions across $q$ queries.

## Claimed Bound & Tightness
- **Information-theoretic core:** Advantage is $O(q^2 / 2^n)$ (birthday bound in the *half-block* size $n$, not full block $2n$): concretely $q(q-1)/2^n$ (up to small explicit constant factors such as $3q^2/2^n$ or $5q^2/2^n$ depending on presentation/accounting).
- **Computational total:** $\text{Adv} \le r \cdot \text{Adv}^{\text{PRF}} + O(q^2 / 2^n)$.
- **Tightness:** Tight up to constant factors for 3- and 4-round Feistel (matching birthday distinguishers exist at $q \approx 2^{n/2}$). Later work (Patarin) proved higher-round Feistel can exceed the $2^{n/2}$ barrier, leaving the 3/4-round Luby–Rackoff theorems completely intact.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (classic landmark theorem; later simplified via Patarin's H-coefficient method and Bellare–Rogaway code-based games, with no flaw in the theorem statement).
- **Why it is a model standing proof:**
  1. **Clean computational / information-theoretic decomposition:** Isolates the computational PRF assumption into an elementary $r$-step hybrid before analyzing collisions purely combinatorially.
  2. **Sharp round thresholds:** Proves both positive bounds (3 rounds for PRP, 4 rounds for SPRP) and explains why fewer rounds fail—directly governing block-cipher security boundaries.
  3. **Exact half-block birthday accounting:** Correctly tracks $2^n$ (half-block) rather than $2^{2n}$ (full block) in collision bounds.

## Modelling Target for ProofOven
- **Corpus Categories B & G:**
  - Category B parameter perturbation: Feistel 1–4 rounds (1–2 rounds BURNT as PRP; 3 rounds PROVED as PRP but BURNT as SPRP; 4 rounds PROVED as SPRP) and block-size perturbation verifying the half-block $q^2/2^n$ birthday bound.
  - Category G standing proof: V3 kernel / Lean 4 game-hopping + bad-event collision bound + O2 small-instance exact enumeration on $n \in \{2,3,4\}$.
