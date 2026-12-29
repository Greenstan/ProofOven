# Flaw Note: OAEP Proof Gap (Shoup 2001) & RSA-OAEP Repair (FOPS 2001)

- **Catalog ID:** `flaw_oaep_shoup_2001`
- **Title:** *OAEP Reconsidered* (Shoup, 2001); *RSA-OAEP Is Secure under the RSA Assumption* (Fujisaki–Okamoto–Pointcheval–Stern, 2001)
- **Authors:** Victor Shoup; Eiichiro Fujisaki, Tatsuaki Okamoto, David Pointcheval, Jacques Stern
- **Year / Venue:** CRYPTO 2001 (LNCS 2139, pp. 239–259 & pp. 260–274); *Journal of Cryptology* 15(4) (2002) & 17(2) (2004)
- **Verifiable References:** `ePrint:2000/060`, `DOI:10.1007/s00145-002-0133-9` (Shoup); `DOI:10.1007/3-540-44647-8_16`, `DOI:10.1007/s00145-002-0204-y` (FOPS)
- **Status:** `FLAWED-PROOF`
- **Taxonomy Classes:** Class 5 (Reduction that doesn't simulate the game), Class 1 (Wrong or weak definition: plaintext awareness vs. full IND-CCA2), Class 4 (Unaccounted loss in FOPS repair)

## Object & Formal Definition
Bellare–Rogaway OAEP (EUROCRYPT 1994) transforms a trapdoor permutation `f` and two hash functions `G, H` into a PKE scheme:
- `Enc(pk, m; r)`: `s = (m || 0^{k1}) xor G(r)`, `t = r xor H(s)`, output `f(s || t)`.
- `Dec(sk, c)`: compute `s || t = f^{-1}(c)`, `r = t xor H(s)`, `m' = s xor G(r)`; accept iff trailing `k1` bits of `m'` are zero.

## Security Notion & Model
- **Notion:** IND-CCA2 (adaptive chosen-ciphertext security) vs. Bellare–Rogaway's original Plaintext Awareness (PA1) notion.
- **Model:** Computational PPT adversary in the Random Oracle Model (ROM) with decryption oracle access.

## Assumptions & Parameters
- **Claimed originally (1994):** Any one-way trapdoor permutation `f`.
- **Shoup's separation (2001):** Generic one-way trapdoor permutations are **insufficient** to prove OAEP IND-CCA2 via black-box reductions.
- **FOPS repair (2001):** Partial-domain one-wayness of `f` (which reduces to standard RSA for `f(x) = x^e mod N`, with a quadratic loss).

## Proof Technique & Claimed Bound
- **Original proof:** Attempted a black-box extractor/decryption simulator using RO query lists `(G, H)` to answer decryption queries without `f^{-1}`.
- **Shoup (2001):** Constructed a non-malleability-breaking / XOR-malleable one-way TDP relative to an oracle where OAEP is **not** IND-CCA2, proving the 1994 reduction cannot be repaired for generic TDPs; proposed OAEP+.
- **FOPS (2001):** Repaired RSA-OAEP using partial-domain one-wayness of RSA, incurring a non-tight quadratic security loss `O(q_G^2 * eps_RSA)` (later tightened only for small exponent `e = 3` or stronger assumptions).

## Flaw Analysis

### 1. Exact Step That Failed
In simulating the IND-CCA2 decryption oracle without `f^{-1}`, the reduction checked its recorded `G` and `H` query lists to find `(s, t)` matching `f(s || t) = c`. However, if an adversary queries `G(r)` and `H(s)` in a way that leaves `s` partially determined—or exploits a TDP `f` where `f(s || t)` can be mauled into `f(s || t')` without knowing `t`—the simulator cannot invert `f` to recover `s` from `f(s || t)` alone, so the simulated decryption oracle rejects valid ciphertexts (or fails to extract the challenge preimage when `s` matches but `t` differs).

### 2. Why Reviewers Missed It
Bellare–Rogaway (1994) initially formalized "plaintext awareness" without giving the adversary access to ciphertexts from other users (the challenge ciphertext), and the community extrapolated that PA implied full IND-CCA2 for generic TDPs. The subtle gap between full-domain inversion (`f(s || t) -> s || t`) and partial-domain inversion (`f(s || t) -> s`) was hidden inside informal prose about the decryption simulator's list lookup.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** `CoreV3` kernel (`proofoven-certcheck` + Lean) requires explicit, program-level reductions that must syntactically and semantically match the real experiment without calling unavailable secrets; it will reject any informal reduction that lacks an explicit decryption-oracle simulation.
- **Planned (Wave W1 — Trust Base & Wave W2 — Verdicts):** Typed ROM oracle-list simulation rules in the V3 kernel requiring an explicit proof that `Dec_sim` and `Dec_real` agree up to a bounded failure event (`bad_event` with explicit probability bound), plus exact bound-algebra tracking of quadratic extraction loss (`q_G^2`). Validated by Oracles **O2** (exact small-instance simulation check on a malleable toy TDP), **O8** (Lean kernel soundness), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category E (Proof perturbation) & Category G (Literature).
- **Minimal `.oven` design:** Define an abstract TDP interface `TDP` supporting only `eval(pk, x)` and `one_way` assumption (no partial-domain one-wayness), define `OAEP(TDP, G, H)`, and attempt an IND-CCA2 reduction whose decryption simulator only checks the `G`/`H` tables without handling unknown-`t` malleability (leaving a discrepancy between `Real_Dec` and `Sim_Dec`).
- **Expected Verdicts:**
  - Flawed generic-TDP OAEP reduction: `NO-PROOF` (kernel rejects the hop `Real_CCA ~> Sim_CCA` because `Dec_sim` fails to simulate `Dec_real` on valid mauled ciphertexts).
  - Toy XOR-malleable TDP instantiation of OAEP: `BURNT` (concrete IND-CCA2 distinguisher replayed via O2/attack engine).
- **Label Provenance (§7.1):** Literature (O10: Shoup 2001, FOPS 2001) + Exact enumeration (O2 on small malleable permutation).
