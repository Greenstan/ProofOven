# Flaw Note: GCM Security Proof Flaws (Iwata–Ohashi–Minematsu, CRYPTO 2012)

- **Catalog ID:** `flaw_gcm_iwata_2012`
- **Title:** *Breaking and Repairing GCM Security Proofs*
- **Authors:** Tetsu Iwata, Keisuke Ohashi, Kazuhiko Minematsu
- **Year / Venue:** 2012, CRYPTO 2012 (LNCS 7417, pp. 31–49)
- **Verifiable References:** `DOI:10.1007/978-3-642-32009-5_3`; `ePrint:2012/438`
- **Status:** `FLAWED-PROOF`
- **Taxonomy Classes:** Class 3 (Hop between non-equivalent games), Class 4 (Unaccounted loss / wrong collision bound), Class 8 (Assumption/lemma applied outside its valid parameter regime: `|IV| != 96`)

## Object & Formal Definition
AES-GCM (NIST SP 800-38D) is a nonce-based AEAD mode combining CTR encryption with the polynomial universal hash `GHASH_H` over `GF(2^{128})`:
- When `|IV| = 96` bits, initial counter `J_0 = IV || 0^{31} || 1`.
- When `|IV| != 96` bits, `J_0 = GHASH_H(IV || 0^s || [|IV|]_{64})`.
- Encryption uses `CTR` starting at `inc_32(J_0)`; authentication tag is `GHASH_H(A, C) xor E_K(J_0)`.

## Security Notion & Model
- **Notion:** Nonce-respecting AEAD: IND-CPA privacy and authenticity (INT-CTXT / forgery resistance) in the standard model.
- **Model:** Computational PPT adversary making `q` encryption queries and `q_v` decryption/verification queries with distinct nonces (nonces of arbitrary or non-96-bit length).

## Assumptions & Parameters
- Underlying block cipher `E_K : {0,1}^{128} -> {0,1}^{128}` is a secure PRP.
- Parameters: block length `n = 128`, IV length `l_IV`, total encrypted blocks `sigma`, max IV blocks `l_A`.

## Proof Technique & Claimed Bound
- **Original McGrew–Viega proof (INDOCRYPT 2004 / NIST submission):** Bounded the probability of counter-block collisions when `|IV| != 96` by claiming a lemma about the collision probability of `inc_32^i(GHASH_H(IV)) = inc_32^j(GHASH_H(IV'))`.
- **Iwata–Ohashi–Minematsu (CRYPTO 2012):** Refuted the counter-collision lemma with an explicit counterexample showing the probability can be `2^{22}` times larger than claimed for certain parameters (and broke the main privacy and authenticity theorems for `|IV| != 96`); then provided a repaired proof with a significantly weaker (larger) concrete bound depending on `l_IV` and `sigma`.

## Flaw Analysis

### 1. Exact Step That Failed
In Lemma 1 of the original McGrew–Viega GCM proof, the authors bounded the probability over uniform `H in GF(2^{128})` that two distinct IVs produce colliding counter blocks after 32-bit increments (`inc_32^i(GHASH_H(IV)) = inc_32^j(GHASH_H(IV'))`). They treated the 32-bit integer addition `inc_32` as if it commuted cleanly with `GF(2^{128})` XOR/polynomial structure, ignoring carries in the lower 32 bits. Because `inc_32^i(x) xor inc_32^j(y)` takes up to `2^{32}` (or carry-dependent) values rather than a single fixed constant in `GF(2^{128})`, the number of roots of the resulting polynomial equation in `H` was severely underestimated.

### 2. Why Reviewers Missed It
The flaw occurred only on the non-default branch (`|IV| != 96` bits) and relied on an intuitive-looking algebraic conflation of modular addition (`+ mod 2^32`) with XOR (`xor` in `GF(2^{128})`). Reviewers checked the common `|IV| = 96` path carefully and skimmed the auxiliary collision lemma for arbitrary-length IVs.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** `proofoven-rewrite` and `proofoven-ir` currently suffer from type-erasure / unchecked algebraic rewrites (Spec 16 `pc01`), which is precisely the kind of bug that permits conflating `BitVec` addition and XOR!
- **Planned (Wave W1 — Trust Base & Wave W3 — Estimator):**
  1. **Typed algebraic side conditions** distinguishing `GF(2^n)` XOR from `Z_{2^32}` modular addition (`inc_32`), forbidding unsound rewrites between ring/field structures.
  2. **Exact bound algebra** in `proofoven-certcheck` / Lean kernel requiring every `bad_event` collision bound over a polynomial hash to derive its root count from a proved algebraic lemma rather than an asserted constant.
  3. Validated by Oracles **O2** (exact small-instance enumeration over `GF(2^8)` with 4-bit counter `inc_4`, where the exact collision probability immediately exceeds the false bound!) and **O8** (Lean soundness).

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category E (Proof perturbation: wrong collision loss) & Category G (Literature).
- **Minimal `.oven` design:** Model a toy GCM-like `J0 = GHASH_H(IV)` over `GF(2^8)` with 4-bit modular increment `inc_4(J0)` vs. `xor` masking. Include a proof attempting a `bad_event` hop claiming collision probability `<= l / 2^8` for `inc_4^i(GHASH_H(IV)) == inc_4^j(GHASH_H(IV'))` (ignoring carry multiplicity).
- **Expected Verdicts:**
  - Flawed bound proof: `NO-PROOF` (kernel rejects unproved algebraic collision bound; O2 exact small-instance checker refutes the claimed probability bound numerically).
  - Repaired bound with explicit carry factor: `PROVED` (once exact carry-multiplicity lemma is discharged).
- **Label Provenance (§7.1):** Literature (O10: Iwata–Ohashi–Minematsu 2012) + Exact small-instance enumeration (O2 on `GF(2^8)`).
