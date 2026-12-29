# Flaw Note: Lim–Lee Small-Subgroup Key Recovery Attack (CRYPTO 1997)

- **Catalog ID:** `flaw_lim_lee_subgroup_1997`
- **Title:** *A Key Recovery Attack on Discrete Log-based Schemes Using a Prime Order Subgroup*
- **Authors:** Chae Hoon Lim, Pil Joong Lee
- **Year / Venue:** 1997, CRYPTO 1997 (LNCS 1294, pp. 249–263)
- **Verifiable References:** `DOI:10.1007/BFb0052240`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 8 (Assumption applied in the wrong group: composite ambient group `Z_p^*` without subgroup membership check), Class 10 (Implementation omitting public-key/message validation assumed by the proof)

## Object & Formal Definition
Discrete-logarithm-based key exchange (Diffie–Hellman) and public-key encryption (ElGamal) operating in a prime-order subgroup `G` of order `q` inside `Z_p^*` (where `p - 1 = q * prod p_i^{e_i}` has smooth cofactor factors `p_i`), when the receiver computes `y^x mod p` on an untrusted incoming element `y` without checking `y^q == 1 mod p`.

## Security Notion & Model
- **Notion:** Static key secrecy / IND-CCA / AKE key secrecy against an active adversary supplying malformed group elements.
- **Model:** Computational active adversary interacting with a static-key oracle computing `y -> f(y^x mod p)` (e.g., key confirmation or decryption).

## Assumptions & Parameters
- DDH / CDH in prime-order subgroup `G` of order `q`, **misapplied** to the ambient composite-order group `Z_p^*` of order `p - 1`. (Note also that DDH itself is unconditionally **false** in full `Z_p^*` because the Legendre symbol `(g^a / p) = (-1)^a` leaks parity of exponents!)

## Proof Technique & Claimed Bound
- **Flawed assumption:** Schemes proved secure in an abstract prime-order group `G` were instantiated in `Z_p^*` without enforcing `y in G`.
- **Attack (Lim–Lee, CRYPTO 1997):** By sending elements `y_i` of small prime order `p_i | (p - 1) / q`, the adversary constrains `y_i^x` to a tiny subgroup of size `p_i`, solves `x mod p_i` by exhaustive search / baby-step giant-step, and combines residues via the Chinese Remainder Theorem (CRT) to recover the entire static private key `x` modulo `prod p_i` (or full `x` once `prod p_i > q`).

## Flaw Analysis

### 1. Exact Step That Failed
The security reduction assumed every group element lies in the prime-order subgroup `G` (where every non-identity element has order `q` and DDH/CDH holds). Without enforcing `y in G` (`y != 1 && y^q == 1 mod p`), the ambient group `Z_p^*` exposes small-order subgroups and quadratic-residuosity characters (Legendre symbol) where DDH and Pohlig–Hellman hardness completely fail.

### 2. Why Reviewers Missed It
Textbook and paper proofs abstract the group as "let `G` be a cyclic group of prime order `q`", hiding the ambient representation `Z_p^*` (or elliptic curve with cofactor `h > 1`). The necessity of validating untrusted inputs against subgroup membership falls between the abstract proof and concrete arithmetic.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven's `algebra G : PrimeOrderGroup` currently lacks strict enforcement distinguishing `Z_p^*` (full multiplicative group) from prime-order subgroups, and does not reject DDH applied to `Z_p^*` or unchecked ambient inputs.
- **Planned (Wave W1 — Trust Base, Wave W3 — Estimator, Wave W4 — Cryptanalysis):**
  1. **Typed Group Algebra & Assumption Applicability (`std.assump`):** Reject `DDH(Z_p^*)` immediately as `ASSUMPTION-INAPPLICABLE` (Legendre symbol breaks DDH in `Z_p^*` for any odd prime `p > 2`!) and reject applying `PrimeOrderGroup` assumptions to composite-order groups without subgroup membership validation.
  2. **Cryptanalysis attack (Wave W4):** Automated Legendre-symbol DDH distinguisher on `Z_p^*` (exact advantage 1/2) and small-subgroup CRT key-recovery attack on unchecked `y^x mod p`, verified by independent replay (`BURNT`).
  3. Validated by Oracles **O2** (exact enumeration on `Z_p^*` for small primes `p = 23, 47`), **O5**, and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category B (Parameter perturbation: `Z_p^*` vs. prime-order subgroup) & Category F (Assumption perturbation: wrong group) & Category G (Literature).
- **Minimal `.oven` design:**
  - Case 1: ElGamal instantiated over `Z_p^*` (full multiplicative group, generator `g` of order `p-1`) attempting `by reduce DDH(Z_p^*)`.
  - Case 2: Static DH oracle over `Z_p^*` (`p = 2*3*5*11 + 1 = 331`, subgroup `q = 11`, cofactor `30`) without `y^q == 1` check.
- **Expected Verdicts:**
  - Case 1: `ASSUMPTION-INAPPLICABLE` (for proof) and `BURNT` (for `attack`: Legendre symbol distinguishes ElGamal ciphertexts with exact advantage `>= 1/4`, verified by O2).
  - Case 2: `BURNT` (small-subgroup CRT attack recovers `sk mod 30`, replayed natively).
- **Label Provenance (§7.1):** Literature (O10: Lim–Lee CRYPTO 1997; Boneh 1998) + Exact small-group enumeration (O2).
