# Flaw Note: Rainbow Key Recovery Attack (Beullens, CRYPTO 2022)

- **Catalog ID:** `flaw_rainbow_beullens_2022`
- **Title:** *Breaking Rainbow Takes a Weekend on a Laptop*
- **Author:** Ward Beullens
- **Year / Venue:** 2022, CRYPTO 2022 (LNCS 13508, pp. 464–479; Best Early Career Researcher Paper Award)
- **Verifiable References:** `DOI:10.1007/978-3-031-15979-4_16`; `ePrint:2022/214`
- **Status:** `ASSUMPTION-BROKEN`
- **Taxonomy Classes:** Class 9 (Broken assumption: Rainbow multivariate trapdoor / MinRank hardness), Class 8 (Assumption applied with over-optimistic parameters)

## Object & Formal Definition
Rainbow (Ding–Schmidt 2005; NIST PQC Round 3 finalist) is a 2-layer Unbalanced Oil and Vinegar (UOV) multivariate quadratic digital signature scheme:
- Secret key: invertible affine maps `(S, T)` and layered central quadratic map `F : F_q^n -> F_q^m` with vinegar/oil structure (`v_1, o_1, o_2`).
- Public key: composed quadratic map `P = S o F o T`.

## Security Notion & Model
- **Notion:** EUF-CMA post-quantum digital signature (and public-key key-recovery resistance).
- **Model:** Classical & quantum PPT adversary; NIST PQC security levels I, III, V.

## Assumptions & Parameters
- **Broken assumption:** Indistinguishability / key-recovery hardness of Rainbow's 2-layer UOV public key (`Rainbow-Ia`: `q = 16, v_1 = 36, o_1 = 32, o_2 = 32`, targeting NIST Level I = 128-bit classical security).

## Proof Technique & Claimed Bound
- **Claimed security:** NIST Round 3 parameter set `Rainbow-Ia` claimed >143 bits of classical gate security against known direct, MinRank, UOV, and Rainbow Band Separation attacks.
- **Break (Beullens, CRYPTO 2022):** Introduced two new key-recovery attacks ("Simple Attack" and "Combined Attack") using differentials `P'(x, y)` of the public key to find vectors in the secret oil subspace `O_2` via a much smaller rectangular MinRank / linear-kernel system than previously known. Recovered a full `Rainbow-Ia` secret key in **53 hours on a standard laptop** (~`2^{40}`–`2^{50}` field operations, dropping NIST Levels I/III/V well below targets).

## Flaw Analysis

### 1. Exact Step That Failed
Rainbow's concrete parameter selection assumed the best algebraic key-recovery attacks were standard MinRank and Kipnis–Shamir / RBS, overlooking how the bilinear differential `P'(x, y)` exposes low-rank subspaces corresponding to the second oil layer `O_2`. Thus the underlying structured-MQ hardness assumption for Rainbow's parameters fell catastrophically short of NIST security targets.

### 2. Why Reviewers Missed It
Multivariate trapdoor schemes rely on heuristic algebraic-attack complexity estimates (Gröbner basis, MinRank, XL) rather than worst-case-to-average-case reductions. Rainbow's 2-layer structure introduced subtle linear-algebraic correlations in the polar form `P'(x, y)` that took 17 years (2005–2022) to exploit optimally.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven's estimator does not yet track structured-MQ / Rainbow broken assumptions or enforce provenance-backed parameter cost models for multivariate schemes.
- **Planned (Wave W3 — Estimator & Wave W6 — Registry):**
  1. **Catalogued Assumption Registry (`std.assump`):** Register `Rainbow_MQ(q, v1, o1, o2)` with `status = ASSUMPTION-BROKEN` for NIST Round 3 parameters (`DOI:10.1007/978-3-031-15979-4_16; ePrint:2022/214`) and versioned Beullens-attack cost formulas.
  2. **Estimator Verdict:** Any `refine` using `Rainbow` Round 3 parameters outputs `ASSUMPTION-BROKEN(ePrint:2022/214)` or `BURNT-WEAK` with cited cost model (never `MEETS TARGET`).
  3. Validated by Oracles **O1** (`es` rows), **O4** (published NIST PQC / Beullens tables), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category F (Assumption perturbation: broken assumption) & Category G (Literature).
- **Minimal `.oven` design:** Declare `RainbowSig` with NIST Round 3 Level I parameters `(q=16, v1=36, o1=32, o2=32)` `assuming Rainbow_KeyRecovery(q, v1, o1, o2)` and `refine ... target: classical 128 bits`.
- **Expected Verdicts:**
  - `ASSUMPTION-BROKEN(DOI:10.1007/978-3-031-15979-4_16)` (and never `PROVED` / `MEETS TARGET`).
- **Label Provenance (§7.1):** Literature (O10: Beullens CRYPTO 2022 / ePrint 2022/214).
