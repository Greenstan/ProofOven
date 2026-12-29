# Flaw Note: GeMSS / HFEv- Key Recovery Attack (Tao–Petzoldt–Ding, CRYPTO 2021)

- **Catalog ID:** `flaw_gemss_hfev_tao_2021`
- **Title:** *Efficient Key Recovery for All HFE Signature Variants*
- **Authors:** Chengdong Tao, Albrecht Petzoldt, Jintai Ding
- **Year / Venue:** 2021, CRYPTO 2021 (LNCS 12825, pp. 70–93)
- **Verifiable References:** `DOI:10.1007/978-3-030-84242-0_4`; `ePrint:2020/1424`
- **Status:** `ASSUMPTION-BROKEN`
- **Taxonomy Classes:** Class 9 (Broken assumption: HFEv- / GeMSS trapdoor MinRank hardness), Class 8 (Assumption applied with insufficient parameters)

## Object & Formal Definition
GeMSS (Casanova et al., NIST PQC Round 3 alternate) is a multivariate quadratic digital signature scheme built on the `HFEv-` (Hidden Field Equations with vinegar variables and minus projections) trapdoor over `F_2`:
- Central polynomial `F(X, v_1, ..., v_v)` of low degree `D` over extension field `F_{2^n}`, hidden by secret affine transforms `(S, T)` and `a` dropped equations (`minus` modifier).

## Security Notion & Model
- **Notion:** Post-quantum EUF-CMA digital signature and key-recovery resistance.
- **Model:** Classical & quantum PPT adversary; NIST PQC Security Levels I, III, V (`GeMSS128`, `GeMSS192`, `GeMSS256`).

## Assumptions & Parameters
- **Broken assumption:** Key-recovery hardness of the `HFEv-` trapdoor (specifically MinRank / Kipnis–Shamir resistance of `GeMSS128` parameters `n = 174, D = 513, v = 12, a = 12`, claiming 128-bit classical security).

## Proof Technique & Claimed Bound
- **Claimed security:** GeMSS Round 3 specification claimed `GeMSS128` achieved >128-bit security against MinRank and direct algebraic attacks (estimating Kipnis–Shamir MinRank complexity above `2^{140}`).
- **Break (Tao–Petzoldt–Ding, CRYPTO 2021):** Exploited the structural property that the low-rank `HFEv-` central map retains small rank even after projecting away vinegar variables (`projected MinRank` / support-minors modeling), reducing `GeMSS128` key recovery far below the 128-bit target (practical key recovery demonstrated on reduced/full challenges and dropping `GeMSS128` / `GeMSS192` / `GeMSS256` below NIST Levels I/III/V, leading NIST to drop GeMSS after Round 3).

## Flaw Analysis

### 1. Exact Step That Failed
The concrete security claim for GeMSS assumed the `minus` (`a`) and `vinegar` (`v`) modifiers prevented efficient MinRank extraction of the secret `HFE` quadratic form. Tao, Petzoldt, and Ding proved that restricting to a subspace eliminates the vinegar rank contribution and lets support-minors MinRank solvers recover the secret key far faster than claimed.

### 2. Why Reviewers Missed It
Like Rainbow, HFEv- lacked a worst-case reduction to an unstructured hard problem; its security estimates extrapolated older Kipnis–Shamir algorithms without accounting for newer support-minors / projection MinRank techniques.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven's estimator lacks structured multivariate/HFEv- assumptions and provenance-tracked NIST PQC attack cost models.
- **Planned (Wave W3 — Estimator & Wave W6 — Registry):**
  1. **Catalogued Assumption Registry (`std.assump`):** Register `HFEv_Minus` / `GeMSS` with provenance `DOI:10.1007/978-3-030-84242-0_4; ePrint:2020/1424`, marking Round 3 GeMSS parameter sets as `ASSUMPTION-BROKEN` / `BURNT-WEAK` under the Tao–Petzoldt–Ding projected MinRank cost model.
  2. Validated by Oracles **O1** (`es` manifest rows), **O4** (published attack tables), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category F (Assumption perturbation: broken PQC assumption) & Category G (Literature).
- **Minimal `.oven` design:** Define `GeMSS128_Sig` `assuming HFEv_Minus(n=174, D=513, v=12, a=12)` with `refine ... target: classical 128 bits`.
- **Expected Verdicts:**
  - `ASSUMPTION-BROKEN(DOI:10.1007/978-3-030-84242-0_4)` or `BURNT-WEAK` with cited Tao–Petzoldt–Ding cost model (never `MEETS TARGET` or `PROVED`).
- **Label Provenance (§7.1):** Literature (O10: Tao–Petzoldt–Ding CRYPTO 2021 / ePrint 2020/1424).
