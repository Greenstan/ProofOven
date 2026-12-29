# Flaw Note: SIDH / SIKE Key Recovery Attack (Castryck–Decru, EUROCRYPT 2023)

- **Catalog ID:** `flaw_sidh_castryck_decru_2023`
- **Title:** *An Efficient Key Recovery Attack on SIDH*
- **Authors:** Wouter Castryck, Thomas Decru
- **Year / Venue:** 2023, EUROCRYPT 2023 (LNCS 14008, pp. 423–447; ePrint posted July/August 2022)
- **Verifiable References:** `DOI:10.1007/978-3-031-30589-4_15`; `ePrint:2022/975`
- **Status:** `ASSUMPTION-BROKEN`
- **Taxonomy Classes:** Class 9 (Broken assumption: SIDH with auxiliary torsion points)

## Object & Formal Definition
Supersingular Isogeny Diffie–Hellman (SIDH, Jao–De Feo 2011) and its Fujisaki–Okamoto CCA-transformed KEM **SIKE** (NIST PQC Round 4 alternate):
- Public parameters: starting supersingular elliptic curve `E_0 / F_{p^2}` (`p = 2^a 3^b - 1`) with torsion bases `(P_A, Q_A)` of `E_0[2^a]` and `(P_B, Q_B)` of `E_0[3^b]`.
- Alice picks secret `2^a`-isogeny `phi_A : E_0 -> E_A` and publishes `(E_A, phi_A(P_B), phi_A(Q_B))` (auxiliary torsion-point images needed because isogenies do not commute).

## Security Notion & Model
- **Notion:** IND-CCA2 post-quantum KEM (SIKE) / key agreement (SIDH).
- **Model:** Classical and quantum PPT adversary (QROM / ROM).

## Assumptions & Parameters
- **Broken assumption:** Supersingular Isogeny Diffie–Hellman / Computational Supersingular Isogeny with Torsion Points (`CSSI-Torsion` / `SIDH` problem).
- Claimed security levels: SIKEp434 (NIST Level 1, 128-bit), SIKEp503, SIKEp610, SIKEp751 (NIST Level 5, 256-bit).

## Proof Technique & Claimed Bound
- **Prior proof:** Hofheinz–Hövelmanns–Kiltz FO transformation proved SIKE IND-CCA2 in ROM/QROM **strictly conditional** on the hardness of the SIDH/SI-DDH assumption with auxiliary torsion points.
- **Break (Castryck–Decru, ePrint 2022/975 / EUROCRYPT 2023; generalized to arbitrary starting curves by Robert, ePrint 2022/1038 & Maino–Martindale):** Using **Kani's reducibility criterion** on products of elliptic curves (`E_0 x E_A`), the authors constructed a polynomial-time "glue-and-split" chain of `(2,2)`-isogenies between abelian surfaces that tests guesses of the secret isogeny step-by-step using the published torsion-point images `(phi_A(P_B), phi_A(Q_B))`. Recovered SIKEp434's secret key in ~1 hour on a single CPU core (and SIKEp751 in hours), completely breaking SIDH/SIKE in classical polynomial time!

## Flaw Analysis

### 1. Exact Step That Failed
The FO-transform reduction itself was mathematically valid, **but** its underlying hardness assumption (SIDH with published torsion-point images) was false. Publishing `(phi_A(P_B), phi_A(Q_B))` gave away far more algebraic structure than pure isogeny path-finding; lifting the problem to dimension-2 abelian varieties (via Kani's theorem) turned the torsion images into an efficient distinguishing/recovery oracle for the secret isogeny.

### 2. Why Reviewers Missed It
For over a decade (2011–2022), cryptanalysts analyzed SIDH primarily in dimension 1 (elliptic curves and endomorphism rings) and assumed auxiliary torsion points only enabled active adaptive attacks (GPST 2016), which SIKE mitigated via Fujisaki–Okamoto. Nobody anticipated lifting a 1-dimensional curve problem into 2-dimensional (and later 4/8-dimensional) abelian varieties via Kani's 1997 algebraic-geometry theorem.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven's estimator / assumption registry does not yet maintain a provenance-backed broken-assumption status for `SIDH` / `SIKE`.
- **Planned (Wave W2 — Verdicts, Wave W3 — Estimator, Wave W6 — Registry):**
  1. **Catalogued Assumption Registry (`std.assump`):** Register `SIDH` / `SIKE` / `CSSI_Torsion` with `status = ASSUMPTION-BROKEN`, provenance `DOI:10.1007/978-3-031-30589-4_15; ePrint:2022/975`, concrete classical complexity = polynomial time.
  2. **Fail-closed Verdict & Estimator:** Any `theorem ... assuming SIDH(...)` or `refine` targeting SIKE parameters MUST emit `ASSUMPTION-BROKEN(ePrint:2022/975)` and `0` / poly-time bit security (overrides may NOT raise it above broken status!).
  3. Validated by Oracles **O1** (`es` manifest rows), **O5** (monotonicity & rebranding invariance), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category F (Assumption perturbation: broken assumption) & Category G (Literature).
- **Minimal `.oven` design:** Define an FO-transformed KEM `SIKE_KEM` `assuming SIDH(p434)` (even with a valid FO reduction skeleton) and `refine ... target: quantum 128 bits`. Include a variant that attempts a user security override `override: 128 bits`.
- **Expected Verdicts:**
  - Both variants: `ASSUMPTION-BROKEN(DOI:10.1007/978-3-031-30589-4_15)` (never `PROVED` or `MEETS TARGET`; override rejected because overrides may only lower estimates).
- **Label Provenance (§7.1):** Literature (O10: Castryck–Decru EUROCRYPT 2023 / ePrint 2022/975).
