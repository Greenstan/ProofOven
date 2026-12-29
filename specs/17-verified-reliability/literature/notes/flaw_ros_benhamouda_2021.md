# Flaw Note: ROS Attacks on Blind & Threshold Signatures (Benhamouda et al., EUROCRYPT 2021)

- **Catalog ID:** `flaw_ros_benhamouda_2021`
- **Title:** *On the (In)security of ROS*
- **Authors:** Fabrice Benhamouda, Tancrède Lepoint, Julian Loss, Michele Orrù, Mariana Raykova
- **Year / Venue:** 2021, EUROCRYPT 2021 (LNCS 12696, pp. 33–53; Best Paper Award)
- **Verifiable References:** `DOI:10.1007/978-3-030-77870-5_2`; `ePrint:2020/945`
- **Status:** `BROKEN` (also `ASSUMPTION-BROKEN` for the ROS hardness conjecture)
- **Taxonomy Classes:** Class 9 (Broken assumption: ROS problem solved in polynomial time), Class 2 (Model gap: sequential vs. concurrent signing sessions)

## Object & Formal Definition
The **ROS problem** (Random inhomogeneities in an Overdetermined Solvable system of linear equations, introduced by Schnorr 2001): given a prime `p`, dimension `l`, and random oracle `H_ros : Z_p^l -> Z_p`, find `l+1` vectors `(rho_{k,1}, ..., rho_{k,l})` and a vector `(c_1, ..., c_l)` such that `sum_j rho_{k,j} c_j = H_ros(rho_{k,1}, ..., rho_{k,l}) mod p` for all `k in [0..l]`.
Schemes whose concurrent one-more unforgeability (OMUF) reduces to ROS include Schnorr blind signatures, Okamoto–Schnorr blind signatures, and 2-round threshold/multi-signatures (e.g., MuSig v1, CoSi, FROST without preprocessing/binding).

## Security Notion & Model
- **Notion:** One-More Unforgeability (OMUF) for blind signatures; EUF-CMA for concurrent 2-round multi-/threshold signatures.
- **Model:** Computational PPT adversary in the Random Oracle Model (ROM) opening `l > log_2 p` concurrent signing sessions.

## Assumptions & Parameters
- **Broken assumption:** Conjectured hardness of ROS for `l > log_2 p` (previously believed to require Wagner's sub-exponential `2^{O(sqrt(log p))}` algorithm).
- For 256-bit groups (`log_2 p = 256`), opening just `l = 257` concurrent signing sessions suffices.

## Proof Technique & Claimed Bound
- **Prior beliefs/proofs:** Schnorr (2001) proved blind Schnorr signatures secure in the GGM+ROM assuming ROS is hard; sequential-session proofs held for bounded concurrency `l = O(log lambda)`, while practitioners routinely assumed ROS remained hard for practical concurrency `l >= 256`.
- **Break (Benhamouda et al., EUROCRYPT 2021):** Gave a **polynomial-time algorithm** solving ROS whenever `l > log_2 p` by constructing an explicit linear combination over binary-encoded powers of 2 (`2^i mod p`) using two hash evaluations per coordinate (`c_{i,0}, c_{i,1}`), completely breaking concurrent Schnorr blind signatures and 2-round multi-signatures in milliseconds.

## Flaw Analysis

### 1. Exact Step That Failed
1. **Broken hardness assumption:** The community conjectured ROS had no polynomial-time algorithm because Wagner's `k`-sum attack was sub-exponential; Benhamouda et al. showed that for `l > log_2 p`, each coordinate can contribute a controlled bit (`0` or `2^i`) to target any desired right-hand side `H(rho_{l+1})` in polynomial time!
2. **Model gap (concurrency):** Sequential-session proofs (or proofs with `l = O(log lambda)` concurrency) were deployed in protocols allowing unbounded concurrent sessions (`l >= 256`), crossing directly into the broken regime.

### 2. Why Reviewers Missed It
For ~20 years after Schnorr (2001) and Wagner (2002), ROS was treated as a plausible generalized-birthday-hard assumption, and no algebraic structure linking binary representation to linear systems over `Z_p` was noticed. Simultaneously, protocol designers often treated sequential vs. concurrent oracle access as a minor technicality.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None — ProofOven's assumption registry does not currently flag `ROS` as `ASSUMPTION-BROKEN` for `l > log_2 p`, nor enforce concurrency bounds on oracle budgets.
- **Planned (Wave W2 — Verdicts, Wave W3 — Estimator, Wave W6 — Registry):**
  1. **Catalogued Assumption Registry (`std.assump`):** Register `ROS(p, l)` with an explicit parameter-dependent status: `ASSUMPTION-BROKEN(DOI:10.1007/978-3-030-77870-5_2)` whenever `l > log_2 p` (and sub-exponential Wagner cost otherwise).
  2. **Estimator & Verdict Lattice:** Any theorem citing `ROS(p, l)` with unconstrained concurrency `l` or `l > log_2 p` must output `ASSUMPTION-BROKEN(citation)` (never `PROVED` or `MEETS TARGET`).
  3. Validated by Oracles **O1** (manifest), **O4/O10** (literature & cost-model ground truth), and **O2** (concrete polynomial-time ROS forgery replay on toy blind Schnorr over small `p`).

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category F (Assumption perturbation: broken assumption) & Category G (Literature).
- **Minimal `.oven` design:**
  - Case 1: State a theorem proving `BlindSchnorr` is `OMUF` `assuming ROS(G, l)` with `G = P256` and concurrent sessions `l = 257` (or unbounded `l`).
  - Case 2: Implement toy `BlindSchnorr` over small prime `p = 17` (`log_2 p < 5`) with `l = 5` concurrent sessions and replay the Benhamouda et al. ROS solver to produce 6 valid signatures from 5 signing sessions.
- **Expected Verdicts:**
  - Case 1: `ASSUMPTION-BROKEN(DOI:10.1007/978-3-030-77870-5_2)` (never `PROVED`).
  - Case 2: `BURNT` (6 valid signatures on distinct messages verified from 5 oracle calls, replayed natively).
- **Label Provenance (§7.1):** Literature (O10: Benhamouda et al. EUROCRYPT 2021) + Exact small-instance replay (O2).
