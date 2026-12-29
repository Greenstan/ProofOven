# S09: Lindell (2017 / ePrint 2016/046) — How to Simulate It

## Reference
- **Author:** Yehuda Lindell
- **Title:** How to Simulate It – A Tutorial on the Simulation Proof Technique
- **Venue / Year:** *Tutorials on the Foundations of Cryptography* (dedicated to Oded Goldreich, Y. Lindell ed.), Springer, Chapter 6, 2017 (IACR ePrint 2016/046)
- **Verifiable Identifiers:** `DOI:10.1007/978-3-319-57048-8_6`; `ePrint:2016/046`

## Object & Formal Definition
- **Object:** Systematic tutorial formalizing **simulation-based security proofs** for two-party and multi-party computation (MPC) in both the **semi-honest** and **malicious** standalone models, illustrated with concrete protocols (e.g., Oblivious Transfer, Zero-Knowledge, Yao's garbled circuits, GMW, coin tossing).
- **Formal Definitions:**
  - *Semi-honest (deterministic functionality):* Correctness + existence of simulator $\mathcal{S}_i(1^n, x_i, f_i(x,y)) \stackrel{c}{\approx} \text{view}_i^\pi(x,y,n)$.
  - *Semi-honest (randomized functionality) & Malicious:* Indistinguishability of the **joint distribution** of the adversary's output and the honest parties' outputs:
    $$\{\text{IDEAL}_{f,\mathcal{S}(z),i}(x,y,n)\} \stackrel{c}{\approx} \{\text{REAL}_{\pi,\mathcal{A}(z),i}(x,y,n)\}$$

## Security Notion & Model
- **Notions:** Standalone semi-honest simulation security; standalone malicious simulation security (with abort); sequential modular composition theorem.
- **Model:** Computational standard model (and $\mathcal{F}$-hybrid model for sequential composition).

## Assumptions & Parameters
- **Tutorial-level:** Concrete worked examples rely on standard primitives (IND-CPA encryption, commitments, OT, PRFs, trapdoor permutations); parameterized by security parameter $n$ and number of parties.

## Proof Technique
- **Simulator construction discipline:** The simulator $\mathcal{S}$ receives *only* corrupted parties' inputs and their ideal functionality outputs—NEVER honest parties' inputs.
- **Joint-distribution verification:** Emphasizes why checking only the adversary's view fails for randomized functionalities and malicious adversaries (where corrupted inputs can correlate with honest outputs).
- **Input extraction & rewinding (malicious):** Demonstrates black-box extraction of a malicious adversary's effective input to feed to the ideal functionality, plus proving that rewinding runs in expected polynomial time without biasing output distributions.
- **Hybrid arguments:** Bridges $\text{REAL}$ to $\text{IDEAL}$ through intermediate hybrids so each computational indistinguishability claim reduces cleanly to a single primitive assumption.

## Claimed Bound & Tightness
- Asymptotic computational indistinguishability (negligible distinguishing advantage $\mu(n)$); explicit structural checklists prevent the classic simulation proof errors (secret-reading simulators, missing joint output coupling, non-polynomial expected-time rewinding errors).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (widely adopted graduate reference for MPC simulation proofs; zero known soundness flaws).
- **Why it is a model standing reference:**
  1. **Diagnoses the exact failure modes of simulation proofs:** Explicitly catalogs why forgetting joint honest outputs or letting $\mathcal{S}$ depend on honest inputs invalidates proofs.
  2. **Clear semi-honest vs. malicious boundary:** Demonstrates protocols secure against semi-honest adversaries that completely break under malicious adversaries.
  3. **Modular hybrid composition:** Shows how to prove sub-protocols cleanly via sequential composition in the $\mathcal{F}$-hybrid model.

## Modelling Target for ProofOven
- **Corpus Categories C, E, & G:**
  - Category C: Semi-honest protocol falsely claimed secure against malicious adversaries; PSI/MPC protocol leaking extra information (set size/order/elements) not in the ideal functionality.
  - Category E: Simulator that reads honest inputs (MUST be rejected by ProofOven's information-flow / simulation checker).
  - Category G: Standing semi-honest OT / Yao / additive secret-sharing simulation proof.
