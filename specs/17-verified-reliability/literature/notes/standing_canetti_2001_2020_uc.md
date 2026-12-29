# S08: Canetti (FOCS 2001 / ePrint 2000/067 / JACM 2020) — Universally Composable (UC) Security

## Reference
- **Author:** Ran Canetti
- **Title:** Universally Composable Security: A New Paradigm for Cryptographic Protocols (JACM title: *Universally Composable Security*)
- **Venue / Year:** *42nd Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2001), pp. 136–145, 2001; living technical report IACR ePrint 2000/067; archival journal version *Journal of the ACM* (JACM), Vol. 67, No. 5, Article 29, pp. 1–94, 2020
- **Verifiable Identifiers:** `DOI:10.1109/SFCS.2001.959888` (FOCS 2001); `ePrint:2000/067`; `DOI:10.1145/3402457` (JACM 2020)

## Object & Formal Definition
- **Object:** The **Universal Composability (UC)** execution and security framework:
  - System of Interactive Turing Machines (ITMs) with session IDs (`sid`), party IDs (`pid`), and polynomial-time runtime discipline (locally polynomial / ITI runtime bounds in the 2020 JACM revision).
  - **Ideal functionality** $\mathcal{F}$ specifying both correctness and allowable leakage/adversarial influence.
  - **Protocol realization** $\pi$ UC-realizes $\mathcal{F}$ ($\pi \ge_{\text{UC}} \mathcal{F}$) if for every PPT adversary $\mathcal{A}$ there exists a PPT simulator $\mathcal{S}$ such that for every PPT environment $\mathcal{Z}$:
    $$\text{EXEC}_{\pi,\mathcal{A},\mathcal{Z}} \approx \text{IDEAL}_{\mathcal{F},\mathcal{S},\mathcal{Z}}$$
  - **Dummy adversary lemma:** Equivalence between quantifying over all $\mathcal{A}$ and proving security against the single *dummy adversary* $\mathcal{D}$ that merely forwards messages between $\mathcal{Z}$ and protocol parties.

## Security Notion & Model
- **Notion:** Universally composable real/ideal simulation security under arbitrary concurrent composition (with static or adaptive corruptions).
- **Model:** Computational; standard model or $\mathcal{G}$-hybrid / global-UC (GUC) setup models (e.g., $\mathcal{F}_{\text{CRS}}, \mathcal{F}_{\text{RO}}, \mathcal{F}_{\text{CA}}$), since Canetti–Fischlin (2001) proved UC commitment/MPC is impossible in the plain model without setup.

## Assumptions & Parameters
- **Framework-level:** No single cryptographic assumption; concrete UC realizations rely on setup functionalities plus computational assumptions (e.g., DDH, LWE, trapdoor permutations).

## Proof Technique
- **Universal Composition Theorem:** If $\pi$ UC-realizes $\mathcal{F}$ and a higher-level protocol $\rho^{\mathcal{F}}$ makes calls to $\mathcal{F}$, then replacing calls to $\mathcal{F}$ with instances of $\pi$ yields $\rho^{\pi}$ indistinguishable from $\rho^{\mathcal{F}}$ to any PPT environment $\mathcal{Z}$. Proved via a hybrid argument over the polynomial number of concurrent $\mathcal{F}$-sessions invoked by $\mathcal{Z}$, using $\mathcal{Z}$ as a distinguisher against the single-session realization.
- **Straight-line simulation:** Because the environment $\mathcal{Z}$ is interactive and external, UC simulators cannot rewind $\mathcal{Z}$—requiring straight-line extractable/equivocable primitives (typically enabled by setup such as CRS or RO).

## Claimed Bound & Tightness
- Stated asymptotically in terms of negligible distinguishing advantage in security parameter $\kappa$; concrete composition over $m$ concurrent sessions adds at most $m$ times the single-session realization error.
- **Historical errata / refinements:** Early drafts (2000–2005) underwent substantial formal refinements to polynomial-time ITI execution definitions (avoiding exponential blowup across unbounded machine spawning) culminating in the rigorously updated JACM 2020 edition.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (the archival JACM 2020 formalization is the gold-standard foundation for composable protocol security).
- **Why it is a model standing reference:**
  1. **Compositional guarantee:** Eliminates the classic standalone-vs-concurrent composition gap where individually proven sub-protocols break when combined.
  2. **Explicit dummy-adversary reduction:** Simplifies every UC proof to constructing one straight-line simulator $\mathcal{S}$ against the dummy adversary $\mathcal{D}$.
  3. **Explicit setup transparency:** Forces every trust assumption (PKI, CRS, clock, RO) to appear explicitly as a hybrid functionality $\mathcal{F}$.

## Modelling Target for ProofOven
- **Simulation / Functionality Engine (`realizes`):** ProofOven's `realizes` / real-vs-ideal functionality checks (Wave W2, §10) MUST be grounded in explicit real/ideal simulation semantics (never label-only or heuristic), enforcing that simulators cannot read honest parties' secret inputs (Category E/C).
- **Corpus Category G:** Standing simple UC / hybrid-model realization (e.g., $\mathcal{F}_{\text{SMT}}$ secure message transmission from $\mathcal{F}_{\text{AUTH}}$ + IND-CCA/AEAD, or OTP realization of $\mathcal{F}_{\text{SMT}}$ in the $\mathcal{F}_{\text{KEY}}$-hybrid model).
