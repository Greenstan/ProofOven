# S26: Arranz-Olmos et al. (2025/2026) — KEM-IND-CCA-Preserving Compilation of Jasmin's ML-KEM

## Reference
- **Authors:** Santiago Arranz-Olmos, Gilles Barthe, Lionel Blatter, Benjamin Grégoire, Vincent Laporte, Paolo Torrini
- **Title:** KEM-IND-CCA-Preserving Compilation of Jasmin's ML-KEM
- **Venue / Year:** arXiv preprint, Nov 2025 (v2 August 2026); open-source Rocq artifact `DOI:10.5281/zenodo.21968144`
- **Verifiable Identifier:** `arXiv:2511.11292` (local PDF verified directly: `research/arranzolmos2025_jasmin_mlkem.pdf`)

## Object & Formal Definition
- **Object:** End-to-end **compiler preservation of functional correctness and game-based cryptographic security (specifically KEM-IND-CCA)** from Jasmin source programs (including probabilistic **rejection sampling** loops in ML-KEM) down to generated x86-64 assembly, mechanized completely in the **Rocq** (Coq) theorem prover.
- **Formal Game Model:** KEMs modeled as triples of Interaction Trees (`itree Rnd R`) with implicit rejection (`GenKey`, `Encap`, `Decap`), and adversaries as interactive ITrees (`itree (Dec +' Rnd) R`) whose interaction `⟨A ⊳ Decap(sk)⟩` explicitly tracks queried ciphertexts `L(A_2)` and defines exact advantage over the denotational subdistribution semantics `⟦t⟧ = lim_{n→∞} ⟦t⟧_n`.

## Security Notion & Model
- **Notion:** Preservation of arbitrary **game-based security properties** formulated over oracle systems (instantiated to **KEM-IND-CCA** for ML-KEM) and probabilistic functional correctness under **almost-sure termination** (unbounded rejection-sampling loops).
- **Model:** Computational denotational probabilistic semantics via coinductive **Interaction Trees (ITrees)** in Rocq. Explicitly notes side-channel/speculative leakage is out of scope of this theorem (planned as orthogonal future work via assembly-level speculative constant-time typing).

## Assumptions & Parameters
- **Source security:** Assumes source-level EasyCrypt proofs of functional correctness and KEM-IND-CCA for Jasmin ML-KEM (`S25`, Almeida et al. TCHES 2023 & CRYPTO 2024).
- **Explicit TCB:** Rocq kernel, OCaml compiler, Jasmin preprocessor and assembly printer, and formalization of x86-64 ISA semantics.

## Proof Technique
1. **ITree probabilistic semantics:** Gives both Jasmin and assembly a coinductive ITree semantics supporting `Rnd` sampling events and potentially non-terminating rejection-sampling loops (`iter`), interpreted into discrete subdistributions via `n`-step approximation limits.
2. **Relational Hoare Logic (RHL) for ITrees:** Develops a lightweight RHL preserving random sampling events *exactly* across every Jasmin compiler pass (inlining, register allocation, stack allocation, instruction selection, dead-code elimination, etc.)—about 110K lines of Rocq.
3. **General Security Preservation Theorem (Theorems 4.1, 4.2, 4.5):** Proves that ITree compiler correctness (preserving observational behavior / weak bisimilarity of oracle ITrees) implies exact equality of adversarial distinguishing advantage for *all* game-based security notions.

## Claimed Bound & Tightness
- **Zero compilation loss (exact equality):**
  $$\text{Adv}^{\text{KEM-IND-CCA}}(\mathcal{C}_{\text{asm}}, \mathcal{A}) = \text{Adv}^{\text{KEM-IND-CCA}}(\mathcal{C}_{\text{src}}, \mathcal{A})$$
  for every ITree adversary $\mathcal{A}$ interacting through the specified KEM interface.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (fully mechanized in Rocq; closes the "last-mile" compiler-trust gap for a real deployed post-quantum implementation used in Signal).
- **Why it is a model standing proof:**
  1. **Handles real probabilistic loops:** Explicitly supports almost-sure termination and rejection sampling (critical for FIPS 203 ML-KEM matrix/noise sampling) without artificially bounding loop iterations.
  2. **Explicit TCB & model boundaries:** Clearly lists every component in the TCB and explicitly states that cache/branch-predictor side channels lie outside the game-based interface model (`MODEL-GAP` honesty matching ProofOven §1!).
  3. **General oracle-system foundation:** Proves security preservation once for *all* oracle-system games, not just KEM-IND-CCA.

## Modelling Target for ProofOven
- **Semantic Core Inspiration (`plan/semantics.md`):** ITree-based denotational subdistribution semantics for probabilistic oracle games (supporting rejection sampling / loops) is directly relevant to formalizing ProofOven's Lean 4 semantic core.
- **Corpus Category G / Model-Gap Reference:** Illustrates the distinction between interface-level computational security (PROVED) and side-channel security (explicit `MODEL-GAP`).
