# S32: Abate / Haselwarter et al. (CSF 2021 / TOPLAS 2023) — SSProve

## Reference
- **Authors:** Carmine Abate, Philipp G. Haselwarter, Exequiel Rivas, Antoine Van Muylder, Théo Winterhalter, Cătălin Hriţcu, Kenji Maillard, Bas Spitters (journal version adds Nikolaj Sidorenco)
- **Title:** SSProve: A Foundational Framework for Modular Cryptographic Proofs in Coq
- **Venue / Year:** *34th IEEE Computer Security Foundations Symposium* (CSF 2021), pp. 576–590, 2021 (IACR ePrint 2021/397); extended journal version *ACM Transactions on Programming Languages and Systems* (TOPLAS), Vol. 45, No. 3, Article 15, pp. 1–61, 2023
- **Verifiable Identifiers:** `DOI:10.1109/CSF51468.2021.00048` (CSF 2021); `ePrint:2021/397`; `DOI:10.1145/3594735` (ACM TOPLAS 2023)

## Object & Formal Definition
- **Object:** **SSProve**, a foundational mechanized framework in **Coq / Rocq** unifying:
  1. **State-Separating Proofs (SSP)** (Brzuska et al., ePrint 2018/306): high-level algebraic composition of stateful cryptographic **packages** (sequential composition `P1 ∘ P2`, parallel composition `P1 || P2`, identity packages, and triangle inequality over advantage).
  2. **Foundational pRHL** (probabilistic relational Hoare logic over a free-monad probabilistic programming language) to prove individual package equivalences and concrete bad-event bounds inside Coq.
- **Demonstrated Proofs:** ElGamal IND-CPA, PRF-based symmetric encryption, KEM-DEM hybrid encryption (modular SSP composition!), and Sigma-protocols / zero-knowledge.

## Security Notion & Model
- **Notion:** Stateful **package indistinguishability** $\varepsilon(P_0, P_1)$ (advantage of any adversary/distinguisher interacting with exported typed oracle interfaces of $P_0$ vs. $P_1$).
- **Model:** Computational (standard model & ROM), completely foundational inside Coq's kernel.

## Assumptions & Parameters
- **Trusted Computing Base (TCB):** Only the **Coq/Rocq kernel** and the standard mathematical/cryptographic definitions (no external SMT solver in the TCB!).
- **Strict State-Separation Enforcement:** Package typing explicitly tracks read/write memory locations (`L_1 ⊥ L_2`), preventing accidental state aliasing when composing packages sequentially or in parallel.

## Proof Technique
- **Two-level modular proof workflow:**
  1. *High-level algebraic reasoning:* Rewrite complex multi-component games (like KEM-DEM or TLS key schedules) using kernel-proved SSP package-algebra laws (associativity, interchange law, triangle inequality, reduction factoring `Adv(R ∘ G_0, R ∘ G_1) <= Adv(G_0, G_1)`).
  2. *Low-level code reasoning:* Discharge leaf package equivalences and up-to-bad probability bounds using Coq-proved pRHL rules over stateful probabilistic free-monad programs.

## Claimed Bound & Tightness
- Produces kernel-checked exact concrete advantage inequalities automatically propagated through package composition (e.g., $\text{Adv}_{\text{KEM-DEM}} \le \text{Adv}_{\text{KEM}} + \text{Adv}_{\text{DEM}}$ with zero unverified side conditions).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (foundational Coq/Rocq mechanization; peer-reviewed at CSF 2021 and ACM TOPLAS 2023; actively used as a backend target by Cryspen's `hax` verification toolchain).
- **Why it is a model standing reference:**
  1. **Compositional scaling without losing foundational soundness:** Combines SSP's clean algebraic modularity (also used in MLS `S36`) with CertiCrypt-grade kernel checking (`S27`).
  2. **Explicit memory-disjointness side conditions:** Catches one of the most pervasive pen-and-paper proof bugs—hidden shared state between a reduction and an oracle or sub-protocol.
  3. **Direct template for typed module composition in ProofOven:** Shows how typed interfaces + disjoint state let multi-scheme proofs (KEM-DEM, EtM, hybrid KEMs) compose cleanly.

## Modelling Target for ProofOven
- **Architecture & Kernel Reference:** Informs ProofOven's stateful-module disjointness checks and compositional game-hopping rules (as well as `models/ssprove.md` in Phase A2).
- **Corpus Category G:** Modular KEM-DEM composition proof (`Adv_KEM-DEM <= Adv_KEM + Adv_DEM`) and ElGamal IND-CPA.
