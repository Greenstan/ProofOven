# Flaw Note: Breaking Concrete Fiat–Shamir on GKR (Khovratovich–Rothblum–Soukhanov, CRYPTO 2025)

- **Catalog ID:** `flaw_fs_gkr_khovratovich_2025`
- **Title:** *How to Prove False Statements: Practical Attacks on Fiat–Shamir*
- **Authors:** Dmitry Khovratovich, Ron D. Rothblum, Lev Soukhanov
- **Year / Venue:** 2025, CRYPTO 2025 (IACR Cryptology ePrint Archive 2025/118)
- **Verifiable References:** `ePrint:2025/118`
- **Status:** `BROKEN` (ROM-to-standard-model soundness break of Fiat–Shamir on a natural protocol)
- **Taxonomy Classes:** Class 12 (ROM-to-standard-model / concrete hash instantiation failure), Class 7 (Random-oracle / Fiat–Shamir soundness failure under concrete hash), Class 2 (Model gap: ROM vs. standard model with explicit hash code)

## Object & Formal Definition
The Goldwasser–Kalai–Rothblum (**GKR**) interactive proof / succinct argument protocol for layered arithmetic circuits, compiled into a non-interactive succinct argument via the **Fiat–Shamir (FS) transform** using any concrete hash function `h` (e.g., SHA-256, Blake3, Poseidon, Rescue) to generate the sum-check challenges across rounds.

## Security Notion & Model
- **Notion:** Adaptive soundness of a non-interactive argument (`FS[GKR, h]`): no PPT prover can produce an accepting proof for a false statement `(C, y)` where `C(w) != y`.
- **Model:** Standard model (concrete hash function `h` whose description/circuit is known to the adversary) **vs.** Random Oracle Model (ROM), where `FS[GKR, H]` is proven sound!

## Assumptions & Parameters
- Interactive GKR is unconditionally sound (information-theoretic soundness error `O(d * log S / |F|)`), and `FS[GKR, H]` is proven sound in the **Random Oracle Model** (assuming `H` is an uninstantiated black-box random oracle).
- Crucially, GKR relies on **round-by-round / local soundness** over a bounded-depth circuit — yet when instantiated with **any** concrete hash function `h`, the adversary can embed the circuit of `h` itself inside the statement circuit `C*`!

## Proof Technique & Claimed Bound
- **Prior ROM proofs:** Claimed `FS[GKR, H]` achieves negligible soundness error in the ROM, and practitioners widely assumed the classic Goldwasser–Kalai (2003) / Canetti–Goldreich–Halevi (1998) Fiat–Shamir counterexamples only applied to contrived, artificial protocols never used in practice.
- **Break (Khovratovich–Rothblum–Soukhanov, ePrint 2025/118 / CRYPTO 2025):** For **every** concrete hash function `h`, constructed an explicit, natural GKR circuit `C*` (and for any circuit `C` and target output `y`, a functionally equivalent circuit `C*`) embedding evaluations of `h` so that a malicious prover can deterministically compute an **accepting non-interactive proof for a false statement** (`C*` outputs `y` when it does not!). This is the first practical, concrete refutation of Fiat–Shamir soundness for a widely deployed natural interactive proof system.

## Flaw Analysis

### 1. Exact Step That Failed
The ROM soundness proof models `H` as a black-box oracle independent of the statement circuit `C`. Once `H` is instantiated with a concrete hash function `h` (SHA-256, Poseidon, etc.), the prover knows the circuit of `h` and can construct an adaptive statement circuit `C*` that computes `h` on the prover's own sum-check transcript messages — achieving a self-referential correlation ("bad challenge" correlation intractability violation) that is impossible against a black-box RO but trivial against any concrete `h`!

### 2. Why Reviewers Missed It
For 20+ years, the cryptography community treated Canetti–Goldreich–Halevi (1998) and Goldwasser–Kalai (2003) ROM-uninstantiability counterexamples as theoretical curiosities requiring contrived "fail if hash equals program" triggers, assuming natural protocols like GKR or sum-check were immune when compiled with standard hashes like SHA-256 or Poseidon.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven does not yet explicitly distinguish `ROM` vs. `StandardModel` verdicts in every output line (§1 mandates stating `M` including `ROM`, `QROM`, `AGM`, `GGM` wherever used!).
- **Planned (Wave W2 — Verdicts & Wave W6 — Registry):**
  1. **Mandatory Model Tagging (§1):** Every proof relying on the Random Oracle Model MUST report `PROVED in ROM` (never unconditional standard-model `PROVED`), and attempting to instantiate a ROM-only Fiat–Shamir theorem with a concrete hash circuit inside the statement without a correlation-intractability (CI) assumption MUST emit `MODEL-GAP(ROM-to-standard-model: concrete hash instantiation requires correlation intractability; see ePrint:2025/118)`.
  2. **Assumption Registry:** Track `ROM` vs. `CorrelationIntractableHash` separately in `std.assump` so a user cannot silently replace an abstract RO with an in-circuit concrete hash.
  3. Validated by Oracles **O1** (verdict/model-tag manifest), **O5** (invariance), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category F (Assumption/model perturbation: ROM-to-standard-model substitution) & Category G (Literature).
- **Minimal `.oven` design:** Define a Fiat–Shamir proof theorem `GKR_FS_Soundness` proved in `model: ROM` (using abstract oracle `H`), and then write a `refine` / instantiation block claiming `StandardModel` adaptive soundness by substituting concrete `H = SHA256` (or `Poseidon`) without adding a `CorrelationIntractable` assumption.
- **Expected Verdicts:**
  - Abstract ROM claim (`model: ROM`): `PROVED` (explicitly labelled `model = ROM`, never `StandardModel`) once FS kernel rule exists, or `UNSUPPORTED` until then.
  - Concrete `StandardModel` claim substituting `H = SHA256` into a ROM-only FS proof: `MODEL-GAP(ROM-to-StandardModel)` / `ASSUMPTION-INAPPLICABLE` (never `PROVED` in StandardModel).
- **Label Provenance (§7.1):** Literature (O10: Khovratovich–Rothblum–Soukhanov CRYPTO 2025 / ePrint 2025/118).
