# Flaw Note: Weak Fiat–Shamir (Bernhard–Pereira–Warinschi 2012 & "Frozen Heart" 2022)

- **Catalog ID:** `flaw_weak_fs_bpw_2012`
- **Title:** *How Not to Prove Yourself: Pitfalls of the Fiat–Shamir Heuristic and Applications to Helios* (2012); *Frozen Heart: Coordinated Vulnerability Disclosure* (Trail of Bits, 2022)
- **Authors:** David Bernhard, Olivier Pereira, Bogdan Warinschi (2012); Trail of Bits (Jim Miller et al., 2022)
- **Year / Venue:** ASIACRYPT 2012 (LNCS 7658, pp. 626–643); Trail of Bits Coordinated Disclosure (April 2022)
- **Verifiable References:** `DOI:10.1007/978-3-642-34961-4_38`, `ePrint:2016/771` (Bernhard–Pereira–Warinschi); Trail of Bits Frozen Heart 2022 advisory (no single DOI; academic follow-up verified in `flaw_weak_fs_zk_dao_2023`, `DOI:10.1109/SP46215.2023.10179408`)
- **Status:** `BROKEN` (and `FLAWED-PROOF` for NIZK soundness proofs assuming weak FS suffices)
- **Taxonomy Classes:** Class 7 (Random-oracle programming or rewinding error), Class 1 (Wrong or weak definition: static vs. adaptive statement soundness), Class 10 (Implementation deviating from proven specification)

## Object & Formal Definition
Given a 3-move public-coin Sigma protocol `(a, e, z)` proving `x in L`:
- **Strong Fiat–Shamir:** challenge `e = H(x, a)` hashes **both** the public statement `x` (and public parameters) and the prover's first-round commitment `a`.
- **Weak Fiat–Shamir:** challenge `e = H(a)` hashes only the commitment `a` (omitting `x` or public parameters). Deployed in the Helios e-voting system (Chaum–Pedersen DDH/OR proofs) and later in production implementations of Girault's PoK, Bulletproofs, and PlonK ("Frozen Heart", 2022).

## Security Notion & Model
- **Notion:** Adaptive soundness, knowledge soundness, and zero-knowledge / ballot privacy of NIZKs.
- **Model:** Computational PPT adversary in the Random Oracle Model (ROM) able to choose the statement `x` adaptively after querying `H`.

## Assumptions & Parameters
- Discrete Logarithm / DDH in prime-order group `G` + Random Oracle `H`.

## Proof Technique & Claimed Bound
- **Flawed intuition/proofs:** Many papers and standards wrote `e = H(a)` thinking the Sigma protocol's special soundness carries over to Fiat–Shamir regardless of whether `x` is hashed.
- **Bernhard–Pereira–Warinschi (ASIACRYPT 2012):** Proved that Weak Fiat–Shamir is **not** adaptively sound (or simulation-sound): an adversary can pick arbitrary `(a, z)`, compute `e = H(a)`, and *solve backwards* for a statement `x` matching the verification equation (e.g., for Schnorr `g^z = a * x^e`, set `x = (g^z * a^{-1})^{e^{-1}}`, or forge dishonest Helios ballots / break ballot privacy).
- **Frozen Heart (Trail of Bits, 2022):** Showed the identical mistake recurred across real-world ZKP libraries (Bulletproofs, PlonK, Girault), enabling trivial forgery of proofs for arbitrary false statements.

## Flaw Analysis

### 1. Exact Step That Failed
When the statement `x` (or public parameters/inputs) is omitted from `H(...)`, the adversary is no longer committed to `x` before learning the random oracle challenge `e = H(a)`. In a soundness reduction via rewinding/forking, programming `H(a)` to a fresh `e'` does not pin `x`, allowing the adversary to select `x` *as a function of `e`* so that the verification relation holds for a false statement (`x not in L`) with probability 1.

### 2. Why Reviewers Missed It
1. Textbook descriptions of Schnorr identification often write `e = H(R, m)` for signatures, where `pk` is omitted in some historical presentations (non-multi-user setting) or assumed fixed; when lifted to NIZKs where the statement `x` is chosen by the prover (like an encrypted ballot or ZK rollup state), omitting `x` becomes catastrophically unsound.
2. Academic papers often wrote `H(a)` as shorthand while implicitly assuming `x` was fixed in advance (non-adaptive soundness), and implementers transcribed the shorthand verbatim into code.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** Note from Spec 15 §0: `benchmarks/v2/correctness_suite/cases/strong/a07_schnorr_strong_fs.oven` previously baked falsely; ProofOven does not yet have a semantic Fiat–Shamir transcript-completeness check.
- **Planned (Wave W1 — Trust Base & Wave W4 — Cryptanalysis):**
  1. **Kernel Fiat–Shamir soundness rule:** A `by fiat_shamir` or ROM-soundness step MUST verify by dataflow/typed-IR inspection (not identifier names!) that the hash input domain unambiguously and injectively encodes **every** public parameter, statement variable `x`, and prior prover message `a_i` before deriving challenge `e_i`.
  2. **Cryptanalysis / replay attack (Wave W4):** Concrete adaptive forgery synthesizer for weak-FS Sigma protocols (compute `e = H(a)` first, solve for statement `x`), replayed natively on fresh random params -> `BURNT` (adv = 1).
  3. Validated by Oracles **O2** (exact small-group forgery), **O5** (invariance under renaming `x`, `a`, `e`), **O8** (Lean soundness), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation: Schnorr/Chaum–Pedersen weak FS) & Category G (Literature).
- **Minimal `.oven` design:** Define `WeakFS_Schnorr_NIZK` with `Prove(x, w): r <-$ Z_q; a = g^r; e = H(a); z = r + e*w; return (a, z)` and `Verify(x, (a, z)): g^z == a * x^H(a)`. State `claim: WeakFS_Schnorr_NIZK is AdaptiveSound`. Pair with `StrongFS_Schnorr_NIZK` using `e = H(x, a)`.
- **Expected Verdicts:**
  - `WeakFS_Schnorr_NIZK`: `BURNT` (forged `(x, a, z)` for a statement whose witness is unknown — or false Chaum–Pedersen DDH tuple `(g, h, u, v)` — replayed and accepted by `Verify` with adv = 1); any attempted soundness proof returns `NO-PROOF`.
  - `StrongFS_Schnorr_NIZK`: `PROVED` (once ROM forking kernel rule is implemented; `UNSUPPORTED` until then, never false `BURNT`).
- **Label Provenance (§7.1):** Literature (O10: Bernhard–Pereira–Warinschi 2012) + Exact small-group attack replay (O2).
