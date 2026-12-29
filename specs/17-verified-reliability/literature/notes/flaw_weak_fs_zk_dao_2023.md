# Flaw Note: Weak Fiat–Shamir Attacks on Modern Proof Systems (Dao et al., IEEE S&P 2023)

- **Catalog ID:** `flaw_weak_fs_zk_dao_2023`
- **Title:** *Weak Fiat–Shamir Attacks on Modern Proof Systems*
- **Authors:** Quang Dao, Jim Miller, Opal Wright, Paul Grubbs
- **Year / Venue:** 2023, *IEEE Symposium on Security and Privacy (S&P 2023)*, pp. 1995–2012
- **Verifiable References:** `DOI:10.1109/SP46215.2023.10179408`; `ePrint:2023/691`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 7 (Random-oracle programming / Fiat–Shamir transcript omission), Class 10 (Implementation deviating from proven strong-FS specification)

## Object & Formal Definition
Modern non-interactive zero-knowledge (NIZK) proof systems and verifiable delay functions compiled via Fiat–Shamir — specifically open-source implementations of **Bulletproofs** (inner-product range proofs), **PlonK** (polynomial IOP SNARKs), **Spartan**, and **Wesolowski's VDF** — where the Fiat–Shamir transcript hash omits public inputs, circuit/statement commitments, or intermediate round messages.

## Security Notion & Model
- **Notion:** Knowledge soundness and adaptive soundness of NIZK arguments and VDFs.
- **Model:** Computational PPT malicious prover in the Random Oracle Model (ROM), adaptively choosing public statements/inputs after querying the Fiat–Shamir hash.

## Assumptions & Parameters
- Discrete Logarithm / KZG / RSA/class-group assumptions + Random Oracle Model `H`. Even with ideal `H` and ideal group hardness, omitting statement/public-input elements from `H`'s input destroys soundness.

## Proof Technique & Claimed Bound
- **Prior proofs:** Multi-round interactive proofs (Bulletproofs, PlonK, Spartan) are proven special-sound / knowledge-sound under the **strong** Fiat–Shamir transform (hashing the full common reference string, public statement/inputs, and every prover message in order).
- **Break (Dao–Miller–Wright–Grubbs, IEEE S&P 2023):** Surveyed open-source ZK libraries and discovered **30 vulnerable weak Fiat–Shamir implementations across 12 distinct proof systems**. Formalized and proved concrete polynomial-time knowledge-soundness forgery attacks against weak-FS Bulletproofs (forging arbitrary range proofs / minting unlimited confidential currency), weak-FS PlonK (forging proofs for arbitrary public inputs), Spartan, and Wesolowski's VDF.

## Flaw Analysis

### 1. Exact Step That Failed
In multi-round Fiat–Shamir transcripts (`m_1, c_1, m_2, c_2, ..., m_k, c_k`), implementations initialized the Merlin/Keccak/Blake2/Poseidon transcript without absorbing the public statement `x` (e.g., Pedersen value commitments `V` in Bulletproofs, or public-input polynomials / gate selectors in PlonK) before squeezing challenge `c_1`. Just like single-round weak FS (`flaw_weak_fs_bpw_2012`), leaving `x` unbound lets the prover pick random round messages, obtain fixed challenges `c_i`, and algebraically solve backwards for a malicious statement `x` that satisfies the verifier equation without knowing any witness.

### 2. Why Reviewers Missed It
Multi-round ZK papers frequently treat the statement `x` and public parameters `pp` as "implicitly in the transcript" in high-level pseudocode, leaving transcript initialization to library implementers. Auditors checked individual polynomial identities and elliptic-curve arithmetic while missing a single omitted `transcript.append(public_input)` line at initialization.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None — ProofOven does not yet have a multi-round Fiat–Shamir transcript dataflow verifier.
- **Planned (Wave W1 — Trust Base, Wave W5 — Information-Flow / Dataflow, Wave W6 — Static Checks):**
  1. **Typed Transcript-Completeness Gate in `CoreV3` / `proofoven-prover`:** For every multi-round public-coin interactive proof compiled via Fiat–Shamir, verify via typed IR dataflow that every `public_param`, `statement` input, and prover message `m_1..m_i` is injectively absorbed into the hash state **before** challenge `c_i` is derived; reject any soundness proof missing an input with `NO-PROOF` (naming the exact omitted variable).
  2. **Cryptanalysis attack (Wave W4):** Symbolic/algebraic backward-solving forgery synthesizer for weak multi-round FS on toy range/linear proofs, replayed natively -> `BURNT`.
  3. Validated by Oracles **O2** (small-field toy weak-FS PlonK/Bulletproofs forgery), **O5** (invariance under renaming transcript variables), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation: omitted statement/round-message in multi-round FS) & Category G (Literature).
- **Minimal `.oven` design:** Model a 2-round public-coin inner-product / linear relation NIZK `ToyMultiRound_WeakFS` where `c1 = H(a1)` omits statement `V` and `c2 = H(c1, a2)` omits `a1`. State `claim: ToyMultiRound_WeakFS is KnowledgeSound`. Pair with `ToyMultiRound_StrongFS` hashing `(pp, V, a1)` then `(pp, V, a1, c1, a2)`.
- **Expected Verdicts:**
  - `ToyMultiRound_WeakFS`: `BURNT` (forged proof for witnessless `V`, replayed natively) and `NO-PROOF` on any soundness proof attempt.
  - `ToyMultiRound_StrongFS`: `PROVED` (once ROM multi-round FS rule is implemented; `UNSUPPORTED` until then).
- **Label Provenance (§7.1):** Literature (O10: Dao–Miller–Wright–Grubbs IEEE S&P 2023) + Exact small-field forgery replay (O2).
