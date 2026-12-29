# Flaw Note: The Last Challenge Attack on KZG-Based SNARKs (Ciobotaru–Peter–Velichkov, 2024)

- **Catalog ID:** `flaw_last_challenge_snark_2024`
- **Title:** *The Last Challenge Attack: Exploiting a Vulnerable Implementation of the Fiat–Shamir Transform in a KZG-based SNARK*
- **Authors:** Oana Ciobotaru, Maxim Peter, Vesselin Velichkov
- **Year / Venue:** 2024, IACR Cryptology ePrint Archive (presented at Financial Cryptography and Data Security)
- **Verifiable References:** `ePrint:2024/398`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 7 (Random-oracle programming / Fiat–Shamir transcript omission of final batching challenge), Class 10 (Implementation deviating from proven SNARK specification)

## Object & Formal Definition
KZG-based PLONK SNARK verifiers (motivated by real-world ZK-rollup verifier audits such as OpenZeppelin's audit of Linea's PLONK verifier) batch multiple polynomial opening proofs into a single pairing check using a final Fiat–Shamir challenge `u` (or `v`) derived from the protocol transcript including all polynomial commitments and claimed evaluations.

## Security Notion & Model
- **Notion:** Soundness / knowledge soundness of a non-interactive KZG-based SNARK (state-transition integrity in ZK rollups).
- **Model:** Computational PPT malicious prover in the Random Oracle Model (ROM) + Algebraic Group Model (AGM) / `q`-SDH.

## Assumptions & Parameters
- `q`-SDH / KZG binding on pairing-friendly curve (e.g., BN254/BLS12-381) + Random Oracle `H` hashing the **entire** transcript (including every opening proof commitment and evaluation claim) before computing the final batching challenge.

## Proof Technique & Claimed Bound
- **PLONK / KZG soundness proof (Gabizon–Williamson–Ciobotaru 2019):** Proves soundness under the condition that the final random batching challenge `u` is computed by hashing all preceding commitments, evaluations, and opening proofs (so the prover cannot choose opening proof commitments after learning `u`).
- **Break (Ciobotaru–Peter–Velichkov, ePrint 2024/398):** Analyzed verifier implementations where the final batching challenge in KZG verification was improperly derived or omitted earlier proof commitments/evaluations from the hash transcript. Exploiting these extra degrees of freedom in the final pairing check, a malicious prover can forge accepting SNARK proofs for **arbitrary false statements** in polynomial time (allowing unauthorized state transitions / fund theft in a rollup).

## Flaw Analysis

### 1. Exact Step That Failed
In batched KZG opening verification, the verifier checks a single random linear combination weighted by the final Fiat–Shamir challenge `u` to verify multiple polynomial evaluations simultaneously. When the implementation omitted the final opening commitments (or claimed evaluations) from the hash producing `u`, the prover could learn `u` first (or decouple `u` from the tampered polynomial term) and algebraically cancel the invalid evaluation error inside the batched pairing equation, passing verification with probability 1 for a false statement.

### 2. Why Reviewers Missed It
PLONK verifiers are optimized heavily for on-chain gas cost (Solidity/EVM bytecode), splitting transcript hashing across multiple helper contracts and precompiles. The earlier rounds (`beta, gamma, alpha, zeta`) followed strong Fiat–Shamir correctly, creating a false sense of security while only the **final** KZG batching challenge omitted a commitment from the hash state.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven does not yet verify multi-round Fiat–Shamir transcript completeness across helper functions / batched opening checks.
- **Planned (Wave W1 — Trust Base, Wave W6 — Static Checks):**
  1. **End-to-End Multi-Round FS Transcript Dataflow Check:** Verify across **all** rounds (including the final batching challenge `c_k` and helper calls, per Wave W6 "findings in reachable helpers") that every commitment and evaluation checked in the verifier equation was absorbed into the hash **prior** to deriving any challenge used in that equation.
  2. **Cryptanalysis / Algebraic Cancellation Test (Wave W4):** On a toy batched-evaluation verifier missing a commitment from the last challenge hash, synthesize a forged evaluation pair passing the batched check (`BURNT`).
  3. Validated by Oracles **O2** (small-field toy batched-KZG forgery), **O5** (invariance under helper extraction/inlining!), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation: omitted last-round transcript element) & Category D/O5 (helper extraction invariance) & Category G (Literature).
- **Minimal `.oven` design:** Define `ToyBatchedEval_LCA` with 2 polynomial evaluation claims `(y1, y2)` verified by `e(W1 + u*W2, ...) == ...` where `u = H(C1, y1, y2)` omits `C2` (and a second variant where `u` is computed inside a helper function `derive_last_challenge`). State `claim: ToyBatchedEval_LCA is Sound`.
- **Expected Verdicts:**
  - Both direct and helper-wrapped `ToyBatchedEval_LCA`: `BURNT` (forged `(C2, y2)` passes batched check for false evaluation, replayed natively) and `NO-PROOF` on soundness proof.
  - Fixed `ToyBatchedEval_Strong` hashing `(C1, C2, y1, y2, W1, W2)`: `NO-PROOF`/`UNSUPPORTED` until ROM pairing-batching rule exists, or `PROVED` once supported — never false `BURNT`.
- **Label Provenance (§7.1):** Literature (O10: Ciobotaru–Peter–Velichkov ePrint 2024/398) + Exact small-field forgery replay (O2).
