# Flaw Note: BitForge — Threshold ECDSA MPC Wallet Key-Extraction Attacks (Makriyannis et al., 2023)

- **Catalog ID:** `flaw_bitforge_mpc_2023`
- **Title:** *Practical Key-Extraction Attacks in Leading MPC Wallets* (BitForge)
- **Authors:** Nikolaos Makriyannis, Oren Yomtov, Arik Galansky (Fireblocks)
- **Year / Venue:** 2023, IACR Cryptology ePrint Archive (presented at ACM CCS / industry coordinated disclosure)
- **Verifiable References:** `ePrint:2023/1234`; `CVE-2023-33241`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 10 (Implementation deviating from proven MPC specification: omitted ZK proofs & abort-on-failure), Class 2 (Model gap: semi-honest / idealized-abort assumption vs. active malicious retries), Class 6 (Simulator/UC proof gap when malicious Paillier modulus validation is absent)

## Object & Formal Definition
Multi-party threshold ECDSA protocols widely deployed in institutional Web3 wallets:
- **GG18 / GG20 (Gennaro–Goldfeder):** `t`-of-`n` threshold ECDSA using additively homomorphic Paillier encryption (`N_i = p_i q_i`) for Multiplicative-to-Additive (`MtA`) share conversion, supposed to include ZK proofs that `N_i` has no small prime factors (`Bi-prime` / `NoSmallFactor` proof) and range proofs.
- **Lindell17:** 2-party ECDSA using Paillier encryption and explicit abort-on-cheat when signature verification fails.

## Security Notion & Model
- **Notion:** Malicious-adversary UC / simulation-based threshold unforgeability and secret-share confidentiality.
- **Model:** Computational active malicious adversary corrupting `<= t` parties (or 1 party in 2PC) across multiple signing sessions.

## Assumptions & Parameters
- Paillier semantic security, Strong RSA, ECDLP/ECDSA, plus **well-formedness of every party's Paillier modulus `N_i`** (no small prime factors `p_i < B`) and **mandatory immediate permanent abort** on verification failure.

## Proof Technique & Claimed Bound
- **Original papers (GG18/GG20, Lindell17):** Claimed simulation-based security against malicious adversaries assuming ideal Paillier modulus well-formedness (or auxiliary ZK proofs) and strict abort semantics.
- **Break (Makriyannis–Yomtov–Galansky, ePrint 2023/1234 / CVE-2023-33241):**
  1. **GG18/GG20 (`CVE-2023-33241`):** Both the published pseudocode and deployed libraries omitted the Paillier `NoSmallFactor` ZK proof (or bi-primality check) during keygen! A malicious signer selects `N_i` with small prime factors `p_1, ..., p_k` (e.g., 16-bit primes), injects malformed `MtA` ciphertexts, and reads out the honest party's secret ECDSA share `x_j mod p_r` via CRT across ~16 signing sessions (full private key extracted!).
  2. **Lindell17 implementations:** Libraries failed to permanently halt / abort after an invalid signature check, turning failed signing attempts into a 1-bit leakage oracle that extracts the full 256-bit ECDSA secret key in ~256 signing attempts.
  3. **Custom TSS protocols:** Extracted full key in as few as 1 signature.

## Flaw Analysis

### 1. Exact Step That Failed
1. **Unchecked algebraic well-formedness in simulation/UC proof:** The GG18/GG20 simulator implicitly assumed the corrupted party's Paillier modulus `N_i` had no small prime factors so `MtA` range proofs prevented modular wrap-around leakage; because the pseudocode omitted that ZK proof, the real protocol leaked `x_j mod p_r` while the ideal functionality leaked nothing.
2. **Missing abort-state persistence:** Lindell17's proof relies on aborting the key/protocol upon detecting a cheat (so a malicious party learns at most 1 bit before permanent lockout). Implementations that merely returned an error and allowed retries violated the single-abort model assumption.

### 2. Why Reviewers Missed It
Complex multi-round MPC threshold papers specify dozens of sub-protocols and ZK proofs in prose/appendices, often deferring "standard keygen modulus validation" or "abort and halt" to boilerplate text. Both reviewers of GG18/GG20 and library implementers dropped those side conditions without noticing they were essential to the simulator's extraction and indistinguishability proofs.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** `CoreV3Sim` (`tests/phase11_slices234/`) currently verifies only simple single-round simulation proofs (like OTP / Shamir) and does not yet enforce multi-session malicious-adversary abort semantics or parameter well-formedness ZK obligations.
- **Planned (Wave W1 — Trust Base, Wave W2 — Verdicts, Wave W5 — Information-Flow / Engine Layer):**
  1. **Malicious-Simulation Precondition Checker:** Any simulation proof `realizes F_ThreshSign` under `threat malicious adversary` MUST enforce explicit validation predicates on every adversarial input (e.g., modulus factor bounds / ZK proof verification) and reject proofs where real-world error/abort branches leak secret-dependent information across repeated oracle calls.
  2. **Information-Flow Noninterference (Wave W5):** Flag any retryable error path that branches on a secret key share (as in non-halting Lindell17) as a potential leakage oracle.
  3. Validated by Oracles **O2** (exact small-modulus CRT extraction attack on toy `MtA` without small-factor check), **O8** (Lean simulation soundness), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation: semi-honest / omitted ZK check claimed malicious-secure) & Category G (Literature).
- **Minimal `.oven` design:**
  - Case 1 (`Toy_MtA_SmallFactor`): 2-party multiplicative-to-additive share protocol accepting an unchecked adversary modulus `N_adv` without verifying `N_adv` has no small factors; state `claim: Toy_MtA_SmallFactor realizes F_MtA` under `threat malicious adversary`.
  - Case 2 (`Toy_2PC_RetryOracle`): 2-party signing protocol that checks a secret-dependent condition and returns `Err` without halting, allowing repeated queries.
- **Expected Verdicts:**
  - Both cases: `BURNT` (concrete key-share recovery attack replayed on fresh random shares via CRT / binary search with adv = 1) and `NO-PROOF` if a simulator attempts to claim malicious UC realization.
- **Label Provenance (§7.1):** Literature (O10: Makriyannis–Yomtov–Galansky ePrint 2023/1234 / CVE-2023-33241) + Exact small-instance replay (O2).
