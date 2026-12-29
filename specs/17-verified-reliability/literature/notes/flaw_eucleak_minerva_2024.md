# Flaw Note: ECDSA Nonce Side-Channel Leakage — Minerva (2020) & EUCLEAK (2024)

- **Catalog ID:** `flaw_eucleak_minerva_2024`
- **Title:** *Minerva: The Curse of ECDSA Nonces* (2020); *EUCLEAK Side-Channel Attack on Infineon ECDSA / YubiKey 5* (2024)
- **Authors:** Jan Jancar, Vladimír Sedláček, Petr Švenda, Marek Sýs (2020); Thomas Roche / NinjaLab (2024)
- **Year / Venue:** 2020 (*IACR TCHES 2020*, Issue 4, pp. 281–308; Best Paper); 2024 (NinjaLab Disclosure / Yubico Advisory)
- **Verifiable References:** `DOI:10.46586/tches.v2020.i4.281-308` (Minerva); `CVE-2024-45678` (EUCLEAK)
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 2 (Model gap: timing/EM side channels absent from black-box EUF-CMA model), Class 10 (Implementation deviating from constant-time / uniform-unrevealed-nonce requirement)

## Object & Formal Definition
ECDSA signing on an elliptic curve group of order `n`:
- Sample nonce `k <-$ Z_n^*`, compute `R = k * G`, `r = x(R) mod n`, `s = k^{-1} (H(m) + r * d) mod n`.
- Standard proofs assume `k` is uniformly random and **zero bits of `k`** (or its modular inversion `k^{-1}`) are leaked to the adversary.
- In Minerva (smart cards / crypto libraries), variable-time scalar multiplication leaked the bit-length (leading zero bits) of `k`.
- In EUCLEAK (`CVE-2024-45678`, Infineon SLE78 / YubiKey 5 firmware < 5.7), a **non-constant-time Extended Euclidean Algorithm (EEA)** used to compute `k^{-1} mod n` leaked partial information about `k` via EM side channels.

## Security Notion & Model
- **Notion:** EUF-CMA / private-key secrecy of ECDSA under physical timing or EM side-channel leakage.
- **Model:** Black-box computational EUF-CMA (where ECDSA is sound in GGM/ROM) **vs.** physical leakage-resilient model where execution timing/EM depends on secret nonce `k`.

## Assumptions & Parameters
- ECDLP on NIST P-256 / secp256k1 + uniform, completely hidden per-signature nonce `k`. Even leaking **< 1 bit** on average per signature (e.g., whether `k` has leading zeros) suffices for lattice Hidden Number Problem (HNP) key recovery across hundreds to a few thousand signatures!

## Proof Technique & Claimed Bound
- **Black-box ECDSA proofs (e.g., Brown 2005 in GGM; Fersch–Kiltz–Poettering 2016):** Prove EUF-CMA assuming `k` is uniformly random with zero side-channel leakage.
- **Minerva (TCHES 2020) & EUCLEAK (2024):** Showed that tiny variable-time leaks in `k * G` (Minerva) or `EEA(k, n)` (EUCLEAK) yield linear inequalities `|k_i| < n / 2^{l_i}` on signed messages, which lattice reduction (LLL/BKZ on the Boneh–Venkatesan Hidden Number Problem) solves to recover the full 256-bit private key `d` in seconds–minutes!

## Flaw Analysis

### 1. Exact Step That Failed
1. **Model gap:** Black-box cryptographic proofs do not model timing/EM leakage from secret-dependent branches or loop counts (`while r != 0` in variable-time EEA or bit-length-dependent double-and-add).
2. **Implementation deviation:** Libraries implemented `k * G` and `k^{-1} mod n` using variable-time routines (missing constant-time scalar multiplication or Fermat inversion `k^{n-2} mod n` / multiplicative blinding), violating the unrevealed-nonce invariant.

### 2. Why Reviewers Missed It
Mathematical specification reviews check only the functional input/output equation `s = k^{-1}(H(m) + r*d) mod n`. Even in FIPS/Common-Criteria-certified hardware (Infineon SLE78, 14 years undetected!), reviewers focused on scalar multiplication `k * G` and overlooked the modular inversion `k^{-1} mod n` inside EEA.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven already has a lattice HNP benchmark (`tests/lattice/07_boneh_venkatesan_minerva_hnp.oven`), **but** lacks a sound noninterference / constant-time type system (Wave W5) and explicit `MODEL-GAP` reporting for side channels (§1).
- **Planned (Wave W2 — Verdicts, Wave W4 — Cryptanalysis, Wave W5 — Information-Flow Type System):**
  1. **Noninterference / Secret-Dependent-Control-Flow Type System (Wave W5):** Track secret taint on `sk` and ephemeral nonces `k`; reject or emit a conservative `MODEL-GAP(side-channel: secret-dependent branch/loop)` warning whenever a secret nonce `k` controls a loop bound or branch condition (such as variable-time EEA or variable-length scalar multiplication).
  2. **Explicit `MODEL-GAP` in Output (§1):** Every black-box computational proof must state explicitly that timing/EM side channels lie outside model `M`.
  3. **Lattice HNP Attack Replay (Wave W4):** Given biased/MSB-leaked nonces (e.g., `k < n / 2^4`), run LLL/BKZ HNP solver and independently verify recovered `sk` against `pk = sk * G` -> `BURNT` (adv = 1).
  4. Validated by Oracles **O2/O3** (HNP key-recovery replay on fresh random keys), **O5** (renaming `k`/`sk` must not silence noninterference warnings!), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation: biased/leaked ECDSA nonce) & Category G (Literature).
- **Minimal `.oven` design:**
  - Case 1 (`ECDSA_BiasedNonce_HNP`): ECDSA signing where nonce `k` leaks top 4 bits (or is sampled from `Z_{n/16}`), claiming `EUF_CMA`.
  - Case 2 (`ECDSA_VarTimeEEA`): ECDSA signing implementing `inv(k)` via a `while k != 0` branch on secret `k`, analyzed by the noninterference type checker.
- **Expected Verdicts:**
  - Case 1: `BURNT` (lattice HNP recovers `sk` on fresh random keys, verified by independent replay verifier).
  - Case 2: Noninterference type system emits `MODEL-GAP(secret-dependent control flow on nonce k)` (preserved under alpha-renaming of `k` per O5).
- **Label Provenance (§7.1):** Literature (O10: Jancar et al. TCHES 2020; Roche/NinjaLab CVE-2024-45678) + Independent HNP replay verification (O2/O3).
