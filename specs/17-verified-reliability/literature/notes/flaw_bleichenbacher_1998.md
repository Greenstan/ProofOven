# Flaw Note: Bleichenbacher's PKCS #1 v1.5 Padding Oracle Attack (CRYPTO 1998)

- **Catalog ID:** `flaw_bleichenbacher_1998`
- **Title:** *Chosen Ciphertext Attacks Against Protocols Based on the RSA Encryption Standard PKCS #1*
- **Author:** Daniel Bleichenbacher
- **Year / Venue:** 1998, CRYPTO 1998 (LNCS 1462, pp. 1–12)
- **Verifiable References:** `DOI:10.1007/BFb0055716`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 1 (Wrong or weak definition: passive/CPA mindset instead of IND-CCA2), Class 2 (Model gap: decryption error oracle / side channel omitted from model)

## Object & Formal Definition
RSA PKCS #1 v1.5 encryption formats a plaintext `m` as `EM = 0x00 || 0x02 || PS || 0x00 || m` (where `PS` is at least 8 non-zero random bytes) and outputs `c = EM^e mod N`. Deployed in SSL 3.0 / TLS RSA key exchange.

## Security Notion & Model
- **Notion:** IND-CCA2 (adaptive chosen-ciphertext confidentiality) / plaintext recovery resistance.
- **Model:** Active chosen-ciphertext adversary with access to a 1-bit validity oracle `O(c')` returning whether `(c')^d mod N` begins with `0x00 || 0x02` (leaked via SSL/TLS alert messages or timing).

## Assumptions & Parameters
- RSA modulus `N` (e.g., 1024 or 2048 bits), public exponent `e`. Even if RSA is completely one-way, the multiplicative homomorphism `(c * s^e)^d = m * s mod N` breaks PKCS #1 v1.5 under a 1-bit conformity oracle.

## Proof Technique & Claimed Bound
- **Original standard:** Heuristic padding with no IND-CCA2 proof.
- **Attack (Bleichenbacher, CRYPTO 1998):** Exploiting RSA's multiplicative malleability, the adversary submits `c' = c * s^e mod N` for chosen multipliers `s`. Whenever `O(c') = 1`, the plaintext satisfies `2B <= (m * s mod N) < 3B` (where `B = 2^{8(k-2)}`), iteratively narrowing intervals containing `m` until a unique plaintext remains (~`2^{20}` queries for 1024-bit RSA, later reduced further by Bardou et al. / ROBOT).

## Flaw Analysis

### 1. Exact Step That Failed
1. **Weak security definition:** Designers assumed randomizing RSA with `PS` prevented deterministic/textbook-RSA guessing (CPA-level thinking), without requiring IND-CCA2.
2. **Model gap:** Protocol specifications allowed servers to emit distinct error alerts or timing behavior upon malformed padding, granting an active adversary a free decryption conformity oracle `O(c')` that destroys confidentiality via RSA's homomorphic property.

### 2. Why Reviewers Missed It
PKCS #1 v1.5 was standardized before IND-CCA2 was widely adopted as the mandatory notion for public-key encryption in interactive protocols, and error-handling behavior ("return decrypt_error on bad padding") was treated as an innocuous implementation detail rather than an adversarial oracle.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None — ProofOven currently does not model decryption-error oracles or enforce IND-CCA2 for PKE in interactive key transport.
- **Planned (Wave W2 — Verdicts & Wave W4 — Cryptanalysis):**
  1. **Explicit IND-CCA2 notion in `std.notions`:** Including explicit error/padding-conformity observables (`Dec(sk, c) -> Ok(m) | Err(reason)`), forbidding any PKE claim of `IND_CCA2` when `Dec` distinguishes error causes or lacks a soundness proof under CCA.
  2. **Cryptanalysis attack engine (Wave W4):** Detect RSA multiplicative malleability + partial-validity oracle on toy parameters and replay the interval-narrowing attack to recover a random plaintext (`BURNT`).
  3. Validated by Oracles **O2** (exact small-modulus RSA PKCS#1 oracle attack), **O3** (statistical/measured advantage), and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation) & Category G (Literature).
- **Minimal `.oven` design:** Define `ToyRSA_PKCS1v15` over small RSA modulus `N` with `Enc(pk, m)` formatting a 2-bit prefix tag and `Dec_Oracle(sk, c) -> Bool` returning whether `c^d mod N` falls in `[2B, 3B)`. State `claim: ToyRSA_PKCS1v15 is IND_CCA2`.
- **Expected Verdicts:**
  - `attack` / `bake`: `BURNT` (Bleichenbacher interval-narrowing witness recovers `m` with advantage 1 on fresh random keys/messages, verified by independent replay verifier).
  - Attempting an IND-CPA-only proof for an `IND_CCA2` claim: rejected (`NO-PROOF` / notion mismatch).
- **Label Provenance (§7.1):** Literature (O10: Bleichenbacher CRYPTO 1998) + Exact small-instance replay (O2).
