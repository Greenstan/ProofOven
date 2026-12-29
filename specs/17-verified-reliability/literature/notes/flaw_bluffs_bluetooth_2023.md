# Flaw Note: BLUFFS — Bluetooth Forward & Future Secrecy Attacks (Antonioli, CCS 2023)

- **Catalog ID:** `flaw_bluffs_bluetooth_2023`
- **Title:** *BLUFFS: Bluetooth Forward and Future Secrecy Attacks and Defenses*
- **Authors:** Daniele Antonioli
- **Year / Venue:** 2023, *ACM SIGSAC Conference on Computer and Communications Security (CCS 2023)*, pp. 636–650
- **Verifiable References:** `DOI:10.1145/3576915.3623066`; `CVE-2023-24023`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 2 (Model gap: cross-session key-derivation & negotiation downgrade omitted from single-session models), Class 8 (Assumption applied with wrong/downgradeable parameters: 1-byte key entropy), Class 1 (Wrong or weak definition: KDF lacking mutual freshness & session-key independence)

## Object & Formal Definition
Bluetooth Classic (BR/EDR Core Specification v4.2–5.4) Session Key Derivation (SKD) protocol derives a per-session encryption key `K_C'` from a long-term link key `K` and session diversifiers exchanged over Link Manager Protocol (LMP), followed by an unauthenticated key-entropy negotiation reducing `K_C'` down to `1..16` bytes (`L` bytes, minimum `L = 1` byte in spec!).

## Security Notion & Model
- **Notion:** Session key secrecy, forward secrecy, future secrecy, and mutual authentication across sessions sharing a long-term link key `K`.
- **Model:** Active wireless MitM / impersonation adversary interacting across past, current, and future Bluetooth sessions (including legacy and Secure Connections modes).

## Assumptions & Parameters
- Link key `K` (128 bits) is secret, and underlying symmetric ciphers (E0 / AES-CCM) are assumed secure **at full key length** — undermined because the protocol permits downgrading effective session-key entropy to **1 byte (8 bits)** and allows a single party (or MitM) to force reuse of session key diversifiers!

## Proof Technique & Claimed Bound
- **Prior analyses / specification:** Bluetooth Core Spec assumed per-session diversification prevented session keys from colliding across sessions and assumed peers would negotiate strong entropy.
- **Break (Antonioli, CCS 2023 / CVE-2023-24023):** Identified **4 architectural flaws** in the Bluetooth Core Specification (unauthenticated key-entropy negotiation down to 1 byte; non-mutual / single-party-controlled session key diversifier; non-key-diversifying KDF; and lack of session-key authentication) enabling **6 novel attacks (BLUFFS)** that force two victims to derive the **exact same 1-byte-entropy session key** across sessions, brute-forcing it in milliseconds (`2^8` candidates) to impersonate devices and decrypt past and future traffic.

## Flaw Analysis

### 1. Exact Step That Failed
1. **Unauthenticated parameter downgrade:** The key-length parameter `L` (down to 1 byte = 8 bits!) was negotiated without cryptographic authentication, collapsing the effective key space `|K|` from `2^{128}` to `2^8`.
2. **Weak KDF freshness / single-sided diversifier:** Session key derivation did not require authenticated fresh nonces from **both** peers, letting a MitM replay or pin the diversifier so past and future sessions derive the identical weak key.

### 2. Why Reviewers Missed It
Previous analyses focused on initial pairing (`SSP` / Numeric Comparison) rather than the post-pairing Session Key Derivation (SKD) state machine and legacy-compatibility entropy negotiation parameters (`L_min = 1` byte) buried in the multi-thousand-page Bluetooth specification.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** ProofOven does not yet verify cross-session forward/future secrecy via Tamarin or enforce minimum negotiated key-length lower bounds in parameter estimation.
- **Planned (Wave W3 — Estimator, Wave W4 — Cryptanalysis, Wave W5 — Engine Layer):**
  1. **Key-Space Minimum Cap (Wave W3):** Estimator must evaluate key-space cap at the **minimum** protocol-permitted negotiated key length (`min_L = 8 bits -> BURNT-WEAK`, never the maximum `128 bits`!).
  2. **Symbolic Tamarin/ProVerif Translation (Wave W5):** Model explicit unauthenticated parameter-negotiation messages and multi-session key-derivation lemmas (`forward_secrecy`, `session_key_independence`), catching both key-length downgrade and diversifier replay (`BURNT`).
  3. **Generic Exhaustive Search (Wave W4):** Replay exhaustive brute-force recovery on downgraded 1-byte session key (`|K| = 2^8`) -> `BURNT` (adv = 1).
  4. Validated by Oracles **O4** (Tamarin/ProVerif), **O2/O3**, and **O10**.

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category B (Parameter perturbation: downgradeable key length `8..128 bits`) & Category G (Literature).
- **Minimal `.oven` design:** Model `BT_SKD_Downgrade` where peer negotiates unauthenticated `key_bytes in 1..16` and derives `sk = trunc(KDF(link_key, single_nonce), key_bytes * 8)`. State `claim: BT_SKD_Downgrade satisfies session_key_secrecy` and `refine ... target: classical 128 bits`. Pair with fixed `BT_SKD_Fixed` enforcing authenticated `key_bytes == 16` and mutual fresh nonces `(n_A, n_B)`.
- **Expected Verdicts:**
  - `BT_SKD_Downgrade`: `BURNT` (Tamarin finds downgrade + diversifier replay trace; exhaustive search breaks 8-bit key; estimator flags `BURNT-WEAK` at 8 bits).
  - `BT_SKD_Fixed`: `PROVED` (verified by Tamarin with reachability sanity lemmas passing).
- **Label Provenance (§7.1):** Literature (O10: Antonioli CCS 2023 / CVE-2023-24023) + Reference tool (O4: Tamarin).
