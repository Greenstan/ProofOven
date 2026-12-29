# S24: Cohn-Gordon et al. (EuroS&P 2017 / J. Cryptology 2020) — Formal Security Analysis of Signal

## Reference
- **Authors:** Katriel Cohn-Gordon, Cas Cremers, Benjamin Dowling, Luke Garratt, Douglas Stebila
- **Title:** A Formal Security Analysis of the Signal Messaging Protocol
- **Venue / Year:** *IEEE European Symposium on Security and Privacy* (EuroS&P 2017), pp. 451–466, 2017; extended journal version *Journal of Cryptology*, Vol. 33, pp. 1914–1983, September 2020
- **Verifiable Identifiers:** `DOI:10.1109/EuroSP.2017.27` (EuroS&P 2017); `DOI:10.1007/s00145-020-09360-1` (J. Cryptology 2020)

## Object & Formal Definition
- **Object:** Core cryptographic protocol of the **Signal** end-to-end encrypted messaging protocol:
  1. **X3DH (Extended Triple Diffie–Hellman):** Asynchronous initial key agreement combining long-term identity keys ($IK$), signed medium-term prekeys ($SPK$), optional one-time prekeys ($OPK$), and initiator ephemeral keys ($EK$) via 3 or 4 DH shared secrets fed into HKDF.
  2. **Double Ratchet:** Continuous asymmetric (DH ratchet) and symmetric (KDF chain) key evolution producing fresh per-message keys.

## Security Notion & Model
- **Notion:** Custom **Multi-Stage Authenticated Key Exchange** model supporting tree-like / multi-epoch session key evolution with fine-grained corruption queries (`RevLongTermKey`, `RevMediumTermKey`, `RevEphemeralKey`, `RevSessionKey`, `RevRandomness`):
  - Message-key indistinguishability, implicit authentication, **Forward Secrecy (FS)**, **Post-Compromise Security (PCS / self-healing)** after state compromise once an uncompromised DH ratchet completes, and **KCI resistance**.
- **Model:** Computational model (using Gap-DH + PRF/dual-PRF assumptions on HKDF / KDF chains).

## Assumptions & Parameters
- **Assumptions:**
  1. **Gap-DH** (CDH given a DDH oracle) in the X25519 elliptic curve group.
  2. **PRF / dual-PRF** security of HKDF and KDF chains.
  3. **EUF-CMA** signature security (for signed prekey $SPK$).
- **Parameters:** Number of parties, maximum sessions per party, maximum symmetric/asymmetric ratchet stages, medium-term/one-time prekey counts.

## Proof Technique
- **Case-split multi-stage game hopping:** Partitions all allowed ("clean") adversary corruption patterns into distinct freshness clauses (e.g., whether security at stage $t$ comes from an uncompromised initial X3DH DH pair or a subsequent fresh DH ratchet step).
- For each clean clause, constructs an explicit game-hopping reduction guessing the test session and stage indices, embedding a Gap-DH challenge into the uncompromised DH pair, using the DDH oracle to maintain consistent KDF-chain outputs for any attacker-injected shares, and replacing downstream chain keys via PRF/dual-PRF hops.

## Claimed Bound & Tightness
- Concrete non-tight multi-stage bounds with explicit polynomial guessing factors in the number of parties, prekeys, sessions, and ratchet stages; every corruption combination is accounted for by explicit clean-predicate coverage.
- **Note on later extensions:** Later work extended Signal's analysis to post-quantum hybrid X3DH (`S38` PQXDH, 2024) and continuous messaging security (ACD / Alwen–Coretti–Dodis EUROCRYPT 2019), complementing rather than refuting Cohn-Gordon et al.'s core AKE proof.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (first comprehensive formal security proof of Signal's X3DH + Double Ratchet; no known flaw in the journal proof).
- **Why it is a model standing proof:**
  1. **Exact state-compromise freshness predicates:** Makes Post-Compromise Security (PCS) and Forward Secrecy formally falsifiable by specifying *exactly* which combinations of leaked keys still preserve secrecy.
  2. **Asynchronous reality:** Models prekey bundles and offline recipients faithfully instead of assuming synchronous two-party handshakes.
  3. **Explicit KDF-chain assumptions:** Surfaces the exact dual-PRF requirements on HKDF inputs when either the salt or IKM may be attacker-controlled after a compromise.

## Modelling Target for ProofOven
- **Corpus Category G:** Simplified X3DH (3-DH combination + HKDF) and 2-step DH ratchet slice modeled symbolically (Tamarin/ProVerif checking FS and PCS under explicit `Reveal` events) and computationally (HKDF/Gap-DH game hops).
- **Link to PQXDH (`S38`):** Provides the classical baseline against which ProofOven can model post-quantum hybrid upgrades.
