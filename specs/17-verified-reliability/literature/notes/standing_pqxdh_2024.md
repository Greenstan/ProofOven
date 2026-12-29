# S38: Bhargavan–Jacomme–Kiefer–Schmidt (USENIX Security 2024) — Formal Verification of Signal PQXDH

## Reference
- **Authors:** Karthikeyan Bhargavan, Charlie Jacomme, Franziskus Kiefer, Rolfe Schmidt
- **Title:** Formal Verification of the PQXDH Post-Quantum Key Agreement Protocol for End-to-End Secure Messaging
- **Venue / Year:** *33rd USENIX Security Symposium* (USENIX Security 2024), Philadelphia, PA, August 2024 (IACR ePrint 2024/702)
- **Verifiable Identifier:** `ePrint:2024/702` (USENIX Security 2024)

## Object & Formal Definition
- **Object:** **PQXDH** (Post-Quantum Extended Diffie–Hellman), Signal's deployed post-quantum asynchronous key agreement protocol upgrading X3DH (`S24`) by combining X25519 Diffie–Hellman exchanges with a post-quantum **KEM** encapsulation (CRYSTALS-Kyber / ML-KEM-1024) against harvest-now-decrypt-later (HNDL) quantum attackers, while supporting safe downgrade-resistant **coexistence** with legacy X3DH.

## Security Notion & Model
- **Notions:**
  - Session-key secrecy and **post-quantum forward secrecy** (HNDL resistance: even a future quantum adversary breaking all X25519 DH secrets after the handshake cannot recover past session keys).
  - Mutual/implicit authentication, transcript agreement, KCI resistance, and safe **X3DH / PQXDH coexistence** (preventing cross-protocol / downgrade confusion).
  - **KEM Binding Property** (ciphertext-to-public-key binding): formally defined and proved for Kyber/ML-KEM to prevent re-encapsulation/unknown-key-share attacks!
- **Model:** **Dual formal verification** combining **symbolic Dolev–Yao** analysis (**ProVerif** `S31`) and **computational** game-based analysis (**CryptoVerif** `S29`).

## Assumptions & Parameters
- **Symbolic (ProVerif):** Dolev–Yao equational theory for DH, KEM (`encap`/`decap`), signatures, and HKDF, with explicit corruption queries (including post-handshake quantum DH compromise).
- **Computational (CryptoVerif):** Gap-DH (X25519), IND-CCA + ciphertext/pk binding KEM (Kyber/ML-KEM), EUF-CMA signatures, and HKDF PRF/ROM assumptions.

## Proof Technique
1. **Symbolic exploration & refinement in ProVerif:** Modeled full PQXDH + X3DH coexistence, systematically searching for subtle multi-protocol / binding attacks across unbounded sessions.
2. **Computational game transformations in CryptoVerif:** Mechanized concrete computational reductions establishing explicit probability bounds for secrecy and authentication under both classical and post-quantum (HNDL) threat models.
3. **Real-world spec feedback loop:** Formal verification uncovered subtle gaps in early PQXDH draft specifications (including the exact need for KEM binding and domain separation); working directly with Signal engineers, the authors updated the PQXDH specification and proved the revised specification secure!

## Claimed Bound & Tightness
- Machine-checked symbolic proofs in ProVerif (unbounded sessions) plus machine-checked concrete computational advantage bounds generated automatically by CryptoVerif (`Proved ... up to probability P`).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (landmark 2024 deployment-driven dual-engine verification paper; directly demonstrates ProofOven's core thesis of pairing symbolic and computational reference engines!).
- **Why it is a model standing proof:**
  1. **Dual symbolic + computational assurance:** Uses ProVerif for broad multi-mode/coexistence exploration and CryptoVerif for concrete computational bounds—mirroring ProofOven's engine architecture (§5.4).
  2. **Uncovered subtle missing primitive properties:** Discovered that standard IND-CCA of a KEM is *not* enough for protocol authentication without explicit **KEM binding** (a subtle composition pitfall easy to miss in pen-and-paper proofs!).
  3. **Real deployment impact:** Verified the actual revised Signal PQXDH specification before/during global rollout.

## Modelling Target for ProofOven
- **Multi-Engine Architecture Exemplar (§5.4 & O4):** Directly illustrates ProofOven's workflow of running symbolic (Tamarin/ProVerif) and computational (CryptoVerif/V3 kernel) verification on the same protocol specification.
- **Corpus Category G & C:** Simplified PQXDH handshake (DH + KEM + HKDF) verified in ProVerif/Tamarin and CryptoVerif; Category C perturbation substituting a non-binding KEM or removing X3DH/PQXDH domain separation.
