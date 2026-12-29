# S36: Brzuska–Cornelissen–Kohbrok (IEEE S&P 2022) — Security Analysis of the MLS Key Derivation

## Reference
- **Authors:** Chris Brzuska, Eric Cornelissen, Konrad Kohbrok
- **Title:** Security Analysis of the MLS Key Derivation
- **Venue / Year:** *2022 IEEE Symposium on Security and Privacy* (S&P 2022), pp. 2535–2553, IEEE, May 2022 (IACR ePrint 2021/1404)
- **Verifiable Identifiers:** `DOI:10.1109/SP46214.2022.9833678`; `ePrint:2021/1404`

## Object & Formal Definition
- **Object:** The **key schedule (key derivation)** of the IETF **Messaging Layer Security (MLS)** group-messaging standard (RFC 9420): a multi-epoch tree/chain of `HKDF-Extract` and `HKDF-Expand` calls combining:
  - Previous epoch's `init_secret`,
  - New TreeKEM `commit_secret`,
  - Optional pre-shared keys (`psk_secret`),
  - Epoch `GroupContext` transcript hash,
  to derive each epoch's application, handshake, exporter, authentication, and next `init_secret` keys across dynamic group forks/merges.

## Security Notion & Model
- **Notion:** **Adaptive Epoch Key Indistinguishability** across arbitrary adversarial **group-evolution graphs** (branching epochs, dynamic joins/removals, arbitrary state corruptions), capturing both **Forward Secrecy (FS)** and **Post-Compromise Security (PCS)** whenever *any* fresh secret input (`init_secret`, `commit_secret`, or `psk_secret`) enters an epoch uncompromised.
- **Model:** Computational **standard model** (no Random Oracle Model; uses PRF and dual-PRF assumptions on HKDF), formalized using **State-Separating Proofs (SSP)**!

## Assumptions & Parameters
- **Assumptions:**
  1. `HKDF-Extract` is a **dual-PRF** (a PRF when keyed by *either* its salt input OR its IKM input — essential because either the prior `init_secret` or the fresh `commit_secret` may be compromised!).
  2. `HKDF-Expand` is a **PRF**.
- **Parameters:** Number of epochs / graph nodes $N$, maximum tree/graph depth $d$, branching factor, number of PSK injections.

## Proof Technique
- **State-Separating Proofs (SSP) + Adaptive Graph Pebbling:**
  1. Encapsulates the MLS key schedule as modular stateful SSP packages cleanly separated from the TreeKEM / Continuous Group Key Agreement (CGKA) layer and from the messaging AEAD layer.
  2. Handles **adaptive corruptions** (where the adversary dynamically chooses which epoch states to corrupt after seeing earlier outputs) via graph-pebbling / selective-to-adaptive hybrid arguments over the epoch DAG.
  3. Demonstrates exact composability: any secure CGKA supplying fresh `commit_secret`s composes directly with this SSP key-schedule package.

## Claimed Bound & Tightness
- Explicit concrete bounds in terms of $\text{Adv}^{\text{PRF}}_{\text{HKDF-Expand}}$, $\text{Adv}^{\text{dual-PRF}}_{\text{HKDF-Extract}}$, and adaptive epoch-graph size/pebbling factors; explicitly documents the adaptive-corruption tightness trade-off (related to the generalized selective decryption problem).

## Status & Why the Proof Is Good
- **Status:** `STANDING` (landmark peer-reviewed computational analysis of the IETF MLS key schedule; directly informed RFC 9420 key-schedule design and composes cleanly with symbolic/computational CGKA analyses such as Cremers–Hale–Kohbrok USENIX 2021).
- **Why it is a model standing proof:**
  1. **Real-world SSP modularity:** Shows that State-Separating Proofs (`S32` SSProve / Brzuska et al.) scale to an IETF-standardized complex multi-epoch group protocol.
  2. **Explicit dual-PRF necessity:** Precisely explains *why* standard one-sided PRF security of `HKDF-Extract` is insufficient for PCS + FS simultaneously (you need secrecy when *either* the salt *or* IKM is fresh!).
  3. **Standard-model discipline:** Avoids over-idealizing HKDF as a full random oracle.

## Modelling Target for ProofOven
- **Corpus Category G:** Modular multi-epoch key-schedule game-hopping proof (`dual-PRF` + `PRF` over a 2-to-3 epoch chain with FS and PCS corruption queries), directly exercising ProofOven's stateful package/hybrid reasoning and `dual-PRF` assumption entry in `std.assump`.
- **Corpus Category E/F:** Perturbing `HKDF-Extract` from `dual-PRF` to one-sided `PRF` breaks either the FS or PCS branch (must fail to prove!).
