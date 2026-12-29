# S23: Dowling et al. (CCS 2015 / J. Cryptology 2021) — Computational Analysis of TLS 1.3

## Reference
- **Authors:** Benjamin Dowling, Marc Fischlin, Felix Günther, Douglas Stebila
- **Title:** A Cryptographic Analysis of the TLS 1.3 Handshake Protocol (conference precursor: *A Cryptographic Analysis of the TLS 1.3 Handshake Protocol Candidates*)
- **Venue / Year:** *Journal of Cryptology*, Vol. 34, Article 37, 2021; conference precursor *ACM CCS 2015*, 2015
- **Verifiable Identifiers:** `DOI:10.1007/s00145-021-09384-1` (J. Cryptology 2021); `DOI:10.1145/2810103.2813653` (CCS 2015)

## Object & Formal Definition
- **Object:** Computational cryptographic analysis of the **TLS 1.3 handshake protocol** (RFC 8446 in the 2021 journal version; Draft-05 in CCS 2015), covering both the full (EC)DHE handshake and the PSK / PSK-(EC)DHE resumption handshakes (including 0-RTT early traffic keys, handshake traffic keys, application traffic keys, exporter secrets, and resumption master secrets).

## Security Notion & Model
- **Notion:** **Multi-Stage Key Exchange (MSKE)** security (extending Fischlin–Günther CCS 2014):
  - **Match security:** Partnered sessions agree on session identifiers, peer identities, and derived keys at every stage.
  - **Multi-stage key indistinguishability:** Real-or-random indistinguishability across all intermediate and final keys derived by the TLS 1.3 key schedule, with explicit stage-specific properties (forward secrecy vs. non-FS for 0-RTT, replayability flags, key-independence across stages).
- **Model:** Computational **standard model** (no Random Oracle Model required when using PRF-ODH and standard HKDF PRF assumptions).

## Assumptions & Parameters
- **Assumptions:**
  1. **PRF-ODH** (strong / single-nonce PRF-Oracle-Diffie-Hellman) on the DH group + HKDF-Extract.
  2. **PRF / dual-PRF** security of HKDF-Extract and HKDF-Expand.
  3. **EUF-CMA** security of the handshake digital signature scheme.
  4. **Collision resistance (CRHF)** of the transcript hash function.
  5. **AEAD** security for encrypted handshake extensions (`Finished` / `Certificate`).
- **Parameters:** Number of users $n_u$, number of sessions $n_s$, DH group order $q$, hash output length.

## Proof Technique
- **Multi-stage game-hopping reductions:**
  1. Enforce unique DH ephemeral nonces / collision-free transcripts via birthday & CRHF hops.
  2. Guess the target test session and its partnered session (incurring a factor $n_s^2$ or $n_s n_u$).
  3. Replace signatures with forged-signature abort events (EUF-CMA hop) to guarantee peer authentication before key derivation.
  4. Step sequentially down the TLS 1.3 HKDF key-schedule ladder (`Early Secret -> Handshake Secret -> Master Secret -> Traffic/Exporter/Resumption Secrets`), replacing each stage's derived output with uniformly random keys via PRF-ODH and PRF/dual-PRF hops.

## Claimed Bound & Tightness
- Explicit concrete multi-stage advantage bounds of the form:
  $$\text{Adv}^{\text{MSKE}} \le \text{Adv}^{\text{CR}} + n_s^2 / |N| + n_s \cdot \text{Adv}^{\text{EUF-CMA}} + n_s^2 \cdot (\text{Adv}^{\text{PRF-ODH}} + O(\text{Adv}^{\text{PRF}}))$$
  (schematic summary of the quadratic session-guessing loss $n_s^2$; exact stage-by-stage constants are explicitly enumerated in the J. Cryptology 2021 theorems).
- **Tightness:** Non-tight in the number of sessions ($O(n_s^2)$), openly acknowledged and explicitly accounted for—subsequent work studied tighter AKE bounds for TLS-like protocols without invalidating Dowling et al.'s proofs.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (the canonical computational security proof for RFC 8446 TLS 1.3; complements the symbolic Tamarin analysis `S22`).
- **Why it is a model standing proof:**
  1. **Matches the real multi-key schedule:** Captures why TLS 1.3 derives multiple keys *during* the handshake (0-RTT, handshake traffic, application traffic) and proves key independence across stages.
  2. **Honest about weak 0-RTT properties:** Explicitly formalizes that 0-RTT keys lack full forward secrecy and are replayable rather than overclaiming uniform security.
  3. **Standard-model discipline:** Isolates the exact interactive assumption (PRF-ODH) needed without hiding it inside a generic RO.

## Modelling Target for ProofOven
- **Model Complementarity (§1):** Pairing `S22` (symbolic Tamarin) and `S23` (computational MSKE) exemplifies ProofOven's strict separation between symbolic and computational protocol guarantees.
- **Corpus Category G:** Simplified 2-stage signed-DH + HKDF key-schedule game-hopping proof in ProofOven's computational engine / CryptoVerif cross-check.
