# Flaw Note: Terrapin Attack on SSH (Bäumer–Brinkmann–Schwenk, USENIX Security 2024)

- **Catalog ID:** `flaw_terrapin_ssh_2024`
- **Title:** *Terrapin Attack: Breaking SSH Channel Integrity By Sequence Number Manipulation*
- **Authors:** Fabian Bäumer, Marcus Brinkmann, Jörg Schwenk
- **Year / Venue:** 2024, *33rd USENIX Security Symposium (USENIX Security 2024)*, Distinguished Paper
- **Verifiable References:** `arXiv:2312.12422`; `ISBN:978-1-939133-44-1`; `CVE-2023-48795`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 2 (Model gap: handshake-to-channel transition & unauthenticated control messages omitted from channel-integrity proofs), Class 1 (Wrong or weak definition: per-packet AEAD integrity instead of stream/prefix integrity)

## Object & Formal Definition
The SSH Binary Packet Protocol (RFC 4253) combined with modern per-packet authenticated modes (`chacha20-poly1305@openssh.com` and Encrypt-then-MAC `*-etm@openssh.com`):
- Each side maintains a 32-bit implicit packet sequence number `seqno` initialized to `0` at TCP connection start — and **NOT** reset to `0` upon `SSH_MSG_NEWKEYS` (when authenticated encryption activates!).
- During the unauthenticated plaintext handshake (before `NEWKEYS`), optional control messages like `SSH_MSG_IGNORE` are accepted and increment `seqno` without being authenticated into the exchange hash `H`.
- Immediately after `NEWKEYS`, RFC 8308 sends `SSH_MSG_EXT_INFO` (negotiating signature algorithms and countermeasures like OpenSSH's keystroke-timing obfuscation).

## Security Notion & Model
- **Notion:** Authenticated channel integrity (specifically **prefix integrity** / stream integrity from the start of the encrypted channel).
- **Model:** Active network MitM adversary able to inject/drop packets during the unauthenticated handshake and drop encrypted packets immediately after `NEWKEYS`.

## Assumptions & Parameters
- ChaCha20-Poly1305 and CBC-EtM are completely sound as per-packet AEAD schemes; the attack breaks the **protocol composition** of KEX + implicit sequence numbers + record layer!

## Proof Technique & Claimed Bound
- **Prior proofs:** Existing computational analyses of SSH (e.g., Bellare–Kohno–Namprempre 2002/2004, Albrecht–Paterson–Watson 2009) modeled the encrypted SSH Binary Packet Protocol in isolation starting from synchronized sequence numbers (`seqno_C = seqno_S = 0`), proving per-packet/stream integrity under EtM/AEAD.
- **Break (Bäumer–Brinkmann–Schwenk, USENIX Security 2024 / CVE-2023-48795):** A MitM injects `k` unauthenticated `SSH_MSG_IGNORE` packets before `NEWKEYS` (advancing receiver's `seqno` by `+k`) and then **deletes** the first `k` encrypted packets (e.g., `SSH_MSG_EXT_INFO`) sent after `NEWKEYS`! Because the sender's `(k+1)`-th encrypted packet carries `seqno = base + k`, it matches the receiver's shifted `seqno` and passes MAC/AEAD verification seamlessly — stripping `EXT_INFO` with probability 1 (and in AsyncSSH, combined with state-machine bugs CVE-2023-46445/46446, enabling shell redirection). Fixed by **strict KEX** (resetting `seqno := 0` at `NEWKEYS` and forbidding unauthenticated `IGNORE` during KEX).

## Flaw Analysis

### 1. Exact Step That Failed
The channel-layer integrity proof assumed sender and receiver enter the encrypted phase with synchronized initial sequence numbers (`seqno_send == seqno_recv`) and that the first encrypted message cannot be dropped without desynchronizing `seqno`. Because the SSH handshake allowed unauthenticated `IGNORE` packets that mutated `seqno` without resetting `seqno` on `NEWKEYS`, an active MitM could pre-shift `seqno_recv` by `+1` before encryption started and delete encrypted message #1 (`EXT_INFO`) without triggering any integrity error.

### 2. Why Reviewers Missed It
For >20 years, cryptographers analyzed the SSH KEX handshake and the SSH encrypted Binary Packet Protocol as separate protocols, missing that the mutable `seqno` counter persisted across the unauthenticated-to-authenticated phase boundary! Ironically, Terrapin worked specifically against the *newer, "more secure"* EtM and ChaCha20-Poly1305 modes (which avoid CBC's inter-packet chaining state across `NEWKEYS`).

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None — ProofOven does not yet model multi-phase stateful counters crossing handshake-to-channel boundaries.
- **Planned (Wave W5 — Engine Layer):**
  1. **Stateful Tamarin / ProVerif Translation:** Represent explicit phase transitions (`PlaintextKEX -> NewKeys -> EncryptedChannel`) with shared persistent counter state `SeqNo(role, n)` and allow adversary injection of any unauthenticated plaintext message in `PlaintextKEX`; assert stream-prefix integrity (`received_stream` is a prefix of `sent_stream` starting from index 0 after `NewKeys`).
  2. **Explicit `MODEL-GAP` warning** whenever a record-layer proof assumes `seqno == 0` at entry without checking the preceding handshake resets `seqno`.
  3. Validated by Oracles **O4** (Tamarin finds the exact `IGNORE`-inject + `EXT_INFO`-drop trace) and **O12** (consistency + reachability).

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category G (Literature) & Category C (Structural perturbation: non-reset sequence counter across phase transition).
- **Minimal `.oven` design:** Model `SSH_BPP_NoStrictKEX` with `PlaintextPhase` (allowing `IGNORE` incrementing `recv_seq`), `NewKeys` (preserving `send_seq, recv_seq`), and `EncPhase` authenticating `(seq, msg)`. State `claim: SSH_BPP_NoStrictKEX satisfies encrypted_prefix_integrity`. Pair with `SSH_BPP_StrictKEX` resetting `send_seq = recv_seq = 0` at `NewKeys` and forbidding `IGNORE` in `PlaintextPhase`.
- **Expected Verdicts:**
  - `SSH_BPP_NoStrictKEX`: `BURNT` (Tamarin finds the 1-`IGNORE` + 1-drop prefix-truncation trace; replayed natively).
  - `SSH_BPP_StrictKEX`: `PROVED` (verified by Tamarin with passing reachability sanity lemmas).
- **Label Provenance (§7.1):** Literature (O10: Bäumer–Brinkmann–Schwenk USENIX Security 2024 / CVE-2023-48795) + Reference tool (O4: Tamarin).
