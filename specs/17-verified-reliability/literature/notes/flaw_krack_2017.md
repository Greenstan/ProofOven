# Flaw Note: KRACK — Key Reinstallation Attacks on WPA2 (Vanhoef–Piessens, CCS 2017)

- **Catalog ID:** `flaw_krack_2017`
- **Title:** *Key Reinstallation Attacks: Forcing Nonce Reuse in WPA2*
- **Authors:** Mathy Vanhoef, Frank Piessens
- **Year / Venue:** 2017, *ACM SIGSAC Conference on Computer and Communications Security (CCS 2017)*, pp. 1313–1328
- **Verifiable References:** `DOI:10.1145/3133956.3134027`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 2 (Model gap: state-machine retransmission & key-reinstallation transition omitted from proven handshake model), Class 10 (Implementation / spec state machine deviating from cryptographic AEAD nonce-uniqueness precondition)

## Object & Formal Definition
IEEE 802.11i (WPA2) 4-way handshake establishes a Pairwise Transient Key (`PTK`) from a Pre-Shared Key / Pairwise Master Key (`PMK`) and fresh nonces `(ANonce, SNonce)`:
1. `AP -> Client`: `ANonce`
2. `Client -> AP`: `SNonce, MIC(KCK, msg2)`
3. `AP -> Client`: `ANonce, GTK, MIC(KCK, msg3)` (triggers client to install `PTK` and reset transmit packet-number / nonce counter `PN := 0`)
4. `Client -> AP`: `MIC(KCK, msg4)`

Once installed, `PTK` is used with a nonce-based AEAD/stream cipher (`AES-CCMP`, `AES-GCMP`, or `TKIP`) requiring strictly unique `(PTK, PN)` pairs.

## Security Notion & Model
- **Notion:** Authenticated key exchange composed with nonce-respecting data-confidentiality/integrity channel.
- **Model:** Active network MitM adversary able to drop, delay, and replay unacknowledged protocol frames (specifically blocking message 4 so the AP retransmits message 3).

## Assumptions & Parameters
- Cryptographic primitives (HMAC-SHA1, PRF, AES-CCMP/GCMP) are unbroken; AES-CCMP/GCMP requires strict nonce uniqueness (`PN` never repeats under the same `PTK`).

## Proof Technique & Claimed Bound
- **Prior formal proof (He et al., CCS 2005):** Proved the WPA2 4-way handshake satisfies key secrecy and authentication in a formal protocol model — **but** abstracted away message-3 retransmission after key installation and did not model the handshake-to-record-layer nonce-counter reset interface.
- **Break (Vanhoef–Piessens, CCS 2017):** By blocking message 4, the attacker forces the AP to retransmit message 3 while the client has already begun transmitting encrypted data frames. Upon receiving the retransmitted message 3, the IEEE 802.11i state machine **reinstalls** the same `PTK` and resets `PN := 0` (and in `wpa_supplicant` Android/Linux, installed an all-zero key!), forcing catastrophic keystream/nonce reuse across `CCMP`, `TKIP`, and `GCMP` (enabling packet decryption, forgery, and replay with probability 1).

## Flaw Analysis

### 1. Exact Step That Failed
The He et al. (2005) proof stopped at "both parties derive a secret `PTK`" and never modeled the stateful retransmission loop (`Msg3` replayed after `Msg4` dropped) nor the coupling invariant connecting the handshake's `install_key(PTK)` action to the record layer's `PN := 0` nonce-uniqueness precondition. Re-executing `install_key(PTK)` reset `PN` while keeping `PTK` constant, violating AES-CCMP/GCMP's core security precondition.

### 2. Why Reviewers Missed It
Protocol analysts treated the key-exchange handshake and the symmetric data-confidentiality layer as cleanly separable black boxes, ignoring packet-loss retransmission transitions specified in the IEEE 802.11i state machine diagram. Even the 802.11i specification itself ambiguously allowed message 3 to be accepted multiple times after `PTK` installation.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None — ProofOven does not currently verify state-machine retransmission loops or enforce cross-layer nonce-uniqueness invariants.
- **Planned (Wave W5 — Engine Layer & Wave W2 — Verdicts):**
  1. **Stateful Tamarin translation with mutable counter/key-installation facts:** Model `InstallKey(sid, PTK)` as a state transition that emits `UseNonce(PTK, 0)` and assert the invariant `forall k n i j. UseNonce(k, n)@i & UseNonce(k, n)@j ==> i = j` (no nonce reuse under same key across retransmissions).
  2. **Explicit `MODEL-GAP` diagnostic** if a handshake proof does not model message retransmission / state persistence when composed with a nonce-based AEAD.
  3. Validated by Oracles **O4** (Tamarin finds the exact KRACK retransmission trace, matching Cremers–Kiesl–Medinger's formal KRACK model) and **O12** (consistency + reachability).

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category G (Literature) & Category C (Structural perturbation: retransmission resets nonce counter under same key).
- **Minimal `.oven` design:** Model `WPA2_4Way_StateMachine` with `Client` accepting retransmitted `Msg3` and executing `install(PTK); pn = 0; send(AEAD_Enc(PTK, pn++, data))`. State `claim: WPA2_4Way_StateMachine satisfies nonce_uniqueness(PTK, pn)`. Pair with patched `WPA2_4Way_NoReinstall` that rejects `Msg3` once `PTK` is installed.
- **Expected Verdicts:**
  - `WPA2_4Way_StateMachine`: `BURNT` (Tamarin finds the drop-Msg4/retransmit-Msg3 trace causing `(PTK, 0)` reuse; replayed natively).
  - `WPA2_4Way_NoReinstall`: `PROVED` (verified by Tamarin with executable reachability sanity lemma passing).
- **Label Provenance (§7.1):** Literature (O10: Vanhoef–Piessens CCS 2017) + Reference tool (O4: Tamarin).
