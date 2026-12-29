# Flaw Note: TLS Triple Handshake Attack (Bhargavan et al., IEEE S&P 2014)

- **Catalog ID:** `flaw_triple_handshake_2014`
- **Title:** *Triple Handshakes and Cookie Cutters: Breaking and Fixing Authentication over TLS*
- **Authors:** Karthikeyan Bhargavan, Antoine Delignat-Lavaud, Cédric Fournet, Alfredo Pironti, Pierre-Yves Strub
- **Year / Venue:** 2014, *IEEE Symposium on Security and Privacy (S&P 2014)*, pp. 98–113
- **Verifiable References:** `DOI:10.1109/SP.2014.14`
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 2 (Model gap: cross-session / protocol composition of resumption & renegotiation), Class 1 (Wrong or weak definition: master-secret binding omitted full handshake transcript)

## Object & Formal Definition
TLS 1.0–1.2 compound protocol combining:
1. Full handshake (establishing `master_secret = PRF(PMS, "master secret", client_random || server_random)` — notably **not** hashing server certificates or full transcript into `master_secret`),
2. Abbreviated session-resumption handshake (reusing `master_secret` with fresh nonces),
3. Renegotiation (RFC 5746 `renegotiation_info` binding only the previous `verify_data`, not the full transcript/identities) and `tls-unique` channel bindings.

## Security Notion & Model
- **Notion:** Compound session authentication (client authentication, server authentication, channel binding uniqueness) across composed initial, resumed, and renegotiated TLS connections.
- **Model:** Active MitM network adversary interacting simultaneously with an honest client `C` and honest server `S`, also able to run a legitimate malicious server `M` to which `C` willingly connects.

## Assumptions & Parameters
- Underlying TLS 1.2 cryptographic primitives (RSA/DH, PRF, signatures, AEAD) are completely intact; the attack works even with ideal primitives.

## Proof Technique & Claimed Bound
- **Prior proofs:** Multiple formal proofs (computational and symbolic, e.g. Jager et al. CRYPTO 2012, Krawczyk–Paterson–Wee CRYPTO 2013) proved single standalone TLS 1.2 handshakes secure in isolation.
- **Break (Bhargavan et al., IEEE S&P 2014):** Constructed a 3-handshake MitM attack:
  1. Client `C` connects to malicious server `M` (RSA or DH); `M` forwards `C`'s handshake to honest server `S` (manipulating DH params or RSA PMS) so both `C<->M` and `M<->S` share the **exact same `master_secret`**, even though `C` authenticated `M` and `M` authenticated `S`.
  2. `M` forces session resumption on both connections with identical nonces, yielding identical `verify_data` (`Finished` messages) on both legs — breaking `tls-unique` channel binding and RFC 5746 renegotiation binding!
  3. On renegotiation with client authentication, `M` forwards `C`'s client-auth handshake to `S`, impersonating `C` to `S` and injecting arbitrary requests (fixed by RFC 7627 Extended Master Secret).

## Flaw Analysis

### 1. Exact Step That Failed
`master_secret` in TLS 1.0–1.2 depended only on `(PMS, client_random, server_random)` and did **not** hash the full handshake transcript (including server certificates and DH parameters). When composed with session resumption and RFC 5746 renegotiation, two sessions with different peers could be synchronized to the same `master_secret` and therefore the same `verify_data` on resumption, allowing an attacker to splice a client-authenticated renegotiation onto a session bound to a different server.

### 2. Why Reviewers Missed It
Academic proofs analyzed the full handshake in isolation (modeling a single handshake without session resumption, renegotiation, or dishonest servers) and treated RFC 5746's `verify_data` binding as sufficient without modeling compound multi-handshake state machines.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None — ProofOven lacks multi-phase protocol composition verification and reference-engine translation.
- **Planned (Wave W5 — Engine Layer):**
  1. **Tamarin / ProVerif audited translator** modeling compound protocols (persistent session-cache facts, resumption, renegotiation, dishonest server keys) so cross-session key-synchronization traces are explored automatically.
  2. **Explicit `MODEL-GAP` reporting** when a proof covers only a single-phase subprotocol while the user's specification declares resumption/renegotiation phases.
  3. Validated by Oracles **O4** (Tamarin/ProVerif find the Triple Handshake trace and verify the Extended Master Secret fix) and **O12** (reachability/consistency).

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category G (Literature) & Category C (Structural perturbation: omitted transcript hash in master secret).
- **Minimal `.oven` design:** Model `TLS_Compound_NoEMS` with 3 phases (`FullHandshake`, `Resume`, `RenegotiateClientAuth`), where `ms = KDF(pms, cr, sr)` excludes `pk_S`, and `reneg_bind = MAC(ms, prev_finished)`. State `claim: TLS_Compound_NoEMS satisfies client_auth_agreement(S, C, session_key)`. Pair with `TLS_Compound_EMS` setting `ms = KDF(pms, H(transcript))`.
- **Expected Verdicts:**
  - `TLS_Compound_NoEMS`: `BURNT` (Tamarin/ProVerif finds the 3-handshake MitM trace; replayed natively).
  - `TLS_Compound_EMS`: `PROVED` (verified by Tamarin and ProVerif with passing reachability sanity lemmas).
- **Label Provenance (§7.1):** Literature (O10: Bhargavan et al. IEEE S&P 2014) + Reference tools (O4: Tamarin/ProVerif).
