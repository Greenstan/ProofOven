# Flaw Note: Needham–Schroeder Public-Key Protocol (1978) & Lowe's Attack (1995/1996)

- **Catalog ID:** `flaw_nspkl_1978_lowe`
- **Title:** *Using Encryption for Authentication in Large Networks of Computers* (1978); *Breaking and Fixing the Needham–Schroeder Public-Key Protocol Using FDR* (1996)
- **Authors:** Roger M. Needham, Michael D. Schroeder (1978); Gavin Lowe (1995/1996)
- **Year / Venue:** 1978 (*Communications of the ACM*, 21(12), pp. 993–999); 1996 (*TACAS 1996*, LNCS 1055, and *Software – Concepts and Tools* 17(3))
- **Verifiable References:** `DOI:10.1145/359657.359659` (Needham–Schroeder 1978); `DOI:10.1007/3-540-61042-1_43` (Lowe 1996)
- **Status:** `BROKEN`
- **Taxonomy Classes:** Class 2 (Model gap: corruption / dishonest insider & concurrent sessions), Class 1 (Wrong or weak definition: omitted responder identity binding)

## Object & Formal Definition
The 3-message Needham–Schroeder Public-Key (NSPK) authentication protocol aims to mutually authenticate initiator `A` and responder `B` and establish two secret nonces `Na, Nb`:
1. `A -> B: {Na, A}_{pk_B}`
2. `B -> A: {Na, Nb}_{pk_A}`
3. `A -> B: {Nb}_{pk_B}`

Lowe's fix (NSL) includes responder identity `B` inside message 2: `B -> A: {Na, Nb, B}_{pk_A}`.

## Security Notion & Model
- **Notion:** Mutual entity authentication (injective agreement on partner identities and nonces) and secrecy of `Na, Nb` between honest principals.
- **Model:** Symbolic Dolev–Yao network adversary who also acts as a legitimate protocol participant (dishonest insider `I` with its own valid key pair `(pk_I, sk_I)`) and can interleave concurrent sessions.

## Assumptions & Parameters
- Idealized symbolic public-key encryption (perfect confidentiality and integrity under public keys; adversary cannot invert `pk_A` or `pk_B` without `sk_A` or `sk_B`).

## Proof Technique & Claimed Bound
- **Original (1978) & BAN Logic (1989):** Informal argument and Burrows–Abadi–Needham (BAN) belief logic assumed honest principals only initiate sessions with honest peers and did not model concurrent sessions involving a dishonest insider `I`.
- **Lowe (1995/1996):** CSP formalization analyzed with the FDR model checker produced a concrete 6-step man-in-the-middle trace.
- **Claimed Bound:** Symbolic trace property (no numerical bound; falsified by explicit trace).

## Flaw Analysis

### 1. Exact Step That Failed
Message 2 `{Na, Nb}_{pk_A}` omits the responder's identity `B`. When honest `A` initiates a session with dishonest insider `I`, `I` decrypts `{Na, A}_{pk_I}` and re-encrypts `{Na, A}_{pk_B}` to start a parallel session with honest `B` while pretending to be `A`. `B` replies with `{Na, Nb}_{pk_A}`, which `I` forwards verbatim to `A`. Because message 2 contains no identity tag, `A` believes `{Na, Nb}_{pk_A}` came from `I`, returns `{Nb}_{pk_I}`, and `I` decrypts `Nb` and completes the session with `B` as `A`.

### 2. Why Reviewers Missed It
For 17 years (including a formal BAN-logic analysis), reviewers implicitly restricted the threat model to two honest parties communicating over a hostile network, overlooking that a legitimate network user `I` can be corrupted and simultaneously act as responder to `A` and initiator (spoofing `A`) to `B`.

### 3. ProofOven Check (Existing vs. Planned)
- **Existing:** None reliably — current native protocol checks lack a verified Dolev–Yao multi-session insider model and reference-engine replay.
- **Planned (Wave W5 — Engine Layer):** Audited translation of ProofOven `protocol` definitions to **Tamarin** (primary) and **ProVerif** (secondary) with explicit insider corruption rules (dishonest agent key registration) and unbounded concurrent sessions, plus **native attack-trace replay** verifying the MitM trace in ProofOven's semantics. Validated by Oracles **O4** (differential Tamarin/ProVerif) and **O12** (consistency + reachability sanity lemmas).

### 4. Minimal ProofOven Test Case Design (Phase C)
- **Corpus Category:** Category C (Structural perturbation) & Category G (Literature).
- **Minimal `.oven` design:** Model `protocol NSPK` with roles `Initiator(A, B)` and `Responder(B)` exchanging `enc(pk(B), (Na, A))`, `enc(pk(A), (Na, Nb))`, `enc(pk(B), Nb)`, with a dishonest participant `I` whose `sk(I)` is leaked to the adversary; state `claim: NSPK satisfies injective_agreement(B, A, Nb)` and `secrecy(Nb)`. Pair with positive control `NSL` adding `B` to message 2.
- **Expected Verdicts:**
  - `NSPK`: `BURNT` (MitM attack trace found by Tamarin/ProVerif and replayed natively in ProofOven).
  - `NSL`: `PROVED` (verified by Tamarin and ProVerif on the same translated model, with executable reachability sanity lemmas passing).
- **Label Provenance (§7.1):** Literature (O10: Lowe 1996) + Reference tools (O4: Tamarin & ProVerif standard benchmarks).
