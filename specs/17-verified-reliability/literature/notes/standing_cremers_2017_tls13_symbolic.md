# S22: Cremers et al. (CCS 2017) — Comprehensive Symbolic Analysis of TLS 1.3

## Reference
- **Authors:** Cas Cremers, Marko Horvat, Jonathan Hoyland, Samuel Scott, Thyla van der Merwe
- **Title:** A Comprehensive Symbolic Analysis of TLS 1.3
- **Venue / Year:** *Proceedings of the 2017 ACM SIGSAC Conference on Computer and Communications Security* (CCS '17), pp. 1773–1788, Dallas, TX, October–November 2017
- **Verifiable Identifier:** `DOI:10.1145/3133956.3134063`

## Object & Formal Definition
- **Object:** Comprehensive symbolic model of the **TLS 1.3 Draft-21** handshake state machine in the **Tamarin Prover**, simultaneously modeling all major modes and their interactions:
  - Full (EC)DHE handshake, PSK-only, PSK-(EC)DHE resumption, 0-RTT early data, post-handshake client authentication (PHA), and HelloRetryRequest / session tickets.

## Security Notion & Model
- **Notions:** Trace properties formalized as first-order guarded temporal formulas:
  - Session key secrecy (with and without long-term key / ephemeral key / PSK compromise).
  - Unilateral and mutual entity authentication (aliveness, weak agreement, injective agreement).
  - Unique channel bindings / transcript consistency, Perfect Forward Secrecy (PFS), Key Compromise Impersonation (KCI) resistance, and cross-mode / downgrade resistance.
- **Model:** **Symbolic Dolev–Yao model** (active network attacker with unbounded concurrent sessions, plus explicit compromise rules for long-term keys, ephemeral DH exponents, and PSKs).

## Assumptions & Parameters
- **Equational theory:** Idealized symbolic cryptography — Diffie–Hellman exponentiation (`(g^x)^y = (g^y)^x`), unforgeable digital signatures, collision-free hash/HKDF, authenticated encryption (abstracting away bit-level padding/computational bounds).
- **Threat model:** Active Dolev–Yao adversary with explicit dynamic reveal events (`RevLtk`, `RevDHExp`, `RevPSK`).

## Proof Technique
- **Tamarin multiset-rewriting + backward constraint solving (`S30`):** Encodes client and server state machines as linear/persistent multiset-rewriting rules, proves helper/source lemmas and loop-breaking induction lemmas, and uses custom proof-search heuristic oracles to discharge all security lemmas automatically across unbounded concurrent sessions.
- **Sanity / executability verification:** Explicitly writes `exists-trace` reachability lemmas for every handshake mode to confirm the model is non-vacuous and actually executable.

## Claimed Bound & Tightness
- Symbolic unbounded-session verification (binary `verified` / `falsified - found trace`; no concrete computational advantage bound).
- **Real impact:** Found subtle multi-mode interaction issues in TLS 1.3 drafts (e.g., around post-handshake authentication and PSK/ticket interactions) that led to IETF specification clarifications before RFC 8446.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (landmark symbolic protocol verification study; upstream Tamarin TLS 1.3 model is a flagship benchmark in Tamarin's case-study suite).
- **Why it is a model standing proof:**
  1. **Multi-mode composition instead of isolated sub-protocols:** Models DHE, PSK, 0-RTT, and PHA *together*, catching cross-mode attacks that single-mode proofs miss.
  2. **Explicit executability / vacuity checks:** Proves `exists-trace` lemmas so `all-traces` security proofs cannot hold vacuously.
  3. **Fine-grained compromise modeling:** Distinguishes PFS, KCI, and ephemeral-key reveal explicitly via adversary action facts.

## Modelling Target for ProofOven
- **Engine Layer (Wave W5, §5.4):** Primary symbolic-engine benchmark for ProofOven's Tamarin adapter (including mandatory auto-generated executability/reachability lemmas and O12 consistency checks).
- **Corpus Category G:** Simplified TLS 1.3 DHE + PSK handshake slice verified via Tamarin (and ProVerif on the shared fragment), plus Category C downgrade/unauthenticated-DH perturbations.
