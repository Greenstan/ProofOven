# S30: Meier et al. (CAV 2013 & ETH Zurich PhD Thesis 2013) — The TAMARIN Prover

## Reference
- **Authors:** Simon Meier, Benedikt Schmidt, Cas Cremers, David Basin (tool paper); Simon Meier (PhD dissertation)
- **Title:** The TAMARIN Prover for the Symbolic Analysis of Security Protocols (CAV 2013); *Advancing Automated Security Protocol Verification* (ETH Zurich PhD Thesis, Diss. ETH No. 20742, 2013)
- **Venue / Year:** *25th International Conference on Computer Aided Verification* (CAV 2013), LNCS Vol. 8044, pp. 696–701, Springer, 2013; ETH Zurich Doctoral Thesis, 2013
- **Verifiable Identifiers:** `DOI:10.1007/978-3-642-39799-8_48` (CAV 2013); `DOI:10.3929/ethz-a-009790675` (PhD Thesis; local PDFs verified directly: `research/meier2013_advancing_automated_security_protocol_verification.pdf` and `research/meier2013_advancing_automated_security_protocol_verification_abstract.pdf`)

## Object & Formal Definition
- **Object:** The **Tamarin Prover**, a leading automated and interactive symbolic verifier for security protocols with **mutable global state**, **loops**, **unbounded sessions**, and rich algebraic equational theories (including **Diffie–Hellman exponentiation**, bilinear pairings, and XOR).
- **Protocol Model:** Labeled **multiset rewriting (MSR)** rules manipulating linear facts (consumed on use—modeling non-monotonic mutable state and fresh nonces), persistent facts (`!F`), network facts (`In`/`Out`), and observable action facts (`@[...]`) generating execution traces.

## Security Notion & Model
- **Notions:**
  - **Trace properties:** Guarded first-order temporal logic formulas (`all-traces` for safety/secrecy/authentication, `exists-trace` for reachability/executability sanity).
  - **Observational equivalence** (in later diff-mode extension): bi-system equivalence for unlinkability/privacy.
- **Model:** **Symbolic Dolev–Yao model** with active network attacker and built-in/user-defined equational theories (subterm-convergent + finite-variant DH/AC theories).

## Assumptions & Parameters
- **Model assumptions:** Perfect symbolic cryptography modulo the declared equational theory (no bit-level, timing, or concrete computational advantage bounds); unbounded concurrent protocol threads and fresh values.
- **Known tool caveats (for adapter guards, §4 A2):** External defect tracking (e.g., `tamarin-prover` #917 / `tamarin-bugs` 2026) showed soundness/diagnostic traps such as `last()` inside restrictions breaking induction's safety classifier and dead-code vacuity checks—requiring explicit adapter guards in ProofOven!

## Proof Technique
- **Backward constraint solving over dependency graphs:** Searches backward from a negated trace formula (seeking a counterexample trace) using constraint-reduction rules, finite-variant narrowing, normal-form DH message deduction, precomputed source-typing lemmas (`sources`), and induction—supported by both automated heuristics/oracles and an interactive GUI.
- **Machine-checked meta-trust (Thesis Part II):** Meier's thesis also introduces proof-generating verification (`scyther-proof` generating Isabelle/HOL proofs), demonstrating how automated protocol provers can emit independently checkable certificates.

## Claimed Bound & Tightness
- Symbolic unbounded verification: outputs `verified` (proof over all unbounded traces), `falsified - found trace` (concrete symbolic attack trace), or `analysis incomplete` (timeout/non-termination). Verified industrial protocols include TLS 1.3 (`S22`), 5G-AKA, WireGuard, Noise, and EMV.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (the premier reference engine for stateful symbolic protocol verification; theoretical soundness proved in Meier's 2013 thesis, while concrete implementation bugs are guarded via O12 self-consistency checks).
- **Why it is a model standing reference:**
  1. **True mutable state & loops:** Unlike Horn-clause over-approximation (`S31`), linear facts faithfully model state updates, key ratchets, and non-monotonic consumption.
  2. **Strong DH & AC support:** Native normal-form Diffie–Hellman reasoning handles modern AKE protocols (TLS 1.3, Signal, Noise) without state-space explosion.
  3. **Concrete counterexample traces:** Every falsification produces an explicit dependency graph / attack trace that ProofOven can independently replay!

## Modelling Target for ProofOven
- **Primary Symbolic Reference Engine (§5.4 & §1.1):** Default engine for ProofOven's symbolic protocol fragment, with audited translator, auto-generated `exists-trace` vacuity/executability lemmas, guard forbidding `last()` in restrictions, native trace replay for every `falsified - found trace`, and O12 consistency/symmetry checks.
- **Corpus Categories G & I:** Standing protocol proofs (Needham–Schroeder–Lowe, TLS 1.3 slice `S22`, DH key exchange) plus Category I stress/vacuity/known-bug guard tests.
