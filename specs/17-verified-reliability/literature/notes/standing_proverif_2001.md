# S31: Blanchet (CSFW 2001) — ProVerif

## Reference
- **Author:** Bruno Blanchet
- **Title:** An Efficient Cryptographic Protocol Verifier Based on Prolog Rules
- **Venue / Year:** *Proceedings of the 14th IEEE Computer Security Foundations Workshop* (CSFW-14), pp. 82–96, Cape Breton, Nova Scotia, Canada, June 2001 (comprehensive monograph later published in *Foundations and Trends in Privacy and Security*, 2016)
- **Verifiable Identifier:** `DOI:10.1109/CSFW.2001.930138`

## Object & Formal Definition
- **Object:** **ProVerif**, a fully automated symbolic cryptographic protocol verifier translating **applied pi-calculus** protocol specifications into **Horn clauses** (Prolog-style logic rules) and solving reachability / correspondence / equivalence queries via resolution.

## Security Notion & Model
- **Notions:**
  - **Reachability secrecy** (whether the attacker can derive a secret term `attacker(s)`).
  - **Correspondence assertions** (`event(end(x)) ==> event(begin(x))`, including injective agreement for replay resistance).
  - **Strong secrecy & observational equivalence** (via biprocesses / `diff[M, N]` in later versions).
- **Model:** **Symbolic Dolev–Yao model** with unbounded concurrent sessions and unbounded message space; supports constructors, destructors, and equational theories (including basic DH via equations).

## Assumptions & Parameters
- **Equational theory:** Idealized symbolic primitives defined by rewrite rules and equations.
- **Over-approximation discipline:** Horn-clause translation soundly **over-approximates** the set of reachable protocol traces (notably abstracting away linear state consumption / phase ordering unless encoded carefully). Therefore:
  - If no derivation of `attacker(s)` exists $\implies$ property **definitely holds** (`is true`).
  - If a Horn-clause derivation exists, ProVerif attempts **trace reconstruction** in the concrete pi-calculus: if reconstruction succeeds $\implies$ definite attack (`is false` + trace); if reconstruction fails (false attack from over-approximation) $\implies$ **`cannot be proved`**!

## Proof Technique
- **Horn-clause saturation with free selection:** Translates processes and attacker capabilities into Horn clauses `H_1 && ... && H_n -> C`, saturates the clause set using resolution with a selection function avoiding `attacker(x)` variables, and checks derivability of target security queries.
- **Explicit sound uncertainty (`cannot be proved`):** Never conflates a failed proof search or unreconstructible over-approximated derivation with either a proof or an attack.

## Claimed Bound & Tightness
- Symbolic unbounded-session verification (no concrete computational probability bound). Verified major real-world protocols including TLS 1.3 drafts, Signal/PQXDH (`S38`), Noise, and MLS components.

## Status & Why the Proof Is Good
- **Status:** `STANDING` (battle-tested industry-standard symbolic verifier; soundness of Horn-clause translation and resolution proved formally by Blanchet).
- **Why it is a model standing reference:**
  1. **Fail-closed three-valued verdict discipline:** Cleanly separates `is true` (`PROVED`), `is false` + concrete trace (`BURNT` after replay), `cannot be proved` (`UNKNOWN(NO-PROOF)`), and non-termination (`INCONCLUSIVE(timeout)`).
  2. **Fast push-button automation:** Often terminates in milliseconds on stateless / monotonic protocols where interactive constraint solvers need helper lemmas.
  3. **Ideal differential cross-check for Tamarin:** Completely different internal algorithm (Horn-clause saturation vs. Tamarin's backward MSR constraint solving), making Tamarin + ProVerif cross-checking (`O4`/`O12`) extraordinarily high-signal.

## Modelling Target for ProofOven
- **Secondary Symbolic Reference Engine (§5.4 & §1.1):** Run alongside Tamarin on the shared symbolic fragment; definite disagreements trigger `ENGINE-DISAGREEMENT`, and `cannot be proved` MUST map strictly to `UNKNOWN(NO-PROOF)` (never PROVED or BURNT).
- **Corpus Categories G & I:** Standing protocol benchmarks shared with Tamarin (Needham–Schroeder–Lowe, authenticated DH, PQXDH symbolic slice `S38`) plus Category I stress cases exercising `cannot be proved` and `diff`-equivalence symmetry.
