# Reference Tool Study: ProVerif

- **Pinned / target reference version:** ProVerif `2.05` (latest stable release in the `2.0x` series; `2.04`–`2.05` introduced lemmas, axioms, restrictions, induction, natural numbers, and fast subsumption).
- **Upstream repository:** `https://gitlab.inria.fr/bblanche/proverif` (distribution & manual at `https://bblanche.gitlabpages.inria.fr/proverif/`).
- **License:** **GNU General Public License v2.0 or later (`GPL-2.0-or-later`)** (as declared in the official distribution and OPAM package metadata; developed by Bruno Blanchet and Vincent Cheval at Inria). Must be invoked strictly as an external subprocess; never vendor, link, or copy upstream OCaml code into MIT-licensed ProofOven.
- **Primary references verified:**
  - Bruno Blanchet, *An Efficient Cryptographic Protocol Verifier Based on Prolog Rules*, IEEE CSFW 2001.
  - Martín Abadi, Cédric Fournet, *Mobile Values, New Names, and Secure Communication*, POPL 2001 (Applied $\pi$-calculus foundations).
  - Bruno Blanchet, Martín Abadi, Cédric Fournet, *Automated Verification of Selected Equivalences for Security Protocols*, Journal of Logic and Algebraic Programming (JLAP) 2008.
  - Bruno Blanchet, *Modeling and Verifying Security Protocols with the Applied Pi Calculus and ProVerif*, Foundations and Trends in Privacy and Security, 2016.
  - Bruno Blanchet, Vincent Cheval, Véronique Cortier, *ProVerif with Lemmas, Induction, Fast Subsumption, and Much More*, IEEE S&P 2022.
  - Ralf Küsters, Tomasz Truderung, *Reducing Protocol Analysis with XOR to the XOR-Free Case in the Horn Theory Based Approach*, ACM CCS 2008; *Using ProVerif to Analyze Protocols with Diffie-Hellman Exponentiation*, IEEE CSF 2009.
  - Vincent Cheval, Charlie Jacomme, Steve Kremer, Robert Künnemann, *SAPIC+: Protocol Verifiers of the World, Unite!*, USENIX Security 2022.
  - Nadim Kobeissi, *Stop Calling Them Provers: The Case for Calling ProVerif and Tamarin Symbolic Protocol Analyzers*, IACR ePrint 2026/2683.

---

## 1. Semantics

ProVerif models cryptographic protocols in a typed dialect of the **applied $\pi$-calculus** (`pitype`, `.pv` files; legacy untyped `.pi` and raw Horn clauses `horn`/`horntype` are also supported via `-in`):

- **Messages & cryptographic primitives:** Sorted terms built from infinite sets of names (channels, fresh nonces `new n: bitstring`), variables, **constructors** (`fun f(t1,...,tn): t`), **destructors** defined by rewrite rules (`reduc forall x...; g(M) = N [otherwise ...]`), and **equational theories** (`equation forall x...; M = N`). Terms are evaluated modulo the equational theory $E$ and destructor rewrite rules.
- **Protocol (Process):** A concurrent process $P$ built from:
  - `0` (nil), `P | Q` (parallel composition), `!P` (unbounded replication / unbounded sessions),
  - `new a: T; P` (fresh name generation),
  - `in(c, x: T); P` and `out(c, M); P` (message input/output on public or private channels),
  - `if M = N then P else Q` and `let x = D in P else Q` (conditionals & destructor evaluation),
  - `event e(M1, ..., Mn); P` (security instrumentation events),
  - `insert tbl(M1, ..., Mn); P` and `get tbl(x1, ..., xn) suchthat cond in P else Q` (monotonic key-value tables),
  - `phase n; P` (monotonic execution phases, e.g., modeling post-session compromise / forward secrecy),
  - `choice[M, N]` (biprocesses for observational / diff-equivalence).
- **State:** Operational semantics is a labeled transition system over process configurations (active processes, active substitution frame $\sigma$, generated names, monotonic tables, phase counter). Crucially, tables are **monotonic** (entries can be inserted and read, not deleted); mutable cells can be encoded over private channels, but Horn-clause abstraction normally loses non-monotonicity unless aided by `preciseActions`, lemmas, and induction (S&P 2022).
- **Adversary (Dolev–Yao):** Any applied $\pi$-calculus evaluation context $C[\_]$ sharing the public channels (`free c: channel`) and free public names, without access to private names/channels (`[private]`). The adversary intercepts, drops, reorders, replays, constructs, and applies all non-private constructors/destructors arbitrarily.
- **Trace:** A sequence of internal reductions and visible I/O + `event(...)` transitions of $C[P]$ (modulo structural congruence and $E$).
- **Properties:**
  - **Reachability secrecy:** `query attacker(M)` — does there exist a trace in which the adversary derives $M$? (Reported negated as `not attacker(M)`.)
  - **Correspondence assertions (authentication):** `query x: T; event(e1(x)) ==> event(e2(x))` (non-injective) and `inj-event(e1(x)) ==> inj-event(e2(x))` (injective agreement), plus nested correspondences, temporal ordering (`@i`), and disjunctions.
  - **Observational / diff-equivalence:** `choice[M1, M2]` biprocess equivalence (`equivalence P Q` or biprocess `process ... choice[...] ...`).
  - **Strong secrecy / non-interference:** `noninterf x` (indistinguishability across secret values).
  - **Weak secrets (offline guessing resistance):** `weaksecret s` (reduced internally to a biprocess equivalence checking whether a correct guess is distinguishable from a fresh random value).
  - **Auxiliary declarations (since 2.02–2.05):** `lemma` (proved by ProVerif, then reused), `axiom` (assumed without proof on all traces), `restriction` (filters considered traces).

---

## 2. Logic and Verification Algorithm

- **Blanchet's Horn-clause abstraction:** ProVerif translates the applied $\pi$-calculus process $P$ into a finite set of **Horn clauses** over predicates such as `attacker(M)`, `mess(c, M)`, `event(e)`, `table(tbl(...))` (and `attacker'(M1, M2)`, `bad` for biprocess equivalence):
  - **Key over-approximation:** Fresh names `new a` are replaced by Skolem functions `a[x1, ..., xn]` parameterized by the session inputs/variables in scope (ignoring exact replication multiplicity); clauses can be applied **arbitrarily many times** (monotonicity assumption: linear state transitions and one-time state consumption are collapsed!).
  - Because the Horn-clause set over-approximates the reachable traces of $P$, **non-derivability of a bad fact in the Horn clauses soundly proves the property holds on $P$**.
- **Ordered resolution with free selection & subsumption:** ProVerif saturates the Horn clauses using ordered resolution with a custom selection function (avoiding resolving on `attacker(x)` variables) and **fast subsumption** (S&P 2022) to eliminate redundant clauses. Because Horn-clause derivability is undecidable in general, saturation may fail to terminate.
- **Derivation check & attack trace reconstruction:**
  - If saturation derives a clause contradicting the query (e.g., `attacker(s)` or `bad`), ProVerif attempts to **reconstruct a concrete execution trace** in the applied $\pi$-calculus corresponding to the Horn-clause derivation.
  - If reconstruction succeeds → **`is false`** (a genuine symbolic attack in the applied $\pi$ model, barring bugs).
  - If reconstruction fails (due to the Horn-clause over-approximation) → **`cannot be proved`** (a **false attack** / inconclusive result!).
- **Lemmas, induction, and `preciseActions` (Blanchet–Cheval–Cortier, IEEE S&P 2022):**
  - User-supplied `lemma`s are proved (optionally by induction over trace length) and then applied during Horn-clause saturation to prune impossible derivations (eliminating many state-related false attacks).
  - `set preciseActions = true` injects internal `Precise` events on inputs/tables so ProVerif can unify terms received at the same occurrence, recovering precision on stateful protocols (e.g., cells over private channels).

---

## 3. Trusted Base and Soundness

- **What is in ProVerif's TCB:**
  1. **OCaml implementation of ProVerif** (lexer/parser, typechecker, equational-theory completion/subterm processor, applied-$\pi$ to Horn-clause compiler, ordered resolution engine, subsumption checker, lemma/induction application engine, and concrete trace reconstructor).
  2. **User-supplied `axiom` and `restriction` declarations:** `axiom`s are assumed **without proof**; an unsound `axiom` or vacuous `restriction` silently breaks soundness.
  3. **User-defined `equation` / `reduc` encodings:** Hand-crafted incomplete encodings of algebraic primitives (e.g., naive DH without full group laws) create model gaps.
  4. **ProofOven's `.oven` → `.pv` translator** (when ProofOven invokes ProVerif as a reference engine).
- **Soundness argument (and lack of independent proof checking):**
  - Blanchet's abstraction, resolution, equivalence (`diff`), and S&P 2022 lemmas/axioms/induction have rigorous **pen-and-paper soundness proofs** (CSFW 2001, JLAP 2008, FnT 2016, S&P 2022).
  - **Not machine-checked:** ProVerif emits no externally checkable proof certificate (also noted by Kobeissi, ePrint 2026/2683). Its attack traces, however, *are* concrete applied-$\pi$ executions reconstructed by a separate trace-simulation pass—and ProofOven will independently replay them in its own semantics (§1.1).
  - **Crucial asymmetry for equivalence:** For `choice[...]` / observational equivalence, `noninterf`, and `weaksecret`, ProVerif proves **diff-equivalence** (strictly stronger than observational equivalence). Thus `is true` is sound for observational equivalence, while a failed equivalence proof reports `cannot be proved` (or a divergence trace that is *not* guaranteed to be an observational attack).

---

## 4. Expressibility and Limits

| Capability | ProVerif (`2.05`) Support | Limits / Caveats |
|---|---|---|
| **Equational theories** | Convergent rewrite systems (especially subterm-convergent) via `reduc` and `equation`; finite-variant-like completion for simple equations (e.g., basic DH commutativity `exp(exp(g, x), y) = exp(exp(g, y), x)` without inverses or multiplication). | **No native AC theories:** Cannot natively handle **XOR** (AC + cancellation) or **full abelian-group DH** (exponent multiplication + inverses) or bilinear pairings with full AC. Attempting naive AC equations causes non-termination or missed attacks; external Küsters–Truderung reductions cause exponential blow-up (XOR) or restrict to exponent-ground fragments (DH). |
| **Mutable state & loops** | Unbounded replication (`!P`), monotonic `table`s, `phase`s, natural numbers (`nat`, since 2.02), and private-channel cells. | Horn clauses are fundamentally **monotonic**. Non-monotonic mutable state (counters, revocable keys, state machines, ratchets) historically caused pervasive **false attacks** (`cannot be proved`). ProVerif `2.05` mitigates this with `preciseActions`, `lemma`s, `axiom`s, and induction, but Tamarin remains far stronger for non-monotonic stateful protocols and loops. |
| **Trace vs. observational equivalence** | Strong support for reachability secrecy, (injective) correspondence assertions, temporal queries, `choice[M,N]` biprocess equivalence, `noninterf`, and `weaksecret`. | Equivalence mode proves **diff-equivalence** (requires identical control-flow structure on both sides) and **cannot conclusively falsify** observational equivalence (outputs `cannot be proved` on failure). |
| **Probabilities & computational bounds** | **None.** Purely symbolic Dolev–Yao model (for computational proofs in an applied-$\pi$-like calculus, Bruno Blanchet created **CryptoVerif** separately). | Cannot prove IND-CPA/PRF reductions, concrete bounds, or birthday bounds. |
| **Quantum / post-quantum** | **No native quantum model.** Post-quantum primitives can only be abstracted symbolically as black-box constructors/destructors. | Model gap for QROM or quantum protocols; must map to `MODEL-GAP` in ProofOven. |

---

## 5. Exact Verbatim Status Strings & Exit / Reporting Semantics

From the ProVerif `2.05` manual and standard CLI output (`proverif <file>.pv`), ProVerif prints per-query `RESULT` lines during execution followed by a consolidated `Verification summary:` block at the end.

### 5.1 Per-Query `RESULT` Lines & `Verification summary:` Block

```text
--------------------------------------------------------------
Verification summary:

Query <formula> is true.

Query <formula> is false.

Query <formula> cannot be proved.

Observational equivalence is true.

Observational equivalence cannot be proved.

Non-interference <var> is true.

Non-interference <var> cannot be proved.

Weak secret <var> is true.

Weak secret <var> cannot be proved.
--------------------------------------------------------------
```
*(Note: In ProVerif `2.05`, individual lines printed before the summary are prefixed with `RESULT `, e.g. `RESULT not attacker(s[]) is true.`, `RESULT not attacker(s[]) is false.`, `RESULT not attacker(s[]) cannot be proved.`, `RESULT inj-event(end(x)) ==> inj-event(begin(x)) is true.`, `RESULT Observational equivalence is true.`, `RESULT Observational equivalence cannot be proved.`, `RESULT Non-interference s is true.`, `RESULT Weak secret s is true.`. Exact wording of auxiliary `Lemma` / `Axiom` / `Restriction` summary lines and any `is true (bad not derived)` or `is false (true if ...)` suffix variants in `2.05` should be verified against captured real `proverif 2.05` outputs in Phase C unit tests — marked `UNVERIFIED` until locally captured.)*

| Verbatim Status Suffix | Query Class | Meaning | ProofOven §1.1 Mapping |
|---|---|---|---|
| `is true.` | `Query` / `Lemma` / `Observational equivalence` / `Non-interference` / `Weak secret` | Soundly proved for unbounded sessions (modulo model, equations, and any `axiom`/`restriction`). | `PROVED` (only if zero `axiom`s or all axioms accounted for, zero fatal warnings, and reachability sanity checks pass) |
| `is false.` | Trace `Query` (secrecy, correspondence) | Concrete attack trace reconstructed in the applied $\pi$-calculus. | Candidate `BURNT` → **must pass ProofOven native replay**; if replay fails → `REPLAY-FAILED` |
| `cannot be proved.` | Any (`Query`, `Lemma`, `Observational equivalence`, `Non-interference`, `Weak secret`) | Inconclusive: Horn-clause derivation failed trace reconstruction (false attack), precision limit hit, or equivalence divergence. | `UNKNOWN(NO-PROOF)` (NEVER `PROVED`, NEVER `BURNT`!) |
| *(process timeout / killed)* | Any | Horn-clause saturation or trace reconstruction did not terminate within wall-clock/memory limit. | `UNKNOWN(INCONCLUSIVE(timeout | budget))` |

### 5.2 Warnings, Errors & Exit Codes

- **Syntax / typing / semantic errors:** ProVerif prints `Syntax error` or `Error: ...` (with file, line, column) and exits with a **non-zero exit code** (commonly exit code `2` on syntax/CLI/runtime errors; exact code distinctions across error classes marked `UNVERIFIED` until locally captured). ProofOven mapping: `MODEL-ILLFORMED` (or internal translator error).
- **Warnings:** ProVerif emits `Warning: ...` (e.g., for non-terminating rewrite rules/equations, unused identifiers, or unsupported option interactions). Any warning impacting soundness or equational convergence must be checked and fail closed to `MODEL-ILLFORMED` unless explicitly allowlisted.
- **Exit code `0` pitfall (CRITICAL):** ProVerif returns **exit code `0` whenever execution finishes cleanly — including when queries are `is false.` or `cannot be proved.`**! ProofOven's adapter MUST NEVER treat exit code `0` as success; it must parse the `Verification summary:` (and `RESULT` lines), verify that every expected obligation appears with an exact recognized status, and fail closed to `UNKNOWN` if any obligation is missing or unrecognized.

---

## 6. Known Soundness & Diagnostic Bugs and Required ProofOven Adapter Guards

| # | Bug / Pitfall & Reference | Root Cause & Impact | Required ProofOven Adapter Guard |
|---|---|---|---|
| **P1** | **Over-approximation false attacks & `cannot be proved`** (Blanchet FnT 2016; ProVerif manual) | Horn-clause abstraction collapses linear/mutable state and session counts; ProVerif produces a derivation that fails trace reconstruction and prints `cannot be proved.` (or prints a derivation trace before `cannot be proved.`). Naive wrappers that grep for `attack` or `trace` falsely mark these as `BURNT`! | Map `cannot be proved.` **strictly** to `UNKNOWN(NO-PROOF)`. Never parse derivation traces of `cannot be proved.` queries as attacks. Only treat `RESULT ... is false.` with a reconstructed concrete trace as a candidate `BURNT` (still gated by native replay). |
| **P2** | **Observational equivalence (`diff`) false attacks / cannot falsify** (Blanchet–Abadi–Fournet JLAP 2008; ProVerif manual) | ProVerif verifies diff-equivalence (requires matched branching). On failure it prints `Observational equivalence cannot be proved.` (possibly with a divergence trace), which does **not** prove observational inequivalence. | Never map an equivalence failure in ProVerif to `BURNT` unless ProofOven independently replays a genuine distinguishing attack experiment. Always check **equivalence symmetry** (O12: swap `choice[L, R]` to `choice[R, L]`). |
| **P3** | **Subsumption bug on ground public terms** (Fixed in ProVerif `2.04`, official changelog) | Prior to `2.04`, a bug in clause subsumption incorrectly removed `attacker(...)` facts containing ground public terms, risking unsound pruning of derivations. | **Pin minimum version `ProVerif >= 2.05`** in ProofOven's engine registry; reject older versions with `ENGINE-UNAVAILABLE` / version-mismatch diagnostic. |
| **P4** | **Unsound `axiom`s and vacuous `restriction`s / unreachable events** (Blanchet–Cheval–Cortier S&P 2022; ProVerif manual) | `axiom`s are trusted without proof; contradictory `restriction`s or dead process branches make correspondence queries `event(A) ==> event(B)` and `not attacker(s)` vacuously `is true.`. | ProofOven's translator MUST **never emit unverified `axiom`s** into `.pv` models. For every translated protocol and every query event `e`, auto-emit a reachability sanity query `query event(e)` (which MUST return `is false.` — meaning `not event(e)` is falsified and `e` is actually reachable!). If `event(e)` is unreachable (`is true.` for `not event(e)`), flag `MODEL-ILLFORMED`. |
| **P5** | **Incomplete / unsound equational theory encodings (DH, XOR, pairings)** (Küsters–Truderung CCS 2008 / CSF 2009; ProVerif manual) | Standard ProVerif lacks native AC theories. Encoding DH merely as `exp(exp(g, x), y) = exp(exp(g, y), x)` omits inverses, identity, and group structure — silently missing algebraic attacks (false `PROVED` relative to a full DH group!). Encoding XOR naively causes non-termination or missed cancellations. | **Fragment gating in engine registry:** Do NOT route protocols using `XOR`, `bilinear-pairing`, or DH with inverses/exponent-algebra to ProVerif (route to Tamarin primary; emit `UNSUPPORTED` for ProVerif on those theories). Only route pure subterm-convergent (and explicitly scoped basic-DH-without-inverses, if explicitly declared in the model) protocols to ProVerif. |
| **P6** | **Type-flaw masking (`set ignoreTypes = false` vs `true`)** (ProVerif manual) | Typed applied $\pi$-calculus (`pitype`) defaults to enforcing types (`ignoreTypes = false`), which can mask **type-flaw attacks** where an untyped network attacker confuses bitstring encodings (e.g., substituting a nonce for a ciphertext or identity). | Document the typing assumption explicitly in the model statement `M`, or run with `set ignoreTypes = true` when checking type-flaw resilience (matching Tamarin's untyped `msg` sort) so differential runs between Tamarin and ProVerif compare apples to apples! |
| **P7** | **Non-termination / unbounded memory consumption** (Undecidability of Horn-clause saturation) | Certain equational theories, recursive processes, or `lemma` configurations (`fullSat`, `instantiateSat`) cause infinite saturation or stack overflow (`2.04` fixed unification stack overflows, but divergence remains inherent). | Run ProVerif inside a bounded subprocess with explicit wall-clock timeout and memory limit; map timeout/OOM to `UNKNOWN(INCONCLUSIVE(timeout | budget))`. |
| **P8** | **No independent proof certificate** (Kobeissi ePrint 2026/2683) | ProVerif's `is true.` is backed by its OCaml resolution engine, not an external proof kernel. | Cross-check on the shared fragment against Tamarin (O4) and run O12 self-consistency checks (reachability sanity, `ignoreTypes` alignment, `choice` symmetry, configuration invariance across `preciseActions` / subsumption flags). |

---

## 7. Standard Benchmarks & Upstream Regression Suites

ProVerif's upstream repository (`https://gitlab.inria.fr/bblanche/proverif`, **GPL-2.0-or-later**) ships a large `examples/` suite structured by input format:

- **`examples/pitype/`** (recommended modern typed `.pv` models — hundreds of files):
  - Classic authentication & key-exchange protocols (Needham–Schroeder PK & Lowe fix, Otway–Rees, Yahalom, Woo–Lam, Skeme, Denning–Sacco).
  - Secrecy, injective/non-injective correspondence, and phase-based forward secrecy tests.
  - Observational equivalence (`choice`), `noninterf`, and `weaksecret` (e.g., EKE, password-based protocols, private authentication, Helios/voting).
  - Stateful / lemma / induction examples (S&P 2022 benchmarks: YubiKey, TPM, Signal/Noise submodels, TLS 1.3 submodels, certified email).
- **`examples/pi/`**: Legacy untyped `.pi` models (deprecated).
- **`examples/horn/`** & **`examples/horntype/`**: Direct Horn-clause resolution tests.
- Additionally, **SAPIC+** (`tamarin-prover` `examples/sapic/`, GPL-3.0) provides dual-target models specifically designed to compile to both Tamarin and ProVerif for cross-tool comparison.

### Licensing & Reuse Policy for ProofOven
- **License constraint:** ProVerif and its `examples/` are **GPL-2.0-or-later**. **Do NOT copy or vendor upstream `.pv` files into MIT-licensed ProofOven.**
- **Permitted reuse for O4 / O12:**
  1. Model classic protocols from published specifications in clean-room `.oven` files inside ProofOven's corpus, lower them to both `.pv` and `.spthy`, and verify zero unresolved disagreements between ProVerif `2.05` and Tamarin `1.12.0`.
  2. In dev/CI scripts only (unbundled), fetch pinned ProVerif `2.05` examples into a scratch directory to test ProofOven's output-status parser and O12 sanity harness on real upstream models.

---

## 8. Adoption and Translation Recommendations for ProofOven

Per Spec 17 §5.4:
1. **Role in ProofOven:** Make **ProVerif (`2.05`, pinned)** the **secondary REFERENCE engine** for symbolic protocol verification on the shared fragment (subterm-convergent equational theories, secrecy, injective/non-injective correspondence, and observational equivalence via `choice`), running alongside Tamarin for cross-engine differential verification (O4 / O12). Invoke strictly as an external subprocess.
2. **Translator architecture (`.oven` `TypedIr` → `.pv`):**
   - Emit typed applied $\pi$-calculus (`pitype`) with explicit `set ignoreTypes = true` when cross-checking against Tamarin's untyped `msg` model (or document typed-channel assumptions explicitly in `M` when `ignoreTypes = false`).
   - Emit deterministic process structure without unverified `axiom`s.
   - Auto-generate reachability sanity queries (`query event(e)`) for every protocol completion and every correspondence antecedent event to catch vacuity.
   - Keep the generated `.pv` file and its SHA-256 digest with the verdict record (§1.1).
   - Gate out unsupported equational theories (`XOR`, full abelian-group `DH` with inverses, `bilinear-pairing`) cleanly as `UNSUPPORTED(equational_theory, loc)` rather than emitting unsound approximations.
3. **Cross-engine combination & disagreement handling:**
   - When both Tamarin and ProVerif return definite verdicts on the same `.oven` protocol, they MUST agree. Any `PROVED` vs `BURNT` conflict emits `ENGINE-DISAGREEMENT` and writes a bug bundle (model, `.spthy`, `.pv`, outputs, tool versions).
   - When ProVerif returns `cannot be proved.` (e.g., on non-monotonic state) while Tamarin returns `verified` (with clean sanity checks), Tamarin's definite verdict is authoritative on Tamarin's fragment while ProVerif's `cannot be proved.` is logged transparently as an expected abstraction limitation (not a conflict).
4. **Native engine coexistence:** Keep ProofOven's clean-room Rust Horn-clause engine (`compiler/crates/proofoven-cryptanalysis/src/symbolic_msr.rs`, Engine A) strictly `EXPERIMENTAL` / `SHADOW` until it achieves zero definite-wrong answers against ProVerif `2.05` and Tamarin `1.12.0` over the full corpus.
5. **Status parser & O12 harness:** Unit-test the `Verification summary:` / `RESULT` parser against captured real `proverif 2.05` outputs for every status string in §5, explicitly testing that `cannot be proved.` never maps to `PROVED` or `BURNT`, and that exit code `0` is never trusted without parsing every obligation line.
