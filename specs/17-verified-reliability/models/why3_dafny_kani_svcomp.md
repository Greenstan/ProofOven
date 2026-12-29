# Reference-Tool Study: Verifier Standards — Why3, Dafny, Kani, SV-COMP, and SMT-LIB2

**Scope:** Phase A2 reference-tool study for ProofOven Spec 17 (`specs/17-verified-reliability/orchestrator_prompt.md`, §1.1, §4 A2, §7 O12).
This note studies verifier verdict vocabularies, per-obligation reporting, resource-limit handling, witness validation, SV-COMP scoring, SMT-LIB2 solver interfaces (Z3, cvc5, Alt-Ergo), and known soundness pitfalls, yielding exact verbatim status tables and adapter recommendations for ProofOven.

---

## 1. Why3

### 1.1 Overview, Semantics, and License

- **Role:** Deductive verification platform and universal front-end/orchestrator for external automated (Alt-Ergo, Z3, cvc5, Vampire, E) and interactive (Coq/Rocq, Isabelle/HOL, PVS) provers. Used as the verification backbone for EasyCrypt's SMT discharge, Frama-C/WP, SPARK/GNATprove, and Creusot.
- **Semantics:** Programs in **WhyML** (ML-like language with ghost code, contracts, regions/aliasing, exceptions) are lowered by a Weakest-Precondition (WP) verification-condition generator into first-order polymorphic logic tasks (`Task`), transformed via explicit task transformations (splitting conjunctions, inlining, eliminating algebraic types), and formatted via per-prover **drivers** (`.drv`).
- **License:** **GNU LGPL-2.1** (with select OCaml-derived files under LGPL-2.0 and separate icon licenses). Compatible with MIT ProofOven if invoked externally as a separate process; never vendor/statically link without review.

### 1.2 Exact Verbatim Status Vocabulary

In Why3's OCaml module `Call_provers`, every prover invocation produces an exact `prover_answer` algebraic datatype value:

```ocaml
type prover_answer =
  | Valid
  | Invalid
  | Timeout
  | OutOfMemory
  | StepLimitExceeded
  | Unknown of string
  | Failure of string
  | HighFailure of string
```

- **`Valid`**: The prover discharged the verification condition (VC).
- **`Invalid`**: The prover refuted the VC (counterexample/falsification found).
- **`Timeout`**: Wall-clock / CPU time limit reached.
- **`OutOfMemory`**: Memory limit exceeded.
- **`StepLimitExceeded`**: Deterministic internal solver step/resource budget exceeded.
- **`Unknown of string`**: Prover terminated normally without proving or refuting, with diagnostic reason string (e.g., `(unknown)` / `:reason-unknown`).
- **`Failure of string`**: Prover reported an internal error, crash, or input parse error.
- **`HighFailure of string`**: Infrastructure/driver failure — Why3 could not launch the prover, OR **none of the driver's output regular expressions matched the prover's stdout/stderr**. *(Critical fail-closed design pattern: unrecognized output is NEVER silently treated as valid or ignored!)*

In Why3's persistent XML proof sessions (`why3session.xml`), per-goal session statuses additionally distinguish **`Obsolete`** (proof predates a source/VC change) and **`Detached`** (goal no longer matches any current VC).

### 1.3 Per-Obligation Reporting and Soundness Pitfalls

- **Per-obligation granularity:** Why3 splits each function's WP into individual named proof obligations (precondition, postcondition, loop invariant init/preservation, variant decrease, bounds check) and records the exact prover name, version, time, steps, and `prover_answer` for each obligation.
- **Known soundness pitfalls:**
  1. **Inconsistent user axioms / `val` specs:** Declaring `axiom` or an unimplemented `val` with contradictory postconditions makes all downstream VCs vacuously `Valid`.
  2. **Driver regex bugs:** A malformed `.drv` regex matching a substring of an error message or comment as `Valid` causes a false positive (mitigated by strict anchored regexes + `HighFailure` fallback).
  3. **Unchecked SMT outputs:** Why3 trusts external SMT solvers unless proof obligations are replayed inside an interactive prover (Coq/Isabelle).

---

## 2. Dafny (and Boogie IVL)

### 2.1 Overview, Semantics, and License

- **Role:** Verification-aware programming language (developed by Microsoft Research / Amazon AWS) compiling code + Hoare-style contracts (`requires`, `ensures`, `invariant`, `decreases`, ghost code) to the **Boogie** Intermediate Verification Language (IVL), which generates SMT-LIB2 VCs discharged by Z3.
- **License:** **MIT License** (`https://github.com/dafny-lang/dafny`).

### 2.2 Exact Verbatim Status Vocabulary

At the Boogie / Dafny verification-result layer, each verification unit (method, lemma, or isolated assertion batch) resolves to one of the exact outcome states:

- **`Verified`** — all assertions in the unit proved (`unsat` of negated VC).
- **`Errors`** — at least one assertion failed (SMT solver returned `sat` with candidate counterexample, highlighted at source line).
- **`Inconclusive`** — solver stopped without exhausting time/memory/resources and without proving or refuting (e.g., incomplete quantifier instantiation or nonlinear arithmetic).
- **`TimedOut`** — wall-clock limit (`--verification-time-limit` / `{:timeLimit}`) exceeded.
- **`OutOfResource`** — deterministic Z3 **Resource Unit (`rlimit`)** budget exceeded (`{:rlimit}`).
- **`OutOfMemory`** — memory limit exceeded.
- **`SolverException`** — solver crash, protocol error, or unexpected exception.

CLI summary line format (verbatim prefix):
```text
Dafny program verifier finished with <N> verified, <M> error(s)[, <T> time out][, <I> inconclusive][, <R> out of resource]
```
*(Exact formatting of optional pluralization/clauses varies slightly across Dafny 3.x/4.x versions; adapters must pin a version and test against captured outputs.)*

### 2.3 Per-Obligation Reporting, Reproducibility, and Soundness Pitfalls

- **Assertion isolation:** `--isolate-assertions` (or `{:isolate_assertions}`) splits a method into one VC per assertion so a single timeout/error does not mask other obligations in the same method.
- **Deterministic resource budgets (`rlimit`):** Dafny strongly prefers Z3's deterministic Resource Units (`rlimit`) over wall-clock timeouts so verification outcomes are reproducible across fast/slow CI runners — a major best practice for ProofOven.
- **Known soundness pitfalls:**
  1. **Vacuous preconditions / `assume false`:** A method with `requires false` or an unguarded `assume` verifies every postcondition vacuously. (Dafny added `--warn-contradictory-assumptions` / `--warn-shadowing` and `expect`/audit features such as `dafny audit` to surface `{:axiom}`, `assume`, `{:verify false}`, and unimplemented `extern` bodies.)
  2. **Verification skipping:** Attributes like `{:verify false}` or empty-body `lemma {:axiom}` silently introduce unverified assumptions unless flagged by an explicit audit pass.
  3. **Inconsistent recursive function axioms / fuel:** Unsound termination bypasses or malformed `{:axiom}` declarations pollute the SMT context.

---

## 3. Kani (Rust Model Checker / CBMC)

### 3.1 Overview, Semantics, and License

- **Role:** Bit-precise bounded model checker for Rust (developed by Amazon). Compiles `rustc` MIR into GotoC IR and invokes **CBMC** (C Bounded Model Checker) to encode bounded executions into SAT/SMT formulas.
- **Licenses:**
  - **Kani** (`model-checking/kani`): dual-licensed **MIT OR Apache-2.0**.
  - **CBMC** (`diffblue/cbmc`): **4-Clause BSD License** (original BSD with advertising clause!). **License caution:** Never bundle or statically link CBMC into an MIT distribution without checking 4-clause BSD obligations; invoke externally only.

### 3.2 Exact Verbatim Status Vocabulary

Kani emits structured per-property (`Check`) results followed by an overall harness summary:

**Overall Harness Verdicts (verbatim):**
- `VERIFICATION:- SUCCESSFUL` — all checks passed (and no failure/undetermined check occurred).
- `VERIFICATION:- FAILED` — at least one check failed, was undetermined, or failed unwinding assertions.

**Individual Property / Check Statuses (verbatim):**
- `Status: SUCCESS` — safety/assertion property holds on all explored paths within bounds.
- `Status: FAILURE` — concrete counterexample trace found violating the property.
- `Status: UNDETERMINED` — Kani/CBMC could not decide the property (e.g., unsupported Rust construct like inline assembly, solver limit).
- `Status: UNREACHABLE` — no valid execution path reaches the assertion (**vacuously true**; flagged distinctly from `SUCCESS`!).
- `Status: SATISFIED` — for `kani::cover!(cond)` reachability checks: at least one valid execution path satisfies `cond`.
- `Status: UNSATISFIABLE` — for `kani::cover!(cond)`: no valid execution path satisfies `cond` (signals vacuity / over-constrained `kani::assume`).
- `COVERED` — code-coverage / reachability marker indicating a branch/location was exercised.

### 3.3 Vacuity Detection, Concrete Playback, and Soundness Pitfalls

- **First-class vacuity detection:** Kani's distinction between `SUCCESS` vs. `UNREACHABLE` and its `kani::cover!` (`SATISFIED` / `UNSATISFIABLE`) mechanism directly catches over-constrained `kani::assume(...)` assumptions that would otherwise silently turn broken code into `SUCCESS`.
- **Concrete Playback (`--concrete-playback`):** When a check reports `FAILURE`, Kani extracts concrete input bytes from the SAT/SMT model and synthesizes an executable Rust unit test that replays the bug under standard `rustc` execution — directly validating the counterexample independently of CBMC's semantics.
- **Known soundness pitfalls:**
  1. **Bounded unwinding:** Loop bounds (`#[kani::unwind(k)]`) only verify up to $k$ iterations; Kani mitigates this by inserting **unwinding assertions** (which fail if a loop could iterate $> k$ times) unless explicitly disabled (`--no-unwinding-checks`).
  2. **Over-constrained `kani::assume`:** Silently eliminates valid execution traces.
  3. **Unsound stubs (`#[kani::stub]`):** Replacing a function with a simplified stub places the stub's fidelity into the TCB.

---

## 4. SV-COMP & BenchExec

### 4.1 Overview and License

- **Role:** The International Competition on Software Verification (**SV-COMP**), executed using the **BenchExec** benchmarking container harness (developed by SoSy-Lab, LMU Munich). Sets the gold standard in formal verification for standardized verdicts, independent witness validation, and soundness-weighted scoring.
- **License:** BenchExec and SV-Benchmarks are predominantly **Apache-2.0** (individual benchmark files carry varied open-source licenses).

### 4.2 Exact Verbatim Verdict Vocabulary (SV-COMP / BenchExec)

**Verifier Verdicts:**
- `true` — specification holds for all executions.
- `false(<property>)` — specification violated for `<property>`, e.g.:
  - `false(unreach-call)` (designated error function `reach_error()` reachable)
  - `false(no-overflow)` (signed integer overflow detected)
  - `false(valid-deref)` / `false(valid-free)` / `false(valid-memtrack)` (memory safety)
  - `false(termination)` (non-terminating execution found)
- `unknown` — tool cannot decide.

**BenchExec Resource / Failure Statuses (verbatim):**
- `TIMEOUT` — CPU or wall-clock limit exceeded (e.g., 900s in SV-COMP).
- `OUT OF MEMORY` — RAM cgroup limit exceeded (e.g., 15,000 MB in SV-COMP).
- `ERROR (...)` / `EXCEPTION` — tool crashed or returned invalid output.

### 4.3 SV-COMP Scoring Scheme

SV-COMP's asymmetric scoring explicitly penalizes unsoundness far more heavily than abstaining:

| Verifier Answer | Ground Truth | Witness Validation | Score | ProofOven §1.1 Analog |
| --- | --- | --- | ---: | --- |
| `true` | Property holds | **Confirmed** | **+2** | Correct `PROVED` (+2) |
| `false(<prop>)` | Property violated | **Confirmed** | **+1** | Correct `BURNT` with replayed witness (+1) |
| `true` / `false` | Matches ground truth | **Unconfirmed** | **0** *(modern strict rule; legacy 1 pt for unconfirmed true in some years)* | `REPLAY-FAILED` / `UNKNOWN` (0) |
| `unknown` / `TIMEOUT` / `OUT OF MEMORY` / `ERROR` | Any | N/A | **0** | `UNKNOWN` / `INCONCLUSIVE` (0) |
| `false(<prop>)` | Property holds | Any | **−16** | False `BURNT` (−16) |
| `true` | Property violated | Any | **−32** | False `PROVED` (−32) |

Notice the mathematical design: a single false `PROVED` (−32) wipes out **16** correct proofs (+2 each), and a single false `BURNT` (−16) wipes out **16** correct bug finds (+1 each). Abstaining (`UNKNOWN`, 0) is strictly preferable to guessing.

### 4.4 Witness Validation and Witness 2.0 (YAML 1.2)

To eliminate self-certifying claims, SV-COMP requires every `true` or `false` verdict to emit a machine-checkable witness validated by **independent witness validators** (different tools from the verifier that produced it).

**Witness 2.0** (`format_version: "2.0"`, YAML 1.2 — replacing legacy GraphML) separates witnesses by `entry_type`:
1. **Correctness Witness (`entry_type: "invariant_set"`):** Supplies location/loop invariants (`location_invariant`, `loop_invariant`) and metadata (producer, input file hash, specification) allowing an independent validator to re-prove safety without re-discovering invariants.
2. **Violation Witness (`entry_type: "violation_sequence"`):** Supplies a concrete sequence of waypoints (branch choices, variable assumptions, target error location) enabling an independent validator/simulator to replay and confirm the bug.

---

## 5. SMT-LIB 2.6 and Solvers (Z3, cvc5, Alt-Ergo)

### 5.1 Licenses

| Solver | Repository | License | ProofOven Integration Constraint |
| --- | --- | --- | --- |
| **Z3** | `Z3Prover/z3` | **MIT** | Permissive; external process or optional binding. |
| **cvc5** | `cvc5/cvc5` | **3-Clause BSD** | Permissive; external process (supports Alethe/LFSC proof production!). |
| **Alt-Ergo** | `OCamlPro/alt-ergo` | **Apache-2.0** *(note: OCamlPro also offers commercial support/editions; verify exact version license in `plan/toolchain.md`)* | External process (especially via EasyCrypt/Why3). |

### 5.2 Exact Verbatim SMT-LIB 2.6 Status Strings

**`(check-sat)` / `(check-sat-assuming ...)` responses (SMT-LIB 2.6 standard):**
- `sat` — assertions are satisfiable (a model exists; query via `(get-model)`). **Note polarity:** when verifying a VC $\phi$ by asserting $\neg \phi$, `sat` means a **candidate counterexample**, NOT a proof!
- `unsat` — assertions are contradictory (if $\neg \phi$ was asserted under a **consistent** background context, $\phi$ is proved).
- `unknown` — solver did not decide.
- `(error "<msg>")` — syntax, sort, or command error.
- `unsupported` — requested logic, command, or option is unsupported.

**`(get-info :reason-unknown)` responses (SMT-LIB 2.6 standard + Z3/cvc5):**
- Standard response form: `(:reason-unknown <reason>)` where `<reason>` is a symbol or quoted string:
  - `"memout"` (or `memout`) — memory limit exceeded.
  - `"timeout"` (or `timeout`) — time limit exceeded.
  - `"resourceout"` (or `resourceout`) — deterministic resource/step/conflict limit exceeded (e.g., Z3 `rlimit`, cvc5 `--rlimit`).
  - `"incomplete"` (or `incomplete`) — decision procedure is incomplete for the logic/theory (e.g., quantifiers, nonlinear arithmetic).
  - `"interrupted"` — external signal (`SIGINT` / API interrupt).
  - `"canceled"` — canceled (e.g., portfolio/async cancellation or Z3 timeout cancellation).
  - Solver-specific diagnostic strings (e.g., Z3 may emit `"max. memory exceeded"`, `"smt tactic failed to show goal to be sat/unsat (incomplete ...)"`, `"canceled"`).

**Alt-Ergo Native vs. SMT-LIB2 Output:**
- In **SMT-LIB2 mode** (`--input smtlib2` / `.smt2` files): emits standard `sat`, `unsat`, `unknown`.
- In **native mode** (`.ae` / Why3 native syntax, proving validity rather than satisfiability):
  - `Valid` (corresponds to `unsat` of negated goal)
  - `Invalid` (corresponds to `sat` of negated goal)
  - `I don't know` (corresponds to `unknown`)
  - `Timeout` (time limit reached)

### 5.3 Known Soundness Pitfalls and SMT Solver Fuzzing

SMT solvers are complex C++/OCaml codebases (~hundreds of kLoC) and **cannot be assumed bug-free**:

1. **Empirical Soundness Bugs via Fuzzing:**
   - **Yinyang** (Dominik Winterer, Chengyu Zhang, and Zhendong Su, PLDI 2020 *"Validating SMT Solvers via Semantic Fusion"* and OOPSLA 2020 *"On the Unusual Effectiveness of Type-aware Operator Mutations for Testing SMT Solvers"*): uncovered **>1,500 bugs** — including numerous critical soundness bugs (returning `unsat` on satisfiable formulas or `sat` on unsatisfiable formulas) — in Z3 and CVC4/cvc5.
   - **Storm** (Muhammad Numair Mansur, Maria Christakis, Valentin Wüstholz, and Fuyuan Zhang, ESEC/FSE 2020 *"Detecting Critical Bugs in SMT Solvers Using Blackbox Mutational Fuzzing"*): uncovered critical soundness bugs across mature SMT solvers via blackbox mutational fuzzing.
2. **Vacuous `unsat` from Inconsistent Axioms/Context:**
   - If the background theory/axioms $\Gamma$ are themselves contradictory ($\Gamma \models \bot$), then $\Gamma \cup \{\neg \phi\}$ returns `unsat` for **every** $\phi$ — even `false`!
3. **Model Soundness / Unverified `sat`:**
   - In quantified or incomplete theories (e.g., `AUFNIRA`, nonlinear bitvectors/reals), a solver may emit `unknown` or a partial/approximate model; treating raw `sat` as `BURNT` without evaluating the model in ProofOven's ground semantics causes false alarms (`SOUND-FN`, −16).
4. **Non-Determinism & Wall-Clock Flakiness:**
   - Wall-clock timeouts make proofs pass locally and fail in CI; random seeds and hash-table ordering can flip `unknown` ↔ `unsat`.

---

## 6. Exact Recommendations for ProofOven (§1.1, Verdict Lattice, and Solver Adapters)

### 6.1 Verbatim Status Mapping Table (for `models/status_vocabulary.md` & §1.1)

Every external status MUST map through a unit-tested table against captured real outputs of pinned tool versions, failing closed on any unrecognized string (Why3 `HighFailure` pattern):

| Engine / Standard | Verbatim Output String / Status | ProofOven §1.1 Verdict Class | Required Guard / Post-Check |
| --- | --- | --- | --- |
| **SMT-LIB2** (Z3, cvc5, Alt-Ergo SMT2) | `unsat` (on $\Gamma \cup \{\neg \phi\}$) | `PROVED` *(for that VC only, or intermediate lemma)* | Context $\Gamma$ must pass prior `check-sat` $\neq$ `unsat` consistency check; prefer proof certificate (cvc5 Alethe/LFSC → Lean) or dual-solver agreement (Z3 + cvc5) in O12 |
| **SMT-LIB2** | `sat` + `(get-model)` | Candidate counterexample → `BURNT` **iff** replayed, else `REPLAY-FAILED` / `UNKNOWN(NO-PROOF)` | Model MUST be evaluated in ProofOven's independent runtime semantics on fresh inputs; never promote raw `sat` directly to `BURNT` |
| **SMT-LIB2** | `unknown` + `:reason-unknown` = `"timeout"` / `"canceled"` / `"interrupted"` | `INCONCLUSIVE(timeout)` | Record exact `:reason-unknown` string and limit |
| **SMT-LIB2** | `unknown` + `:reason-unknown` = `"resourceout"` / `"memout"` | `INCONCLUSIVE(budget)` | Record exact `rlimit`/memory limit |
| **SMT-LIB2** | `unknown` + `:reason-unknown` = `"incomplete"` / other | `INCONCLUSIVE(analysis incomplete)` | Preserve verbatim `:reason-unknown` |
| **SMT-LIB2** | `(error ...)` / `unsupported` / unparseable / non-zero crash | `MODEL-ILLFORMED` or `UNSUPPORTED` or `INCONCLUSIVE(solver-error)` | **Fail closed** (Why3 `HighFailure` rule); never swallow stderr/exit code |
| **Alt-Ergo (native)** | `Valid` / `Invalid` / `I don't know` / `Timeout` | Same polarity as `unsat` / `sat` / `unknown(incomplete)` / `timeout` above | Prefer SMT-LIB2 mode for uniform parsing |
| **Why3** | `Valid` | `PROVED` *(that VC)* | Reject if session contains `axiom`, `Obsolete`, or `Detached` obligations without `ADMITTED` tag |
| **Why3** | `Invalid` | Candidate counterexample (requires replay) | Same replay guard as SMT `sat` |
| **Why3** | `Timeout` | `INCONCLUSIVE(timeout)` | — |
| **Why3** | `OutOfMemory` / `StepLimitExceeded` | `INCONCLUSIVE(budget)` | — |
| **Why3** | `Unknown(msg)` | `INCONCLUSIVE(analysis incomplete: msg)` | — |
| **Why3** | `Failure(msg)` / `HighFailure(msg)` | `INCONCLUSIVE(engine-error: msg)` | Fail closed; file diagnostic bundle |
| **Dafny / Boogie** | `Verified` | `PROVED` *(if `dafny audit` reports 0 axioms/assumes/skips)* | Else `ADMITTED(listed)` |
| **Dafny / Boogie** | `Errors` | Candidate counterexample / `UNKNOWN(NO-PROOF)` | Distinguish refuted counterexample (replayed → `BURNT`) from unproved VC (`NO-PROOF`) |
| **Dafny / Boogie** | `TimedOut` / `OutOfResource` / `OutOfMemory` | `INCONCLUSIVE(timeout \| budget)` | Prefer deterministic `rlimit` |
| **Dafny / Boogie** | `Inconclusive` / `SolverException` | `INCONCLUSIVE(analysis incomplete \| solver-error)` | Fail closed |
| **Kani** | `Status: SUCCESS` (with `VERIFICATION:- SUCCESSFUL` and cover checks `SATISFIED`) | `PROVED` *(bounded unless unwinding checks pass)* | Reject if any `Status: UNREACHABLE` or `Status: UNSATISFIABLE` on cover checks (`MODEL-ILLFORMED`) |
| **Kani** | `Status: FAILURE` | `BURNT` **iff** concrete playback succeeds | Use Kani concrete-playback pattern |
| **Kani** | `Status: UNDETERMINED` | `INCONCLUSIVE` / `UNSUPPORTED` | Never treat as `SUCCESS` |
| **Kani** | `Status: UNREACHABLE` / `Status: UNSATISFIABLE` | `MODEL-ILLFORMED` (vacuity) | Alert user to vacuous preconditions/assumptions |
| **SV-COMP / BenchExec** | `true` (+ confirmed witness) | `PROVED` (+2) | Unconfirmed witness → `UNKNOWN` (0) |
| **SV-COMP / BenchExec** | `false(<prop>)` (+ confirmed witness) | `BURNT` (+1) | Unconfirmed witness → `REPLAY-FAILED` (0) |
| **SV-COMP / BenchExec** | `unknown` / `TIMEOUT` / `OUT OF MEMORY` / `ERROR` | `INCONCLUSIVE` (0) | Never map to `PROVED` or `BURNT` |

### 6.2 Concrete Architectural Adoptions for ProofOven

1. **Per-Obligation Isolation and Worst-Case Summary (§1.1):**
   - Follow Why3 and Dafny `--isolate-assertions`: emit one structured record per obligation (claim, hop, lemma, protocol property, sanity check) containing `{obligation_id, verdict, reason_class, engine, engine_version, model_or_cert_digest, resource_usage, evidence}`.
   - Compute the overall verdict strictly as the **worst** verdict in the lattice (where any `BURNT` or `ENGINE-DISAGREEMENT` or `MODEL-ILLFORMED` or `UNKNOWN` prevents an overall `PROVED`), and return a non-zero exit code whenever any obligation is not `PROVED` (or does not match the requested check mode).
2. **Deterministic Resource Budgets First, Wall-Clock Second:**
   - Configure Z3 (`rlimit`) and cvc5 (`--rlimit`) with deterministic resource limits alongside a hard wall-clock watchdog so CI corpus scores remain reproducible across machines (Dafny/Why3 practice).
3. **Mandatory Vacuity & Context-Consistency Checks (Kani + O12):**
   - Before checking $\Gamma \cup \{\neg \phi\}$ in SMT, check that $\Gamma$ alone is not `unsat` (prevents silent vacuity from contradictory axioms).
   - For protocol/program models, generate Kani-style reachability/`cover` sanity obligations (`exists-trace`) and map unreachable targets to `MODEL-ILLFORMED` instead of `PROVED`.
4. **Independent Witness Validation & Replay (SV-COMP Witness 2.0 + Kani Concrete Playback):**
   - Treat every solver/prover counterexample (`sat`, `Invalid`, `falsified`) as an **untrusted candidate** until ProofOven's independent replay verifier reproduces the violation on fresh runtime-random inputs (`BURNT`); otherwise emit `REPLAY-FAILED`.
   - For `PROVED` verdicts, persist the exact certificate (Lean V3 proof term) or translated reference-engine model + SHA-256 digest (analogous to SV-COMP Witness 2.0 `invariant_set` metadata).
5. **Defense Against SMT Solver Bugs (Yinyang/Storm Lesson):**
   - Keep ProofOven's core soundness anchored in the **Lean 4 kernel** (no SMT solver in the V3 kernel TCB).
   - Where SMT solvers are used (e.g., side conditions, helper tactics, EasyCrypt/Why3 backends), enable **cross-solver differential checks** (Z3 vs. cvc5) in O12 — any `sat`/`unsat` disagreement triggers `ENGINE-DISAGREEMENT` and dumps a minimal SMT-LIB2 reproducer bundle.
   - Adopt Why3's **`HighFailure` fail-closed rule** in every parser/adapter: any non-zero exit code, truncated output, extra stderr warning, or unmatched stdout line MUST produce an uncertain/error state, never silently succeed.
6. **SV-COMP Asymmetric Scoring in Corpus Reports (§1.1, §7.3):**
   - Report raw counts alongside the SV-COMP-style score (`+2` correct `PROVED`, `+1` correct replayed `BURNT`, `0` `UNKNOWN`, `−16` false `BURNT`, `−32` false `PROVED`) on every wave, with a hard CI gate of **0** false `PROVED` and **0** false `BURNT`.
