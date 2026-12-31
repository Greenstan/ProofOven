# Engine Status Vocabulary & §1.1 Verdict Mapping Table

> **Spec 17 Deliverable:** `models/status_vocabulary.md` (Phase A2; drives §1.1 mapping & Phase C unit tests).
> **Rule:** Every external engine status maps to a ProofOven §1 verdict class through an explicit, fail-closed table. Exit code `0` alone is **never** sufficient for `PROVED`; unrecognized, truncated, or missing obligation outputs MUST fail closed (Why3 `HighFailure` pattern) to `UNKNOWN`.
> **Verification posture:** All strings below are verified against official manuals, founding papers, and upstream source/changelogs in Phase A2 (`models/*.md`). Entries marked `LIVE-CAPTURE-PENDING` must be confirmed against captured stdout/stderr of the pinned binaries installed in Phase C before any adapter ships.

---

## 1. Unified Mapping Overview (§1.1 Contract)

| Engine | Pinned Target Version | Definite `PROVED` Signal (all guards required) | Candidate `BURNT` Signal (native replay required) | Explicit `UNKNOWN` / `ADMITTED` / `MODEL-ILLFORMED` Signals | Exit-Code Pitfall |
|---|---|---|---|---|---|
| **Tamarin** | `1.12.0` (Maude `<= 3.5.1`) | `<lemma> (all-traces): verified (<N> steps)` + 0 warnings + all `exists-trace` sanity lemmas `verified` | `<lemma> (all-traces): falsified - found trace (<N> steps)` → native replay → `BURNT` (else `REPLAY-FAILED`) | `analysis incomplete` → `INCONCLUSIVE`; `WARNING:` / `exists-trace: falsified - no trace found` → `MODEL-ILLFORMED`; timeout/OOM → `INCONCLUSIVE(timeout\|budget)` | Exits `0` on `falsified`, `incomplete`, and warnings (unless `--quit-on-warning`). |
| **ProVerif** | `2.05` (`>= 2.05`) | `Query <f> is true.` / `RESULT <f> is true.` / `Observational equivalence is true.` + 0 `axiom`s + reachability checks `is false.` | `Query <f> is false.` / `RESULT <f> is false.` (concrete trace) → native replay → `BURNT` (else `REPLAY-FAILED`) | `cannot be proved.` → `UNKNOWN(NO-PROOF)`; `Syntax error`/`Error:` → `MODEL-ILLFORMED`; timeout/OOM → `INCONCLUSIVE(timeout\|budget)` | Exits `0` on `is false.` and `cannot be proved.`. |
| **CryptoVerif** | `>= 2.10` | `RESULT Proved ... up to probability <P>` (+ `RESULT time(...)`) + reachability checks pass | *(None — CryptoVerif does not produce attacks)* | `RESULT Could not prove ...` → `UNKNOWN(NO-PROOF)`; `Error:` → `MODEL-ILLFORMED`; timeout → `INCONCLUSIVE(timeout)` | Exits `0` on `Could not prove`. |
| **Lean 4** | `v4.16.0` *(upgrade tracked)* | Exit `0`, `-DwarningAsError=true`, `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}` ∪ catalogued `A`, elaborated statement matches user `.oven` | *(None — kernel only checks proofs)* | `sorryAx` / `declaration uses 'sorry'` / `Lean.ofReduceBool` / `Lean.trustCompiler` / unlisted axiom → `ADMITTED(listed)`; `error:` → `UNKNOWN(NO-PROOF)`; `(deterministic) timeout` → `INCONCLUSIVE(timeout)` | Exits `0` on `sorry`, custom `axiom`, and `native_decide`! |
| **EasyCrypt** | `r2026.05+` *(pinned post-PR #1097)* | Exit `0`, zero errors, AND static AST audit confirms 0 `admit`/`admitted` and only catalogued `axiom`s | *(None — interactive prover)* | Any `admit`/`admitted`/uncatalogued `axiom` → `ADMITTED(listed)`; `cannot prove goal (strict)` / `[error-...]` → `UNKNOWN(NO-PROOF)`; `[critical] anomaly` → `INCONCLUSIVE`; SMT timeout → `INCONCLUSIVE(timeout)` | Exits `0` silently on `admit.`/`admitted.` (no `-no-admit` flag!). |
| **SMT-LIB 2.6** (Z3 / cvc5 / Alt-Ergo SMT2) | Pinned per solver | `unsat` on $\Gamma \cup \{\neg\phi\}$ (that VC only) AND $\Gamma$ consistency check $\neq$ `unsat` | `sat` + `(get-model)` → native replay → `BURNT` (else `REPLAY-FAILED` / `UNKNOWN(NO-PROOF)`) | `unknown` + `:reason-unknown` (`timeout`/`canceled`/`interrupted`/`resourceout`/`memout`/`incomplete`) → `INCONCLUSIVE(<reason>)`; `(error ...)`/`unsupported` → `MODEL-ILLFORMED`/`UNSUPPORTED` | `unsat` is vacuous if $\Gamma$ is inconsistent! |

---

## 2. Detailed Verbatim Strings by Tool

### 2.1 Tamarin Prover (`1.12.0`) — see `models/tamarin.md`

- **Required invocation flags:** `tamarin-prover --prove --quit-on-warning --derivcheck-timeout=60 <file>.spthy` (NEVER `--derivcheck-timeout=0`).
- **Summary block framing:**
  - `summary of summaries:`
  - `analyzed: <path>`
  - `processing time: <N.NN>s`
- **Per-lemma verbatim lines:**
  - `<lemma> (all-traces): verified (<N> steps)` → **`PROVED`** (gated by 0 warnings + all sanity lemmas verified)
  - `<lemma> (exists-trace): verified (<N> steps)` → **Sanity PASS** (reachability/executability witness)
  - `<lemma> (all-traces): falsified - found trace (<N> steps)` → **Candidate `BURNT`** (requires native replay; else `REPLAY-FAILED`)
  - `<lemma> (exists-trace): falsified - no trace found (<N> steps)` → **`MODEL-ILLFORMED`** (vacuous / unreachable protocol or antecedent)
  - `<lemma> (<quant>): analysis incomplete (<N> steps)` → **`UNKNOWN(INCONCLUSIVE(analysis incomplete))`**
  - `DiffLemma:  Observational_equivalence : verified (36 steps)` *(live-captured on Tamarin `1.12.0`: note `DiffLemma:  ` prefix and space before `:`)* → **`PROVED`** (gated by 0 warnings + O12 diff symmetry)
  - `DiffLemma:  Observational_equivalence : falsified - found trace (7 steps)` *(live-captured on Tamarin `1.12.0`)* → **Candidate `BURNT`** only if independent observational-distinguishability replay succeeds; else **`UNKNOWN(NO-PROOF)`** (diff-equivalence can produce false attacks)
  - `DiffLemma:  Observational_equivalence : analysis incomplete (<N> steps)` → **`UNKNOWN(INCONCLUSIVE(analysis incomplete))`**
- **Warnings & diagnostics:**
  - `/* All wellformedness checks were successful. */` *(live-captured clean marker — parsers MUST NOT trigger on bare `"wellformedness check"`!)*
  - `WARNING: the following wellformedness checks failed!` *(with `--quit-on-warning`, exits **`1`** and prints `quit-on-warning mode selected - aborting on wellformedness errors.`)* → **`MODEL-ILLFORMED`**
  - `WARNING: <K> wellformedness check failed!` / `The analysis results might be wrong!` → **`MODEL-ILLFORMED`**
  - `<N> partial deconstructions left` → precomputation diagnostic (advisory; may precede non-termination)
  - Parse error *(live-captured: `"t_parse.spthy" (line 5, column 1):\nunexpected end of input\n...`, exits **`1`**)* → **`MODEL-ILLFORMED`**
  - External timeout / OOM → **`UNKNOWN(INCONCLUSIVE(timeout | budget))`**

### 2.2 ProVerif (`2.05`) — see `models/proverif.md`

- **Summary block framing:** `Verification summary:` (preceded by per-query `RESULT ` lines).
- **Per-query verbatim patterns:**
  - `Query not attacker(s_ok[]) is true.` / `Query not event(Never) is true.` / `RESULT <formula> is true.` *(live-captured on ProVerif `2.05`: adds `not ` and `[]` on free names, strips empty `()` on events)* → **`PROVED`** (gated by 0 unverified `axiom`s + reachability sanity queries returning `is false.`)
  - `Query not attacker(s_leak[]) is false.` / `Query not event(Done) is false.` / `RESULT <formula> is false.` → **Candidate `BURNT`** (concrete reconstructed trace; requires native replay; else `REPLAY-FAILED`)
  - `Query <formula> cannot be proved.` / `RESULT <formula> cannot be proved.` → **`UNKNOWN(NO-PROOF)`** (**NEVER** `PROVED`, **NEVER** `BURNT`; ignore any non-reconstructed derivation trace)
  - `Observational equivalence is true.` *(live-captured in `Verification summary:` without `Query`/`RESULT` prefix)* → **`PROVED`** (gated by O12 `choice` symmetry)
  - `Observational equivalence cannot be proved.` *(live-captured in `Verification summary:` without `Query`/`RESULT` prefix)* → **`UNKNOWN(NO-PROOF)`**
  - `Termination warning: ...` *(live-captured during normal biprocess equivalence completion — advisory only, NOT a fatal `Warning:`)*
  - `Non-interference <var> is true.` / `cannot be proved.` → **`PROVED`** / **`UNKNOWN(NO-PROOF)`**
  - `Weak secret <var> is true.` / `cannot be proved.` → **`PROVED`** / **`UNKNOWN(NO-PROOF)`**
- **Warnings & errors:**
  - `Error: Syntax error.` / `Error: ...` *(live-captured on ProVerif `2.05`, exits **`2`**)* → **`MODEL-ILLFORMED`**
  - `Warning: ...` (non-terminating rewrite / equational issue) → fail closed to **`MODEL-ILLFORMED`** unless allowlisted

### 2.3 CryptoVerif (`>= 2.10`) — see `models/cryptoverif.md`

- **Per-query verbatim lines:**
  - `RESULT Proved secrecy of <var> up to probability <P>` → **`PROVED`** (bound `<P>`)
  - `RESULT Proved one-session secrecy of <var> up to probability <P>` → **`PROVED`** (bound `<P>`)
  - `RESULT Proved <correspondence_formula> up to probability <P>` → **`PROVED`** (bound `<P>`, gated by reachability check that `event(B) ==> false` is NOT proved)
  - `RESULT Proved indistinguishability between game <N> and game <M> up to probability <P>` (and `... from the initial game` / `... from the final game`) → **`PROVED`** (bound `<P>`)
  - `RESULT time(context for game <N>) = ...` → attached concrete runtime bound metadata
  - `All queries proved. <t>s (user <u>s + system <s>s), max rss <K>K` → footer cross-check (all obligations must still match 1-to-1)
  - `RESULT Could not prove secrecy of <var>` / `one-session secrecy of <var>` / `<correspondence_formula>` / `indistinguishability` → **`UNKNOWN(NO-PROOF)`** (**NEVER** `BURNT` or `PROVED`)
  - `Error: syntax error` / `Error: ...` (exit `2`) → **`MODEL-ILLFORMED`**
  - External timeout / OOM → **`UNKNOWN(INCONCLUSIVE(timeout | budget))`**

### 2.4 Lean 4 (`v4.16.0`) — see `models/lean4.md`

- **Clean `#print axioms`:**
  - `'<decl>' does not depend on any axioms` → **`PROVED`** (iff elaborated statement matches user `.oven` program)
  - `'<decl>' depends on axioms: [propext, Classical.choice, Quot.sound]` (subset, plus explicitly catalogued assumption axioms `A`) → **`PROVED`**
- **Admitted / compiler-trust hazards (all exit `0` by default!):**
  - `sorryAx` in `#print axioms` or `warning: <file>:<line>:<col>: declaration uses 'sorry'` (or backticked) → **`ADMITTED(sorryAx)`** (compile with `-DwarningAsError=true`)
  - `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler` in `#print axioms` → **`ADMITTED(native_decide)` / REJECT**
  - Any unlisted custom axiom `<Ax>` in `#print axioms` → **`ADMITTED(<Ax>)`**
  - `Aborting evaluation since the expression depends on the 'sorry' axiom...` → **`ADMITTED(sorryAx)`**
- **Errors & timeouts (exit `1`):**
  - `error: <file>:<line>:<col>: ...` → **`UNKNOWN(NO-PROOF)`** or **`MODEL-ILLFORMED`**
  - `(deterministic) timeout` (`maxHeartbeats`) → **`UNKNOWN(INCONCLUSIVE(timeout))`**

### 2.5 EasyCrypt (`r2026.05+`) — see `models/easycrypt.md`

- Clean exit `0` with zero errors AND static AST scan of file + transitive local imports confirms 0 `admit`, 0 `admitted`, and only catalogued `axiom`s → **`PROVED`**
- Exit `0` with `admit.` / `admitted.` / uncatalogued `axiom` → **`ADMITTED(listed)`**
- `cannot prove goal (strict)` / `[error-...]` on `stderr` (exact codes `LIVE-CAPTURE-PENDING`) → **`UNKNOWN(NO-PROOF)`**
- `[critical] anomaly: File "...", line ..., characters ...: Assertion failed.` → **`UNKNOWN(INCONCLUSIVE)`** + adapter bug bundle
- SMT timeout/unknown → **`UNKNOWN(INCONCLUSIVE(timeout | analysis incomplete))`**

### 2.6 SMT-LIB 2.6 (Z3, cvc5, Alt-Ergo) & Verifier Standards — see `models/why3_dafny_kani_svcomp.md`

- **SMT-LIB 2.6 `(check-sat)`:**
  - `unsat` → **`PROVED`** (that VC only, gated by prior context-consistency check $\Gamma \not\models \bot$)
  - `sat` + `(get-model)` → **Candidate counterexample** (requires native replay for `BURNT`)
  - `unknown` + `(get-info :reason-unknown)`:
    - `"timeout"` / `"canceled"` / `"interrupted"` → **`UNKNOWN(INCONCLUSIVE(timeout))`**
    - `"resourceout"` / `"memout"` → **`UNKNOWN(INCONCLUSIVE(budget))`**
    - `"incomplete"` / solver-specific → **`UNKNOWN(INCONCLUSIVE(analysis incomplete))`**
  - `(error "<msg>")` → **`MODEL-ILLFORMED`** (or adapter bug)
  - `unsupported` → **`UNSUPPORTED`**
- **Alt-Ergo native mode (`.ae`):** `Valid` (`unsat`), `Invalid` (`sat`), `I don't know` (`unknown`), `Timeout` (`timeout`). Prefer `--input smtlib2`.
- **Reference verifier benchmarks (design patterns adopted, not default engines):**
  - **Why3:** `Valid`, `Invalid`, `Timeout`, `OutOfMemory`, `StepLimitExceeded`, `Unknown(s)`, `Failure(s)`, `HighFailure(s)` (+ session `Obsolete`, `Detached`). **Adopted rule:** unrecognized output ⇒ fail-closed `HighFailure`.
  - **Dafny / Boogie:** `Verified`, `Errors`, `Inconclusive`, `TimedOut`, `OutOfResource`, `OutOfMemory`, `SolverException`. **Adopted rule:** deterministic `rlimit` budgets + assertion isolation.
  - **Kani:** `VERIFICATION:- SUCCESSFUL` / `FAILED`; per-check `Status: SUCCESS`, `FAILURE`, `UNDETERMINED`, `UNREACHABLE`, `SATISFIED`, `UNSATISFIABLE`, `COVERED`. **Adopted rule:** `UNREACHABLE` / `UNSATISFIABLE` vacuity ⇒ `MODEL-ILLFORMED`, plus concrete playback replay.
  - **Squirrel / DY\* (F\*):** Squirrel `Goal <name> is proved. Exiting proof mode.` (forbid `admit`/`Admitted`/`Abort`); F\* `Verified module: <M>` + `All verification conditions discharged successfully` (forbid `admit()`/`assume`/`--admit_smt_queries true`/`--lax`).
  - **SV-COMP / BenchExec:** `true` (+2), `false(<prop>)` (+1 if witness confirmed), `unknown`/`TIMEOUT`/`OUT OF MEMORY`/`ERROR` (0), false `false` (−16), false `true` (−32).

---

## 3. Fail-Closed Parser Contract (Required for Phase C/D Unit Tests)

Every engine status parser MUST satisfy these invariants:
1. **1-to-1 obligation accounting:** Every emitted obligation (lemma, query, hop, sanity check) must appear in the parsed output; any missing or duplicate obligation fails closed to `UNKNOWN(INCONCLUSIVE(missing-obligation))`.
2. **Zero-trust exit codes:** Exit code `0` NEVER overrides parsed output; non-zero exit code ALWAYS blocks `PROVED`.
3. **Unrecognized-output fallback:** Any unexpected warning, stderr anomaly, or unmatched result line triggers Why3-style `HighFailure` (`UNKNOWN` / `MODEL-ILLFORMED`), never `PROVED` or `BURNT`.
4. **Captured fixture tests:** Each adapter must carry unit tests against real stdout/stderr captures of its pinned tool version covering every row in §2 (replacing all `LIVE-CAPTURE-PENDING` markers before W5 closes).
