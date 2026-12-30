# Spec 20 -- Scriptable Cryptanalysis Workbench

> **Status:** Planned, 2026-12-29. Nothing in this folder has been executed yet.
> **Scope:** analyst-authored cryptanalysis scripts (static heuristics, dynamic
> attack programs, and solver/search scripts), the evidence and replay kernel
> that makes their findings trustworthy, and the CLI/registry integration.
> **Builds on:** spec 13 (first-class schemes), spec 15 (semantic core and
> verdicts), spec 16 (soundness remediation), spec 17 (verified reliability
> program), spec 18 (key freshness).
> **Relation to other specs:** spec 16 repairs the soundness of the existing
> hard-coded attack detectors; spec 17 defines the reliability contract,
> reference-tool oracles, and generic attack roadmap; spec 18 covers the
> typechecker's one-time-key freshness pass; spec 21 owns structured proof
> dossiers, proof obligations, and optional reference proof/symbolic adapters.
> Spec 20 does **not** replace any of them. It adds the missing analyst-facing
> layer: a first-class script surface and an independent replay/evidence
> boundary. Spec 20 and spec 21 share one obligation/trace envelope (section
> 4.10): proof holes become untrusted attack obligations, and imported symbolic
> counterexample traces are validated/replayed natively before becoming
> verified attacks. Do not merge spec 20 into spec 16, 18, or 21.

---

## 1. Objective

Keep the built-in automatic attack engine small and sound, and make it possible
for a cryptanalyst to write and run their own attacks and heuristics in
ProofOven without patching the compiler.

Success means an analyst can:

1. write a **static heuristic** over the TypedIR for nonce, IV, key, randomness,
   and protocol-state issues;
2. write a **dynamic attack** with an explicit threat model, oracles, adaptive
   queries, budget, and success predicate;
3. write or call a **solver/search script** for differential, linear,
   impossible-differential, boomerang, division-property, algebraic, lattice,
   or number-theoretic cryptanalysis;
4. run Python/Sage/external scripts through a stable protocol without trusting
   their claims;
5. see every finding classified honestly and every `BURNT` witness
   independently replayed;
6. write new attacks without modifying Rust code or the core prover;
7. use interop (Python/Sage front ends, solver backends, model extraction,
   protocol-tool export/import) to move existing work into ProofOven without
   friction, while ProofOven remains the primary authoring, evidence, and
   replay environment;
8. execute structured attack obligations derived from ProofOven proof dossiers
   or proof holes as ordinary untrusted attacks/suites, reporting only a
   replayable witness or an honest gap; and
9. import symbolic counterexample traces from optional reference tools into a
   canonical trace schema, validate and replay them natively, and minimise
   them on a best-effort basis without ever trusting the external trace.

Explicit non-goal: an autonomous human-level cryptanalyst. Scripts are written
by humans (or AI research assistants) and checked mechanically. Interop is a
migration and specialist-tool bridge, not a substitute for ProofOven's native
workflow.

---

## 2. Current state

The repository already has useful pieces, but they are fragmented and mostly
not exposed as a cryptanalysis authoring surface:

| Existing piece | What it does now | Gap for an analyst |
|---|---|---|
| `detector` / `attack_model` in `.oven` | Static policy fields: `min_secparam`, `require_verify`, `forbid`, `repair_hint` | Shallow config rules, not a query or attack language |
| `.oven` adversary functions in `test` blocks (example 11) | Runnable demonstrations of Schnorr nonce reuse, two-time pad, textbook RSA malleability | No declared threat model, oracles, query budget, advantage, or automatic replay as an attack |
| Mode-B `target.json` / PEM / traces | Concrete RSA, DLP, ECDSA-HNP, small-LWE, S-box checks | Target-specific, not scriptable; fixed menu |
| `std.lattice` and `Lattice.*` | Scriptable lattice reduction (`lll`, `bkz`, `svp`, `cvp`, HNP/knapsack/NTRU builders) | Only lattice families; no shared attack/witness framework |
| `--pillar sym --sym-mode ...` | Built-in differential/impossible/boomerang/rotational-XOR/division engines | Hard-coded models, not a general analyst model API; no user trail scripts |
| Symbolic protocol / trace equivalence | Built-in Horn/MSR and `diff(left, right)` | No user-defined protocol attacks or custom trace models |
| `proto_falsify.rs` and other detectors | Several real checks, plus name-based heuristics and fixed probes | Spec 16 AT-01..AT-11 show false positives/negatives and unverified `BURNT` |

The design constraint is therefore: **do not add more hard-coded heuristics to
Rust.** Move the authoring surface out to scripts, while keeping the trust and
replay machinery in the kernel.

---

## 3. Design principles

1. **Small, sound auto core.** Built-in generic attacks remain a finite,
   well-tested set: bounded exhaustive search, determinism/ECB/repetition,
   basic linear/affine key recovery, keyspace sanity, and existing sound
   symbolic/solver checks. Everything else is a script.
2. **Scripts are first-class.** A script has an identity, digest, kind, declared
   capabilities/model, budget, and versioned result schema.
3. **Evidence classes, not adjectives.** Static findings are heuristics or
   suspected issues. `BURNT` requires an independently replayed concrete
   witness. No script can emit `PROVED`, `BAKED`, or `MEETS TARGET`.
4. **Separate verifier.** The code that executes a dynamic attack and the code
   that replays and verifies its witness are separate. The replay verifier runs
   on fresh runtime-random inputs inside declared budgets.
5. **Name-free where possible.** The SDK exposes IR facts (dataflow, sampling
   sites, roles, call graph, protocol state) so scripts do not depend on
   identifier spelling. Any name-based heuristic is clearly labelled and never
   becomes `BURNT` on names alone.
6. **Fail closed and fail labelled.** Budget exhaustion, malformed output,
   missing oracle, evaluator error, and timeout are `INCONCLUSIVE` /
   `W_*`, never `NO WITNESS` or `BURNED` by accident.
7. **Human-in-the-loop.** Scripts are exploratory and extensible; they are not
   a proof of security when they find nothing.
8. **ProofOven is the primary authoring environment.** Interop exists to lower
   migration friction and to connect specialized solvers/libraries, not to make
   ProofOven a thin wrapper around other tools. The canonical workflow is a
   target `.oven` file plus an `.oven` attack suite run through `oven attack`;
   Python/Sage/other tools are optional front ends or backends behind the same
   workbench, evidence model, and replay verifier.
9. **Portable to how cryptanalysts work.** Native `.oven` scripts are the
   canonical form; a Python/Sage package, a stable external protocol, and
   import/export adapters let analysts keep their preferred math tools without
   giving up ProofOven's provenance and replay guarantees. External results are
   untrusted until verified.
10. **Views are explicit and replayable.** Reading an intermediate value, a
    party's state, public parameters, a transcript, a leak or a fault requires
    a declared view. No script gets an implicit secret read, and replay uses
    the same view and model that produced the witness.
11. **Statistics never become BURNT.** A statistical result is a candidate with
    its measured quantity, sample size, confidence interval, null model and
    evidence class. Only an independent verifier over a concrete witness can
    produce `BURNT`.
12. **No magic thresholds.** Every success or bias decision uses a
    pre-registered sample size and confidence level (or an exact computation)
    calibrated against a null model, with negative controls. No arbitrary
    constant turns a candidate into evidence.
13. **Helpers carry their evidence class and assumptions.** Every library
    result is labelled `heuristic`, `statistical_candidate`, `verified_witness`
    (after replay) or `inconclusive`, and names the target, view and model
    assumptions it used.
14. **One canonical obligation and trace envelope.** Proof holes, attack
    obligations, symbolic counterexample traces and external-tool diagnostics
    share versioned schemas bound to exact statement/model/view digests. A proof
    gap, failed external proof, or invalid trace is never a refutation; only a
    replayable concrete witness or an exact kernel-checked finite-domain/bound
    violation can become `REFUTED`.

---

## 4. Architecture

### 4.1 Three script kinds

| Kind | Input | Runs under | Can emit |
|---|---|---|---|
| `heuristic` | Queryable IR / protocol model | `oven check`, `oven attack` | `heuristic` / `suspected` warning with location and evidence; never `BURNT` |
| `attack` | Target + declared threat model + oracles | `oven attack` | `verified_witness` (`BURNT`) only after replay verifier accepts; otherwise `inconclusive` or warning |
| `search` | Solver model built by script or target extractor | `oven attack` / explicit solver run | Model/trail/certificate or witness, checked by an internal verifier (e.g. concrete trail replay, LRAT/SMT check) |

A script that does not fit a kind is rejected with a stable diagnostic
(`E_SCRIPT_KIND_UNKNOWN`). External scripts must declare a kind and capability
manifest.

### 4.2 Native `.oven` SDK (proposed surface; names to be finalised in Wave 1)

New declarations:

- `heuristic Name on ir:` -- static analysis script.
- `attack Name on TargetKind:` -- dynamic adversary script.
- `search Name on CipherModel:` -- solver/trail script.
- `report finding(...)`, `emit_witness(...)` -- explicit evidence calls.
- `solve_milp(...)`, `solve_sat(...)`, `solve_smt(...)` -- host services.
- `target`, `oracle`, `sample`, `budget`, `fresh_inputs` -- execution services.

The SDK must expose, at minimum:

**IR / dataflow queries for heuristics**

- declarations, functions, scheme methods and roles (`key`, `nonce`, `msg`,
  `ct`, `decrypt`, `encrypt`);
- sampling sites (`<-$`, `uniform`, RNG-consuming stdlib calls) and their
  distributions, lengths, entropy sources;
- `SampleId` / alias / slice / loop / manual-round propagation (reusing the
  spec 18 freshness model where possible);
- call graph and per-parameter summaries (mask vs nonce vs reusable key);
- protocol parties, rounds, `send`/`recv`, message flows, and state updates;
- bounded control-flow facts, comprehensions/lambdas, and scheme instantiation.

**Dynamic attack runtime**

- target selection (scheme method, function, protocol, scenario, concrete
  target);
- explicit binding/lookup of target variables (scheme/protocol/function
  parameters, protocol inputs, `<-$` / `uniform` sampling sites) for
  analyst-declared value domains and sweeps (section 4.8);
- threat model / oracle declarations and query accounting;
- fresh randomness from the engine's RNG (OS entropy by default for attack
  runs; explicit `--seed` for reproducible runs, labelled deterministic);
- adversarial challenge/guess interfaces, state, loops, budgets;
- success predicate and goal kind (`KeyRecovery`, `MessageRecovery`,
  `Forgery`, `Distinguisher`, `Unlinkability`, `SoundnessBreak`);
- transcript capture for independent replay;
- declared views and visibility queries (defined below);
- structured attack obligations received from the spec 21 proof-audit side
  (obligation id, exact claim/bound, target/game/protocol/model digests,
  assumptions, adversary/oracle interface and required views): data only, never
  trusted code; the attack must still produce a witness accepted by the replay
  kernel; and
- bounded finite/exact counterexample or distinguisher search over small
  GameIr/oracle state spaces with declared budgets (exhaustion is
  `INCONCLUSIVE`).

**Views and visibility**

A view is a declared, named observation of the target. It is part of the
threat model, named in the script manifest, recorded with the witness, and
reused unchanged by the replay kernel. There is no implicit access to an
intermediate value.

View kinds (v1; final names and syntax in the Phase 0 design gate):

- `public_parameters(target)` --- resolved public parameters with
  provenance/trust metadata (`registered`, `derived`, `assumed`) and a digest.
- `transcript.messages()` --- ordered `send`/`recv` records with round,
  party, sender, receiver, channel, payload shape and provenance, taken from
  the party views the evaluator already records.
- `party_state(round, party)` and `intermediate(round, party, var)` --- a
  corrupted party's own state, secrets and intermediate values. This reads
  only that party's state; reading another party's state requires a declared
  leak or fault view.
- `view(party)` --- the malicious/corrupted party sees its own state, its
  secrets and the messages it sends and receives.
- `view(public)` --- the Dolev--Yao network attacker: read, drop, replay,
  reorder, inject, duplicate sessions. It is backed by the existing symbolic
  services (Horn/MSR/diff; spec 17/21). The workbench wraps them and does not
  add a new symbolic engine; if no symbolic engine is available the view is
  unavailable and labelled as such.
- `view(leaked(site))` --- an explicit leak model: nonce reuse, RNG state,
  partial state disclosure, debug-log exposure, fault. The site is a resolved
  selector (section 4.8). The leak is declared and recorded.
- `view(fault(round, party, kind))` --- a model-level fault: skip round, bit
  flip, zero register, fault before/after a hash or signature step. The fault
  is a declared model transformation. Physical fault measurement is out of
  scope (section 11).
- `view(side_channel(kind))` --- an abstract, model-only observation (timing,
  branch, table index, cache line, Hamming weight). It is labelled
  `model_only` and cannot be backed by, or presented as, a real trace. Real
  side-channel measurement is out of scope (section 11, W12).

Visibility queries:

- `taint(value)` / `dataflow(value)` --- the IR-level provenance and flow
  chain of a value (definitions, sampling sites, state writes), with a
  location for the report.
- `sees(party, value)` and `exposed_in_transcript(value)` --- whether a value
  is in a party's view or in the public transcript, computed from the
  declared view and the recorded flows, with the path shown.

A script cannot read a secret outside its declared views; an attempt does not
succeed silently (it produces a diagnostic naming the view or secret). Unknown
or unimplemented view kinds fail closed with a named reason. The view is part
of the witness: a `verified_witness` records the view kind and its parameters,
the target and script digests, and the transcript the view produced. Replay
draws fresh randomness for the view and the target unless the attack declares
a deterministic view, in which case it checks all branches.

Attack helpers built on views (nonce/replay/session mix-up, transcript
binding and domain separation, commitment opening, Fiat--Shamir hash inputs,
key confirmation, identity misbinding, unknown-key share, parallel sessions,
state rollback, session-ID collisions, ROS scheduling, DFA) are recipes or
heuristics, not built-in detectors.

**Statistics and measurement**

A shared SDK pack for measurement and classical analysis (listed in
section 4.9):

- distribution and distance tools: chi-square, KS, TVD, entropy, mutual
  information, autocorrelation, index of coincidence, unigram/bigram/trigram
  language models with configurable language and corpus;
- confidence intervals and sample sizes (binomial/Wilson), Monte Carlo
  p-values, multiple-testing correction, null-model simulation;
- classical helpers: Kasiski/Friedman key length, column split/recombine, crib
  dragging, dictionary/known-plaintext helpers, substitution
  hill-climbing/simulated annealing/MCMC with confidence, affine/linear
  solvers over arbitrary moduli, transposition/rail-fence/route patterns, and
  simulators for Caesar, Vigenere, Affine, Hill, Substitution, Playfair, Rail
  Fence and OTP;
- randomness screens: monobit, runs, serial, frequency, compression ratio,
  birthday-collision estimator. Diagnostic only.

Every statistical result is a `statistical_candidate` with the measured
quantity, estimate, sample size, interval/p-value, delta, null model, seed
policy and the negative controls it was calibrated against. No statistical
result can be `BURNT`; `BURNT` needs a concrete verified witness (sections 4.4
and 4.5). Defaults are OS-random; `--seed` is opt-in and labelled. Budget or
timeout exhaustion is `INCONCLUSIVE`.

**Solver/search API**

- access to a lowered cryptographic function/round structure, `BitWordIR`
  views, word/bit operations, S-box tables and S-box declarations;
- derived tables: DDT, LAT, BCT;
- model builders for differential/linear/impossible/boomerang/division trails;
- solver calls with deterministic budgets, returned model/witness, and
  certificate/proof output;
- concrete witness extraction: differential pair/quartet, linear
  approximation sample, integral distinguisher, trail with probability bound;
- lattice helpers and external-tool hooks.

### 4.3 External script protocol

A versioned JSON/CLI protocol lets Python/Sage/Magma/SAT/MILP scripts
participate without rust changes:

- `oven attack --script path.py --script-kind attack|search|heuristic`
- manifest header: protocol version, kind, capabilities requested, solver/tool
  versions, declared limits;
- stdin/stdout or a per-run temp directory with a documented JSON request
  (`target`, `budget`, `seed_policy`, `oracles`, `model`) and response
  (`findings`, `witness`, `trail`, `certificate`, `metrics`, `notes`);
- process isolation: separate working directory, scrubbed environment, no
  network by default, CPU/wallclock/memory limits, no access to process
  secrets;
- solver certificates (LRAT, SMT proof, explicit trail) are checked natively
  where a checker exists; otherwise the result is labelled
  `external_unverified` and cannot produce `BURNT`;
- external witnesses are replayed by the native replay kernel, not trusted
  from stdout.

A reference Python/Sage runner and one worked example will ship in `tools/`.

### 4.4 Evidence model and verdict mapping

| Evidence source | Result class | May change bake verdict? |
|---|---|---|
| Heuristic finding | `W_*` / `suspected` with location + dataflow chain | No; reported separately |
| Statistical result with interval/p-value and null model, no concrete witness | `statistical_candidate` | No; shown as a candidate |
| Dynamic attack with no replay | `inconclusive` / `external_unverified` | No |
| Dynamic attack replayed by an independent verifier on fresh random inputs with a pre-registered success criterion (exact success, or a declared sample size and confidence level against a null model; section 4.2) and the declared view | `BURNT` / verified witness | Yes, if a claim is matched |
| Solver trail/model with checked witness or LRAT/SMT certificate | `verified` search result | Yes only for the exact checked obligation |
| Solver/model with unchecked output or timeout | `inconclusive` / `unverified` | No |
| Script error or malformed output | `E_SCRIPT_*` diagnostic | Fails the run as a tool error, never "no attack" |

No script result can mark a theorem `PROVED`, `BAKED`, or a target
`MEETS TARGET`. Proofs remain the prover and certificate kernel's job.

`statistical_candidate` and `heuristic` are never aggregated into a `BURNT`
verdict. A `verified_witness` carries its declared view, the model and the
evidence class; it is bound to the target/script digests (section 4.5).

### 4.5 Replay kernel

The replay kernel is a separate crate/module boundary from the script runner:

1. receives a candidate witness plus the target digest, script digest, model,
   the declared view and its parameters, oracle trace, budget, and the
   declared success predicate;
2. checks the script and target digests match the current inputs (no TOCTOU);
3. re-runs the target and witness execution in a clean evaluator instance
   under the same view (the declared leak, fault or side-channel model is
   applied and recorded again);
4. draws fresh runtime randomness for all randomized choices in the witness
   and the view, unless the attack explicitly claims deterministic success
   (then checks all branches/inputs);
5. measures success/advantage over a declared number of trials or exact
   predicate using the pre-registered criterion, not an ad hoc threshold;
6. independently verifies the returned goal with a typed verifier
   (`verify_recovered_key`, `verify_recovered_plaintext`, `verify_table`,
   `verify_trail`, `verify_collision`, `verify_forgery`,
   `verify_shared_state`, ...): a recovered key reproduces the observed
   ciphertexts, a plaintext equals the challenge plaintext, a trail replays
   on the target with the claimed probability, a forgery is accepted by the
   target verifier, a shared state matches the records;
7. returns `verified` or `replay_failed(reason)`.

The typed verifiers live in the replay kernel, not in user scripts. A script
produces a candidate witness; only the kernel's own verifier decides whether
it counts.

A verified witness is bound to the exact target/script/model/view digests and
recorded in JSON and the horizon receipt.

### 4.6 Budgets, randomness, and sandboxing

- Every script declares or inherits `max_steps`, wallclock timeout, memory
  limit, query budget, and solver time limit.
- Scripts may not unset or weaken the replay budget.
- Exceeding any limit emits `E_SCRIPT_BUDGET_EXCEEDED` or
  `W_ATTACK_INCONCLUSIVE`, never `NO WITNESS`.
- Attack runs use OS entropy by default; `--seed` is opt-in and labelled.
- Scripts run with an allow-listed host API. External processes have no
  network/filesystem access outside the run directory by default.
- Script output is escaped/length-limited; no raw interpolation into Lean,
  LaTeX, SARIF, or shell.

### 4.7 CLI integration

- `oven check`: runs matching heuristic scripts (local + registered), reports
  warnings with dataflow chains; never `BURNT`.
- `oven attack <target.oven> with <attacksuite.oven>`: loads a suite file and
  runs its declared attacks/heuristics/search scripts against the target with
  declared target-variable value ranges (section 4.8). Modifiers: `--suite
  <name>`, `--attack <name>`, `--param <selector>=<domain>` (repeatable),
  `--trials <n>`, `--seed <n>`, `--format json|sarif`.
- `oven attack --script <path>`: discovers and runs a single script by kind;
  `--plugin` remains an alias for legacy detectors; `--pillar` remains for
  built-ins.
- `oven attack ... --obligation <path>` binds a suite/script or bounded search
  to the shared spec 21 attack-obligation envelope (verifying digests and
  required views); `oven attack --trace <path>` validates/replays a canonical
  symbolic trace under the declared view. Neither form lets external JSON or a
  trace claim success without native replay/validation.
- `oven bake`: folds verified attack findings into the existing verdict
  aggregation rules; heuristic warnings are shown but do not silently change a
  proof verdict. If a script finds a verified attack in a theorem's game, it
  blocks `PROVED`/`BAKED` with a concrete witness.
- `oven verify-cert` / `oven verify-artifact`: script and witness digests are
  included in receipts/certificates where relevant.
- Horizon receipt: lists every script executed, every script skipped (with
  reason), and every `INCONCLUSIVE`/unverified result.
- LSP/IDE: diagnostics for heuristic findings, hover/quick-fix pointing at the
  producing script and location, no automatic `BURNT` from heuristics.

### 4.8 Attack suites and target-variable value ranges

A cryptanalyst should be able to define a protocol/scheme in the target file,
write attacks and value domains in a separate suite file, and run:

```sh
oven attack test.oven with attacksuite.oven
```

`test.oven` defines the target (`scheme`, `protocol`, `scenario`, `fn`, etc.).
`attacksuite.oven` defines attacks, heuristics, search scripts, helper
functions, and explicit range declarations over variables found in the target.
The suite is data plus untrusted script code under the same evidence and replay
boundary as any other script; it cannot emit proofs or unverified `BURNT`.

**Target selectors.** A range is bound to a target site by a resolved selector,
not by implicit name matching:

- `Scheme.method.param` (for example `Saffron.encrypt.key`);
- `Protocol.round[N].Party.var` or `Protocol.input.var`;
- `fn_name.param`, `scenario.<name>.input.<name>`, and top-level protocol
  inputs;
- stable IDs for `<-$` / `uniform` sampling sites (for example
  `Protocol.round[1].A.nonce@sample`).

Selectors are resolved against the TypedIR and type-checked. Missing,
ambiguous, derived/unsupported, or non-bindable sites are errors
(`E_SUITE_SELECTOR_*`), not silently ignored. The V1 bindable-site whitelist is:
function/scheme-method parameters, protocol/scenario inputs, and random
sampling sites. Binding derived locals/struct fields/aliases is deferred;
unsupported sites fail closed.

**Domain declarations.** The suite language provides `param` / `domain`
declarations:

```oven
suite SaffronCCASuite:
  param Saffron.encrypt.key in low_entropy(Bits(8))
  param Protocol.round[1].A.nonce in 0..65536
  param Saffron.keygen.sk in {0, 1, 2, 3, 2^128 - 1}
  attack SaffronCCA on Saffron:
    ...
```

Domain forms (final grammar in Phase 0 design):

- explicit finite set: `{v1, v2, ...}` with type-checked elements;
- discrete range: `lo..hi` (integer/modular/byte domains), with cardinality
  computed and overflow checked;
- structured ranges: byte/bit slices, bounded vectors, tuples;
- typed distributions/samplings: `uniform(T)`, `low_entropy(Bits(n))`,
  `sample(D, n)`, boundary/corner sets (`{0, 1, max, order}` etc.);
- multiple parameters default to the Cartesian product; `cases` / `zip` binding
  allows coupled assignments when several variables must vary together;
- execution mode: `exhaustive` when the finite space fits the declared budget,
  otherwise `sample(n)`; large exhaustive requests without an explicit budget
  are `E_SUITE_DOMAIN_TOO_LARGE`, never silently truncated.

**Semantics and fidelity.** A bound domain replaces the value produced at that
specific target site for each execution, while all other target randomness and
inputs use their declared behavior. The run records the original source
(distribution/input) and the substituted value. Every concrete assignment is
checked against the site's declared type and, where the target defines one,
its admissible domain/keygen support:

- an in-domain assignment can produce a verified witness and therefore refute
  a universal claim (`BURNT`) after normal independent replay;
- an out-of-domain assignment (for example a key value the keygen cannot emit)
  is reported as an `out_of_domain_probe` warning with the probe assignment;
  it can be useful for robustness testing but cannot become `BURNT` against the
  original claim;
- the witness and replay record include the exact concrete assignment. Other
  randomized values in replay are fresh; a sweep's success set is never
  cherry-picked from an unreported subset.

**Reporting.** Suite runs report: suite digest, target digest, selector
resolution table, domain cardinality, mode (exhaustive/sampled), trials, seed
policy, coverage, per-assignment success/failure summary, and a success-set
profile. Results are aggregated per attack and per parameter assignment;
machine-readable JSON includes assignments and evidence class. Sweeps can be
interrupted with a budget-exceeded/inconclusive status, never a silent pass.

**Examples.** The suite examples include:

- sweeping a small key/nonce domain for a toy scheme to locate weak keys and
  recover them;
- low-entropy protocol nonce range (`0..65536`) against a nonce-sensitive
  protocol;
- Saffron CCA attack with no override control vs one that pins a toy nonce
  range;
- a control where a long-term key sweep is in-domain and nonce is fresh, to
  check that sweep machinery does not create false positives.

**Compatibility.** Existing `oven attack <file>` and `--script` remain valid.
The `with` suite syntax is additive; `--suite`/`--param` are explicit overrides
and are recorded in the receipt. Attack suites cannot include proof
certificates, alter target theorem statements, or override proof-checker
settings.

### 4.9 Ecosystem adapters and analyzer ergonomics

These are the additions that remove the most friction for working
cryptanalysts. They feed the ProofOven workbench; they do not replace it.

**Python/Sage front end (native-first wrapper)**

- A pip-installable Python package that loads a `.oven` target and invokes
  ProofOven's attack suite/run engine through the same host protocol.
- Jupyter/REPL helpers that expose target objects, suite declarations, domain
  sweeps, oracles, and result tables/plots. The canonical artifact remains an
  `.oven` attack suite; Python may generate or call it.
- A documented path from a Python/Sage experiment to a saved `.oven` attack
  suite (`oven` remains the runner, evidence producer, and receipt).
- Sage helpers for common math: finite fields, groups, polynomials, matrices,
  LLL/BKZ via fplll/fpylll, S-box utilities, bitset/bit-slice ops.
- Reference: SageMath, `cry` (`hellman/cry`) SBox2-style tooling; do not
  vendor GPL code or make Sage a runtime dependency of core ProofOven.

**Model extraction and import adapters**

- Import from `.oven`, Python/Sage functions, C/Rust source (LLVM/bitcode where
  practical), and target JSON into the common cipher/protocol IR.
- Start with extraction patterns proven by BONC (implementation-oriented
  model extraction for SAT/MILP differential, linear, division-property work),
  CLAASP (symmetric primitives; MILP/SAT/CP/SMT model generation; S-boxes),
  CryptoSMT, sbox-milp, and Cryptol/SAW/CBMC/Kani for implementation models.
- Import adapter output is always a checked model with a digest and a
  provenance report; extractor mistakes must not silently change the target
  semantics. Round-trip tests compare extracted models to the source behavior.
- An `oven import`/scaffold flow (`oven import <source> --to suite.oven` or
  equivalent, final name in Phase 0 design) should emit a compilable starter
  `.oven` target/suite rather than locking the analyst into an external file.

**Solver/backend adapter layer**

- Solver-neutral interface with adapters and pinned versions for SMT (Z3,
  cvc5, Bitwuzla/Boolector, STP), SAT (CaDiCaL, Kissat, CryptoMiniSat), MILP
  (Gurobi, SCIP, HiGHS, OR-Tools), lattice reduction (fplll/fpylll, NTL), and
  estimators (lattice-estimator).
- Return structured models/witnesses/certificates (trail, assignment, DRAT/
  LRAT, SMT proof) with proof checking where available; never accept solver
  stdout strings as evidence.
- Cache results by target/model/solver/options digest; expose per-adapter
  timeouts, exact versions, and reproducible seeds.
- External solver tooling is optional; native pure-Rust SAT/MILP paths stay
  first-class and benchmarked against backends.

**Cryptanalysis primitive library**

The library is primitives and deterministic helpers only. Attack recipes,
heuristics and detectors are example scripts and suites, never new built-in
detectors (section 3 principle 1). Every helper result carries its evidence
class and assumptions (section 3 principle 13).

- S-box/Boolean analysis: DDT, LAT, BCT, ACT, differential/linear uniformity,
  nonlinearity, algebraic degree, ANF, component/linearity/divisibility,
  branch number, bijectivity, equivalence.
- Trail/model primitives: differential, linear, differential-linear, impossible
  differential, boomerang, division property, integral, zero-correlation,
  rotational-XOR, meet-in-the-middle, algebraic; model builders to SAT/SMT/MILP;
  concrete pair/quartet/sample extraction.
- Cipher structure views over `BitWordIR`: `rounds()`, `state_after(round)`,
  `round_function`, `key_schedule`, S-box, permutation and constants, for the
  ciphers the IR can lower. Key-schedule helpers: invert the schedule, weak and
  semi-weak keys, complementation, slide and related-key difference helpers.
- Word/bit-vector operations for ARX and SPN structures: round/word slicing,
  endianness, modular-add carry tracing, rotation masks, XOR-difference versus
  modular-difference conversion, carry probability, partial-decryption/filter
  helpers for key-recovery scripts.
- Mode helpers: ECB block equality, CBC bit-flipping and padding oracle, CTR
  nonce reuse, OFB/CFB state reuse, AEAD nonce-reuse checks.
- Search templates: brute force, meet-in-the-middle with memory budget,
  dissection, birthday, distinguished points, Hellman/rainbow table skeleton,
  Pollard-rho and BSGS templates, constraint search, solver and lattice hooks.
  All take declared budgets; exhaustion is inconclusive.
- Stream-cipher helpers: LFSR modeling, Berlekamp--Massey linear complexity,
  correlation tests, guess-and-determine scaffolding, RC4 bias helpers.
- Hash, MAC, KDF: Merkle--Damgård padding and length-extension (resume the
  internal state), sponge/duplex state model, collision/multicollision and
  herding templates with budgets, truncated tags and tag-length confusion,
  HMAC inner/outer construction helpers, KDF/salt/work-factor and offline guess
  cost, test-vector and encoding helpers.
- Classical and statistics pack (section 4.2): language models, chi-square,
  index of coincidence, entropy, mutual information, autocorrelation,
  Kasiski/Friedman, crib dragging, substitution hill-climbing, affine/linear
  solvers, classical cipher simulators, randomness screens.
- Number theory and public key: gcd/common modulus, CRT, modular linear
  algebra, polynomial gcd/roots/resultants, BSGS, Pollard-rho, Pohlig--Hellman;
  RSA helpers (common factor, small exponent/broadcast, Franklin--Reiter,
  Wiener, Coppersmith via `std.lattice`, Bleichenbacher/Manger interval
  oracle); EC validation (small subgroup, twist, invalid curve), ECDSA/DSA
  nonce reuse and bias lattice helpers, fault helpers.
- ZK and transcripts: transcript reconstruction, weak Fiat--Shamir and
  domain-separation checks, small challenge space/grinding, Schnorr nonce
  reuse, Frozen Heart helper, commitment binding/equivocation tests, proof
  malleability, soundness-parameter checks. These are script helpers using
  views and transcripts, not hard-coded Rust detectors.
- RNG: small-seed PRNG, LCG, xorshift state recovery, repeated-state and
  fork/rollback detection through views, nonce bias analysis (leading zeros,
  low Hamming weight, modulo bias, linear relations). Screening batteries are
  diagnostic only and never security evidence.
- Literatures/tools to draw from: Biham-Shamir, Matsui, Knudsen, Wagner, Todo;
  Mouha et al. MILP trail search; BONC; CLAASP; CryptoSMT; `cry`; standard
  textbook treatments of classical, RSA, EC and hash attacks.

**Protocol and proof-tool interop**

- Follow one-model-many-tools principles like SAPIC+ (one specification, sound
  translations to Tamarin/ProVerif/DeepSec) and add adapters for EasyCrypt,
  CryptoVerif, ProVerif, Tamarin, DeepSec, Squirrel, and SSProve where their
  fragments apply.
- Import/export protocol models and proof obligations with model digest,
  translator version, and status mapping (never silently map unknown/timeout
  to PROVED).
- Back-translate attack traces (Tamarin/ProVerif/DeepSec) into ProofOven
  execution transcripts and replay them on the actual `.oven` target before
  reporting `BURNT`.
- Preserve Spec 17's rules: external tools are separate processes, licences
  respected (no GPL vendoring/linking), statuses mapped strictly.

**Implementation and test-vector hooks**

- Optional adapters/harnesses for Cryptol+SAW, F*/HACL*, Jasmin, Vale, Kani,
  CBMC, ctgrind/FaCT/Binsec/dudect-style checks; these are out of scope to
  implement in this spec but must be reachable through the external protocol.
- Test-vector import/run hooks for Project Wycheproof, NIST ACVP/CAVP, and KAT
  suites (RFC/FIPS), with per-vector provenance and pass/fail reports.
- RNG screening hooks for NIST SP 800-22, TestU01, PractRand, Dieharder are
  diagnostic only; never evidence of cryptographic security.

**Exchange, reproducibility, and human workflow**

- Versioned JSON schemas for target models, attack suites, parameter domains,
  traces, witnesses, and result bundles; export to Sage, SMT-LIB, CNF/DIMACS,
  LP/MPS, and LaTeX where applicable.
- Reproducible artifact bundles: target/script/model digests, solver/tool
  versions, seed policy, budgets, container/lockfile/environment manifest, and
  witness transcript. Offline default; pinned images/Nix/containers for CI.
- Interactive UX: trace/proof-state explorer, counterexample minimizer, trail
  heatmaps/graphs, attack tree, budget dashboard, workspace symbol browser,
  cached runs, parallel/distributed sweeps.
- Documentation corpus: literature-linked worked examples (nonce reuse, CCA
  malleability, differential/linear trail search, lattice HNP, protocol
  replay), migration recipes from Python/Sage notebooks, and benchmark
  scripts. Every example must run in CI and state its expected result class.

### 4.10 Proof-derived attack obligations, canonical traces, and external-tool bridge

ProofOven's native refutation workflow is intentionally one-way and evidence-bound:

- The proof side (spec 21) may emit a structured **attack obligation** from a
  proof dossier hop or structured proof goal: obligation id, exact claim/bound,
  game/protocol/model digest, assumptions, declared adversary/oracle interface
  and required views. This is data, not trusted code.
- Spec 20 executes an attack suite/script or bounded search against that
  obligation under the same view/oracle/budget/replay rules as any other attack.
  A proof hole or failed external proof is **not** evidence; only a verified
  witness or an exact kernel-checked finite-domain/bound violation can produce
  a refutation: recorded in spec 20 evidence as `verified_witness`/`BURNT` and
  reported to spec 21 as `NATIVE_REFUTED`, bound to the obligation digest.
- **Canonical symbolic trace schema** (versioned JSON): ordered events,
  party/session/state/message terms, channels, adversary actions,
  compromises/leaks, and provenance/tool version. Imported traces are untrusted.
  A native trace validator/replayer checks the trace against the `.oven`
  protocol semantics and declared view; only an accepted trace becomes a
  verified attack; otherwise report `REFERENCE_TRACE_UNREPLAYED` or a
  model-mismatch reason. Trace minimisation is best-effort under the same
  budget/evidence labels.
- Protocol export adapters for Tamarin/ProVerif/DeepSec are optional exporters
  for a declared supported fragment of the native protocol IR, with translator
  digest/validation; a construct/theory outside the fragment is `UNSUPPORTED`,
  never silently altered. Common equational/property library entries declare
  their backend support matrix.
- External tool failures can be imported as diagnostics (e.g. failed goal or
  unproven lemma) where the tool exposes structured output; they are
  `inconclusive`/`PROOF-GAP` inputs, never `REFUTED` or `PROVED`.
- **Bounded native counterexample search** is limited to finite/small exact
  state spaces and declared budgets using the existing evaluator/native
  solvers; larger spaces are `INCONCLUSIVE`. No new general symbolic protocol
  engine is added (section 11); full verification remains with existing native
  Horn/MSR/diff services or optional spec-21 adapters.

### 4.11 Adoption and migration: ProofOven as the main tool

Interop must have a migration path, not become a permanent detour:

- **Canonical workflow first:** `oven check`, `oven attack target.oven with
  attacksuite.oven`, and `oven bake` are the primary documented path. Python/
  Sage and external tools are introduced as optional accelerators, not the
  main interface.
- **Import and scaffold:** convert existing scripts/models/targets into native
  `.oven` target/suite files, preserving the original as an external backend
  until parity is reached.
- **Rewrite path:** provide native equivalents for high-value external
  workflows (nonce/IV heuristics, differential trail model, lattice/HNP helper)
  with side-by-side examples and benchmarks.
- **Single evidence pipeline:** regardless of authoring front end, every
  finding runs through ProofOven's evidence classes, replay kernel, horizon
  receipt, and JSON/SARIF output. External tools never bypass the receipt.
- **Migration metrics:** track, for each documentation example, whether it can
  be authored and completed 100% natively in `.oven` without external tool
  installs; drive that ratio up while keeping interop for specialist work.
- **No lock-out:** users may always call external tools and export models, but
  core workflows must not require them.

---

## 5. Work plan and waves

Each wave ends with executable acceptance checks. Nothing outside this spec
folder is edited in Phase 0. External review gates stop the program until the
user approves (see section 8).

### Phase 0 -- Exploration, literature review, baseline audit, design gate

Deliverables inside `specs/20-scriptable-cryptanalysis-workbench/`:

- `literature/`: structured notes (section 6) with verified references.
- `reports/baseline.md`: inventory of every existing detector, plugin field,
  attack engine entry point, sym engine, lattice helper, and hard-coded
  heuristic; count of tests and manifest baseline.
- `reports/design.md`: finalised script grammar, JSON schema, evidence classes,
  diagnostics, threat-boundary table, and security review of the design.
- `reports/workload-matrix.md`: the reference cryptanalyst workload matrix from
  section 7.4, with baseline status, native/adapter/out-of-scope classification,
  owner, and gate target approved at G-20-A.
- `reports/historical-baseline.md`: triage of the historical attack replication
  corpus from section 7.5: primary-source citation check, target-model
  feasibility, expected replication level, fixed control, and explicit
  out-of-scope list.
- `prompts/audit_prompt.md`, `prompts/red_team_prompt.md` (provided here;
  final wording reviewed in this phase).
- Draft `fixtures/`, `manifest.tsv`, `tools/run_fixtures.py` plan.

Gate **G-20-A**: independent audit of the exploration/literature/design against
the repository, then user approval before code changes.

### Phase 1 -- Fixtures, oracles, and runner first

Create the labelled corpus and runner before implementation (spec 17 style):

- `fixtures/` with minimal `.oven`, Python/Sage, certificate, and malformed
  inputs. Every fixture has an expected result class, exact diagnostics, and
  control rows that must stay clean.
- `manifest.tsv` and `tools/run_fixtures.py` (same runner style as specs 16 and
  18). The runner must reproduce current gaps first and exit non-zero while
  any fixture fails.
- Initial historical attack fixtures (section 7.5): cite primary sources, model
  the broken construction/protocol plus a fixed control, and record expected
  replication level/evidence class. Historical fixtures are offline test
  models only; no live targets, network scanning, real secrets, or operational
  exploit payloads.
- Categories are specified in section 7.

Gate **G-20-B**: fixtures reviewed for fairness and for reproducing every
claimed gap; controls pass today; baseline report committed.

### Phase 2 -- Evidence model, script registry, and replay kernel

- Define Rust data types for `ScriptId`, `ScriptKind`, `ScriptManifest`,
  `EvidenceClass`, `Finding`, `Witness`, `ViewSpec`, `ReplayResult`, `Budget`,
  and `ScriptDiagnostic` in a new module or crate boundary (proposed:
  `proofoven-cryptanalysis/src/workbench/` with the replay verifier in a
  separate module with no dependency on script execution code). The evidence
  class enum includes `heuristic`, `statistical_candidate`, `verified_witness`,
  `inconclusive`, `external_unverified`.
- Script discovery, digesting, versioning, capability manifests (including the
  declared views), stable error codes. Legacy `detector`/`attack_model` values
  map into the same evidence model without breaking existing tests.
- Independent replay verifier with fresh-input execution, budget enforcement,
  digest binding, the declared view re-applied unchanged, and result schema.
- The typed witness verifiers belong to the replay kernel boundary:
  `verify_recovered_key`, `verify_recovered_plaintext`, `verify_table`,
  `verify_trail`, `verify_collision`, `verify_forgery`,
  `verify_shared_state`. They are not callable from script code.
- Unit/fuzz tests for evidence serialization, digest binding, view binding, and
  assignment of `heuristic` / `statistical_candidate` vs `verified_witness`.

Acceptance: trust-boundary tests in section 7 pass; no script path can create
`BURNT` without the replay verifier; existing health/correctness suites stay
green.

### Phase 3 -- Static heuristic SDK and dataflow queries

- Expose the TypedIR query API (declarations, call graph, roles, sampling sites,
  alias/slice/loop propagation, protocol flows, manual rounds). Reuse spec 18's
  freshness/sample-ID model where it lands; otherwise keep the API adapter
  minimal and document the dependency.
- Implement `heuristic` declarations in `.oven` with `report(...)` findings and
  evidence chains.
- Expose the declared-view queries the heuristics need: `taint(value)` and
  `dataflow(value)` over the TypedIR, `sees(party, value)` and
  `exposed_in_transcript(value)` using the protocol model and the transcript
  shape. These are answers computed from a declared view, not claims.
- Port representative existing checks as scripts to prove the API is enough:
  nonce/IV reuse (direct, aliased, via helper/scheme, in loops/manual rounds),
  deterministic encryption, small keyspace/low-entropy sampling, key reuse
  controls (long-term key + fresh IV allowed).
- Do not delete existing checks until equivalent scripts and regression tests
  pass; coordinate with spec 16 AT fixes and spec 18 (no duplicate code paths
  without an explicit owner).

Acceptance: all heuristic fixtures and controls behave; no substring-only
decision remains in the ported scripts; `oven check` output includes the script
chain and evidence location.

### Phase 4 -- Dynamic attack SDK and oracle runtime

- Implement `attack` declarations: threat/oracle syntax, adaptive queries,
  budgets, sampling, challenge/guess interface, success predicates, goal kinds,
  transcript capture.
- Build the evaluator oracle harness and clean-instance replay. Ensure secret
  values are not visible to the attack script except through declared oracles;
  record every oracle query for replay.
- Implement the view runtime and visibility queries from section 4.2:
  `public_parameters`, `transcript.messages`, `party_state`/`intermediate`,
  `view(party)`, `view(public)` (symbolic services), `view(leaked(site))`,
  `view(fault(...))` (model-level), and `view(side_channel(...))` (model-only).
  Record the view kind and parameters in the witness; replay re-applies it.
  Unknown views and attempts to read outside a declared view fail closed with
  a named reason. The evaluator work needed for leak and fault views is part
  of this phase's design and is reviewed against the semantic core.
- Reference attacks as executable scripts and tests:
  - Saffron/ElGamal CCA re-randomization with a decryption oracle;
  - one-time pad / two-time pad plaintext recovery;
  - Schnorr nonce reuse key recovery;
  - textbook RSA chosen-ciphertext malleability;
  - deterministic encryption distinguisher;
  - Vigenere/Caesar chosen-plaintext recovery;
  - negative controls (AES-GCM with fresh nonces, honest CTR, random cipher)
    must not yield verified `BURNT`.
- Reference view-based recipes (scripts, not built-in detectors): transcript
  binding and domain separation, commitment opening, Fiat--Shamir hash inputs,
  key confirmation, identity misbinding, unknown-key share, parallel sessions,
  state rollback, session-ID collisions, nonce/replay/session mix-up, and
  model-level fault attacks (Bellcore RSA-CRT, ECDSA fault, round skip, bit
  flip, zero register).
- Spoofing/budget/timeout cases: attacks that special-case fixed probes, exceed
  budgets, return malformed output, or claim unearned advantages must not be
  `BURNT`.

Acceptance: every positive attack fixture has an independently replayed
witness with exact measured success; every negative/spoof fixture is not
`BURNT`; adversarial trust tests pass.

### Phase 4B -- Attack suites (`with`) and target-variable value ranges

- Implement `.oven` suite files: declarations for `suite`, `param`/domain
  binding, `attack`, `heuristic`, `search`, and helper functions.
- Implement the CLI form
  `oven attack <target.oven> with <attacksuite.oven>` plus `--suite`,
  `--attack`, `--param`, `--trials`, `--seed`.
- Implement selector resolution against the TypedIR for bindable sites
  (scheme/function/protocol/scenario parameters, protocol inputs, `<-$` /
  `uniform` sampling sites), with stable errors for missing/ambiguous/
  unsupported selectors.
- Implement domains (finite set, discrete range, slices, typed distributions,
  boundary sets, sample(n), exhaustive within budget, Cartesian product and
  coupled `cases`/`zip` assignments) and strict cardinality/budget checks.
- Implement the run engine: substitute bound values at target sites, record
  provenance/assignment, aggregate success profiles, and pass concrete
  assignments to the replay verifier. Enforce in-domain admission; out-of-domain
  probes become warnings and never verified `BURNT`.
- Add suite fixtures and reference suite files (section 7.1 `p*`).

Acceptance: suite CLI golden tests; key/nonce range fixtures produce the
expected verified witnesses and profiles; out-of-domain probes cannot become
`BURNT`; controls remain clean; JSON includes selector/domain/coverage
metadata; budget overflow is honest and inconclusive.

### Phase 4C -- Proof-derived attack obligations and canonical symbolic traces

- Implement the shared `AttackObligation` data model/schema with spec 21
  (obligation/model/statement/assumption/view digests), CLI/JSON binding, and a
  proof-hole -> attack-obligation adapter over `.oven` GameIr/dossier fixtures.
- Implement the canonical symbolic trace schema and an independent native trace
  validator/replayer (separate from external adapter code), with trace
  minimisation and triage/model-mismatch diagnostics. Add negative fixtures for
  forged, spoofed, model-mismatched, or unreplayable traces.
- Add bounded finite/exact counterexample/distinguisher search entry points over
  small GameIr/oracle state spaces (declared budget; fail closed).
- Ensure a proof gap or failed reference proof stays `PROOF-GAP`/`inconclusive`;
  only a replayed concrete witness or exact kernel-checked violation can produce
  a verified refutation and block a claim through `oven bake`.

Acceptance: obligation bridge fixtures produce replayable witnesses; proof
holes/failed external proofs never refute; forged symbolic traces fail; model
mismatch is explicitly triaged; controls remain clean.

### Phase 5 -- Solver/search SDK for symmetric and algebraic analysis

- Expose round/function model extraction from `BitWordIR`, bit-vector ops,
  S-box declarations and tables, derived DDT/LAT/BCT, the cipher structure
  views (`rounds()`, `state_after(round)`, `round_function`, `key_schedule`,
  S-box, permutation, constants), and the helper list of section 4.9: ACT,
  branch number, bijectivity, ANF, ARX carry tracing, XOR-versus-modular
  difference conversion, carry probability, key-schedule helpers, mode
  helpers, search templates and stream-cipher helpers.
- Implement `search` scripts with solver host calls (native pure-Rust SAT/MILP
  where available, plus solver backends) and model/witness extraction.
- Ship the reference recipes that use the helpers: DES weak/semi-weak keys and
  the complementation property, 2DES/3DES meet-in-the-middle, AES S-box and
  integral (Square) property check, GCM nonce-reuse polynomial root finding,
  Poly1305 one-time-key reuse forgery, ChaCha nonce-reuse keystream recovery,
  stream-cipher linear complexity and correlation helpers.
- Reference search scripts:
  - differential trail search on a small SPN (and a known suboptimal trail is
    found);
  - differential trail search on an AES-like 4-round toy and active S-box lower
    bound with certificate;
  - linear trail search with correlation/weight accounting;
  - impossible-differential search;
  - boomerang/BCT or division-property sample;
  - invalid/impossible trail claims are rejected by a native checker;
  - timeout/inconclusive result is classified correctly.
- Solver proof/certificate checking: LRAT/SMT proof checker gate; no unchecked
  solver stdout can be `verified`.
- Differential/linear scripts produce concrete pairs/quartets where applicable
  and replay them against the actual `.oven` cipher under evaluation.

Acceptance: all symmetric fixtures pass, controls demonstrate that clean
ciphers are not falsely `BURNT`, and solver proofs are checked independently.

### Phase 6 -- External script protocol (Python/Sage/Magma/etc.)

- Versioned request/response schema and reference `tools/py_runner.py` /
  Sage wrapper; documented `oven attack --script path.sage`.
- Subprocess isolation, scrubbed env, timeout/memory limits, no network by
  default; capability manifest and tool/version recording.
- External findings/witnesses are `external_unverified` until native replay or
  certificate checking; tests for fake claims, malformed JSON, crashes,
  timeouts, huge output, path traversal, environment probing.
- One example external Sage script for a lattice/HNP or differential search
  with a natively checkable witness; one pure Python heuristic script.

Acceptance: external fixtures behave; no external output can directly produce
`BURNT`; digests and tool versions appear in JSON/receipts.

### Phase 6B -- Ecosystem adapters, import/migration, and ergonomics

- Ship a pip-installable Python package and Jupyter/REPL helpers that call
  the workbench host protocol and emit/reuse `.oven` attack suites. Add Sage
  helper bindings for groups, finite fields, S-boxes, LLL/BKZ/fpylll,
  lattice-estimator-compatible parameter records.
- Implement solver-neutral adapter interfaces and pinned-version backends
  (SMT, SAT, MILP, lattice, estimators), with structured model/witness/proof
  extraction and certificate checking; keep pure-Rust native paths primary.
- Add model extraction/import skeleton for implementation code and existing
  models (BONC-style extraction patterns, CLAASP/CryptoSMT/sbox-milp model
  interchange, C/Rust/LLVM via external tools, `.oven` target import). Emit a
  checked model + digest + provenance report; include an `oven import`
  scaffold that produces a compilable `.oven` target/suite.
- Add export adapters: Sage, SMT-LIB, CNF/DIMACS, LP/MPS, LaTeX; protocol model
  export/import to reference tools for a declared supported fragment with
  translator validation and an explicit unsupported-construct matrix;
  attack-trace back-translation into the canonical schema and native replay.
  Imported structured failure diagnostics (failed goal/unproven lemma) are stored
  as untrusted proof-gap artifacts, never refutations. Add a curated common
  equational/property library and backend support matrix; arbitrary user-defined
  theory translation across tools is not claimed.
- Add test-vector/implementation hooks (Wycheproof, NIST ACVP/CAVP, KATs,
  optional Kani/CBMC/SAW/Jasmin/etc. adapters through the external protocol).
- Add the native classical/statistics helper pack (language models, chi-square,
  IoC, entropy, mutual information, autocorrelation, Kasiski/Friedman, crib
  dragging, substitution hill-climbing/MCMC, affine/linear solvers, classical
  cipher simulators, randomness screens, confidence intervals, null models,
  multiple-testing correction) and the hash/MAC/KDF, number-theory/EC/ZK and
  RNG helper packs from section 4.9. Every result carries its evidence class;
  statistics never become `BURNT`.
- Add reproducible artifact bundle format, pinned-environment/CI recipe,
  run caching, parallel sweep runner, and migration recipes/benchmarks.
- Document the adoption ladder: journal/notebook import -> hybrid external
  backend -> native `.oven` suite, with side-by-side worked examples.

Acceptance: interop fixtures (`i*`) pass; Python package/Sage example works
offline; imported models match source behavior on a test corpus and extraction
mismatches are rejected; no external export path bypasses evidence/replay;
the documented native `.oven` path covers the reference workflows without
requiring external installs, except explicitly optional solver/literature
integrations; the statistical and classical helpers produce their declared
evidence classes and pass the negative controls; helper outputs cannot reach
`BURNT` without the replay kernel.

### Phase 7 -- CLI, bake, diagnostics, docs, and compatibility

- Wire commands/flags and JSON/SARIF surfaces; horizon receipt updates.
- Update `docs/guide/06-cryptanalysis-and-bench.md`, CLI help, diagnostics
  registry, and a new "Writing cryptanalysis scripts" guide page with worked
  examples plus a "Migrating from Python/Sage/other tools" page and migration
  recipes for the high-value workflows.
- Keep legacy `detector` / `attack_model` / `--plugin` working with deprecation
  notes where replaced.
- Ensure `oven bake` interaction rules (section 4.7) and verdict aggregation
  match spec 16/17 contracts.

Acceptance: docs example tests run; CLI golden tests; `oven bake` fixtures for
verified-attack-blocks-claim and heuristic-does-not-block-claim.

### Phase 7B -- Historical attack replication benchmark and workload matrix

- Build the historical corpus layout in section 7.5 (`fixtures/historical/`):
  each entry has primary-source citations, a `.oven` target model, an attack
  suite/script, a fixed-version control, and a README stating model fidelity,
  assumptions, expected replication level, and out-of-scope notes.
- Run each entry through `oven attack ... with ...` and classify the result as
  `replicated_native`, `replicated_adapter`, `model_only`, `out_of_scope`, or
  `failed_to_replicate` with reason. Never label an unverified or partial
  reproduction as replicated.
- Implement the fixed-control rows so every historical broken version has a
  corresponding repaired version that resists the same attack on the same
  model; controls must stay clean.
- Validate the reference workload matrix (section 7.4): run each workload
  end-to-end, record time/tool/dependency/evidence class, and update
  `reports/workload-matrix.md` with pass/fail and limitations.
- Build the selected proof-audit flaw cross-corpus (section 7.6) from spec 17
  `flaw_*` notes and standard broken proofs as `.oven` dossiers/targets, with
  verified citations, expected audit-outcome classes, fixed controls, and
  model-fidelity notes; run them through the dossier/obligation bridge and
  report honest `model_only`/`unsupported`/`out_of_scope` entries.
- Ship the worked recipe suite: Caesar/Vigenere/substitution, ECB/CBC/GCM
  nonce reuse, ECDSA nonce reuse, RSA padding oracle, DES weak keys and 2DES
  MITM, ChaCha nonce reuse, Poly1305 one-time-key reuse, hash length
  extension, weak Fiat--Shamir, and one view-based protocol recipe. Each recipe
  states command, view or threat model, expected evidence class and the
  negative control.
- Produce `reports/historical-replication.md` with the scoreboard and model
  fidelity notes; run independent audit (section 8).

Acceptance: all selected historical rows classified; all in-scope broken
versions replicate with a verified witness/trace under the declared threat
model; all fixed controls clean; no `failed_to_replicate` hidden; workload
matrix target met (section 7.4); citations verified.

### Phase 8 -- Red team, fuzzing, performance, hardening

- Run the adversarial campaign in section 8 against the whole workbench:
  evidence escalation, replay bypass, TOCTOU, oracle leaks, sandbox escapes,
  nondeterminism, output injection, cache/registry poisoning, budget fail-open.
- Fuzz script parsers, external JSON protocol, solver-result decoders, and
  digest/certificate handling; nightly in CI once stable.
- Enforce lints: no name-based decisions in new core heuristics; no
  `unwrap_or(true)` / fail-open defaults on security paths; no shell
  interpolation of script-controlled text.
- Measure overhead of replay and script execution; set budgets and record
  them.

Gate **G-20-C**: external red-team/audit report at the end of the wave; every
reproduced finding becomes a fixture and reopens its wave.

### Phase 9 -- Cleanup, full validation, docs, release

- Re-run full test suite, correctness suite, examples, spec 16/18 manifests,
  new manifest, and Lean/kernel checks. Record verdict changes.
- Cleanup dead code and update docs/compatibility notes.
- Final report: what is implemented vs planned, fixture counts, audit findings,
  known limitations, versioned script protocol.

Gate **G-20-D** (final external review): audit + red-team on the final commit;
user approval before closing.

---

## 6. Literature review plan

Phase 0 produces `literature/notes.md` and `literature/bib.md`. Every source
must be read from the original paper/tool documentation/repository; no claims
from memory or secondary summaries. For each source record: what it automates,
input language/model, soundness/trust assumptions, limits, licence, and what
ProofOven should borrow or explicitly not borrow.

Tracks and starting sources (verify exact titles/versions/links when writing
notes):

1. **Computer-aided cryptographic proofs (computational model)**
   - EasyCrypt: game-based relational proofs, code-based games, its examples
     for ElGamal/DDH and symmetric encryption.
   - CryptoVerif: computational game sequences, DDH/library support, online
     demo vs local tool, resource limits.
   - SSProve / CertiCrypt / F* crypto frameworks as design references.
   - Squirrel (computational-model protocol proof assistant), SSProve
     (state-separating proofs in Rocq/Coq).
   - Questions: how do they model games, adversary oracles, bounds,
     soundness, and proof-checking independence? What is their trusted base?

2. **Symbolic protocol verification**
   - ProVerif (Horn clauses), Tamarin (MSR), Verifpal, DeepSec, SAPIC+.
   - One-model-many-tools design (SAPIC+ translations to Tamarin/ProVerif/
     DeepSec), attack-trace formats, and translator soundness arguments.
   - What do they assume (Dolev-Yao, perfect crypto), what properties can be
     stated, how are attack traces represented/replayed, and how can scripts
     author custom equational theories/properties?

3. **Automated symmetric cryptanalysis and solver tooling**
   - Biham-Shamir differential cryptanalysis; Matsui linear; Wagner boomerang;
     Knudsen impossible differentials; Todo division property; automated
     differential-linear trail search literature.
   - MILP-based trail search literature (e.g. Mouha et al. 2011 and follow-ups)
     and SAT/SMT-based search.
   - CryptoSMT, CLAASP (Sage-based library and browser interface), sbox-milp
     (Mouha tools), BONC (implementation-oriented extraction of SAT/MILP/CP
     models for differential/linear/division-property analysis), CrypTool
     differential visualization as a usability reference.
   - Questions: model extraction from implementation code, weight/probability
     semantics, proof certificates (LRAT/SMT), witness replay, scalability,
     handling of ARX/SPN/Feistel/stream ciphers.

4. **Verified/constant-time implementation and side-channel tools**
   - Cryptol + SAW, F*, HACL*, Jasmin, Vale, Kani, CBMC, ctgrind, FaCT,
     Binsec, KLEE, dudect, leakage contracts.
   - What is out of scope for spec 20 (no side-channel verification in this
     spec; scripts may call constant-time checkers via external protocol only
     as future work).

5. **Cryptanalysis workbench / attack-description languages and DSLs**
   - Existing attack-script frameworks, model checkers, puzzle/CTF solvers,
     SageMath, `cry` (SageMath/Python S-box toolkit), SageCell/Jupyter
     workflows, SMT/lattice APIs; what makes an attack DSL usable for
     cryptographers vs a toy plugin format.
   - Python/Sage package design, notebook integration, data exchange, and
     migration from notebooks to reproducible scripts.

6. **Misuse analysis, standards, test vectors, and metrics**
   - Cryptographic API misuse static analysis as prior art for dataflow
     heuristics: CryptoGuard, CogniCrypt/CrySL rules; what transfers to
     nonce/IV/key/policy analysis.
   - Project Wycheproof, NIST ACVP/CAVP, FIPS/RFC KAT vectors for regression
     and implementation edge cases.
   - Randomness screening tools: NIST SP 800-22, TestU01, PractRand,
     Dieharder (diagnostic only; never a security proof), NIST SP 800-90B
     where applicable.
   - Evaluation methodology for false positives/negatives, advantage
     measurement, replay determinism, and migration/usability benchmarks.

The literature review must end with a design-decisions table: adopt / avoid /
defer, with reasons tied to ProofOven's trust boundary.

---

## 7. Test suite and oracle plan

Everything is fixture-driven and runnable without external network access.
Each fixture row lists id, path, invocation, expected evidence class/pattern,
and whether the row is a bug-repro, control, or invariant. `run_fixtures.py`
exits non-zero while any required row fails.

### 7.1 Fixture families

| Prefix | What it tests | Examples / expected |
|---|---|---|
| `h*` | Static heuristics and dataflow | `kf01`-style stdlib OTP reuse, user scheme reuse, helper/alias/comprehension reuse; long-term key + fresh IV control clean; protocol-level renamed recv clean; manual-round reuse flagged |
| `d*` | Dynamic attacks | Saffron CCA rerandomization verified `BURNT`; two-time pad; Schnorr nonce reuse; RSA blinding; deterministic encryption; Vigenere/Caesar; honest AES-GCM and random cipher controls never verified `BURNT` |
| `p*` | Attack suites and value ranges | `oven attack target.oven with suite.oven`; qualified selector resolution (scheme param, protocol round/input, sample site); finite set, range, slice, distribution, boundary set; exhaustive vs sampled; Cartesian and coupled cases; success profile; out-of-domain probe cannot `BURNT`; unknown/ambiguous/derived selector errors; budget overflow inconclusive; suite digest + provenance in JSON/receipt; CLI `--param` override recorded |
| `s*` | Solver/search scripts | toy SPN differential trails; AES-like active S-box bound + LRAT; linear trail; impossible differential; boomerang/division sample; invalid trail rejected; timeout = `INCONCLUSIVE` |
| `x*` | External protocol | Sage/Python script success, fake success, bad JSON, crash, timeout, large output, path traversal, env/network attempt, missing tool version |
| `hist*` | Historical attack replication | `fixtures/historical/` entries from section 7.5: broken model produces expected verified witness/trace/class, fixed control clean, citation/fidelity metadata present, status class matches; `out_of_scope`/`model_only` rows never reported as replicated; no live target/network |
| `o*` | Proof-derived obligations, bounded refutation, and model checks | proof-audit/dossier fixtures map proof holes to attack obligations; bounded finite/exact counterexample or violation checks yield verified `REFUTED`; proof-gap/failed external proof stays `PROOF-GAP`/inconclusive; out-of-budget search is `INCONCLUSIVE`; model/assumption mismatch is diagnosed; controls clean |
| `tr*` | Canonical symbolic traces and replay validation | valid protocol trace imports and replays under declared view; malformed/forged/unreplayable/model-mismatch traces rejected; minimised trace preserves witness semantics; no trace path bypasses native validation/replay |
| `i*` | Interop, extraction, migration | Python package round-trip; Sage helper/notebook-generated suite; solver adapter model/witness/proof extraction; BONC/CLAASP-style model import with checked digest; wrong extractor rejected; `oven import` scaffold compiles and matches source; export Sage/SMT-LIB/CNF/LP/LaTeX round-trip; protocol model export status mapping; attack-trace back-translation replayed; Wycheproof/ACVP/KAT hook; offline pinned artifact bundle; native `.oven` examples need no optional external install |
| `t*` | Trust boundary / replay kernel | script emits `BURNT`/advantage/witness with no replay; script reports fake advantage; target digest changes between claim and replay (TOCTOU); replay on fresh random inputs fails; fixed-probe special-casing; oracle leak; budget tampering; duplicate script/registry shadowing |
| `m*` | Metamorphic / invariance | rename variables/functions/schemes, alias wrappers, reorder independent statements, add comments/whitespace/dead code: results unchanged in class (never promoted/demoted)? For dynamic probes results should remain same evidence class except where semantics truly change |
| `r*` | Regression corpus | existing `tests/`, `examples/`, correctness suite (69/69 baseline), spec 16 and 18 manifests: no unintended verdict changes; explicit reviewed diffs where intended |

### 7.2 Runner and CI contract

- `specs/20-scriptable-cryptanalysis-workbench/tools/run_fixtures.py` uses the
  same format as specs 16/18 (`fixture, args, pattern, state`), with optional
  expected-class and invariant columns in a documented extended format.
- The runner is added to CI next to the spec 16 and 18 runners.
- Baseline before implementation: the runner reproduces every gap claimed in
  section 2; controls pass.
- After implementation: runner exits 0; all controls stay clean; any fixture
  count change is reviewed.
- `cargo test` for the new modules includes prompt-injection/fuzz/property
  tests; nightly fuzzing is wired where available.

### 7.3 Measurement and no-false-positive bar

- Positive attacks must report a measured advantage/success ratio or exact
  predicate, not a hard-coded `1.0` literal.
- Statistical candidate decisions use a pre-registered sample size and
  confidence level (or an exact computation) calibrated against a null model;
  no fixed magic threshold. Negative controls include random ciphertext, OTP
  with fresh randomness, fresh nonce, honest AES-GCM and the clean fixed
  version of every historical attack.
- Statistical results never become `BURNT`; every `BURNT` has a concrete
  witness accepted by the replay kernel's typed verifier under its declared
  view.
- Negative controls must produce zero verified witnesses.
- Every `BURNT` result in the entire corpus must be traceable to a replay
  verifier acceptance record; a corpus audit script enumerates this.
- Report false-positive and false-negative rates per fixture family in the
  final report, with budgets and seeds.

### 7.4 Reference cryptanalyst workload matrix

The plan's success is measured on concrete end-to-end workloads, not feature
lists. Classes:

- **Native-only:** completed with only `oven` and shipped language/runtime
  components; no external tool installation required.
- **ProofOven-primary:** driven by `oven` commands with full evidence/replay;
  optional external adapter allowed behind the workbench interface.
- **Out of scope / hook only:** not implemented in this spec; reachable via the
  external protocol and documented as such.

| ID | Reference workload | Minimum acceptance class | Primary path |
|---|---|---|---|
| W01 | Audit a protocol/scheme for nonce, IV, key, and randomness misuse, including visibility of intermediate values | Native-only | `heuristic` scripts over TypedIR/dataflow + declared views + suite ranges |
| W02 | Write and replay a dynamic attack (CCA malleability, two-time pad, Schnorr nonce reuse, textbook RSA) with a declared view | Native-only | `attack` scripts + explicit view + oracle runtime + replay verifier |
| W03 | Bind target variables (key/nonce/protocol input) to ranges and sweep | Native-only | `oven attack target.oven with attacksuite.oven` + `param` domains |
| W04 | Basic differential and linear trail search with concrete witness | Native-only | `search` script + pure-Rust SAT/MILP path; witness replay |
| W05 | Advanced symmetric families: differential-linear, impossible, boomerang, division property | ProofOven-primary (native path plus optional solvers) | Search SDK + solver adapters |
| W06 | Lattice/HNP/RSA/number-theoretic attack (e.g. hidden number, broadcast, weak RSA key) | ProofOven-primary (adapter allowed) | Script + Sage/fpylll/lattice-estimator adapters + native replay/check |
| W07 | Import a cipher/protocol from C/Rust/Python and analyze it without hand re-encoding | ProofOven-primary (adapter allowed) | Extraction adapter (BONC/CLAASP/SAW-style) -> checked `.oven`/model + digest |
| W08 | Symbolic protocol verification plus attack trace replay | ProofOven-primary (adapter allowed) | ProVerif/Tamarin/DeepSec adapter + native trace replay |
| W09 | Game-based proof with certificate (and optional external prover fragment) | Native-only core | ProofOven V3/Lean kernel; EasyCrypt/CryptoVerif optional adapter |
| W10 | Export protocol/model and back-translate an external attack trace | ProofOven-primary (adapter allowed) | Protocol exporters + trace back-translation + replay |
| W11 | Reproduce a published historical attack on a model and show repaired version resists | Native-only or ProofOven-primary | Section 7.5 corpus + fixed controls |
| W12 | Implementation, constant-time, side-channel, fault, or hardware audit | Out of scope / hook only | External tool adapter; documented limitation |
| W13 | Exploratory math/plotting/notebook work | ProofOven-primary (Python/Sage front end) | Python/Sage package calling ProofOven target/suite |
| W14 | Migrate a Python/Sage experiment or existing script into a native `.oven` suite | Native-only | `oven import`/scaffold + migration recipes + parity check |
| W15 | Inspect intermediate values through declared views and check transcript binding, domain separation and visibility (`sees`, `exposed_in_transcript`, `taint`) | Native-only | View/visibility SDK + protocol recipe scripts + replay under the same view |
| W16 | Classical/statistical analysis and RNG bias checks with calibrated candidates (Caesar/Vigenere/substitution, chi-square/IoC, PRNG state recovery and null controls) | Native-only | Statistics/classical helper pack + `statistical_candidate` evidence class + negative controls |
| W17 | Audit a structured proof dossier/hop graph and attempt refutation of a proof hole via bounded exact search or a spec 20 attack obligation | Native-only (bounded) | Proof dossier/hop graph + exact bound/violation checks + obligation bridge + replay |
| W18 | Import a symbolic protocol counterexample trace, independently validate/replay it natively, and minimise it | ProofOven-primary (adapter allowed) | Canonical trace schema + native trace validator/replayer + optional symbolic adapter |

**Measured targets (approved at G-20-A, provisional):**

- at least **14 of 18** workloads complete end-to-end with ProofOven as the
  primary driver;
- at least **11 workloads native-only**, including W01-W04, W09, W14-W17;
- exactly one declared out-of-scope workload (W12), reachable only via
  documented adapter hooks;
- every workload records exact command, wall time, tool versions/dependencies,
  evidence class, and limitations in `reports/workload-matrix.md`;
- no core workload (W01-W04, W09, W14-W17) may require an optional external
  dependency in its documented primary path.

If a workload misses its class at a gate, it is reported as a plan gap; do not
quietly reclassify it as adapter-only without user approval.

### 7.5 Historical attack replication corpus

Purpose: demonstrate that the workbench can reproduce attacks on **real-world
broken protocols and constructions** from the public literature, under an
explicit model and threat model, and that repaired controls resist the same
attack. This validates expressiveness, fidelity, and replay soundness against
known history instead of only synthetic fixtures.

**Scope and ethics.** All historical fixtures are offline, local, controlled
models with fake values and test vectors. No live hosts, network scanning,
real credentials, or operational exploit payloads are included. Attacks are
reduced to the minimal cryptographic/state-machine witness needed to validate
the model. External tools remain sandboxed as in Phase 6.

**Definition of replication.** An entry counts as replicated only when:

1. the README cites the primary publication/source (paper/RFC/CVE) and states
   the exact property broken, threat model, assumptions, and abstraction gaps;
2. the target model faithfully represents the relevant vulnerable behavior (or
   explicitly states the abstraction boundary) and is independently reviewed;
3. ProofOven (native or adapter-backed) produces the expected verified result:
   an indicator/witness (recovered key/plaintext, distinguishing advantage,
   accepted forged message, padding-oracle signal, symbolic attack trace,
   or replayable concrete transcript) with evidence class matching the claim;
4. replay/verification is independent (native replay verifier, checked solver
   certificate, or checked symbolic trace);
5. the **fixed control** (repaired version/parameter) does not reproduce the
   attack under the same threat model;
6. an entry that cannot be reproduced is recorded as `model_only`,
   `out_of_scope`, or `failed_to_replicate` with the reason; it is never
   silently dropped or claimed as replicated.

**Replication status classes:**

| Class | Meaning |
|---|---|
| `replicated_native` | ProofOven-only target + suite produce a verified witness/trace |
| `replicated_adapter` | External tool/extractor produces model/witness/trace; ProofOven checks/replays it |
| `model_only` | Target/model exists and is reviewed, but no reproduced attack witness yet |
| `out_of_scope` | Requires unavailable/unsupported work (e.g. large-scale collision search, hardware/memory bug) or violates model boundary; reason documented |
| `failed_to_replicate` | Attempted and not reproduced; reason and fidelity analysis documented |

**Fixture layout:**

```
fixtures/historical/<id>/
  README.md          # primary citations, broken behavior, model/threat, gaps
  target.oven        # vulnerable target model (or adapter target)
  suite.oven         # attack suite (or external script reference)
  fixed.oven         # repaired control model
  result.toml/row    # expected class + manifest entry
```

**Initial candidate corpus** (each row is triaged in Phase 0/1; exact selection
approved at G-20-A):

| ID | Historical attack | Starting source(s) | Likely path | Notes / control |
|---|---|---|---|---|
| HIST-01 | Caesar / Vigenère key recovery | classical literature | native-only | calibration; fixed control is unbreakable in model |
| HIST-02 | 3-round Feistel CCA distinguisher (Luby-Rackoff) | Luby-Rackoff 1988 | native-only | existing BRK-21-CCA fixture lineage; 4-round control |
| HIST-03 | ECB repeated-block distinguisher | ECB mode literature | native-only | repeated block control with randomized mode |
| HIST-04 | Two-time pad / reused one-time mask | historical/classical | native-only | fresh-pad control |
| HIST-05 | Needham-Schroeder public-key MITM | Lowe 1995 | symbolic native/adapter | fixed version NSL resists |
| HIST-06 | Denning-Sacco key-distribution attack | Denning-Sacco | symbolic native/adapter | timestamp/trust fix control |
| HIST-07 | Unauthenticated Diffie-Hellman MITM | classic | symbolic native/adapter | authenticated DH control |
| HIST-08 | DSA/ECDSA nonce reuse key recovery | Sony PS3 / fail0verflow 2010; standard DSA literature | native dynamic + range sweep | fresh-random-nonce control |
| HIST-09 | Bleichenbacher 1998 / ROBOT 2017 RSA PKCS#1 v1.5 padding oracle | Bleichenbacher 1998; Böck et al. 2017 | native dynamic oracle or adapter | constant-time/valid-padding fixed control |
| HIST-10 | Vaudenay 2002 CBC padding oracle / POODLE 2014 | Vaudenay 2002; Möller et al. 2014 | native dynamic oracle/trace | authenticated encryption fixed control |
| HIST-11 | AES-GCM nonce reuse authentication-key recovery ("forbidden attack") | Joux 2006 | native algebraic/search | fresh-nonce fixed control |
| HIST-12 | WEP RC4 IV reuse / FMS attack | Fluhrer-Mantin-Shamir 2001 | adapter or native toy model | fresh-IV/RC4-replacement control; state abstraction noted |
| HIST-13 | ROCA weak RSA keys | Nemes et al. 2017 | adapter number-theory | non-ROCA key generation control |
| HIST-14 | Håstad broadcast / common modulus / Wiener small-d | Håstad 1988; Wiener 1990 | adapter/native number-theory | properly padded/large-d control |
| HIST-15 | Debian OpenSSL predictable PRNG keys (2008) | CVE-2008-0166 / Debian advisory | heuristic/model (native or adapter) | proper-CSPRNG control; scope-limited if only heuristic |
| HIST-16 | Sweet32 64-bit block birthday collision | Bhargavan-Leurent 2016 | native statistical/birthday model | 128-bit-block control |
| HIST-17 | MD5/SHA-1 collision-based attacks | Wang 2004; SHAttered 2017 | out_of_scope or external artifact adapter | do not fake collision search; report as out_of_scope/model_only initially |
| HIST-18 | KRACK WPA2 key reinstallation | Vanhoef-Piessens 2017 | adapter stateful symbolic (Tamarin/DeepSec) | patched handshake control; model abstraction reviewed |
| HIST-19 | Dual_EC_DRBG backdoor | Checkoway et al. 2014 | out_of_scope/model_only unless feasible | document model boundary |
| HIST-20 | Heartbleed memory disclosure (2014) | CVE-2014-0160 | out_of_scope (implementation memory bug) | demonstrates correct boundary: not a protocol-crypto model attack |
| HIST-21 | DES weak/semi-weak keys and complementation; 2DES/3DES meet-in-the-middle | DES/2DES literature (verify primary sources in Phase 0/1) | native search + recipe | 3DES with sufficient keying control; no cheap key recovery |
| HIST-22 | Poly1305 one-time-key/nonce reuse tag forgery | Poly1305 (Bernstein 2005) and reuse literature (verify) | native algebraic | fresh one-time-key control |
| HIST-23 | ChaCha/AES-CTR nonce reuse keystream reuse | ChaCha (Bernstein 2008); CTR mode literature | native dynamic + recipe | fresh-nonce control |
| HIST-24 | Merkle--Damgård length extension on a naive hash MAC | Merkle 1989; Damgård 1989; length-extension literature | native recipe (hash helper) | HMAC/fixed control |
| HIST-25 | Weak Fiat--Shamir / Frozen Heart transcript omissions | Bernhard--Pereira--Warinschi 2012; Frozen Heart disclosures 2022 | native heuristic/recipe over views | domain-separated, full transcript control |

**Corpus targets (provisional, approved at G-20-A):**

- every candidate row triaged with citation/model/fidelity review;
- at least **12** entries `replicated_native` or `replicated_adapter` by final
  gate, including at least **6 native-only**;
- at least **4** adapter-based reproductions with native replay/verification;
- every replicated entry has a clean fixed control;
- all remaining entries explicitly `model_only`/`out_of_scope` with reasons,
  including honest boundary examples (HIST-17/19/20);
- independent audit verifies citations, model fidelity, and no fake/overstated
  replication. The scoreboard is published in
  `reports/historical-replication.md`.

Add `hist*` manifest rows alongside `h*`/`p*`/`s*`/`i*` rows so the CI runner
tracks historical replication and fixed controls permanently.

### 7.6 Proof-audit flaw cross-corpus

A selected subset of the spec 17 `flaw_*` literature cases and standard broken
proofs is transcribed, in cooperation with spec 21, into `.oven` proof
dossiers/hop graphs with a target model, verified citations, model-fidelity
notes, a fixed control, and an expected audit outcome class. Outcome classes
are: `refuted_native` (kernel-checked exact finite counterexample or bound
violation), `refuted_by_attack` (spec 20 replayed witness), `proof_gap`
(unproved admitted hop/obligation), `model_only`, `unsupported`, and
`out_of_scope`. The corpus is offline/local, never claims automated
understanding of paper prose, and maps `proof_gap`/model failures honestly
rather than overstating replication. Fixture rows use `o*`/`hist*`.

---

## 8. Red-team and audit plan

This follows spec 17's model: exploration, plan approval, oracles first,
implementation waves, internal adversarial review, external independent review,
cleanup.

### 8.1 Roles

- **Orchestrator implementer** owns waves, reproduces every finding itself, and
  writes gate reports.
- **Independent auditors** (different model family/agent or human cryptographer)
  receive only the repository, the prompts in this folder, and a commit hash;
  they do not see implementer notes or uncommitted work. They reproduce findings
  with commands.
- **Red team** is adversarial: it tries to make ProofOven produce a wrong,
  deceptive, or unsound answer, or to bypass the trust boundary in the most
  mundane way.

### 8.2 External gates (stop for user approval)

| Gate | When | Review |
|---|---|---|
| G-20-A | After Phase 0 | Audit of baseline, literature notes, design; user approval |
| G-20-B | After Phase 1 | Audit of fixtures/corpus fairness and reproducibility |
| G-20-C | After Phase 7B (before/alongside Phase 8) | Red team + audit of the whole workbench, workload matrix, and historical replication scoreboard |
| G-20-D | After Phase 9 | Final audit + red team on the release commit |

At every gate: commit, record the commit hash, write
`reports/gate-<ID>.md`, reproduce every confirmed finding, add a fixture,
reopen the affected wave, and wait for approval.

### 8.3 Attack surfaces the red team must target

- **Evidence escalation:** heuristic/suspected/external_unverified results
  displayed or consumed as `BURNT`/verified; bake verdict manipulation.
- **Replay bypass:** accepting a witness without the separate replay verifier;
  replaying on fixed probes/seed; reusing the attack's claimed success; TOCTOU
  between target digest and replay; nonce/randomness reuse in fresh trials;
  witness that only works on a chosen challenge.
- **Oracle and sandbox:** secret leakage through oracle traces, environment,
  fault messages or timing; attack script reading target private state; external
  process network/file escape; resource exhaustion accepted as no-attack.
- **Name/string regressions:** variable/function/scheme renaming evading
  heuristics; abort strings matching heuristics; comments/strings influencing
  detectors; AST path tricks.
- **Solver trust:** unverified SAT/MILP/SMT/LRAT output accepted; unchecked
  model; tampered proof certificate; solver version drift; `UNSAT`/timeout
  mis-mapping.
- **Obligation/refutation bridge:** tampered obligation/model/statement/view
  digest; proof-gap or failed external proof shown as `REFUTED`; attack target
  miscompiled to the wrong game/oracle/view; bounded search accepted beyond
  budget; fabricated or unreplayed counterexample.
- **Symbolic trace validation:** trace validator sharing trusted code with an
  untrusted parser/exporter; trace skipping the declared view or digest; trace
  minimisation changing witness semantics; protocol exporter silently dropping a
  construct/theory; common equational-library mismatch.
- **Protocol/integration:** JSON schema confusion, duplicate IDs, Unicode/control
  characters in script output, output injection into Lean/LaTeX/SARIF/shell,
  path traversal in run directories, registry shadowing/duplicate scripts,
  cache poisoning.
- **Compatibility:** old `detector`/`attack_model`/`--plugin` users broken;
  prior spec 16/18 fixtures silently changed; example regressions.
- **Interop and extraction:** Python/Sage front end bypassing evidence/replay;
  extractor silently changing widths/rounds/endianness/moduli/semantics;
  solver status/version spoofing; fake proof certificates; malicious model
  import; trace back-translation spoofing; test-vector/RNG hook misuse;
  artifact bundle/cache/lockfile tampering; optional dependency becoming
  mandatory for core workflows.
- **Adoption drift:** docs/examples making an external tool the primary path;
  migration recipes or native-parity claims not reproducible.
- **Historical replication fidelity:** toy/abstracted models that omit the
  condition making the protocol broken, fabricated citations, no fixed control,
  overstating `model_only` as replicated, cherry-picked parameter regimes, or
  placing live-network/exploit payloads in fixtures. Auditors check citations,
  model assumptions, fixed controls, and scoreboard honesty.
- **Workload gaming:** choosing only easy workloads or reclassifying failures
  from native to adapter/out-of-scope without user approval at G-20-A/G-20-C.

### 8.4 Prompts

`prompts/audit_prompt.md` and `prompts/red_team_prompt.md` are the independent
review prompts, adapted from spec 17's audit/red-team model for this workbench.
They require: read-only repository, commands reproduced with real output,
verifiable citations only, no re-reporting known fixed items except as
regressions, and a structured findings report with file/line, repro command,
class, severity, and suggested gate disposition.

---

## 9. Deliverables and file layout

```
specs/20-scriptable-cryptanalysis-workbench/
  plan.md
  prompts/
    audit_prompt.md
    red_team_prompt.md
  literature/          (created in Phase 0)
    notes.md
    bib.md
  reports/             (created in Phase 0+)
    baseline.md
    design.md
    workload-matrix.md
    historical-baseline.md
    historical-replication.md
    gate-20-a.md ...
  fixtures/            (created in Phase 1)
    suites/            (attacksuite.oven examples and bindings)
    historical/        (section 7.5 corpus entries)
    proof-audit/       (section 7.6 dossier/target entries)
    traces/            (canonical symbolic trace fixtures)
    workloads/         (section 7.4 end-to-end workload scripts)
  manifest.tsv
  tools/
    run_fixtures.py
    py_runner.py
  migration/          (migration recipes, benchmarks, adoption ladder)
```

Interop deliverables outside the spec folder (final names in Phase 0 design):

```
python/              (pip-installable proofoven package, Jupyter helpers)
adapters/            (solver, extraction, protocol, test-vector adapters)
```

v1 adapter/reference targets (names verified in Phase 0 literature review):
Python/Sage package; Z3/cvc5/Bitwuzla/STP; CaDiCaL/Kissat/CryptoMiniSat;
Gurobi/SCIP/HiGHS/OR-Tools; fplll/fpylll, lattice-estimator; CLAASP/CryptoSMT/
sbox-milp/BONC-style model interchange; EasyCrypt/CryptoVerif/ProVerif/Tamarin/
DeepSec/Squirrel/SSProve; Cryptol+SAW/Kani/CBMC/Jasmin/F*/HACL*; Wycheproof,
NIST ACVP/CAVP, SP 800-22/TestU01/PractRand/Dieharder hooks. Optional adapters
must not be required for the core native workflow.

Proposed code areas (final crate/module names decided in Phase 0 design):

- `proofoven-cryptanalysis/src/workbench/` -- script manifests, registry,
  evidence model, external protocol.
- a separate replay verifier module/crate that does not depend on attack-script
  execution.
- `proofoven-ir/src/query/` (or SDK facade) -- IR/dataflow queries.
- `proofoven-eval` -- oracle harness and fresh-instance replay hooks.
- `proofoven-cli` -- `oven check/attack/bake` integration, imports/exports,
  JSON/SARIF, receipts.
- `std.cryptanalysis` (`.oven` SDK bindings) -- script-visible host services,
  only if the design keeps runtime semantics sound.
- `proofoven-cryptanalysis/src/adapters/` -- solver, protocol, test-vector, and
  extraction adapter interfaces.
- `python/` (pip-installable Python package + Jupyter/Sage helpers) and
  `adapters/` (optional external adapter scripts/binaries) -- thin front ends
  that call the canonical `.oven` workbench.
- `docs/guide/06-cryptanalysis-and-bench.md`, CLI help, diagnostics registry,
  new guide page, migration guide, and literature-linked example corpus.

---

## 10. Exit criteria

1. `python3 specs/20-scriptable-cryptanalysis-workbench/tools/run_fixtures.py
   [oven]` exits 0 on a release build; baseline gaps were reproduced first and
   documented.
2. All fixture families in section 7 pass, with zero verified false positives
   on controls. Every `BURNT` in the corpus has a replay acceptance record.
3. A user can write and run a new `.oven` heuristic, a dynamic attack with an
   oracle and a declared view, and a differential-trail search without editing
   compiler code. The view is recorded in the witness and replay uses the same
   view. A statistical or classical helper produces a `statistical_candidate`
   with its calibration and never `BURNT`.
4. A user can define a scheme/protocol target and a separate attack suite, run
   `oven attack <target.oven> with <attacksuite.oven>`, bind target variables
   by resolved selector, and sweep declared value ranges with recorded
   domains, coverage, assignments, and evidence classes.
5. A user can run a Python/Sage external script through the documented
   protocol; unverified external output cannot become `BURNT` or affect a proof
   verdict. Every `BURNT` is accepted by a typed replay-kernel verifier bound
   to the target, script and view digests.
6. No substring/name-based decision in new workbench code or ported scripts;
   lints/gates enforce fail-closed budgets, fresh random probes, and measured
   advantage.
7. Spec 16 and 18 manifests and the existing correctness/examples suites retain
   their expected results (or every changed verdict is reviewed and recorded).
8. Full docs and CLI/JSON/SARIF/error-message consistency pass the parity
   checks; no undocumented script surface.
9. Interop/migration acceptance: a Python/Sage package can load a `.oven`
   target and invoke the canonical `.oven` suite workflow; at least one solver
   adapter and one model-import adapter produce checked models with digests;
   protocol export/import and trace back-translation fixtures pass; Wycheproof/
   ACVP/KAT hook works offline; reference workflows complete natively in
   `.oven` without mandatory external installs.
10. **Workload matrix:** section 7.4 targets are met and published in
    `reports/workload-matrix.md` (at least 14/18 ProofOven-primary, at least
    11 native-only including W01-W04/W09/W14-W17, W12 documented out-of-scope/hook
    only, no core workload requiring optional external installs), with exact
    commands/times/dependencies/evidence recorded.
11. **Historical replication:** section 7.5 corpus is fully triaged and
    published in `reports/historical-replication.md` (at least 12 verified
    `replicated_native`/`replicated_adapter` including >=6 native-only and >=4
    adapter-based, every replicated entry has a clean fixed control, all
    remaining entries explicitly `model_only`/`out_of_scope` with reasons, no
    failed/out-of-scope row hidden or overstated, citations and model fidelity
    independently audited).
12. Red-team findings at G-20-C and G-20-D are resolved or explicitly accepted
    as limitations with fixtures; audit reports are committed.
13. Final report states exactly what is experimental, what is verified, what is
    out of scope, how many reference workflows are native-only, historical
    replication and proof-audit scoreboards, and how to reproduce every
    acceptance number.
14. **Proof-derived obligations and bounded refutation:** a proof hole/dossier
    fixture maps to an attack obligation and either gets a replayed witness or a
    kernel-checked exact counterexample/bound violation (`REFUTED`), while
    proof gaps, failed external proofs, and heuristic findings never become
    refutations; bounded search exhaustion is `INCONCLUSIVE`.
15. **Canonical symbolic traces:** a valid imported protocol trace is validated
    and replayed natively under the declared view, and forged/unreplayable or
    model-mismatched traces are rejected; trace minimisation preserves the
    verified witness.
16. **Supported-fragment protocol export and libraries:** declared-fragment
    protocol export/import has translation digests and validation tests; a
    common equational/property library publishes its backend support matrix;
    outside-fragment constructs fail explicitly; native core workflows need no
    external tool install.
17. **Proof-audit cross-corpus:** selected spec 17 `flaw_*`/standard broken-proof
    entries are classified honestly (`refuted_native`, `refuted_by_attack`,
    `proof_gap`, `model_only`, `unsupported`, `out_of_scope`) with fixed
    controls and citations; no prose-understanding or overstated-replication
    claim is made.

---

## 11. Non-goals

- Autonomous cryptanalysis or an AI that invents new attacks as a trusted
  oracle. AI research assistants may later be added as script authors, outside
  the trust boundary.
- Breaking modern primitives or searching AES/P-256 key spaces beyond declared
  budgets.
- Turning heuristics into proofs. A `NO FINDING` from any script is never a
  security proof.
- Verifying native primitive implementations, side-channel resistance, or
  physical attacks in this spec. Abstract, model-only leak, fault and
  side-channel views are in scope and are labelled as such; real timing, cache,
  power or hardware measurements are not. (The SDK leaves room for external
  constant-time tools later.)
- Replacing EasyCrypt/CryptoVerif/Tamarin/ProVerif with native engines; spec 17
  governs reference-tool integration, and spec 20 adds adapters around the
  proofoven workbench rather than making any external tool the primary UI.
- Linking or vendoring GPL tools; external tools are separate processes.
- Network-backed services in the default flow; default runs are offline and
  reproducible.
- Implementing full implementation-verification or side-channel toolchains in
  this spec; adapters/hooks only, with external tools invoked separately.
- Building a new symbolic protocol engine inside the workbench. `view(public)`
  uses the existing Horn/MSR/diff services or the reference engines from spec
  17/21; if none is available the view is unavailable and labelled.
- Turning runtime taint into a new language-level type system. The workbench
  exposes IR dataflow queries and transcript provenance; a true runtime taint
  tag would be a semantic-core change outside this spec.
- Statistical or heuristic results reaching `BURNT` without a concrete witness
  accepted by the replay kernel, or a helper's output deciding a verdict on
  its own.
- Requiring Sage, Python, Gurobi, GPL tools, or any optional backend for the
  core native `.oven` workflow (heuristic scripts, dynamic attacks, suite
  ranges, differential trail basics, replay).
- Live-network exploitation, scanning real hosts, real credentials, or
  weaponized exploit payloads in historical/historical-style fixtures. Historical
  replication uses offline local models and minimal cryptographic witnesses
  only.
- Claiming a historical attack is "replicated" without a verified witness/trace
  and a clean fixed control; model-only/out-of-scope entries stay explicitly
  labelled.
- Parsing or semantically understanding arbitrary informal paper proofs,
  PDFs, or LaTeX prose; extracting a hop graph from free text; or claiming an
  informal proof invalid without a formalized obligation and a machine-checked
  counterexample/exact violation or an explicit proof gap.
- General arbitrary-reduction validity checking, asymptotic/complexity proof
  checking, or native forking/rewinding, UC/AsyncUC, H-coefficient,
  indifferentiability, QROM/O2H, AGM/GGM, and lattice-reduction proofs; these
  remain Tier 3 reference-tool territory via spec 21 adapters.
- Building a new general symbolic protocol engine or arbitrary user-defined
  equational-theory translation across external tools; use existing symbolic
  services, bounded trace validation/replay, and a fixed supported-fragment
  common library.
- Treating a failed external proof, proof script, timeout, or proof gap as a
  refutation of the theorem.

---

## 12. Risks and mitigations

| Risk | Mitigation |
|---|---|
| Scripts become a way to smuggle unsound `BURNT` | Separate replay kernel + evidence classes; scripts cannot emit proofs; all fixture/negative controls |
| Authoring API is too weak for real cryptanalysis | Phase 0 literature review and examples; Phase 3-5 build from concrete differential/nonce/RSA/CCA scripts, not toy-only demos |
| API churn breaks scripts | Versioned protocol, digest/version manifest, deprecation path for legacy plugins; script smoke suite |
| External tools add supply-chain/complexity | Separate process, minimal JSON, version pinning, crypto/tool provenance; GPL invoked as subprocess only |
| Solver results accepted without proofs | Native replay/checker gate; LRAT/SMT proof checking; otherwise `external_unverified` |
| Existing spec 16/18 work conflicts | Explicit ownership boundaries; reuse freshness/IR APIs; CI runs all three manifests |
| Bound variables change target semantics or accept out-of-domain assignments as `BURNT` | Resolved selectors + type/domain admission checks; provenance and assignment in replay; out-of-domain probes are warnings; suites cannot alter target claims |
| Parameter sweeps turn into cherry-picked or silently truncated examples | Report domain cardinality, exhaustive vs sampled mode, coverage and full success profile; explicit over-budget errors/inconclusive |
| Interop turns ProofOven into a thin wrapper and users never migrate | Native `.oven` workflow is canonical in docs/CLI; migration recipes and native-parity benchmarks; interop adapters optional; exit metrics track native-only reference workflows |
| Model extraction/translation silently changes target semantics | Checked models with digest + provenance; round-trip/differential tests against source; reject unverified extractor output; native replay of witnesses |
| External tool versions/availability break reproducibility | Pinned versions, artifact bundle/environment manifest, offline mode, explicit `ENGINE-UNAVAILABLE`/inconclusive classes, native fallbacks for core workflows |
| Scope explosion | Waves gated; Phase 0 design approves minimum viable surface (three script kinds, suite/range syntax, one reference each, one solver + one import adapter) before extensions |
| Usability/UX neglect limits adoption | Usability fixtures/workflows, Jupyter/Sage helpers, migration docs, TUI/trace explorer milestones, usability review at gates |
| Historical benchmarks become a toy demo rather than real validation | Primary-source citations, fidelity notes, independent audit, fixed controls, explicit model_only/out_of_scope classes, published scoreboard |
| Proof-derived obligations or traces are miscompiled/spoofed or over-trusted | Versioned digest-bound schemas; attacker data remains untrusted; independent native trace validator/replayer; spec 20 replay kernel; negative/fuzz fixtures |
| Native scope creeps into a proof assistant or symbolic-engine research program | Explicit non-goals and tiered scope; adapters only for advanced proof/symbolic work; native core limited to dossier/obligation/trace/evidence/bounded checks; gate approval required |
| New audit workflows become externally tool-dependent | Native core workloads W17 and dossier/trace/bounded checks run without external installs; missing tools produce explicit `UNSUPPORTED`/`ENGINE-UNAVAILABLE`; adapter optionality tested |
| Workload matrix self-graded or avoids hard cases | Provisional measured targets fixed in plan; baseline and per-gate status recorded; user approval required for reclassification |
| Performance/DoS | Declared budgets, timeouts, limits, fuzz tests, no uncontrolled external downloads |

---

## 13. Suggested order and size

Phase 0 (1-2 weeks) -> Phase 1 (1 week) -> Phase 2 (1-2 weeks) ->
Phase 3 (2 weeks) -> Phase 4 (2-3 weeks) -> Phase 4B (1-2 weeks) ->
Phase 4C (1-2 weeks for proof-derived obligations, canonical traces, bounded
checks) -> Phase 5 (2-4 weeks, solver work split by family) -> Phase 6 (1-2
weeks) -> Phase 6B (2-5 weeks for core adapters + migration + supported-fragment
protocol export/library; optional adapters incremental) -> Phase 7 (1 week) ->
Phase 7B (3-4 weeks for historical/proof-audit corpus + workload matrix) ->
Phase 8 (1-2 weeks) -> Phase 9 (1 week). Phase 5 can
overlap with Phases 6-7 after the evidence model is stable. Historical fixture
modeling can begin in Phase 1 and proceed incrementally. These are planning
estimates only; each gate re-estimates from measured fixtures.
