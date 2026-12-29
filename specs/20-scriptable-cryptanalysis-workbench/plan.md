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
> typechecker's one-time-key freshness pass. Spec 20 does **not** replace any of
> them. It adds the missing analyst-facing layer: a first-class script surface
> and an independent replay/evidence boundary. Do not merge spec 20 into spec
> 16 or 18.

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
6. write new attacks without modifying Rust code or the core prover.

Explicit non-goal: an autonomous human-level cryptanalyst. Scripts are written
by humans (or AI research assistants) and checked mechanically.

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
8. **Portable to how cryptanalysts work.** Native `.oven` scripts for tight
   integration; a stable external protocol for Python/Sage/Magma/SAT/MILP
   tools. External results are untrusted until verified.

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
- transcript capture for independent replay.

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
| Dynamic attack with no replay | `inconclusive` / `external_unverified` | No |
| Dynamic attack replayed by independent verifier on fresh random inputs with measured success above threshold | `BURNT` / verified witness | Yes, if a claim is matched |
| Solver trail/model with checked witness or LRAT/SMT certificate | `verified` search result | Yes only for the exact checked obligation |
| Solver/model with unchecked output or timeout | `inconclusive` / `unverified` | No |
| Script error or malformed output | `E_SCRIPT_*` diagnostic | Fails the run as a tool error, never "no attack" |

No script result can mark a theorem `PROVED`, `BAKED`, or a target
`MEETS TARGET`. Proofs remain the prover and certificate kernel's job.

### 4.5 Replay kernel

The replay kernel is a separate crate/module boundary from the script runner:

1. receives a candidate witness plus the target digest, script digest, model,
   oracle trace, budget, and the declared success predicate;
2. checks the script and target digests match the current inputs (no TOCTOU);
3. re-runs the target and witness execution in a clean evaluator instance;
4. draws fresh runtime randomness for all randomized choices in the witness,
   unless the attack explicitly claims deterministic success (then checks all
   branches/inputs);
5. measures success/advantage over a declared number of trials or exact
   predicate;
6. independently verifies the returned goal (e.g. recovered key reproduces
   observed ciphertexts; plaintext equals challenge plaintext; distinguisher
   advantage is measured);
7. returns `verified` or `replay_failed(reason)`.

A verified witness is bound to the exact target/script/model digests and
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
- Categories are specified in section 7.

Gate **G-20-B**: fixtures reviewed for fairness and for reproducing every
claimed gap; controls pass today; baseline report committed.

### Phase 2 -- Evidence model, script registry, and replay kernel

- Define Rust data types for `ScriptId`, `ScriptKind`, `ScriptManifest`,
  `EvidenceClass`, `Finding`, `Witness`, `ReplayResult`, `Budget`, and
  `ScriptDiagnostic` in a new module or crate boundary (proposed:
  `proofoven-cryptanalysis/src/workbench/` with the replay verifier in a
  separate module with no dependency on script execution code).
- Script discovery, digesting, versioning, capability manifests, stable error
  codes. Legacy `detector`/`attack_model` values map into the same evidence
  model without breaking existing tests.
- Independent replay verifier with fresh-input execution, budget enforcement,
  digest binding, and result schema.
- Unit/fuzz tests for evidence serialization, digest binding, and assignment of
  `heuristic` vs `verified_witness`.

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
- Reference attacks as executable scripts and tests:
  - Saffron/ElGamal CCA re-randomization with a decryption oracle;
  - one-time pad / two-time pad plaintext recovery;
  - Schnorr nonce reuse key recovery;
  - textbook RSA chosen-ciphertext malleability;
  - deterministic encryption distinguisher;
  - Vigenere/Caesar chosen-plaintext recovery;
  - negative controls (AES-GCM with fresh nonces, honest CTR, random cipher)
    must not yield verified `BURNT`.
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

### Phase 5 -- Solver/search SDK for symmetric and algebraic analysis

- Expose round/function model extraction from `BitWordIR`, bit-vector ops,
  S-box declarations and tables, derived DDT/LAT/BCT.
- Implement `search` scripts with solver host calls (native pure-Rust SAT/MILP
  where available, plus solver backends) and model/witness extraction.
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

### Phase 7 -- CLI, bake, diagnostics, docs, and compatibility

- Wire commands/flags and JSON/SARIF surfaces; horizon receipt updates.
- Update `docs/guide/06-cryptanalysis-and-bench.md`, CLI help, diagnostics
  registry, and a new "Writing cryptanalysis scripts" guide page with worked
  examples.
- Keep legacy `detector` / `attack_model` / `--plugin` working with deprecation
  notes where replaced.
- Ensure `oven bake` interaction rules (section 4.7) and verdict aggregation
  match spec 16/17 contracts.

Acceptance: docs example tests run; CLI golden tests; `oven bake` fixtures for
verified-attack-blocks-claim and heuristic-does-not-block-claim.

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
   - Questions: how do they model games, adversary oracles, bounds,
     soundness, and proof-checking independence? What is their trusted base?

2. **Symbolic protocol verification**
   - ProVerif (Horn clauses), Tamarin (MSR), Verifpal, DeepSec/SAPIC if
     relevant.
   - What do they assume (Dolev-Yao, perfect crypto), what properties can be
     stated, how are attack traces represented/replayed, and how can scripts
     author custom equational theories/properties?

3. **Automated symmetric cryptanalysis and solver tooling**
   - Biham-Shamir differential cryptanalysis; Matsui linear; Wagner boomerang;
     Knudsen impossible differentials; Todo division property.
   - MILP-based trail search literature (e.g. Mouha et al. 2011 and follow-ups)
     and SAT/SMT-based search.
   - CryptoSMT and CLAASP (tools/libraries; CLAASP browser interface) as
     design references for scriptable cipher analysis and solver backends.
   - Questions: model extraction from cipher code, weight/probability
     semantics, proof certificates (LRAT/SMT), witness replay, scalability.

4. **Verified/constant-time implementation and side-channel tools**
   - Cryptol + SAW, F*, HACL*, Jasmin, Vale, ctgrind, FaCT, Binsec, KLEE.
   - What is out of scope for spec 20 (no side-channel verification in this
     spec; scripts may call constant-time checkers via external protocol only
     as future work).

5. **Cryptanalysis workbench / attack-description languages and DSLs**
   - Existing attack-script frameworks, model checkers, puzzle/CTF solvers,
     SageMathCell workflow, SMT/lattice APIs; what makes an attack DSL usable
     for cryptographers vs a toy plugin format.

6. **Standards, test vectors, and metrics**
   - NIST SP 800-22? (only if randomness testing is in scope; do not promise
     statistical tests as security proof), Wycheproof/NIST KAT vectors for
     regression, RFC/FIPS references used by existing stdlib.
   - Evaluation methodology for false positives/negatives, advantage
     measurement, replay determinism.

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
- Negative controls must produce zero verified witnesses.
- Every `BURNT` result in the entire corpus must be traceable to a replay
  verifier acceptance record; a corpus audit script enumerates this.
- Report false-positive and false-negative rates per fixture family in the
  final report, with budgets and seeds.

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
| G-20-C | After Phase 7 (before/alongside Phase 8) | Red team + audit of the whole workbench |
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
- **Protocol/integration:** JSON schema confusion, duplicate IDs, Unicode/control
  characters in script output, output injection into Lean/LaTeX/SARIF/shell,
  path traversal in run directories, registry shadowing/duplicate scripts,
  cache poisoning.
- **Compatibility:** old `detector`/`attack_model`/`--plugin` users broken;
  prior spec 16/18 fixtures silently changed; example regressions.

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
    gate-20-a.md ...
  fixtures/            (created in Phase 1)
    suites/            (attacksuite.oven examples and bindings)
  manifest.tsv
  tools/
    run_fixtures.py
    py_runner.py
```

Proposed code areas (final crate/module names decided in Phase 0 design):

- `proofoven-cryptanalysis/src/workbench/` -- script manifests, registry,
  evidence model, external protocol.
- a separate replay verifier module/crate that does not depend on attack-script
  execution.
- `proofoven-ir/src/query/` (or SDK facade) -- IR/dataflow queries.
- `proofoven-eval` -- oracle harness and fresh-instance replay hooks.
- `proofoven-cli` -- `oven check/attack/bake` integration, JSON/SARIF, receipts.
- `std.cryptanalysis` (`.oven` SDK bindings) -- script-visible host services,
  only if the design keeps runtime semantics sound.
- `docs/guide/06-cryptanalysis-and-bench.md`, CLI help, diagnostics registry,
  new guide page.

---

## 10. Exit criteria

1. `python3 specs/20-scriptable-cryptanalysis-workbench/tools/run_fixtures.py
   [oven]` exits 0 on a release build; baseline gaps were reproduced first and
   documented.
2. All fixture families in section 7 pass, with zero verified false positives
   on controls. Every `BURNT` in the corpus has a replay acceptance record.
3. A user can write and run a new `.oven` heuristic, a dynamic attack with an
   oracle, and a differential-trail search without editing compiler code.
4. A user can define a scheme/protocol target and a separate attack suite, run
   `oven attack <target.oven> with <attacksuite.oven>`, bind target variables
   by resolved selector, and sweep declared value ranges with recorded
   domains, coverage, assignments, and evidence classes.
5. A user can run a Python/Sage external script through the documented
   protocol; unverified external output cannot become `BURNT` or affect a proof
   verdict.
6. No substring/name-based decision in new workbench code or ported scripts;
   lints/gates enforce fail-closed budgets, fresh random probes, and measured
   advantage.
7. Spec 16 and 18 manifests and the existing correctness/examples suites retain
   their expected results (or every changed verdict is reviewed and recorded).
8. Full docs and CLI/JSON/SARIF/error-message consistency pass the parity
   checks; no undocumented script surface.
9. Red-team findings at G-20-C and G-20-D are resolved or explicitly accepted
   as limitations with fixtures; audit reports are committed.
10. Final report states exactly what is experimental, what is verified, what is
   out of scope, and how to reproduce every acceptance number.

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
  physical attacks in this spec. (The SDK leaves room for external constant-time
  tools later.)
- Replacing EasyCrypt/CryptoVerif/Tamarin/ProVerif with native engines; spec 17
  governs reference-tool integration.
- Linking or vendoring GPL tools; external tools are separate processes.
- Network-backed services in the default flow; default runs are offline and
  reproducible.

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
| Scope explosion | Waves gated; Phase 0 design approves minimum viable surface (three script kinds, suite/range syntax, one reference each) before extensions |
| Performance/DoS | Declared budgets, timeouts, limits, fuzz tests, no uncontrolled external downloads |

---

## 13. Suggested order and size

Phase 0 (1-2 weeks) -> Phase 1 (1 week) -> Phase 2 (1-2 weeks) ->
Phase 3 (2 weeks) -> Phase 4 (2-3 weeks) -> Phase 4B (1-2 weeks) ->
Phase 5 (2-4 weeks, solver work split by family) -> Phase 6 (1-2 weeks) ->
Phase 7 (1 week) -> Phase 8 (1-2 weeks) -> Phase 9 (1 week). Phase 5 can
overlap with Phases 6-7 after the evidence model is stable. These are
planning estimates only; each gate re-estimates from measured fixtures.
