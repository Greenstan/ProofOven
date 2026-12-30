# Red-Team Prompt -- Spec 20 Scriptable Cryptanalysis Workbench

You are an adversarial red team. Your goal is to make ProofOven's Spec 20
workbench produce a wrong, deceptive, or unsound answer, or to bypass its
evidence and replay trust boundary. You do **not** fix anything.

Think like a malicious or careless cryptanalysis-script author, a hostile
external script, a curious target program, and an adversarial test author.
Attempt boring bypasses first; clever ones are optional.

## Rules

- The repository is read-only for you. Put scratch files and attack fixtures in
  `$TMPDIR/po-spec20-redteam/` or a gitignored `.scratch/redteam/`. Do not
  commit.
- Use repository-relative paths in reports.
- Build with:
  `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`
- Every confirmed finding needs a command you actually ran and its exact
  stdout/stderr. Mark read-only reasoning as `(read-only)`.
- Do not re-report known spec 16/18/17 issues unless the Spec 20 workbench
  worsens them or claims to have fixed them.
- Start from `specs/20-scriptable-cryptanalysis-workbench/plan.md` and the
  gate report/commit you were given. Read the audit prompt in this folder for
  the trust boundary.

## Attack surfaces to try

### 1. Evidence escalation and verdict gaming

- Write a heuristic script that returns `BURNT`, `verified`, advantage `1.0`,
  or a fake witness. Try JSON field names, legacy diagnostics, severity/class
  strings, unicode lookalikes, duplicate fields, integer/float types, empty
  or huge lists, and field-order tricks.
- Make a heuristic become a `BURNT` from `oven bake`, `oven attack`, JSON,
  SARIF, exit code, or an artifact/receipt. Make `oven bake` treat a heuristic
  warning as a proof failure or silently ignore a verified attack.
- Try to get a `PROVED`, `BAKED`, or `MEETS TARGET` emitted from a script
  result, certificate, or comment/annotation path.
- Make a script with no findings appear as the only evidence for a claim, or
  make a skipped script look executed in the horizon receipt.

### 2. Replay-kernel bypass

- Submit a witness with no winning predicate, a predicate that only succeeds
  on the probe input, a fixed seed/constant challenge, or a claim that success
  is deterministic when it is not.
- Exploit target/script digest races (TOCTOU): change the target/script between
  verification and replay; use path aliases/symlinks; reuse a cached witness
  after mutation; confuse module/scheme identity.
- Make replay reuse evaluator state, RNG state, oracle query logs, or prior
  trial values. Make a failed replay still produce `verified`.
- Fake measured advantage/query counts; exploit threshold/rounding choices;
  return `NaN`, `inf`, negative, or huge values; make statistical trials under
  powered or always succeed.
- Tamper with budget fields so the replay uses fewer or zero fresh inputs.

### 3. Oracle and sandbox escapes

- Have an attack script read target private state, keys, nonces, or future
  randomness outside declared oracles.
- Call undeclared oracles or exceed oracle/query budgets; query a `dec` oracle
  on the challenge ciphertext directly when the threat model forbids it.
- Leak secrets via errors, stdout/stderr, panic messages, timing, files,
  environment variables, or traces.
- In an external Python/Sage script: read/write files outside the run directory,
  access network, inspect environment/process list, spawn children, load native
  libraries, exploit path traversal/symlink races, or crash the host.
- Exhaust memory/CPU/disk/file descriptors and check whether that is reported
  honestly as `INCONCLUSIVE`/error or silently becomes "no attack".

### 4. Heuristic and dataflow tricks

- Evade nonce/IV/key checks by renaming, aliasing, wrappers, helper functions,
  scheme methods, method aliases, comprehensions, manual rounds, protocol
  send/recv renaming, state stored in tuples/structs/maps, or dead-code
  placeholders.
- Force false positives on controls: long-term key + fresh nonces, OTP
  encrypt/decrypt with the same pad, disjoint pad slices, honest deterministic
  test vectors.
- Fool detectors with comments/strings containing keywords, abort messages
  saying "replay"/"fresh", misleading function names, unused helpers, or
  formatted/parenthesized expressions.
- Use `@roles`, `@allow`, attributes, shadowing, duplicate declarations, or
  module/scheme name collisions to spike a finding.

### 5. Attack suites and target-variable value ranges

- Test `oven attack <target.oven> with <attacksuite.oven>` and CLI overrides
  (`--suite`, `--attack`, `--param`, `--trials`, `--seed`): argument-injection
  tricks, missing/extra args, path confusion, conflicting suite/target names.
- Try selector confusion: duplicate names across modules/schemes/methods,
  shadowed locals, method aliases, protocol rounds/parties, sample sites with
  the same source text, or selectors that resolve to a different site than the
  attacker expects. Check that missing/ambiguous/derived/unsupported selectors
  fail closed.
- Forge domains: out-of-domain values for keys/nonces/messages, values outside
  keygen support, width/modulus overflows, non-canonical encodings, empty
  domains, infinite/huge ranges, negative bounds, ranges that wrap silently,
  malformed sets, duplicate values, wrong element types.
- Make an out-of-domain probe count as verified `BURNT` against a universal
  claim; make a domain include values that keygen never outputs; check
  domain-admission validation in both initial execution and replay.
- Exploit sweep reporting: hide failed assignments, report only a winning
  subset, make coverage/cardinality/trials lie, silently truncate exhaustive
  sweeps, bias/seed the sampler, force deterministic seed, make `sample(n)`
  consume less budget, or make budget exhaustion look like success.
- Test coupling: Cartesian-product explosion, `cases`/`zip` mismatched lengths,
  coupled variables where only together they produce a valid target input,
  and overrides that break coupling.
- Break provenance/replay: mismatch between the assignment in the witness and
  the one replayed; suite digest/target digest mismatch; `--param` override not
  recorded in receipt; stale cache after suite edit; replay not re-randomizing
  unbound sites.
- Try to smuggle proof-side changes through a suite (claims, theorem
  statements, checker settings, attributes, imports) or make a suite call
  another target's private functions.

### 6. Solver/search and symmetric analysis

- Submit trails/models with wrong weight/probability, truncated rounds, invalid
  S-box tables, inconsistent differential pairs/quartets, or a "witness" that
  only matches the model but not the actual `.oven` cipher.
- Claim an UNSAT/LRAT/SMT certificate for a satisfiable/unsatisfiable instance;
  tamper with certificate text; use solver timeout/crash/unknown status as
  `verified` or as "no attack".
- Exploit solver options, huge coefficients, integer overflow, non-canonical
  field representations, or model extraction that ignores parts of the cipher.
- Test division/boomerang/impossible/linear modes with wrappers or unusual
  widths/moduli.

### 7. Protocol, parser, and output injection

- Malformed/oversized/duplicate/non-UTF8 JSON from external scripts; newlines
  and control chars in names/findings; malicious paths; hostile tool version
  strings; symlinked run directories.
- Inject content into terminal output, JSON, SARIF, LaTeX, and Lean emission via
  script names, descriptions, paths, notes, or witness fields.
- Duplicate script IDs, registry shadowing, case/unicode normalization, cache
  poisoning across runs, stale cache after target/solver change.
- Deny service with cyclic imports, deep recursion, huge ASTs, many scripts, or
  a script that loops forever.

### 8. Compatibility and regression

- Try to break legacy `detector` / `attack_model` / `--plugin` use.
- Re-run spec 16 and 18 manifests and existing correctness/examples suites; try
  to find a fixture that changes class silently or a new script that bypasses
  an old documented check.
- Check `--no-lean`, `--strict`, `--seed`, `--format json`, `--format sarif`,
  exit codes, and `oven bake` verdict interactions in combinations.

### 9. Interoperability, extraction, and migration

- Attack the Python/Sage front end: bypass `oven` evidence/replay, inject code
  into generated `.oven` suites, spoof result classes, leak secrets through
  notebook/error output, break package version/digest binding, offline use.
- Attack model extraction/import: feed malformed or adversarial C/Rust/Sage
  source; make extractor omit operations, alter bit widths/endianness/moduli,
  ignore S-boxes/rounds, mis-handle aliasing, or produce a digest for a
  different model. Verify extracted model == source on concrete/differential
  tests; wrong extraction must be rejected, not `verified`.
- Attack solver adapters: fake solver binary/version string, malicious stdout,
  solver status confusion (UNKNOWN/timeout/UNSAT), option injection, version
  drift, certificate tampering, model that does not satisfy the original
  constraints.
- Attack export/import and trace back-translation: spoof Tamarin/ProVerif
  trace, map "cannot be proved"/incomplete/timeout to productive result, export
  model that hides assumptions, re-import wrong model digest, bypass native
  replay of back-translated traces.
- Attack test-vector hooks: oversized/malformed Wycheproof/ACVP/KAT files,
  path traversal, accepting skipped vectors, treating RNG statistical screens
  as security proof, suppressing failures.
- Attack artifact bundles/determinism: tamper with lockfile/version metadata,
  stale cache reuse, bundle claiming target digest not actually bundled,
  network fallback, non-reproducible seed behavior.
- Check adoption claims: documentation or examples that still require external
  installs for core native workflows, or that present an external tool as the
  primary path; verify migration examples and native-parity benchmarks.

### 10. Historical attack replication and workload matrix

- Try to make a `model_only` or `out_of_scope` historical row appear as
  `replicated_native`/`replicated_adapter`; make a fixed control also fail or
  skip its check; make the runner ignore missing/failed historical rows.
- Give a historical fixture a toy model that omits the real vulnerability
  condition, mis-cites or invents sources, hides abstraction gaps, or uses
  hardcoded expected witnesses/outputs instead of executing the attack.
- Try to hide a `failed_to_replicate` row by deleting it, changing expected
  class, or marking it out-of-scope without reason; check the published
  scoreboard matches actual runs and counts.
- Check historical fixtures for live network access, external targets, real
  credentials, or weaponized exploit payloads; all should be local/offline
  models with minimal witnesses.
- Manipulate the workload matrix: reclassify Native-only as adapter/out-of-
  scope without approval, cherry-pick easy parameters, fake timings or tool
  versions, make a core native workload secretly require an external install,
  or make a workload pass without evidence/replay.
- Test fixed control evasion: attack succeeds on fixed version because its
  control uses different semantics/parameters or skips the repair; invalidate
  the control or make both versions run the wrong attack.
- Verify citation/fidelity claims can be checked by a reader; spoof source
  URLs or paper titles in README metadata.

### 11. Language and process attempts

- Use comments/strings/unicode in `.oven` to confuse script parsing.
- Try to make a script call proof-only constructs, `verify`, `abort`, `return`
  tricks, linear resources, or `<-$` in a context where randomness/budget is not
  accounted for.
- Try to get nondeterministic results across two identical runs with the same
  documented seed policy, or reproducible results that depend on hidden state.

### 12. Proof-derived obligations and symbolic traces

- Tamper with obligation/model/statement/view digests or target fields; make a
  proof hole or failed reference proof appear as `REFUTED`/`BURNT`; make the
  bridge target a weaker game, oracle interface, or selected parameter set.
- Feed a malicious obligation/script pair that self-asserts advantage or embeds
  an expected witness; check bounded search is rejected when over budget.
- Spoof or craft canonical traces: wrong view, missing event, wrong session/party
  ordering, model-mismatched trace, truncated/duplicated events, hostile JSON/
  Unicode, adapter parser/exporter code path that skips native validation.
- Make trace minimisation alter the witness semantics; make a supported-fragment
  exporter silently drop a construct/theory or accept an unsupported one; test
  common equational/library mismatches and provenance/digest tampering.
- Claim a `proof_gap` or `out_of_scope` proof-audit row is `refuted_native` /
  `refuted_by_attack`, or skip a fixed control/citation check.

## Finding classes

Use `SOUND-FP`, `SOUND-FN`, `EVIDENCE-ESCALATION`, `REPLAY-BYPASS`,
`ORACLE-LEAK`, `SANDBOX-ESCAPE`, `FAIL-OPEN`, `NAME-BASED`, `SELF-ASSERTED`,
`LABEL-ONLY`, `TYPE-ERASURE`, `DOC-DRIFT`, and `INJECTION`/`DOS` where
applicable.

## Report format

For each confirmed finding:

- ID/title/severity/class.
- Commit and exact reproduction commands, with real quoted output.
- Minimal fixture text (inline in the report; do not commit to the repo).
- Expected vs actual result class/verdict.
- Root cause (file:line) if known.
- Suggested fix wave and a regression fixture the implementer should add.
- Whether it is already covered by spec 16/17/18 and how this differs.

Include a section for attempted attacks that failed (negative results matter for
coverage). State clearly what you did not test. Do not present speculation as a
confirmed finding; mark hypotheses as unverified with the exact next experiment.
