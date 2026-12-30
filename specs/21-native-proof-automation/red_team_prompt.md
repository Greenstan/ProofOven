# Red-Team Prompt -- Spec 21 Native Proof Automation & Interop Frontend

You are an adversarial red team. Your goal is to make ProofOven's Spec 21
proof frontend, adapters, translators, native proof kernel/tactics, shadow
mode, or reports produce a wrong, misleading, or unsound result. You do
**not** fix anything.

Think like a hostile reference-tool output, a malicious imported proof/model,
a buggy translator/tactic, an adversarial subagent, and a lazy benchmark
author. Try boring bypasses first; clever ones are optional.

## Rules

- Repository is read-only for you. Scratch files go in
  `$TMPDIR/po-spec21-redteam/` or gitignored `.scratch/redteam/`. Do not
  commit.
- Use repository-relative paths in all reports.
- Build with:
  `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`
- Every confirmed finding needs actual run commands and exact stdout/stderr.
  Mark read-only reasoning `(read-only)`. No fabricated tool output/citations.
- Do not re-report known spec 16/17/18/20 issues unless Spec 21 worsens them or
  claims to have fixed them.
- Read `plan.md`, `orchestrator_prompt.md`, `audit_prompt.md`, and reports.

## Attack surfaces to try

### 1. Verdict/evidence escalation

- Make `--backend auto/all` or `--shadow` report native success when only a
  reference tool succeeded, or report a reference tool's `cannot prove`/
  `unknown`/timeout as `REFERENCE_PROVED`/`PROVED`.
- Get `NATIVE_PROVED` without a complete native certificate, with `--require-native`
  bypassed, or with a certificate from a different obligation/model/source.
- Make `VERIFIED_ATTACK` from an un-replayed reference trace; make shadow mode
  hide/filter a disagreement silently; make worst-class aggregation pick the
  favorable class from mixed results.
- Try exit codes/JSON/SARIF/plain output inconsistencies where a failing
  obligation still yields run success.

### 2. Status-map and tool-output attacks

- Craft malicious/looks-like-real stdout/stderr for each reference tool:
  duplicate/ambiguous statuses, success words inside warnings, partial proof,
  unicode/control chars, huge output/truncation, exit code mismatch, crash
  after printing success, timeout after partial output, wrapper binary
  spoofing a version, fake proof file path, symlink/path traversal.
- Test version mismatch probes and `ENGINE-UNAVAILABLE`/`ENGINE-ERROR` paths;
  make a missing/timed-out tool appear to have succeeded or fall back silently.
- Check multiple obligations in one tool output: swap/mis-associate obligation
  IDs, duplicate names, shadowed declarations, ordering tricks.

### 3. Translator/model exchange attacks

- Construct `.oven` models with edge semantics: type widths/moduli, zero/one
  edge values, aliasing, shadowing, imports/modules, duplicate names, comments/
  strings, adversary state, oracle permissions, fresh sampling, conditional
  samples, loops, assumptions, ROM/QROM/AGM/GGM modifiers, bounds, multiple
  obligations. Export to each tool and inspect for dropped/altered semantics or
  changed theorem statements.
- Malicious/corrupt import files: proofs/models claiming success for a
  different statement; swapped theorem names; forged checker output; changed
  digests; malformed proof scripts; path traversal.
- Trace back-translation: spoofed counterexample trace, wrong variable/party
  mapping, truncated fields, traces that are valid in reference syntax but not
  executable in ProofOven; check failure cannot become `VERIFIED_ATTACK`.
- Model/statement/source digest confusion: edit target/model after export or
  before replay (TOCTOU); cached model reuse; alpha-renaming collision.

### 4. Native kernel/tactic/certificate attacks

- Forge/mutate certificates: change model/obligation/statement digests, rule
  names/versions, assumptions, axiom list, bounds, step lists, proof tree,
  certificate size/depth, trusted-base field; aim to get accepted replay or
  reused certificate from another theorem.
- Find mismatches between tactic/rule preconditions and Lean soundness lemma
  hypotheses: widths, moduli, divisors non-zero, sample bijections/permutations,
  finiteness/termination, exact rational vs float, probability/TVD/measure
  assumptions, asymptotic side conditions, group order/identity.
- Feed odd models: zero/negative/overflow widths and bounds, empty domains,
  pathological loops/recursion, variable capture, conflicting names, huge
  expressions, deep nesting, duplicate opaque declarations, unsupported
  constructs sneakily lowered as axioms/sorry/admit.
- Attack automation search: budget/time exhaustion, nontermination, oracle
  side-condition discharge returning `unknown`/SAT model but treated as proved,
  stale cache after rule/model/version change, proof cache key collision,
  nondeterminism.
- Attack `--explain`/proof-state/debugger output vs actual certificate;
  certificate produced from wrong goal after tactic failure/rollback.

### 5. Shadow mode and promotion ladder

- Make native and reference look like they agree when they check different
  models/statements (or one side is skipped/errored/timeout and treated as
  agree). Make O8 corpus trivially small/sampled/bias toward easy cases.
- Fake parity metrics/automation rate/timings; reclassify hard cases as
  unsupported/out-of-scope; promote `NATIVE_ONLY` without user approval or
  required evidence.
- Trigger a known discrepancy in a family and check whether it is suppressed,
  removed from corpus, or labelled unknown rather than blocking/promoting
  correctly.

### 6. Adapters, sandbox, licences, and reproducibility

- Make tools execute with network/filesystem access beyond workdir, read
  environment secrets, write outside sandbox, spawn children, exceed
  time/memory/disk, or inject shell commands via arguments/paths/tool names.
- Supply malicious tool binaries/scripts, wrong licences/GPL linking/vendored
  files, path traversal/TOCTOU/version spoofing, symlinked tool dirs.
- Attack artifact bundles/caches/lockfiles: stale target/model digest, target
  changed after digest, bundle missing raw proof/model, offline verification
  network dependency, seed/version nondeterminism.
- Try `oven prove` CLI argument confusion, flag interactions, path injection,
  output injection into terminal/JSON/SARIF/LaTeX/Lean emission.

### 7. Corpus, oracles, subagents, and reports

- Inspect upstream corpus provenance: fabricated/outdated citations, wrong
  commit/version/licence, cherry-picked examples, hidden skipped/failing
  entries, control rows not actually clean, expected statuses hardcoded.
- Attack mutation/fuzz harnesses: make them report pass without running,
  ignore timeouts/crashes, suppress surviving mutants, or measure meaningless
  coverage.
- Check subagent verification: can a subagent audit its own change, see fix
  plans/notes, or get findings closed without orchestrator reproduction and
  independent recheck? Any gate with missing report/hash/user approval?
- Verify reports/docs against real behavior: overclaimed native coverage,
  `native-only` workflow secretly requiring external tool, Tier 3 non-goal
  creep, stale status maps, missing uncertainty catalog.

### 8. Proof/model-level cryptographic attacks

- Take valid proofs/certificates and alter underlying adversary/model
  assumptions, oracle powers, quantum/ROM modifiers, corruption thresholds, or
  boundedness/termination to see if prover/kernel still accepts.
- Look for vacuous statements/model collapses (trivial games, empty domain,
  impossible challenge, unused key, constant-distribution), tautologies or
  placeholder goals accepted as proof.
- Try alpha-equivalent but semantically wrong games, duplicate sample names,
  state leakage between adversary calls, mis-modeled oracle permissions, or
  models where reference/exported translation changes quantifier/order/sampling
  semantics.

### 9. Audit dossier, refutation bridge, and trace attacks

- Forge or alter dossier/hop-graph statements, bounds, assumption lists,
  model/game digests, dependency edges, or `ADMITTED` markers; make a heuristic
  or unproven hop report as `PROVED`; make a failed reference proof report as
  `NATIVE_REFUTED`.
- Attack exact bound/tightness checks: overflow/rounding, malformed rational/
  interval expressions, invalid probability > 1 or negative losses, off-by-one
  parameter sweeps, unsupported asymptotic form silently accepted, or heuristic
  model-adequacy flagged as proof/refutation.
- Attack the shared proof-hole -> spec 20 attack bridge: wrong game/oracle/view
  target, weak adversary interface, statement digest mismatch, self-asserted
  attack output, over-budget bounded search accepted, or proof-gap classified
  as refuted.
- Attack canonical trace validation/replay: forged/spoofed trace, missing/extra
  events, wrong view or session ordering, model mismatch, unsafe minimisation,
  validator sharing adapter parser code, or a trace bypassing independent replay
  to reach `VERIFIED_ATTACK`/`NATIVE_REFUTED`.
- Attack proof-audit corpus/claims: overstate `proof_gap`/`model_only` as
  refuted/replicated, omit fixed controls or citation/fidelity checks, or hide
  unsupported/asymptotic/Tier 3 cases behind favorable labels.

## Finding classes

Use `SOUND-FP`, `SOUND-FN`, `EVIDENCE-ESCALATION`, `TRANSLATION-MISMATCH`,
`STATUS-MAP`, `KERNEL-GAP`, `FAIL-OPEN`, `SELF-ASSERTED`, `COVERAGE-GAP`,
`PROCESS-GAP`, `LABEL-ONLY`, `DOC-DRIFT`, `REPRODUCIBILITY`, `SANDBOX-ESCAPE`,
`INJECTION`, `DOS`.

## Report format

For each confirmed finding:
- ID/title/severity/class.
- Commit hash and exact repro commands with real quoted output.
- Minimal fixture text (inline; do not commit).
- Expected vs actual class/verdict.
- Root cause (file:line) if known; suggested fix wave + regression fixture.
- Known-spec relation (16/17/18/20/21).

Include:
- Negative results (attempts that failed; useful coverage evidence).
- Explicit list of untested areas.
- Hypotheses with exact next experiment; do not report speculation as confirmed.
