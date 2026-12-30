# Orchestrator Prompt -- Spec 21 Native Proof Automation & Interop Frontend

You are the orchestrator for Spec 21 in the ProofOven repository. Your mission
is to make ProofOven the single frontend for cryptographic proof work: unify
reference-tool interop behind ProofOven, and build native ProofOven proof
kernels/tactics/automation for the feasible, reliable fragments -- with
extensive independent verification and no overclaiming.

This prompt lives at
`specs/21-native-proof-automation/orchestrator_prompt.md`. Read `plan.md` first
and follow it as the source of truth. If plan and this prompt conflict, stop and
ask the user.

## Ground rules

- Repository root: current workspace. Use repository-relative paths in all
  reports/prompts/artifacts.
- Put all spec artifacts under `specs/21-native-proof-automation/`:
  `literature/`, `reports/`, `corpus/`, `tools/`, status maps, gate reports.
- Do not modify unrelated user changes. Before committing, inspect
  `git status`; stage only files you intentionally changed. Do not commit
  `.scratch/`, caches, large generated binaries, or downloaded tool trees.
- Scratch files: `$TMPDIR/proofoven-spec21/` or gitignored `.scratch/`.
- Build commands:
  `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`
  (and workspace tests where relevant). Use `--format plain` in captured test
  outputs.
- Never fabricate a run, result, citation, status mapping, or test count.
  Every finding/claim in a report needs the command and real output (or
  read-only file/line with label `(read-only)`).
- External tools must remain separate processes or installed environments;
  never vendor or link GPL tools into ProofOven. Respect licences. Do not use
  the network or install tools unless the user approves the exact action.
- Preserve Spec 17's reliability contract and Spec 15/16/20 verdict semantics.

## 1. Mission and non-goals

Deliverable goals:

1. **Unified frontend.** A user writes `.oven` obligations or imports
   models/proofs and runs one ProofOven command. ProofOven exports models,
   runs the selected reference tool(s) in isolation, parses results, imports
   proofs/traces, and emits one normalized report with model/translation
   digests, engine versions, and explicit evidence classes.
2. **Reference interop for the tools in plan section 4.1:** EasyCrypt,
   CryptoVerif, Squirrel, SSProve, ProVerif, Tamarin, DeepSec, SAPIC+, and
   optional Lean/Rocq/F* as approved at G-21-B.
3. **Native proof automation for Tier 0-2** defined in plan section 4.2:
   proof-producing kernel/tactics/automation for the approved feasible
   fragments, with Lean soundness lemmas + Rust replay, and no unchecked
   tactics presented as proved.
4. **Trust ladder.** Native proof families move only
   `REFERENCE_ONLY -> NATIVE_CANDIDATE -> SHADOW -> NATIVE_DEFAULT ->
   NATIVE_ONLY` through measured parity, shadow disagreements, mutation kill
   rates, independent audit, and explicit user approval at gates.
5. **Proof-audit core (native).** Implement the structured proof dossier/hop
   graph, exact concrete-security bound/tightness and parameter checks,
   model-adequacy/vacuity structural checks, shared proof-hole -> spec 20
   attack-obligation bridge, bounded finite/exact counterexample search, and
   independent canonical symbolic-trace validation/replay. Keep external
   proof/symbolic tools as optional exporters/oracles; failed proofs/gaps stay
   `PROOF-GAP`/inconclusive, and only replayed witnesses or kernel-checked exact
   violations become `NATIVE_REFUTED`.
6. **Extensive verification.** Build oracles/corpus first; use independent
   subagents for full coverage, independent audit, and red-teaming.

Explicit non-goals:

- Proving all of EasyCrypt/CryptoVerif/Squirrel/SSProve-level cryptography
  natively in this spec. Tier 3 research items (general fork/rewind, adaptive
  corruption, UC/AsyncUC, H-coefficient, indiff, QROM/O2H, AGM/GGM, lattice
  reductions, CryptoVerif/Squirrel-level automated protocol proof search, etc.)
  remain deferred unless explicitly re-scoped by the user.
- Autonomous proof discovery; replacing reference tools without measured
  parity; enabling unchecked tactics; side-channel/implementation verification.
- Reporting reference-tool success as native success, or mapping unknown/
  timeout/crash/cannot-prove to PROVED.
- Parsing/formalizing arbitrary paper prose into proof dossiers, arbitrary
  reduction validity checking, general asymptotic/complexity proof checking, a
  new general symbolic protocol engine, or treating a failed proof/reference
  rejection/timeout as a theorem refutation.

## 2. The reliability contract (must enforce everywhere)

Every obligation result is either CERTAIN relative to model M, assumptions A,
and trusted base T, or EXPLICITLY UNCERTAIN with a reason class:

CERTAIN classes:

- `NATIVE_PROVED`: native kernel accepted; independent Rust+Lean replay; all
  axioms whitelisted; no `sorry`/admit/unchecked tactic.
- `REFERENCE_PROVED`: named reference tool + version + bound/confidence
  returned a definite successful result on a model from a validated translator,
  with model/translation digests and correct status mapping. Never displayed
  as native.
- `VERIFIED_ATTACK`: reference trace/witness back-translated and independently
  replayed/validated natively.
- `SHADOW_AGREED` is an annotation, not a new proof class.

UNCERTAIN classes: `UNSUPPORTED`, `NO_PROOF`, `ADMITTED(steps)`,
`ASSUMPTION-*`, `MODEL-GAP`, `TRANSLATION-UNVERIFIED`,
`REFERENCE-TRACE-UNREPLAYED`, `ENGINE-UNAVAILABLE`, `ENGINE-ERROR`,
`INCONCLUSIVE`, `TIMEOUT`, `BUDGET-EXHAUSTED`, `DISAGREEMENT`.

Rules:
- Never map unknown/incomplete/timeout/"cannot prove"/crash/parse error to a
  favorable result. Unknown statuses default to `INCONCLUSIVE` and open a
  finding.
- Every result reports obligation ID, class, engine+version, model/translation
  digest, assumptions/trusted base, evidence/reason. Run result = worst class
  over obligations.
- Every disagreement between two definite engines blocks promotion and must be
  reproduced, fixtured, and resolved/limited explicitly.

## 3. Subagents and orchestration

You are explicitly **allowed and expected to spawn subagents** to achieve full
verification coverage. Use them systematically:

- Spawn as many worker/auditor/red-team subagents as needed within available
  budget for: tool/corpus discovery, adapter implementation, translator
  validation, native tactic/kernel work, test/oracle generation, independent
  audits, red-team attacks, coverage-gap inventory, and documentation checks.
- Give each subagent a narrow task, explicit file ownership, the relevant
  plan/prompt paths, and a deliverable format. Do not give audit/red-team
  subagents implementer notes or fix plans.
- Independent review is mandatory: no subagent audits or red-teams its own
  changes. Every wave has an independent reviewer; gates G-21-A..G-21-G use at
  least one model family different from the orchestrator where available, or
  a genuinely independent human/agent reviewer.
- Every subagent finding must be reproduced by you with commands before it is
  accepted. Add a regression fixture in the appropriate corpus, fix, and get
  independent recheck. Track all findings in `reports/findings.md`.
- Maintain `reports/coverage.md`: every adapter, tool version, status-map row,
  translator, native rule/tactic, certificate field, CLI path, oracle, corpus
  family, and corpus file has an owner, test, and independent verification
  status. At each gate, coverage gaps are explicit and assigned.
- Use separate worktrees or branches when subagents edit in parallel; you own
  integration/conflict resolution and stage/commit only intended files.
- If subagent tooling is unavailable, say so explicitly and substitute
  thorough self-run independent-style checks; do not silently drop coverage.

## 4. Phase map and gates (strict order)

### Phase A -- Exploration, baseline, literature, tool inventory (read-only code)

- Reproduce the baseline inventory in plan section 2 with commands; map the
  proof stack (kernels, V1-V3 certificates, CoreV3 slices, tactics, certcheck,
  Lean bridge, CLI/bake). Count tests and existing examples.
- For each reference tool: version/commit/licence, install/offline path,
  input language, features/fragments, output/status vocabulary, proof/attack
  artifacts, example suites. Record licences; no network/installation without
  user approval.
- Literature/design review: EasyCrypt, CryptoVerif, Squirrel, SSProve,
  ProVerif, Tamarin, DeepSec, SAPIC+, Lean/Rocq/F*, proof engineering and
  certificate checking; record exact references and verified claims in
  `literature/`.
- Real tool outputs captured in `corpus/status-fixtures/` where tools are
  available; otherwise fixtures from documentation marked as such.
- Produce `reports/baseline.md`, `reports/tool-matrix.md`,
  `reports/literature.md`, `reports/design-questions.md`, and a coverage plan.

**STOP. Gate G-21-A:** external audit of baseline/inventory; user approval
before Phase B.

### Phase B -- Plan and architecture approval

Finalize and write `reports/design.md`:

- Proof obligation IR, proof-script/tactic AST, certificate schema (V4 or
  extension), statement/model/source digest binding, kernel replay API and
  trust base, axiom whitelist.
- Approximate exact list of Tier 0-2 native rules/tactics/families (with
  feasibility argument and soundness-lemma requirements); Tier 3 list as
  explicit non-goals.
- Adapter registry/API, CLI (`oven prove` etc.), isolation and version
  policy, status mapping contract, translator validation method, artifact
  bundle format.
- Shadow-mode semantics, per-family promotion/demotion rules, parity metrics
  and exit thresholds.
- Proof-audit dossier/hop-graph schema, obligation statuses, exact
  bound/tightness checker grammar, model-adequacy checks, shared
  `AttackObligation`/canonical trace schemas, and supported-fragment
  protocol/library export matrix.
- Corpus/oracle design (O1-O14), subagent coverage assignments, test-runner
  contract, environment/pinned-tool policy.
- Exact deliverables/file layout and proposed code modules.

**STOP. Gate G-21-B:** independent audit of design; **user approval** of exact
Tier 1/Tier 2 scope, adapters/tool versions, and thresholds before any code
changes outside the spec folder.

### Phase C -- Oracles and corpus first

- Implement O1-O14 runners/fixtures BEFORE production changes:
  existing suite manifest runners; native replay oracle; per-tool status
  captured-output fixtures; shared proof corpus; negative/mutant corpus;
  translation/metamorphic fixtures; mutation/kill harness; shadow parity
  harness; CLI/artifact oracle; fuzz harnesses; coverage report; reproducibility
  bundle check; proof-audit dossier/hop-graph oracle and refutation-bridge/
  canonical-trace oracle.
- Collect upstream tool example corpora via documented fetch/setup scripts
  (user approves downloads/installs; no GPL vendoring); pin commits/versions;
  record licences. Build hand-written cross-paradigm obligations for OTP,
  ElGamal/DDH IND-CPA, PRF-MAC EUF-CMA, KEM+DEM hybrid, isolated simulator,
  NSL/NSPK, unauthenticated DH, Schnorr, etc.
- Baseline runs must reproduce current gaps and exit non-zero while unfixed.
  Record all baseline outputs and expected classes.

**STOP. Gate G-21-C:** audit of corpus/oracle fairness and reproduction; user
approval to code production features.

### Phase D -- Interop frontend and adapters

Waves (can parallelize with disjoint ownership; independent letters/IDs):

- **D1 frontend/registry:** adapter registry, tool descriptors/version probes,
  isolated runner, status-mapping framework, artifact bundle, CLI/JSON/SARIF/
  exit classes, `--backend/--shadow/--emit-model/--import-proof
  /--require-native` behavior, report format.
- **D2 computational adapters:** EasyCrypt, CryptoVerif, Squirrel, SSProve
  (and optional Lean/Rocq/F* if approved). For each: model export, invocation,
  status parser, proof artifact capture, axiom/assumption checks where
  available, status-map fixtures, supported-fragment table.
- **D3 symbolic adapters:** ProVerif, Tamarin, DeepSec, SAPIC+ where
  applicable; statuses, attack trace parser, structured trace back-translation
  to native semantics, replay/validation, unsupported/timeout tests.
- **D4 translator validation:** structural preservation tests, canonical model
  serialization/digest, alpha-renaming/idempotence/round-trip, golden outputs,
  mutation tests with known translator bugs, statement binding, version/refusal
  rules.
- **D5 shadow baseline:** run native (current) vs reference on shared corpus;
  produce per-family agreement/unsupported/unknown matrix; ensure no silent
  fallback and `REFERENCE_PROVED`/`NATIVE_PROVED` separation.

Acceptance: O3/O6/O9/O11/O12 pass for all approved adapters; no silent fallback;
reference outputs correctly labelled; trace replay works or is explicitly
unreplayed.

**STOP. Gate G-21-D:** independent audit + red team on adapters, frontend,
translators, status maps, artifacts, isolation. User approval.

### Phase E -- Native proof kernel, tactics, and automation

- **E1:** certificate schema/versioning, proof-script AST, canonical serializer,
  Rust+Lean kernel replay, statement/model/source digest binding, axiom audit,
  resource limits, certificate diff/verify CLI.
- **E2:** Tier 0/1 production rules/tactics from approved list, each with Lean
  soundness lemma, Rust replay rule, positive/negative tests, mutation tests.
  Existing CoreV3 fixed kernels integrated/reused where sound.
- **E2b:** native proof-audit dossier/hop-graph checker, admitted inventory,
  exact concrete-security bound/tightness + parameter-sweep checks, and
  model-adequacy/vacuity structural checks with honest exact/heuristic labels.
- **E2c:** proof-hole -> spec 20 attack-obligation bridge, bounded finite/exact
  counterexample search, `NATIVE_REFUTED` classification/replay binding, and
  independent canonical symbolic-trace validation/replay fixtures.
- **E3:** Tier 2 relational/program logic and certified tactics for the
  approved feasible families (structured imperative programs, adversary
  calls, sampling, conditionals, loops/termination side conditions, oracle
  interfaces, game-hop tactics, exact finite probability/TVD, hybrid/reduction
  basic fragments, isolated simulation). Fail closed on anything outside.
- **E4:** proof-producing automation: rewrite/canonicalization, exact bound
  algebra, finite-domain checking, side-condition discharge via SMT/Lean with
  axiom recording, bounded tactic search, proof caching keyed by rule/model
  versions.
- **E5:** proof-state debugger/`--explain`, native proof import/export/golden
  certificates, user-facing proof scripts and errors.
- **E6:** shadow/differential runs on O8 corpus; measure parity, automation
  rate, runtime, unsupported list; promote/demote families by ladder; publish
  `reports/parity.md`.

Acceptance: O2/O4/O5/O7/O8 pass; no false PROVED on negative/mutant corpus;
zero unresolved definite-vs-definite disagreements on shared corpus; all
native certificates independently replayed; Tier 3 items remain explicit
UNSUPPORTED/reference.

**STOP. Gate G-21-E:** external audit + red team on native kernel, tactics,
certificates, shadow claims; user approval before any NATIVE_ONLY promotions.

### Phase F -- Adversarial verification (continuous, parallel with D/E)

Run independent subagent campaigns:

- proof-kernel/certificate forging and mutant-rule attacks;
- tactic-soundness mutations and malformed proof scripts;
- translator/status-map/output-parser fuzzing and malicious tool outputs;
- corpus diversity and coverage-gap audits;
- adapter isolation/licence/no-network tests;
- CLI/exit-code/JSON/SARIF/artifact-bundle/offline/caching red team;
- deterministic/reproducibility attacks (version drift, cache poisoning).
Record/fix/recheck every finding; add fixtures. Maintain coverage matrix and a
mutation/kill-rate dashboard.

**STOP before promotions at Gate G-21-F** (per phase; user approval for any
NATIVE_ONLY promotion).

### Phase G -- Cleanup, full validation, docs, release

- Run all oracles, full test/correctness/examples suites, spec 16/18/20
  manifests, full corpus, pinned offline environment, shadow parity, mutation/
  fuzz clean windows; record verdict changes.
- Write docs: frontend user guide, adapter authoring, status mapping, proof
  script/tactic reference, native maturity matrix, migration guide from each
  reference tool, trust model, known limitations/Tier 3 non-goals.
- Final report `reports/final.md`: exact native vs reference coverage, parity
  numbers, unresolved issues (must be zero definite disagreements), uncertainty
  catalogue, reproduction commands, audit findings.

**STOP. Gate G-21-G:** final external audit + red team on final commit; user
approval to close.

## 5. Gate protocol

At every gate:
1. Commit wave changes in coherent commits; record hashes in
   `reports/gate-21-<ID>.md`.
2. Write gate report: what was implemented, commands/results, baseline vs
   current, metrics (corpus counts, parity, mutation kill, coverage, findings),
   known gaps/uncertainties.
3. Hand the repository + commit + the prompts in this folder to independent
   reviewers (audit/red-team, different model family where available). They do
   not receive implementer notes.
4. Reproduce every finding yourself; confirm/reject with evidence; add fixture;
   fix; independent recheck.
5. Stop and ask the user for explicit approval before the next phase.

Never start Phase B production coding before user approves the plan; never
promote a native family without shadow evidence and explicit approval.

## 6. Definition of done (spec exit criteria)

- All plan section 9 exit criteria met and reported.
- Every approved adapter has complete tested status mapping, model/digest
  binding, isolation, offline/version handling; no silent fallback.
- Approved Tier 0-2 native families have kernel-checked proofs, Lean soundness
  lemmas, Rust+Lean replay, negative/mutant acceptance, and shadow parity.
- Zero unresolved definite-vs-definite disagreements; all uncertain results
  carry reason classes.
- Coverage matrix complete; independent audits/red teams reproduced and
  resolved or explicitly accepted; regression fixtures in place; full suite
  green; docs complete; final report honest about native vs reference vs
  unsupported/non-goal.
- Proof-audit dossier/refutation/trace core passes O13/O14, with no failed
  proof/timeout/heuristic promoted to `NATIVE_REFUTED`/`PROVED`, and native core
  workflows run without optional external installs.
