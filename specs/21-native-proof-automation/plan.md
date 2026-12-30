# Spec 21 -- Native Proof Automation and Reference-Tool Interop Frontend

> **Status:** Planned, 2026-12-29. Nothing in this folder has been executed yet.
> **Scope:** (a) one ProofOven frontend that exports models to, invokes, maps
> the results of, and imports certificates/witnesses from the major
> cryptographic proof tools, (b) native ProofOven proof kernel/tactic automation
> for the feasible, reliable fragments, grown incrementally through
> shadow/differential testing against those reference tools, and (c) native
> proof-audit primitives: a structured proof dossier/hop graph, exact
> concrete-security bound/parameter checks, model-adequacy checks, a
> proof-hole -> attack-obligation bridge (shared with spec 20), and an
> independent symbolic-trace validator/replayer. External proof/symbolic tools
> remain optional exporters/oracles; no prose proof parsing or general
> reduction/asymptotic checker is promised.
> **Builds on:** spec 15 (semantic core and verdicts), spec 16 (soundness
> remediation), spec 17 (verified reliability program: reliability contract,
> reference-engine oracles, waves and gates), spec 20 (scriptable cryptanalysis
> workbench and ecosystem adapters).
> **Core constraint:** interop makes ProofOven the single frontend users run;
> native automation grows over time so ProofOven depends less on external
> checkers without ever overstating what is native.

---

## 1. Mission

Make ProofOven the one place a cryptographer runs proof work:

1. **One frontend.** A user writes `.oven` obligations or imports existing
   models/proofs, and runs one ProofOven command. ProofOven handles exporting
   to external tools, running them as isolated pinned processes, parsing
   statuses, importing proofs/traces, and producing one normalized report with
   model digests and evidence classes.
2. **Native by default where reliable.** Implement native ProofOven proof
   kernels, tactics, and proof-producing automation for the feasible fragments
   (Tier 0-2, section 5.6). Each native rule emits a machine-checked
   certificate and is tested against independent soundness mutants.
3. **Trust through measurement.** Run native and reference engines in shadow
   mode on shared corpora, record agreements/disagreements/unsupported gaps,
   and advance native coverage family by family only when parity evidence is
   met. Never claim parity because a small demo passes.
4. **Explicit uncertainty.** Every result is either CERTAIN relative to stated
   model M, assumptions A, and trusted base T, or explicitly UNCERTAIN with a
   reason class, as defined by Spec 17. External-tool results stay labelled as
   reference-verified unless a native proof certificate independently checks
   them.
5. **Auditable claims and honest refutation.** Accept a structured proof
   dossier/hop graph, attach machine-checked obligations, exact
   concrete-security bound/parameter checks, model-adequacy checks, and the
   shared proof-hole -> attack-obligation bridge (spec 20 section 4.10), so a
   proof gap can be located and, when a concrete counterexample exists,
   independently verified as `NATIVE_REFUTED`—never guessed from a failed
   external proof.

Non-goal: proving all of EasyCrypt/CryptoVerif/Squirrel/SSProve-level
cryptography natively in this spec, or an autonomous proof discoverer.

---

## 2. Current state and baseline inventory (to be reproduced in Phase A)

| Area | Current ProofOven state | Gap this spec addresses |
|---|---|---|
| Certificate kernels | V1/V2 legacy; V3 semantic Core slices (`CoreV3` IND-CPA DDH, `CoreV3Mac` EUF-CMA, `CoreV3Sim` isolated simulator, `CoreV3Hybrid` KEM+DEM; `CoreV3Correct` scheme correctness) | Native tactic/certificate foundation exists only for a small set of fixed shapes |
| Proof strategies | Unhinted `egg`/canonicalize and selected `reduce`/`bad_event`/`stat_tvd` rules certified; many advanced tactics fail closed as admit-equivalent | Need a general proof-script/tactic kernel and more native certified rules for feasible fragments |
| Reference proof backend | Not integrated; no model exporters/status mapping/imported certificates | Spec 21 interface; spec 17 W5 defines adapter architecture, this spec makes it the unified frontend |
| Symbolic engines | Native experimental Horn/MSR/equivalence; Tamarin/ProVerif/DeepSec adapters not production-integrated | Uniform adapter layer + trace back-translation + clear `REFERENCE` vs `NATIVE` classes |
| Oracle/corpus | Existing correctness/examples tests and spec 15/16/17 fixtures; no shared cross-tool proof corpus | Build shared corpus of valid/invalid proofs, mutant statuses, translation invariants, mutation tests |
| Native automation | Bound algebra/exact rationals, rewrite rules, CoreV3 fixed templates; no general tactic search | Grow via proof-producing tactics and certified automation, guided by reference-tool corpora |

The Phase A baseline reproduces every row with commands and commit hashes and
records exact gaps in `reports/baseline.md`.

---

## 3. Reliability contract (inherited from Spec 17, specialized for proofs)

Every result belongs to exactly one class:

### 3.1 CERTAIN

A result is CERTAIN only relative to a stated model M, assumptions A, and
trusted base T, with engine and version recorded:

- **NATIVE_PROVED**: the obligation is accepted by the native ProofOven kernel
  with a complete certificate; the certificate is independently replayed by
  `proofoven-certcheck` (pure Rust) and, when applicable, by the Lean kernel;
  no admits, no unchecked tactics, no custom axioms outside the allowed list.
- **REFERENCE_PROVED**: a named reference tool returned a definite successful
  result for a model generated by an audited translator (model digest bound),
  and ProofOven's status mapper maps that output to the correct class. The
  result is labelled with the tool, version, model digest, translation digest,
  and confidence/bound if the tool reports one. It is never displayed as a
  native proof.
- **SHADOW_AGREED** (an audit/report annotation, not a separate proof class):
  both native and reference engines returned the same definite result after
  independent checks; disagreement is a blocking finding.
- **VERIFIED_ATTACK** (for symbolic trace/witness imports): reference tool's
  attack trace is back-translated into ProofOven's execution model and
  independently replayed/checked natively before being labelled a verified
  attack. Otherwise it remains `REFERENCE_TRACE_UNREPLAYED`.
- **NATIVE_REFUTED**: an obligation/claim is refuted relative to stated model M,
  assumptions A, and trusted base T by either (a) an exact finite-domain
  counterexample or exact bound/violation check accepted by a kernel-side
  checker, or (b) a spec 20 `verified_witness` replayed under the obligation's
  declared model/view/oracle interface and bound to its digests. The report
  states the refutation kind (`counterexample`, `bound_violated`,
  `verified_attack`) and exact statement/assumption/model digests. A failed
  proof, timeout, reference-tool rejection, or heuristic is never
  `NATIVE_REFUTED`.

### 3.2 EXPLICITLY UNCERTAIN

With a reason class and what would resolve it:

- `UNSUPPORTED(construct, location)` -- native engine or adapter does not
  cover this construct/obligation.
- `NO_PROOF` -- no successful proof found/returned.
- `ADMITTED(steps)` -- depends on named admitted steps/axioms.
- `ASSUMPTION-UNRESOLVED` / `ASSUMPTION-INAPPLICABLE` / `ASSUMPTION-BROKEN`.
- `MODEL-GAP` -- property outside model M (e.g. side channel, implementation
  behavior not modeled).
- `MODEL-MISMATCH` -- the audited statement/assumption/model or bound digest or
  interface does not match the claim/model being checked.
- `ASSUMPTION-MISMATCH` -- an assumption's applicability, parameter range,
  distribution, or query-bound side condition fails.
- `PROOF-GAP(hop, obligation, reason)` -- a structured hop/obligation is
  admitted/unproved or a reference proof script rejected/failed to establish it
  (location and failing goal recorded); this is not a refutation.
- `BOUND-INCONCLUSIVE` -- the claimed bound/tightness inequality could not be
  checked in the native exact fragment or by an approved checker.
- `TRANSLATION-UNVERIFIED` -- model exported/imported without audited
  translation validation.
- `REFERENCE-TRACE-UNREPLAYED` -- external attack trace not yet replayed in
  ProofOven semantics.
- `ENGINE-UNAVAILABLE` / `ENGINE-ERROR` / `INCONCLUSIVE` / `TIMEOUT` /
  `BUDGET-EXHAUSTED`.
- `DISAGREEMENT(engines, results)` -- engines returned conflicting definite
  answers; blocks any PROVED/BAKED/verified claim for that obligation.

Never:
- report "secure"/"proved" from a heuristic or a non-definite tool status;
- map timeout, unknown, "cannot be proved", "analysis incomplete", crash, or
  parse failure to PROVED/NO-PROOF for the favourable side;
- hide a reference backend behind a native PROVED label;
- accept an imported certificate without checking its own checker and its
  statement binding to the exact obligation/model digest.

### 3.3 Per-obligation output format

Every obligation line reports: obligation ID, result class, engine (and
version/commit), model/translation digest, assumptions/trusted base, evidence
(certificate path/digest, proof script digest, imported proof/witness digest,
or reason class). The run-level result is the worst class over all
obligations; a run succeeds only if every obligation succeeds. Example:

```
claim Saffron is IND_CPA       NATIVE_PROVED   native CoreV4, cert digest ...
lemma OTP_correct              SHADOW_AGREED   native + EasyCrypt<ver>, model digest ...
protocol NSL auth              REFERENCE_PROVED ProVerif<ver>, translation digest ...
protocol example invariant     DISAGREEMENT    native PROVED vs Tamarin falsified trace ... [BLOCK]
goal hard_fragment             UNSUPPORTED     native lacks fork/rewind; use --backend easycrypt
hop  H3 up-to-bad              NATIVE_REFUTED  exact finite counterexample / verified spec-20 attack ...
hop  H4 reduction              PROOF-GAP       unproved simulation side condition at obligation H4.goal2 ...
```

---

## 4. Scope of tools and native proof fragments

### 4.1 Reference tools in scope (interop frontend)

Adapters must provide: model export/import where the tool consumes a model or
proof script; deterministic invocation; pinned version/commit reporting;
subprocess isolation; status parsing; evidence import; artifact storage.

**Computational proof / frameworks**

- EasyCrypt
- CryptoVerif
- Squirrel
- SSProve (Rocq/Coq)
- Optional: Lean 4 (general proof obligations), Rocq/Coq, F* (where reusable);
  no requirement to replace them.

**Symbolic protocol verification**

- ProVerif
- Tamarin
- DeepSec
- SAPIC+ (as a translation source/companion where applicable)
- Optional/related: Verifpal (if tested), CPSA/Maude-NPA only if time allows.

**Non-goals for adapters in this spec**

- Implementation verifiers (SAW/Cryptol/Jasmin/F*/Kani/CBMC) are reached via
  spec 20's external protocol; included only if needed for a proof obligation.
- No vendoring/linking of GPL tools. Adapters invoke upstream tools as separate
  processes installed via documented environment setup; licences recorded.
- No network access during proof runs; offline bundles and pinned environments
  are the default.

### 4.2 Native proof-automation feasibility tiers

Only feasible, reliable, certifiable fragments become required native scope.
Advanced research fragments are staged after kernel/semantics support exists.

**Tier 0 -- already present / harden and unify (must be complete)**

- Certificate replay and statements binding; CoreV3 kernels; exact rational
  bound checks; finite game evaluation; rewrite/`egg` canonicalization;
  existing V1/V2 compatibility rules.
- Native certificate schema/versioning and independent checker.

**Tier 1 -- near-term feasible and reliable (must deliver)**

- More certificate-producing algebraic/rewrite/equational rules with explicit
  side conditions (typed widths/moduli/groups), including exact probability/
  bound normalization.
- Finite-domain/small-instance obligation checking with exact rational/measure
  arithmetic where the state space fits declared budgets, with explicit
  `BUDGET-EXHAUSTED` otherwise; include bounded finite/exact counterexample or
  distinguisher search over small GameIr/oracle state spaces.
- Exact concrete-security bound/tightness arithmetic: rational/interval
  expression AST, probability normalisation, union-bound/bad-event loss
  accounting, and parameter-sweep violation checks. Asymptotic/Big-O reasoning
  is limited to an explicitly bounded algebraic fragment or delegated to
  approved checkers (e.g. Lean/Mathlib); no general asymptotic proof checker.
- Structured proof-audit dossier/hop-graph schema with obligation statuses,
  admitted-step inventory, statement/assumption/model digest binding,
  model-adequacy/vacuity structural checks (exact where decidable, otherwise
  labelled heuristic), and proof-hole -> attack-obligation export (section 4.4).
- More parameterized core templates analogous to existing CoreV3 slices:
  standard PRF/PRP/OWF/DDH-style reductions, OTP/masking, PRF-MAC EUF-CMA,
  hybrid KEM+DEM, isolated passive simulation, modular-additive/XOR OTP
  correctness, generic composition shapes that can be kernel-checked.
- Proof-script/tactic layer v1: seq/let/inline/sample/alpha-rename/case/
  consequence/transitivity/reduction/bound steps, with proof-state output,
  all steps proof-producing and kernel checked.

**Tier 2 -- medium-term feasible with a real proof logic and library (must
deliver a bounded, measured subset; exact list approved at Gate G-21-B)**

- A relational/program logic for game-based proofs covering structured
  imperative programs: adversary calls as opaque procedures, sampling,
  conditionals, loops with termination/budget side conditions, state/oracle
  interfaces, instruction alignment.
- Certified tactics for common hops: game equality/canonicalization, replacing
  sampled values via bijections/permutations, up-to-bad/coupling for explicit
  bad events, hybrid arguments over fixed families, simple reduction
  transformations, simulation of isolated passive protocols, statistical TVD
  for finite distributions with exact rational arithmetic.
- Automated tactic search for routine goals (rewrite/simplification, linear
  arithmetic/bounds, algebraic identities, finite case splits) with bounded
  budgets and proof-term/certificate output.
- Bridge for formulas that reduce to Lean/Mathlib-checked side conditions
  (e.g. group/field/probability facts), with axioms audited and no hidden
  axioms.

**Tier 3 -- research / deferred (not promised in this spec)**

- Automatic computational protocol proof search at CryptoVerif/Squirrel level.
- General forking/rewinding, adaptive corruption, UC/AsyncUC concurrency,
  H-coefficient, indifferentiability, QROM/O2H, AGM/GGM, lattice reductions,
  general asymptotic/complexity proofs.
- These remain reference-tool territory until soundness lemmas, semantics, and
  kernel support are designed and approved. They may be individual later specs.

Tier 2 exact tactics/families are finalized after Phase A corpus analysis and
approved at G-21-B; Tier 3 items are listed as explicit non-goals, not silent
gaps.

Native-core boundary for proof auditing: no parsing/formalization of arbitrary
paper prose, no arbitrary-reduction validity checker, no general symbolic
protocol engine (shared boundary with spec 20), and no general
asymptotic/complexity proof replacement. Those are expressed as structured
obligations and delegated to optional reference tools/Lean or remain explicitly
`UNSUPPORTED`/`PROOF-GAP`.

### 4.3 Proof-audit dossier and hop graph (native core)

A **proof dossier** is a versioned `.oven`/JSON artifact that records the
structured skeleton of a claim to audit without pretending to be a full formal
proof or a parser for academic prose:

- exact claim/security notion, theorem statement, model/threat model,
  assumptions, parameters, and claimed bound (with statement/model digests);
- games/protocol states, named hops between them, each with its justification
  kind (equality/rename, sampling/bijection, indistinguishability, up-to-bad,
  hybrid, reduction template, assumption use, citation), claimed bound/loss,
  side conditions, and admitted facts;
- per-hop obligation nodes and statuses (`NATIVE_PROVED`, `REFERENCE_PROVED`,
  `ADMITTED`, `PROOF-GAP`, `UNSUPPORTED`, `MODEL-MISMATCH`,
  `ASSUMPTION-MISMATCH`, `NATIVE_REFUTED`, etc.).

It builds on the existing ProofScript/GameIr/ProofCertificate structures. The
native checker validates structure, types, digests, dependency DAG acyclicity,
explicit `ADMITTED` inventory, and exact arithmetic obligations; it does not
accept an informal justification as proved. Export to LaTeX/JSON and optional
export to a reference proof tool are supported. Every hop must either close an
obligation or remain explicitly admitted/gapped—never silently dropped.

### 4.4 Refutation bridge, model checks, and trace validation (shared with Spec 20)

- **Proof-hole -> attack-obligation export.** A structured obligation/hop (or
  structured proof-script goal) can be compiled into the shared spec 20
  `AttackObligation` envelope: exact claim/bound, GameIr/protocol/model/
  statement digests, assumptions, adversary/oracle interface, required
  views, and provenance. Attack scripts/suites or bounded search are untrusted;
  only a spec 20 replayed witness or an exact kernel-side finite/bound check
  produces `NATIVE_REFUTED`. No autonomous attack discovery is promised.
- **Exact bound/tightness checks.** Concrete-security expressions and parameter
  sweeps use exact rational/interval arithmetic, probability normalisation, and
  loss/union-bound accounting; a found exact violation produces
  `NATIVE_REFUTED(kind=bound_violated)` with the assignment. Unsupported or
  asymptotic bounds remain `BOUND-INCONCLUSIVE`/`UNSUPPORTED`.
- **Model-adequacy/vacuity checks.** Structural/exact checks for mismatched
  statement/model/assumption digests, missing adversary oracle access or
  challenge visibility, trivially satisfied/vacuous properties, degenerate
  simulators, unused or non-applicable assumptions, and parameter/query-bound
  mismatches. Exact where decidable; otherwise labelled heuristic and never a
  refutation or proof on their own.
- **Reference rejection diagnostics.** Where a reference tool exposes a failed
  goal, unproven lemma, side condition, or axiom, the adapter stores the raw
  artifact and maps it to `PROOF-GAP`/`inconclusive` with the location; a failed
  proof script is never treated as a refutation of the theorem.
- **Symbolic trace validation.** Shared canonical trace schema with spec 20;
  imported Tamarin/ProVerif/DeepSec traces are untrusted. An independent native
  trace validator/replayer checks them against the `.oven` protocol semantics
  and declared view before `VERIFIED_ATTACK`; otherwise
  `REFERENCE_TRACE_UNREPLAYED`/model-mismatch. Supported-fragment protocol
  export and the common equational/property library mirror spec 20 section
  4.10; no new symbolic engine is added.
- **Semantic shadow comparison.** Shadow mode compares statement/model/bound/
  assumption compatibility and failing obligations, not only status strings;
  every disagreement points to the exact hop/game/obligation that diverged.

---

## 5. Architecture

### 5.1 Unified proof frontend

New CLI surface (names finalized at G-21-B; likely `oven prove`):

- `oven prove <obligation/file> --backend native` -- run native kernel/automation
  only.
- `oven prove ... --backend <tool>` / `--backend auto|all` -- export, invoke
  adapter(s), normalize result.
- `--shadow <tool[,tool]>` -- run native and chosen reference tools on the same
  model; report agreement/disagreement; disagreements fail the run.
- `--emit-model --format <tool>` / `--import-proof <path>` -- export/import
  model/proof artifacts explicitly.
- `--certificate <path>` -- emit native certificate; `--require-native` fails
  unless the obligation has a native certificate (no reference fallback).
- `oven prove <dossier.oven> --audit --format json|latex` -- parse/typecheck a
  proof-audit dossier/hop graph, report per-hop statuses/admitted inventory;
  `--emit-attack-obligation <hop>` exports a shared spec 20 obligation, and
  `--trace <path>` validates/replays an imported symbolic trace. External proof
  and symbolic tools remain optional backend/export choices.
- `--format json|sarif`, exit codes strictly aligned with Spec 17 classes.
- One report lists every obligation across backends, artifacts, engine versions,
  digests, and uncertainty reasons.

No user should need to invoke EasyCrypt/CryptoVerif/Squirrel/SSProve/ProVerif/
Tamarin/DeepSec manually; the frontend owns invocation and reporting. Advanced
users may still access exported model files/artifacts for debugging or use the
reference tools directly if they choose.

### 5.2 Adapter framework

Proposed modules (names finalized Phase B):

- `proofoven-interop`-style adapter registry: tool descriptor (name, binary
  path/version probe, license, capabilities, supported fragment, export/
  import functions, status map, artifact schema).
- Each adapter is a subprocess boundary (not linked library) with pinned
  invocation, timeout/memory/step limits, clean working directory, scrubbed
  environment, offline by default, and stdout/stderr capture limits.
- Determinism/provenance: model serializer canonicalization, serializer/
  translator digest, tool version/commit, command line (excluding secrets),
  environment bundle, exit code, raw output artifact digest.
- Failure handling: binary missing -> `ENGINE-UNAVAILABLE`; version mismatch
  -> explicit warning/refusal per policy; crash/timeout/unparseable output ->
  `ENGINE-ERROR`/`INCONCLUSIVE`; never silently fall back to another engine.
- Status parsing is table-driven per tool/version, tested against captured
  real output corpus; unknown status defaults to `INCONCLUSIVE` and raises an
  audit finding until classified.

### 5.3 Status mapping contract

Every adapter must define a total mapping from the tool's observed status
vocabulary (including proof/attack/unknown/timeout/error/warning/partial) to
Spec 21/Spec 17 classes, with test fixtures capturing each output form:

- definite proof success with metainfo -> `REFERENCE_PROVED` (only after
  model/translation digest checking and, where relevant, proof/axiom audit).
- definite attack/counterexample -> parse into the canonical trace schema and
  `VERIFIED_ATTACK` only after independent native replay/validation; otherwise
  `REFERENCE_TRACE_UNREPLAYED`.
- proof script rejected / unproven lemma / failed side condition while the
  statement is not refuted -> `PROOF-GAP(hop,goal)` / `NO_PROOF`, with the
  raw failing-goal artifact stored; never `NATIVE_REFUTED`.
- exact finite counterexample or exact bound violation from an approved checker
  -> `NATIVE_REFUTED` with statement/assumption/model digests and assignment;
  otherwise `INCONCLUSIVE`.
- can't prove / incomplete / unknown / timeout / budget -> `NO_PROOF` or
  `INCONCLUSIVE`, never `REFERENCE_PROVED`.
- tool error/crash/missing/unsupported input -> `ENGINE-ERROR` /
  `ENGINE-UNAVAILABLE` / `UNSUPPORTED`.
- every mapping is documented in `reports/status-maps/<tool>.md` and tested by
  O3 fixtures.

### 5.4 Translator/model exchange contract

Model export and import are security-critical; a translator bug can prove the
wrong theorem.

- **Canonical model export** from the lowered obligation (games, protocols,
  types, assumptions, adversary interfaces, property, bounds, threat model,
  ROM/QROM/AGM/GGM modifiers) to tool syntax. Preserve names/digests, scope,
  types, widths/moduli, fresh sampling, oracle permissions, and proof context.
- **Translation validation:** for each translator, add (a) structural checks
  (all declarations preserved), (b) alpha-renaming/serialization idempotence
  tests, (c) round-trip where tool/format supports it, (d) checker-verified
  statement/digest binding, (e) independent review and mutation tests with
  known translation bugs. If a faithful translation cannot be established,
  report `TRANSLATION-UNVERIFIED`; do not claim `REFERENCE_PROVED` for that
  obligation.
- **Import** of tool proofs/scripts/certificates: store canonical text +
  digest + tool version; for tools with external checkers (Lean/Coq/etc.)
  recheck if available; verify theorem statement binding to the obligation
  (no name-only or opaque trust); otherwise class is `REFERENCE_PROVED` with
  the tool named, not `NATIVE_PROVED`.
- **Trace back-translation:** parse attack trace/counterexample into the shared
  canonical ProofOven trace schema; execute/validate in ProofOven's semantics on
  the target model and fresh inputs where applicable; only then
  `VERIFIED_ATTACK`.
- **Proof-dossier export/import:** export the structured claim/model/hop graph
  where a backend consumes it; record translator/model/hop digests. A tool
  rejecting an exported proof yields `PROOF-GAP`, not refutation; any bound,
  assumption, or statement mismatch blocks the result as `MODEL-MISMATCH`/
  `ASSUMPTION-MISMATCH`.

### 5.5 Native proof engine

Build inside the existing prover/certcheck/Lean bridge structure:

- **Proof obligation IR / ProofScript**: a canonical proof script/AST whose
  every step elaborates to a kernel step. No unchecked tactic can produce a
  certificate. Each tactic has a machine-checked Lean soundness lemma and a
  matching Rust certcheck replay rule.
- **Certificate format** (V4 or extension of V3, backward compatible) with
  schema version, obligation/model/source digests, statement hash, assumption
  list, used rules and rule versions, trusted-base digest, proof object digest,
  and replay verifier output.
- **Kernel trust boundary:** small audited replay code path, dual-checked in
  pure Rust and Lean; no Lean `sorry`; axiom audit whitelist; deterministic
  resource limits; certificate size/depth limits.
- **Proof-state/tactic debugger:** `oven prove --explain`/TUI shows goals,
  hypotheses, assumptions, applied rules; serialized proof states for tests.
- **Automation:** bounded tactic search, rewrite/simplification, algebraic/
  bound normalization, SMT/Lean side-condition discharge where accepted,
  caching keyed by obligation+rule version+tactic options. All automation
  output is a kernel-checkable proof script/certificate.
- **Import/export of native proofs:** native proof scripts can be exported for
  inspection and migrated; no opaque prover-only internal state.

### 5.6 Shadow mode and native replacement ladder

Shadow comparisons cover semantic statement/model/bound/assumption compatibility
and failing obligations, not only terminal status strings; every disagreement
must identify the hop/game/obligation where engines diverged.

For each proof family/workload, track a maturity state:

1. `REFERENCE_ONLY` -- adapter proves; native unsupported.
2. `NATIVE_CANDIDATE` -- native tactic exists but not yet trusted for the
   family; always compare to reference on corpus.
3. `SHADOW` -- in CI and default runs when reference available, run both;
   any `NATIVE_PROVED` vs reference rejection, or `REFERENCE_PROVED` vs native
   rejection, blocks release and creates a blocking finding.
4. `NATIVE_DEFAULT` -- native result is default; reference still runs in CI
   oracle; user can request reference or `--shadow`.
5. `NATIVE_ONLY` -- reference not required for this family, after explicit
   user approval at a gate, with documented measured parity and audit.

Promotion/demotion is data-driven:
- metrics: number of shared obligations, agreement rate, false positives/
  negatives, automation rate (native proves without user hints), proof-script
  length, runtime, unsupported constructs.
- any disagreement demotes the family back at least one stage until fixed and
  audited.
- No family jumps from REFERENCE_ONLY to NATIVE_ONLY without shadow evidence
  and independent audit.

---

## 6. Verification program, oracles, and subagent orchestration

Spec 21 inherits Spec 17's principle: oracles first, extensive independent
verification, and adversarial review. Because this spec touches proof kernels,
translators, and many tools, **the orchestrator is explicitly allowed and
expected to spawn subagents** to achieve full coverage.

### 6.1 Subagent policy

- The orchestrator may spawn as many subagents/worker sessions as needed for
  corpus collection, translator implementation, tactic implementation, test
  generation, independent audit, red-team attacks, and cross-tool verification,
  subject to the available token/compute budget.
- Subagents must not audit or red-team their own changes. Each wave has at
  least one independent reviewer subagent, and gates use at least one different
  model family from the orchestrator where available.
- Subagents receive only the relevant task, repository access rules, and
  prompts; audit/red-team subagents do not see implementer notes, hidden test
  outcomes, or fix plans.
- Every subagent finding is reproduced by the orchestrator with commands before
  being accepted, gets a regression fixture in the appropriate corpus, and is
  tracked in `reports/findings.md` through fix + independent recheck.
- Coverage gaps are assigned explicitly: every adapter, every status mapping,
  every translator, every native tactic/rule, every certificate schema field,
  every CLI flag/exit class, every corpus family, every tool version must have
  an owner and independent verification report.
- Subagents may work in separate worktrees; the orchestrator owns final
  integration, conflict resolution, and gate commits. No self-reported pass is
  accepted without orchestrator/oracle reproduction.
- The orchestrator stops at external review gates; it does not call an
  external model via network unless the user authorizes it, and all prompts/
  artifacts stay inside `specs/21-native-proof-automation/`.

### 6.2 Oracles and corpora (built before implementation)

- **O1 -- Soundness/regression manifests:** specs 16/18/20/21 runners and
  existing ProofOven tests/correctness corpus must remain green; no false
  `PROVED`/`BURNT` or unsupported->proved mapping.
- **O2 -- Native kernel replay oracle:** independent `proofoven-certcheck`
  verifies every native certificate and replays every kernel step; Lean checks
  soundness lemmas and certificates with axiom audit.
- **O3 -- Reference status oracle:** per-tool captured real outputs and version
  fixtures cover every status class (proved, attack/counterexample, unknown,
  cannot prove, incomplete, timeout, error, unsupported, warnings, partial).
  Mapper must match table exactly; unknown => `INCONCLUSIVE`.
- **O4 -- Shared proof corpus:** curated obligations from ProofOven existing
  examples plus upstream examples/suites for EasyCrypt, CryptoVerif, Squirrel,
  SSProve, ProVerif, Tamarin, DeepSec (with commit hashes and licences) plus
  hand-written cross-paradigm obligations (OTP, ElGamal/DDH IND-CPA, PRF-MAC
  EUF-CMA, KEM+DEM hybrid, isolated simulator, NSL/NSPK, DH, Schnorr, etc.).
  Each entry states expected class/bounds/attack trace and tool support matrix.
- **O5 -- Negative/mutant corpus:** forged certificates, missing source binding,
  wrong statement, wrong bound, width/modulus erasure, admitted tactics,
  unsound tactic mutants, non-terminating scripts, fake tool stdout, malformed
  tool output, timeout/unknown status disguised as success, model/version
  mismatch. Every negative must be rejected or classified uncertain.
- **O6 -- Translation/metamorphic oracle:** variable/function/module renaming,
  alpha-renaming, declaration reordering, formatting/comments, serialization
  round-trip, import/export-idempotence; translation validity checks and
  differential status/result on shared corpus. Any semantic drift blocks.
- **O7 -- Mutation/kill-rate oracle:** automatically mutate native kernel
  rules, tactic soundness lemmas, translator mappings, status maps, and
  certificate fields; required rejection rate (threshold approved at G-21-B)
  plus targeted tests for every mutation class.
- **O8 -- Shadow parity oracle:** run native and reference engines on O4;
  report agreement/disagreement/unsupported/unknown matrix by proof family;
  zero unresolved disagreements where both make definite claims; every
  disagreement gets a fixture, triage, and fix/accept decision.
- **O9 -- Interop frontend/orchestration oracle:** CLI golden tests,
  JSON/SARIF/exit codes, artifact bundle completeness, offline mode, pinned
  version recording, missing-tool/licence failure, no silent fallback,
  subprocess isolation, no unrelated files/network.
- **O10 -- Fuzzing:** parsers (tool output, model/proof imports, certificates,
  proof scripts, model exporters/importers), certificate replayers, status
  mappers; property-based tests and nightly corpus fuzzing.
- **O11 -- Coverage matrix:** every adapter tool/version/status, every translator,
  every native tactic/rule/certificate field, every CLI path, every corpus
  family has automated exercised tests; coverage report required at gates.
- **O12 -- Reproducibility/artifact oracle:** pinned environment/toolchain,
  deterministic model serialization, model/proof/translation/tool digests in
  artifacts, offline re-check, no cache poisoning.
- **O13 -- Proof-audit dossier/hop-graph oracle:** valid/invalid/forged
  dossiers; statement/assumption/model/bound mismatch; admitted-step inventory;
  exact bound/tightness arithmetic and parameter sweeps; model-adequacy/vacuity
  fixtures; proof-gap classification; no failed proof, reference rejection, or
  heuristic becomes `NATIVE_REFUTED` or `PROVED`.
- **O14 -- Refutation bridge and trace-validation oracle:** proof-hole ->
  spec 20 attack-obligation fixtures produce replayed witnesses; exact finite
  counterexample/bound-violation fixtures produce `NATIVE_REFUTED`; forged,
  spoofed, unreplayable, or model-mismatched symbolic traces are rejected;
  bridge/trace-checker code is independent of untrusted parsers/exporters;
  controls stay clean.

### 6.3 Review gates (stop for user approval)

| Gate | Point | Required evidence |
|---|---|---|
| G-21-A | After Phase A (exploration, baseline, literature/model inventory) | `reports/baseline.md`, tool/licence matrix, gap inventory, corpus plan; independent audit; user approval |
| G-21-B | After Phase B (plan: tiers, tactics, adapters, status maps, schema, oracle design) | Approved architecture/scope/per-family native targets; independent audit |
| G-21-C | After Phase C (oracles/corpus built, baseline reproduced) | Corpus runner results before fixes; controls; approval to code |
| G-21-D | After Phase D (interop frontend + all adapter status maps/export/import) | Reference adapters pass O3/O9; trace replay; no silent fallback |
| G-21-E | After Phase E (native kernel/tactics Tier 0-2) | Native certificates, shadow parity reports, mutation/kill-rate; external audit/red-team |
| G-21-F | Before/after native-only promotions | Per-family shadow agreement metrics, audit, user approval |
| G-21-G | After Phase G (cleanup, full validation, final red team) | Complete validation report, known limits, final audit |

At each gate: commit, record commit hash and reports, reproduce findings, add
fixtures, reopen waves, stop for approval.

---

## 7. Work plan

### Phase A -- Exploration, literature, baseline, tool inventory (read-only outside spec folder)

- Inventory existing proof stack: proof strategies, certificate schemas/V1-V3,
  CoreV3 kernels, proof checker, Lean bridge, evaluation/bounds, CLI/bake.
- For each reference tool: repo/version/licence, capability fragment, input
  language, status vocabulary, proof/counterexample artifacts, offline
  installation, existing upstream benchmark/examples, known trust assumptions.
- Literature/documentation review: EasyCrypt, CryptoVerif, Squirrel, SSProve,
  ProVerif, Tamarin, DeepSec, SAPIC+, Lean 4, Rocq/Coq, SMT proof tooling,
  proof-automation/certificate-checking papers; Spec 17's usability/reliability
  findings; proof engineering for pRHL/relational logics.
- Build `reports/baseline.md`, `reports/tool-matrix.md`, `reports/literature.md`,
  and draft O1-O14 plans; run existing tests and collect baseline counts.
- Draft exact Tier 1/Tier 2 native fragments with feasibility notes (Phase B
  finalizes).

Gate G-21-A.

### Phase B -- Design and plan approval

- Finalize:
  - proof obligation/proof-script/certificate schema (V4 extension or new);
  - kernel replay API and trusted base;
  - tactic set and soundness-lemma requirements for Tier 0-2;
  - adapter registry/API, CLI, status mapping tables, translator validation
    method, artifact bundle format;
  - proof-audit dossier/hop-graph schema, obligation statuses, exact
    bound/tightness checker grammar, model-adequacy checks, shared
    attack-obligation and canonical trace schemas, and supported-fragment
    protocol/library export matrix;
  - native replacement ladder, shadow-mode rules, native parity exit targets per
    family;
  - subagent coverage assignments and gate checklist.
- Produce `reports/design.md`, update `progress.md`.

Gate G-21-B.

### Phase C -- Oracles and corpus first (no production behavior changes)

- Implement O1-O14 harnesses/runners first; collect pinned upstream tool
  corpora (respect licences; no vendoring GPL; fetch scripts documented);
  build synthetic shared proof corpus and negative/mutant/translation fixtures,
  including proof-audit dossiers, proof-hole/refutation fixtures, and canonical
  symbolic trace replay/forgery fixtures.
- Baseline runs reproduce current gaps and record expected classes; runner
  exits non-zero until missing features are built.
- Set up isolated environments/images or documented installation scripts for
  reference tools; offline defaults.

Gate G-21-C.

### Phase D -- Interop frontend and adapters (Wave D1-D5)

- **D1:** adapter registry, process isolation, version probe, status mapping
  framework, CLI `oven prove`/export/import/shadow skeleton, artifact bundles,
  normalized report/JSON/SARIF/exit classes.
- **D2:** computational adapters: EasyCrypt, CryptoVerif, Squirrel, SSProve
  (model export, invocation, status parsing, proof artifacts, status-map tests,
  qualification of supported fragments).
- **D3:** symbolic adapters: ProVerif, Tamarin, DeepSec, SAPIC+ where
  applicable; trace parsing into the shared canonical trace schema, native
  validator/replay, best-effort minimisation, structured failed-goal/rejection
  diagnostics; missing/unavailable/timeouts/unknown handling.
- **D4:** translator validation for all exporters/importers (structural checks,
  round-trip/idempotence, golden outputs, mutation tests); supported-fragment
  protocol/dossier export and common equational/property library support matrix;
  statement/assumption/bound/digest binding; tool/version refusal on mismatch.
- **D5:** shadow-mode runner and baseline native-vs-reference parity report on
  O4 corpus; semantic statement/game/bound comparison; `REFERENCE_PROVED` vs
  `NATIVE_PROVED` labelling tests and `PROOF-GAP` vs `NATIVE_REFUTED`
  classification tests; optional general proof tool adapters (Lean/Rocq/Coq/F*)
  as scope allows.

Gate G-21-D (external audit/red-team focused on adapters, translators, status
mapping, frontend).

### Phase E -- Native proof kernel, tactics, and automation (Wave E1-E6)

- **E1:** certificate schema V4 (or extension), proof-script AST, kernel replay
  in Rust + Lean, source/statement/model digest binding, axiom audit, budget/
  size limits, certcheck tooling.
- **E2:** Tier 1 rules/templates; port existing fixed kernels onto general
  kernel where appropriate; alpha/rename/inline/sample/rewrite/bound tactics
  with soundness lemmas and tests.
- **E2b:** native proof-audit dossier/hop-graph schema, obligation statuses,
  admitted inventory, exact concrete-security bound/tightness checker with
  parameter sweeps, and model-adequacy/vacuity structural checks; fixtures for
  forged/mismatched/gapped dossiers and no-false-refutation rules.
- **E2c:** proof-hole -> spec 20 attack-obligation bridge, bounded finite/exact
  counterexample search, `NATIVE_REFUTED` classification and replay-binding
  tests (shared `AttackObligation` and trace schemas).
- **E3:** relational/program logic for Tier 2 structured game proofs; tactic
  semantics, proof states, checker rules; only feasible rules, fail-closed
  everything else.
- **E4:** certified automation: rewrite/canonicalization, finite-domain exact
  checking, SMT/Lean side-condition discharge with certificate/axiom tracking,
  bounded tactic search, proof cache.
- **E5:** proof-state debugger/explain mode, native proof import/export, proof
  script tests, golden certificates.
- **E6:** shadow mode integration, per-family metrics, promotion/demotion
  ladder; produce parity reports for every Tier 1/Tier 2 family; user approval
  before any NATIVE_ONLY promotion.

Gate G-21-E (external audit/red-team focused on native kernel, tactic
soundness, certificates, shadow-mode claims).

### Phase F -- Adversarial verification via subagents (parallel with D/E, continuous)

- Independent subagent teams per area:
  - proof-kernel/certificate red team;
  - adapter/status-map/translator audit + fuzz corpus;
  - native-tactic soundness mutation + proof-script attacks;
  - reference-tool corpus/differential verification;
  - CLI/artifact/offline/isolation red team;
  - coverage-gap auditors (inventory every surface against O11).
- Record every finding in `reports/findings.md` with reproduction, class,
  severity, fixture, owner, fix commit, independent recheck.
- Run mutation/fuzz/nightly; fix and recheck; never let a finding close on
  self-attestation.

Gate G-21-F / continuous as scheduled.

### Phase G -- Cleanup, validation, documentation, release

- Full validation: O1-O14, all manifests/corpora, existing tests/examples,
  certificate replay, pinned offline bundle, shadow parity final, mutation
  kill rate, fuzz clean window.
- Docs: CLI/front-end manual, adapter authoring, status mapping, proof-script/
  tactic language, proof-audit dossier/hop-graph and refutation-bridge guide,
  native fragment maturity matrix, migration guide from each reference tool,
  known limitations/non-goals, trust model.
- `reports/final.md`: what is native vs reference, parity numbers per family,
  unresolved disagreements (must be zero for definite shared claims),
  uncertainty catalogue, exact commands, unresolved Tier 3 items, audit and
  red-team summaries.

Gate G-21-G (final external audit/red-team; user approval).

---

## 8. Deliverables / layout

```
specs/21-native-proof-automation/
  plan.md
  README.md
  orchestrator_prompt.md
  audit_prompt.md
  red_team_prompt.md
  literature/                 (notes, tool matrix, papers)
  reports/                    (baseline, design, status-maps/<tool>.md,
                               parity, findings, coverage, gate-21-*.md, final)
  corpus/                     (shared proof corpus, negative/mutant corpus,
                               translation fixtures, dossiers/hop-graphs,
                               trace/refutation fixtures; manifests + runners)
  tools/                      (corpus runners, reference-environment setup docs,
                               capture fixtures, subagent coverage scripts)
```

Proposed code areas (final names in Phase B):

- `proofoven-interop` (or module): adapter registry, model serializers/
  translators, tool runners, status maps, artifact bundles.
- proof export/import modules per tool and shared canonical model schema.
- native proof engine: proof-script/tactic AST, certificate schema/replayer,
  Lean soundness emitters, certcheck updates.
- CLI `oven prove`/export/import/shadow, JSON/SARIF, exit codes, docs.
- No GPL linkage; adapters invoke upstream binaries/separate installed
  environments; licence/version manifest recorded.

---

## 9. Exit criteria

1. O1-O14 and existing test/correctness/examples suites pass; no regressions or
   unreviewed verdict changes.
2. Every reference adapter in section 4.1 (for the approved version matrix) has:
   export/import where applicable, pinned version reporting, isolated
   invocation, complete tested status mapping, and frontend end-to-end tests.
3. Native Tier 0-2 approved families have proof-producing tactics/kernel rules
   with Lean soundness lemmas, Rust+Lean replay, non-trivial corpus proofs, and
   mutation kill rates meeting user-approved thresholds; zero false PROVED on
   negative/mutant/forged corpus.
4. Shadow parity: on shared corpus where both a native and reference engine
   give definite answers, zero unresolved disagreements; every native failure/
   unsupported case recorded; per-family promotion matrix published and no
   NATIVE_ONLY promotion without explicit gate approval.
5. Translation validation: no `REFERENCE_PROVED` from an unvalidated translator
   or unbound model/statement digest; external proof artifacts and traces
   properly labelled and imported/checked/replayed.
6. Subagent verification: coverage matrix complete; independent audit/red-team
   runs done on all surfaces; all confirmed findings reproduced, fixed, and
   regression-fixtured; no self-attested passes.
7. Native-only core workflows in approved Tier 1-2 families complete end-to-end
   with `oven prove --backend native` using no external proof tools, with
   published measured parity and uncertainty catalogue.
8. Final report documents exact native coverage, reference-tool coverage,
   non-goals (Tier 3), trust base/axioms, reproducible commands, and
   environment/version requirements.
9. A structured proof-audit dossier/hop graph can be parsed, typechecked, and
   digest-bound natively; admitted steps are inventoried, exact concrete-security
   bound/tightness and parameter-sweep checks work, and model-adequacy/vacuity
   structural checks are implemented with honest heuristic/exact labels.
10. Proof-hole -> attack-obligation bridge and bounded finite/exact counterexample
    search produce either a spec 20 replayed witness or a kernel-checked exact
    counterexample/bound violation labelled `NATIVE_REFUTED`; proof gaps, failed
    reference proofs, timeouts, and heuristics never produce a refutation, and
    bounded-search exhaustion is `INCONCLUSIVE`.
11. Canonical symbolic trace validation/replay is independent of external
    adapters, rejects forged/unreplayable/model-mismatched traces, and accepts a
    valid trace as `VERIFIED_ATTACK`; protocol export covers a declared supported
    fragment with translation validation and a common equational/property
    library support matrix; no core audit workflow requires an external install.
12. The proof-audit flaw cross-corpus (shared with spec 20) classifies selected
    spec 17 `flaw_*`/standard broken-proof entries honestly
    (`refuted_native`/`refuted_by_attack`/`proof_gap`/`model_only`/`unsupported`/
    `out_of_scope`) with fixed controls and verified citations.

---

## 10. Risks and mitigations

| Risk | Mitigation |
|---|---|
| Overclaiming native equivalence / completeness | Tiered scope; per-family shadow parity metrics; user approval gates; explicit Tier 3 non-goals |
| Translator silently changes statement/model | Structural + round-trip + golden + mutation tests; statement digest binding; unvalidated => `TRANSLATION-UNVERIFIED`; independent audit |
| Status mapper maps unknown/timeout to success | Captured-output fixtures per tool/version; total mapping table; unknown default `INCONCLUSIVE`; red-team/fuzz |
| External tools/licences/drift | Subprocess-only, pinned env, licence manifest, no GPL linkage, offline artifacts; `ENGINE-UNAVAILABLE` explicit |
| Native tactic unsoundness | Every tactic proof-producing; Lean soundness lemma + Rust checker; mutation/kill tests; red-team; no admit hidden |
| Shadow mode disagreements or self-graded parity | Automated oracle, blocking disagreements, promotion gated, independent audit; fixtures for every disagreement |
| Subagents game/shortcut verification | Independent roles, no self-audit, orchestrator reproduces findings, coverage matrix, external gates on another model family |
| Scope/expensive corpus/tool integration | Oracles-first phased waves; exact Tier 1/2 scope approved G-21-B; optional adapters incremental; Tier 3 deferred |
| Proof explosion/performance | Budgets, caching, tactic search bounds, `INCONCLUSIVE`, simple fragments first; measured benchmarks |
| Dossier/hop graph under-specified or heuristic shown as proof/refutation | Explicit `ADMITTED`/`PROOF-GAP` inventory; exact vs heuristic labels; negative/mutant dossier oracle O13; no prose parsing claim |
| Refutation bridge miscompiles obligation or over-trusts attack output | Shared digest-bound `AttackObligation`; attack scripts untrusted; spec 20 replay kernel; independent trace validator/replayer; red-team/fuzz fixtures |
| Exact bound checker gives false certainty or overreaches asymptotics | Rational/interval semantics with side-condition checks; concrete-security scope only; asymptotic/Big-O remains bounded or delegated/`BOUND-INCONCLUSIVE` |
| Native audit scope creeps into proof-assistant/symbolic-engine research | Tier boundaries and explicit non-goals; optional reference adapters; native core limited to dossier/obligation/trace/bounded checks; gate approval |
| New audit workflows become external-tool dependent | Native W17/core dossier/trace/bounded checks run without external installs; missing tools explicit `UNSUPPORTED`/`ENGINE-UNAVAILABLE`; optionality tested |

---

## 11. Key grounding references (verify in Phase A; do not cite blindly)

- EasyCrypt; CryptoVerif; ProVerif; Tamarin; DeepSec; Squirrel; SSProve;
  SAPIC+; Lean 4; Rocq/Coq; F*.
- Spec 17 (`specs/17-verified-reliability/`) reliability contract, oracles,
  and gates; Spec 15 semantic core; Spec 20 scriptable cryptanalysis workbench
  (shared `AttackObligation`/canonical trace envelope, section 4.10, and
  proof-audit flaw cross-corpus, section 7.6).
- Proof-assistant/certificate-checking practice: small trusted kernels,
  proof-producing automation, axiom audits, differential/kill-rate testing.
- Upstream tool documentation and example suites for corpus selection
  (record exact URLs, versions/commits, licences in `literature/`).

---

## 12. Order and rough size

Phase A (1-2 weeks) -> Phase B (1 week) -> Phase C (1-2 weeks) -> Phase D
(4-6 weeks; parallel per tool, including supported-fragment protocol/dossier
export and trace validation) -> Phase E (5-10+ weeks for Tier 0-2 plus native
dossier/refutation/bound-check core; exact scope from B) -> Phase G (1-2 weeks),
with Phase F continuous/parallel and external gates at every phase. These are
planning estimates; G-21-B and G-21-E re-estimate from measured corpus results.
