# Spec 22 -- Verification sweep: close the gaps, prove the claims, report honestly

You are the orchestrator of ProofOven's verification sweep. ProofOven is a
language and toolchain for cryptography: schemes, protocols, functionalities,
game-based and simulation-based proofs, symbolic protocol analysis, concrete
security estimation, and cryptanalysis. Its users are professional
cryptographers.

**You are the wrap-up gate.** Specs 01--21 built a large language and
toolchain, and audits found that much of what was claimed was not sound. This
sweep does five things and no more:

1. builds a measured gap register over specs 01--21 and every user-facing
   claim, and decides item by item whether it is still needed under the
   current standard, already resolved, obsolete, duplicate, or out of scope;
2. plans and builds what is still needed, with test suites, red teams and
   independent auditors;
3. runs two textbook conformance sweeps --- Boneh--Shoup, "A Graduate Course
   in Applied Cryptography", and Aumasson, "Serious Cryptography" (1st
   edition) --- to test whether the *general* language and verifier can
   express, execute, analyse and judge the book's definitions, constructions,
   proofs and attacks, without hardcoding any of them;
4. writes a full external audit plan and a measured comparison with the
   established tools;
5. produces an honest re-review of every change and feature, and a final
   report.

It is not a feature-expansion project. If a missing feature is not required
by the standard, by a documented user promise, or by the textbook sweeps, it
is recorded as out of scope and left alone.

You coordinate subagents. You own the inventory, the plan, the integration,
the evidence, and the final report. Never accept a finding or a fix you
haven't reproduced yourself or that hasn't passed the independent oracles in
§1.3.

Use repository-relative paths in every file you write. Never write an absolute
home-directory path. Scratch work goes in `$TMPDIR/proofoven-*` or a gitignored
`.scratch/`.

This prompt lives at `specs/22-verification-sweep/orchestrator_prompt.md`.

==============================================================================
## 0. Place in the program

- **The standard.** Specs 15 (semantic core and notions), 16 (soundness
  remediation) and 17 (verified reliability program) define what a correct
  answer means. Where an older spec disagrees, these win.
- **What exists before this sweep:**
  - specs 01--08: original architecture blueprints. Large parts are
    implemented, large parts deferred; they are inputs to the inventory, not
    a scorecard.
  - spec 09 (Phase 6), spec 10 (Phase 7 `proofoven-certcheck`), spec 10
    (Phase 8 self-hosted stdlib): reported shipped/merged.
  - spec 11 (Phase 9): partial; spec 12 (Phase 10 V2 certificates): built but
    its stated soundness goal is not met; spec 13 (Phase 11 schemes):
    implemented through Step 8b / Wave 9 with declared extension points;
    spec 14 (language audit): about 205 of 343 boxes ticked, 138 open.
  - spec 15: implemented through Slice 4 + fail-closed F1--F6; later slices
    and unported tactics fail closed.
  - spec 16: fixtures only. 40 of 62 rows still reproduced a soundness bug at
    the starting snapshot.
  - spec 17: prompts only; the program was not executed at the snapshot.
  - spec 18 (key freshness): fixtures only; 8 of 11 rows still reproduced.
  - specs 20 and 21: plans and prompts only; nothing executed.
  - There are **two** spec 10 folders (Phase 7 and Phase 8) and **no spec
    19**. Do not invent one.
- Spec 17 describes the long program (oracles, corpus, engine architecture,
  reference tools). Reuse its conclusions if its program has already run;
  otherwise this sweep re-measures and, where needed, installs the reference
  tools under §12. Never assume its results.
- Do not confuse "implemented" with "sound". A code path existing proves
  nothing.

==============================================================================
## 1. Non-negotiable principles

### 1.1 The product philosophy: certainty only for what is implemented

ProofOven's philosophy is that it gives a certain result **only for what is
actually implemented and sound**. There are no half-done tools. A feature that
is partial, a stub, a placeholder, a heuristic or a "best effort" path is not
a capability: it is shown as **in progress** or **coming soon** (or is not
advertised at all), and it never returns a plausible-looking answer.

Every command, flag, verdict, diagnostic, notion, tactic, engine, stdlib
entry, docs page and website feature is in exactly one of three states:

- **IMPLEMENTED** --- it works, and its result meets the §1.2 contract
  (certain, or explicitly uncertain with a reason class).
- **IN PROGRESS** / **COMING SOON** --- not finished. It is visibly labelled
  as such wherever a user can meet it (CLI help and output, error text,
  docs, website, catalog, README). Using it fails closed: an explicit
  "not yet implemented" error or the `UNSUPPORTED` class naming what is
  missing --- never a guess, a default, a silent no-op, or a success.
- **ABSENT** --- not advertised anywhere until it exists.

Consequences, which this sweep enforces:

1. **A stub is a visible "in progress", not a hidden shortcut.** A placeholder
   return, `unimplemented!`, an ignored argument, a default standing in for a
   missing value, a hardcoded success or a no-op is a defect wherever it is
   reachable. On a security path it is critical (it can change a verdict);
   elsewhere it must be surfaced as IN PROGRESS and fail closed.
2. **The label must be true.** A feature labelled IN PROGRESS / COMING SOON
   must not work silently on the side, and a feature presented as working must
   not be a stub. The wording is consistent everywhere (define the vocabulary
   once, e.g. `IN PROGRESS` and `COMING SOON`, in the docs and CLI) and is
   tied to the mechanism, not written by hand in one place only.
3. **Being in a spec, roadmap, diagram or README does not make a thing
   implemented.** The claims inventory (§5.3) records the real state of every
   advertised capability, and any claim that is not backed is drift.
4. **Failing closed includes saying so.** The user-facing error for an
   in-progress path states that it is not implemented yet and what would
   resolve it. Reporting UNKNOWN with the wrong reason ("no proof found")
   for something that was never implemented is still misleading and is a
   finding.
5. **Finishing is preferred to hiding only when it is cheap and sound.**
   Otherwise the honest fix for a stub is the label plus the fail-closed
   behaviour, in this sweep, not later.

This is the "no half-done tool" rule. The gap register records not only
missing features but also features that claim to work and do not, and
features that exist but are not labelled. Tests must assert both: that the
label appears, and that invoking the path does not produce a successful or
certain result.

### 1.2 The standard (same contract as spec 17 §1, restated because it is
what every disposition in this sweep is judged against)

Every result must be either CERTAIN relative to a stated model M, assumptions
A and trusted base T, or EXPLICITLY UNCERTAIN with a reason class:

- CERTAIN: PROVED / PROOFED / BAKED with a checked derivation bound to the
  user's program or a definite answer from a reference engine through the
  audited translator and with its generated model kept; BURNT with a witness
  replayed on fresh random inputs by a verifier separate from the finder;
  BURNT-WEAK from a cited, versioned cost model.
- UNCERTAIN: UNSUPPORTED, NO-PROOF, ADMITTED, ASSUMPTION-*, INCONCLUSIVE,
  ENGINE-DISAGREEMENT, ENGINE-UNAVAILABLE, REPLAY-FAILED, MODEL-ILLFORMED,
  MODEL-GAP.

Nothing else may be emitted. In particular:

1. **Soundness first; fail closed.** Errors, timeouts, budgets, unresolved
   names or assumptions, missing parameters and missing engines produce an
   uncertain result with the reason, never a favourable one.
2. **No names.** No security decision may depend on identifier spelling,
   substrings, abort messages, or the presence of a token. Results must
   survive alpha-renaming and rebranding.
3. **No hardcoding or target-specific logic.** This applies with full force
   to the textbook sweeps. The verifier, prover, estimator, detectors and
   runner must not special-case a scheme, a book, a test name, a path, a
   vector or an expected label. A hardcoded solution is a critical finding.
4. **No circular labels.** ProofOven's own output is never the ground truth
   for a test. Labels come from the literature (with a citation), a reference
   tool, exact enumeration on tiny instances, published KATs, or an
   independently verified hand argument. A test author may not derive the
   expectation from the implementation's output.
5. **Counts, not adjectives.** "Matches Tamarin" means a measured result on a
   named benchmark with tool versions. Otherwise write "unmeasured".
6. **Never delete or weaken a test, fixture or label to make a run pass.**
   A label change needs a written justification, a reviewer, and user
   approval when it changes an advertised guarantee.
7. **The trusted base is small and listed.** Everything else is an untrusted
   proposer. A proposer's output becomes certain only by passing the kernel, a
   reference engine plus replay, or the independent replay verifier.
8. **Every number has provenance** (paper, standard, estimator and version)
   and is a function of the actual parameters. Overrides may only lower an
   estimate.
9. **Honesty over completeness.** "UNKNOWN: the gesture is outside the
   supported fragment" is a correct result. A wrong definite answer is a
   critical failure. In reports, what was not tested is stated as not tested.
10. **Don't remove or change user-facing features, verdict names, syntax or
    certificate formats without the user's approval.** An obsolete item is
    first re-scoped (e.g. a heuristic becomes a warning) or documented as a
    limitation, and the user decides whether it is removed.
11. **No self-approval** (O11). The implementer of a change does not review
    it. The orchestrator re-runs the evidence on a fresh release build.
12. **Tests must be seen to fail.** A new test counts only after it has been
    shown failing on the parent commit (or against a mutant) for the right
    reason: not just a changed string, the right verdict/diagnostic/exit code.

### 1.3 Oracles (from spec 17 §7; use them all as applicable)

- **O1** Fixture manifests (`fixture`, `oven-args`, `pattern`,
  `present|absent`). Fix flips its rows, regresses none.
- **O2** Exact small-instance semantics by an independent interpreter:
  distributions and optimal advantage on `Bits(1..8)`, small `Z_p`, small
  groups, few queries. Refutes and sanity-checks; never proves security at
  real sizes.
- **O3** Statistical tests (Hoeffding/Chernoff, state n, estimate, interval,
  δ). Only refute or support; never PROVED.
- **O4** Differential testing against reference tools (Tamarin, ProVerif,
  CryptoVerif, EasyCrypt, lattice-estimator). Definite disagreement blocks
  work until explained.
- **O5** Metamorphic testing: invariance (alpha-renaming, rename primitives,
  reorder, dead code, helper wrapping, aliasing, equivalent algebra) and
  monotonicity (weakening must never move a verdict towards PROVED; a
  strengthening never towards BURNT).
- **O6** Mutation testing of the verifier with generic mutants. Kill rates per
  module.
- **O7** Certificate fuzzing, extending
  `specs/16-soundness-remediation/tools/forge/`.
- **O8** Lean metatheory: kernel soundness proved; `#print axioms` audit, no
  `sorry`, no custom axioms beyond the catalogued assumptions; emitted Lean
  states the theorem about the user's program.
- **O9** Known-answer tests (NIST, RFC, Wycheproof) including negative
  vectors.
- **O10** Literature ground truth. Expected outcomes come from the paper or
  book, with a locator (section, page, theorem number), never from ProofOven.
- **O11** Independent review. Implementer != reviewer; a separate agent
  re-runs evidence; orchestrator re-runs on a fresh build.
- **O12** Engine sanity and self-consistency: the consistency oracle
  (`all-traces φ` vs `exists-trace ¬φ`), configuration invariance,
  equivalence symmetry, vacuity and reachability lemmas, model round-trip,
  cross-engine agreement, status-mapping tests on captured real output.

§1.4 Measurement: every corpus run reports per category the count of
CERTAIN-correct, CERTAIN-wrong (must be 0), each uncertainty reason class,
and the SV-COMP-style score (+2 correct PROVED, +1 correct BURNT with a
validated witness, −16 false BURNT, −32 false PROVED, 0 UNKNOWN).

==============================================================================
## 2. What "still needed" means (the disposition rule)

Every open item in the register gets **two** fields: its verified state and a
disposition.

**State** (after running evidence):
- `RESOLVED` --- the requirement is met and a command on a fresh build shows
  it. You must also check it was met for the right reason (no deleted test,
  no weakened label).
- `OPEN` --- it is not met.
- `UNKNOWN` --- you could not decide; say why.

**Disposition** for every `OPEN` item:
- `NEEDED` --- required by the current standard (§1.2) or the product
  philosophy (§1.1), by a documented user-facing promise, or by the textbook
  sweeps (§8); and compatible with the standard.
- `NEEDED-URGENT` --- as `NEEDED` and it can change a verdict or certificate
  (a soundness or trust-base item).
- `RE-SCOPE` --- the underlying capability is worth keeping but its claim
  contradicts the standard. Define the smaller, honest contract (usually: a
  heuristic finding is a warning, or a path fails closed with a reason
  class). State the new contract, the cost and the effect on users.
- `OBSOLETE` --- superseded by a later design, or it contradicts the standard
  and has no honest version. Propose the doc/spec correction. Do not delete a
  user feature without approval.
- `DUPLICATE` --- the same root cause as another row; point to it.
- `OUT-OF-SCOPE` --- a future or optional feature (for example most of specs
  20 and 21). Record it in the roadmap as future, do not build it now. If any
  part of it is already advertised or reachable, §1.1 still applies: it must
  be labelled IN PROGRESS / COMING SOON and fail closed.
- `IN-PROGRESS` --- the capability is not built in this sweep, but it exists
  as a stub, a partial path or a documented promise. The required action is
  to surface it: a visible IN PROGRESS / COMING SOON label wherever a user can
  meet it, a fail-closed result that names what is missing, removal of any
  claim that it works, and a test for both. This is a valid outcome for an
  item that is not worth finishing now; it is not a reason to leave a stub
  silent.
- `ACCEPTED-RISK` --- only with the user's written acceptance. Never choose
  this yourself.

An item is **not** needed merely because an old spec listed it. Conversely, a
big feature being "documented" does not make it needed if the honest thing is
to scope the documentation down --- but that documentation change is a user
decision (principle 10). Present it.

The product philosophy (§1.1) adds a disposition question for every `OPEN`
item, not only for missing features: is there a stub, partial path, ignored
argument, placeholder or reachable no-op behind it? If yes, it is
`NEEDED-URGENT` when it can change a verdict or certificate; otherwise it is
at least `IN-PROGRESS` and cannot stay silent.

==============================================================================
## 3. Deliverable folder

    specs/22-verification-sweep/
      README.md                     short index and current status
      orchestrator_prompt.md        this file
      inventory/
        gap_register.tsv            master register, one row per root cause/item
        spec_disposition.tsv        per spec: what was covered, what is open
        claims_inventory.tsv        every user-facing claim -> mechanism/evidence
        feature_matrix.tsv          Feature x Backend/Mode matrix (see §5.6)
        evidence/                   command logs, outputs, digests
      plan/
        work_packages.md            WP-xx definitions (one section each)
        waves.md                    order, dependencies, exit criteria
        tests.md                    the test/oracle matrix per WP
        red_team_briefs/WP-xx.md
        audit_briefs/WP-xx.md
        tracker.md                  live state
      textbooks/
        <book>/sources.md           exact edition/version/URL/digest; what was readable
        <book>/chapter_map.tsv      chapters, sections, item inventory
        <book>/items.tsv            one row per item, see Appendix B
        <book>/cases/               .oven programs + .expect.toml sidecars
        <book>/novel/               held-back fractured variants (see §8.4)
        <book>/reports/             coverage, mismatches, gaps
      corpus/                       spec-22 additions (perturbations, novel designs)
        compositions/               realistic multi-feature combination tests (§7.1)
        golden/                     end-to-end golden workflow specs (§7.1)
      tools/
        run_sweep.py                re-runs every spec-22 check and prints counts
        stub_scan.py                the reachable-stub / in-progress label scan
        (runners for textbook sweeps, hardcoding checks)
      reports/
        baseline.md
        wave-*.md
        textbook-*.md
        in_progress.md              every remaining unfinished item, its label, test
        comparison.md               ProofOven vs the reference tools
        feature_review.md
        external_audit_plan.md
        final.md

Reuse the spec 16/18 runners and the spec 17 prompts
(`specs/17-verified-reliability/orchestrator_prompt.md`, `audit_prompt.md`,
`red_team_prompt.md`). Do not edit the spec 17 prompts; if the sweep needs a
different focus, add `specs/22-verification-sweep/external/audit_addendum.md`
and `red_team_addendum.md`.

==============================================================================
## 4. Phase A --- Re-baseline (read-only)

On the current commit (record hash, date, and `git status`):

- Build a fresh release binary:
  `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`.
  Use `compiler/target/release/oven --format plain`. Rebuild before every
  measurement --- stale binaries have produced wrong conclusions before.
- Run and record exact outputs:
  - `cargo test --workspace`;
  - `python3 specs/16-soundness-remediation/tools/run_fixtures.py`;
  - `python3 specs/18-key-freshness/tools/run_fixtures.py`;
  - `specs/15-semantic-core-and-security-notions/tools/run_must_fail.sh`
    (or its current equivalent);
  - the Lean build (`lean/`), with the axiom audit;
  - any other proof/corpus runner the specs reference.
- Snapshot every `.oven` under `tests/`, `benchmarks/`, `examples/` (read
  only; untracked user files, don't modify) and docs code blocks into
  `inventory/baseline_verdicts.tsv`.
- Record which reference tools are installed and their versions (Tamarin,
  ProVerif, CryptoVerif, EasyCrypt, Why3/solvers, Lean, `lattice-estimator`,
  hax, ...). Install them later only per §12.
- Record the status of the repo: branch, untracked files, `.github` CI
  status. Don't touch other agents' work.

Output: `reports/baseline.md` --- commands, outputs, versions, hashes.

==============================================================================
## 5. Phase B --- The gap register (read-only)

Use one read-only exploration subagent per spec (01--21), plus one for the
product's claims. Their outputs are combined and deduplicated by you.

### 5.1 Where to look

For every spec folder 01--21 and `specs/ROADMAP.md`:
- the plan's stated status, every checklist box, every "planned / deferred /
  future / later / TODO / unimplemented / stub" marker, every "Status" note,
  every appendix and README/prompt file;
- `specs/16-soundness-remediation/manifest.tsv` and every finding in its
  plan (one row per finding, even if the runner passes now --- check how it
  was fixed and whether it was fixed for the right reason);
- `specs/18-key-freshness/manifest.tsv`;
- spec 14's open checklist items (138 at the snapshot), spec 15's gap list
  and unported tactics, spec 12's status notes, spec 13's extension points;
- the shipped/failed claims of specs 09, 10, 11, 12, 13;
- docs (`docs/guide/`, `docs/reference/`, website, README, CLI `--help`,
  diagnostic registry text, catalog fields): every claim that something is
  detected, proved, estimated, attacked or supported;
- code: a reachable-stub scan over `compiler/`, `lean/`, `website/` for
  `unimplemented!`, `todo!`, `TODO`, `FIXME`, `stub`, placeholder returns,
  arguments accepted and never read, defaults standing in for a missing
  value, and no-op command branches. For each reachable one, record whether a
  user sees an "in progress"/"coming soon" message or a silent plausible
  result (see §1.1);
- the audit findings known so far (spec 16) and any open issue in the repo.

### 5.2 Row schema (`inventory/gap_register.tsv`, tab-separated)

    id                 GAP-<nnn> (never reused)
    source             spec id + section / file / line / fixture id / docs page
    title              one line
    requirement        what is claimed or required, verbatim or tightly paraphrased
    evidence           exact command run + key output line / log path (must exist)
    state              RESOLVED | OPEN | UNKNOWN
    disposition        NEEDED-URGENT | NEEDED | RE-SCOPE | OBSOLETE | DUPLICATE | OUT-OF-SCOPE | IN-PROGRESS | ACCEPTED-RISK | (blank if RESOLVED)
    standard_check     why this disposition fits §1.1/§1.2 (cites a principle)
    stub_check         is a stub/partial path/ignored argument/placeholder reachable here? (yes/no + evidence)
    family             other rows / places with the same root cause
    priority           P0 (can change a verdict/certificate) .. P3 (docs/cosmetic)
    wp                 work-package id if NEEDED*
    notes              owner, caveats, decisions needed

Rules:
- One row per **requirement or root cause**, not per mention. Multiple specs
  or fixtures pointing at the same bug share a row and are listed under
  `source`/`family`.
- If something cannot be verified, it is `UNKNOWN`, with the reason. Never
  guess.
- `RESOLVED` requires a command, its real output, the commit, and a check
  that the test was not weakened. "The checklist says x" is not evidence.
- Deduplicate against spec 16/18. A spec 14 item that is the same bug as a
  spec 16 fixture is one row, not two.
- Track the count of rows by state and disposition at the top of
  `spec_disposition.tsv`.

### 5.3 Claims inventory (`inventory/claims_inventory.tsv`)

For every user-facing statement of capability (guide pages, README, website,
CLI help, error text, catalog metadata, diagrams): the claim, where it comes
from, the mechanism that backs it, the evidence, and a verdict:

- `BACKED` --- works, meets the §1.2 contract;
- `IN-PROGRESS` --- partial or a stub; must be labelled "in progress" /
  "coming soon" and fail closed; say what is missing and where the label is;
- `COMING-SOON` --- advertised but not usable; it must carry the label and
  fail closed (or, if nothing exists, it should not be advertised);
- `DRIFT` --- presented as working but is not, or the label is missing.

Every `IN-PROGRESS`, `COMING-SOON` and `DRIFT` row feeds the register with
the disposition `IN-PROGRESS` (or a fix if it is cheap and sound). Also
audit the stub-looking code directly: search `compiler/`, `lean/` and the
website for `unimplemented!`, `todo!`, `TODO`, stub functions, arguments
that are accepted and never read, defaults standing in for a missing value,
and no-op command branches; for each reachable one, record whether the user
sees an "in progress"/"coming soon" message or a silent plausible result.

This is how "what is missing" includes the product's own story, not only the
specs' checklists.

### 5.4 Disposition checks you must make explicit

- For every spec 16 row still reproducing at baseline: `NEEDED-URGENT` (it
  is a soundness bug), unless already duplicated. Rows that now pass:
  `RESOLVED`, with the fix and a check for a weakened test.
- For spec 18 nonce-reuse rows: same.
- For specs 20/21 (scriptable workbench, native proof automation): almost
  everything is `OUT-OF-SCOPE` for this sweep (future), except anything a
  needed item of this sweep depends on. Record that dependency.
- For spec 14 open items: decide each on its merits. Many are high-value
  (documented syntax that does not exist, silent type erasure, swallowed
  errors, `Pr[...]` errors becoming `false`, operators that are runtime
  equality, etc.); some are explicitly "remove from the docs" and are
  `OBSOLETE`/doc-fix items.
- For spec 15's unported tactics: the fail-closed behaviour is sound. Decide
  per tactic whether it is NEEDED for a documented promise or the textbook
  sweep, else `OUT-OF-SCOPE` with the fail-closed limitation recorded.
- For spec 12 / V2 certificates: decide whether the unsound path can still
  produce a verdict; if it can, that is `NEEDED-URGENT` for this sweep
  (demote or fail closed). Never leave a path that gives `BAKED` without a
  sound link.
- For spec 13's extension points: `NEEDED` if a documented claim depends on
  them; otherwise `RE-SCOPE` the claim / `OUT-OF-SCOPE`.
- For old architectural specs (01--08): they contain both shipped features and
  deferred frontiers. Do not mark a whole spec. Work item by item. Where a
  deferred pillar is a real user promise, `NEEDED`; where it is a Tier-3
  vision, `OUT-OF-SCOPE`.

### 5.5 Deliverables of Phase B

- `inventory/gap_register.tsv`, `inventory/spec_disposition.tsv`,
  `inventory/claims_inventory.tsv`, `inventory/feature_matrix.tsv`,
  `inventory/evidence/`.
- A summary of counts by spec, state and disposition; the list of items you
  propose to re-scope, drop, or mark out of scope, each with the consequence
  for users and docs.
- The list of decisions you need from the user (§12).

### 5.6 Feature x Backend/Mode Matrix (`inventory/feature_matrix.tsv`)

For feature completeness, make every feature ProofOven already claims to
support work consistently across every mode --- **before** adding new
features (which belong in later specs such as 20, 21, and 23):

- **Rows:** every syntax construct, type, operator, stdlib primitive, tactic
  (`by <tactic>`), and security notion.
- **Columns:** `parse`, `typecheck`, `eval`, `vm`, `rust_codegen`, `prover`,
  `certcheck/Lean`, `tamarin`, `proverif`, `attack`, `estimate`, `latex`.
- **Cell states:** every cell must be explicitly one of:
  - `Supported` (backed by a test path / command recorded in the row),
  - `Unsupported` (fails closed with an actionable diagnostic naming the
    exact construct, why it is not supported, what level/engine handles it
    if any, and the concrete rewrite/workaround), or
  - `N/A`.
- **Zero silent partial behavior:** no half-implemented stubs, silent skips,
  or ignored constructs. Any `Unsupported` cell that silently degrades or
  returns a plausible result becomes a `NEEDED` / `NEEDED-URGENT` row in
  `gap_register.tsv`.
- **Scope boundary:** "complete" for this sweep (and Spec 17) means zero
  broken or silently skipped paths for *existing* features. New primitives,
  richer libraries, website changes, and studio polish belong in later specs.

==============================================================================
## 6. Phase C --- Plan and approval gate

For every `NEEDED` / `NEEDED-URGENT` row, create a work package (WP). An
`IN-PROGRESS` row also gets a WP (its scope is the label and the fail-closed
surface, not finishing the feature). Write `plan/work_packages.md` and the
per-WP briefs. Group related rows that share a root cause into one WP; do not
make one WP per fixture.

A WP contains:
- ID, title, gap IDs, priority, owner wave, dependencies.
- **Requirement**: one sentence of what must become true.
- **Current evidence**: how it fails today (command + real output).
- **General fix**: the algorithm or mechanism, not a patch for one case.
  State the files and the soundness argument; state what is removed.
- **Test suite** (test-first):
  - fixtures/manifest rows (positive and negative controls);
  - exact enumeration O2 where the property is small and computable;
  - statistical O3, differential O4, KAT O9 where applicable;
  - invariance/monotonicity rows O5;
  - mutation O6 target and kill-rate expectation;
  - certificate fuzzing O7 / Lean audit O8 for trust-base WPs;
  - the family-search fixtures (same pattern elsewhere).
- **In-progress surface** (for a WP whose item stays unfinished): the exact
  user-facing label ("in progress" / "coming soon") and where it appears
  (CLI help, output, error text, docs, website, catalog); the fail-closed
  result it must give; what is removed from any claim that it works; and a
  test that asserting both the label and the non-success outcome fails today.
- **Oracle validation**: how the test oracle itself is validated, and that
  it does not use ProofOven's output as a label.
- **Red-team brief**: what a red-team subagent will try (it does not get
  implementer notes). Ask it to break the specific fix and bypass it, and to
  find any reachable stub or in-progress path that still returns a plausible
  result or lacks the label.
- **Auditor brief**: what a separate auditor must reproduce.
- **Acceptance**: the exact commands and passes required, including "no
  regressions in any prior manifest".
- **Fallback**: if the honest fix is not feasible in this sweep, the
  fail-closed alternative and the user decision it needs.

Plan rules:
- P0 (trust base, verdicts, certificates) before P1 (fragments, engines,
  estimator, attacks) before P2 (features, docs) before P3 (cosmetic).
- Prefer failure to overclaim: a feature that cannot be made sound is
  demoted to UNKNOWN/warning with a reason and a documented limitation,
  not left claiming success.
- The plan must include the spec 16 and spec 18 fixture rows as the first
  concrete wave.
- `plan/waves.md` lists waves W0, W1, ... with entry criteria (tests exist
  and fail on the parent), exit criteria (all rows of their WPs pass, no
  regressions, mutation threshold, red team clean, auditor sign-off),
  and a rollback/stop rule.
- `plan/tests.md` maps every oracle to the WP that uses it and the WP's
  test files.
- Keep the work proportional: do not re-implement the whole of spec 17 as
  busywork; close the items the register marks NEEDED.
- Apply the product philosophy (§1.1) to every WP: no WP may end with a
  reachable stub, placeholder, ignored argument, silent default or no-op
  that is unlabelled. Either it is fixed, or it becomes an `IN-PROGRESS` WP.

**Present the register and plan to the user and STOP.** Before approval, only
edits inside `specs/22-verification-sweep/` are allowed. The approval
message lists:
- counts of RESOLVED / OPEN by spec and disposition;
- what you propose to drop, re-scope or defer, with consequences;
- the waves and their estimated scope;
- the textbook scope and the sources that are actually available (§8);
- the decisions in §12: accepted-risk items, uncertainty-rate targets,
  whether to install the reference tools and at what sizes, and any doc
  claims you propose to soften.

==============================================================================
## 7. Phase D --- Implementation waves

Work only after approval. Each WP gets its own git worktree; WPs that touch
the same file must be sequenced. Other agents may have uncommitted work ---
never revert or reformat it. Don't push or merge to `main` without approval.

For every WP:
1. Write the tests first and show them failing on the parent commit for the
   right reason.
2. Implement the general fix and run the family search (grep the pattern
   everywhere; add regression tests for every instance).
3. Run: the WP's tests, the full O1 manifests, O5 invariance, O6 mutants,
   and the applicable O2/O3/O4/O7/O8/O9/O12 checks. For any visible CLI
   output, check the exit code and JSON as well as the plain text.
4. Get an independent review (O11) and a red-team round (§11). Any red-team
   success becomes a fixture and reopens the WP.
5. Write `reports/wave-<n>.md`: what changed, commands and real outputs,
   before/after manifest counts (spec 16, 18, 14, 15, ...), corpus counts,
   certainty rates, SV-COMP score, mutation kill rate, findings by severity,
   remaining uncertainty, open decisions.

Wave-specific rules:
- **Spec 16 / 18 fixtures**: a row may move to `ok` only when the intended
  behaviour is achieved. Review every row's diff; never lower a pattern,
  delete a fixture or change an expectation to get `ok`. After a wave the
  runners must be re-run in full; report "N of M still reproduce" with the
  exact command.
- **Verdicts / trust base**: a definite answer that the standard forbids is a
  P0 bug even if it only shows on one fixture. Re-run the Node-style exact
  tiny experiments (O2) and the Lean axiom audit (O8). After the fix, no
  path may return `PROVED`/`PROOFED`/`BAKED` without a checked derivation
  bound to the program.
- **Docs and claims**: only after the mechanism is real. Update the catalog,
  guide, website, help and diagnostics to describe exactly what is
  implemented. Do not claim parity. Add the "Scope and guarantees" page if it
  does not exist.
- **In-progress visible**: anything left unfinished by a wave carries the
  IN PROGRESS / COMING SOON label wherever a user can meet it and fails
  closed with a message naming what is missing. Keep the list in
  `reports/in_progress.md`, with the label location and the test that checks
  it. A silent stub is a finding even off the security path.
- **Cleanup**: remove name-based helpers, duplicate registries, dead paths
  that the new mechanisms replace. No `TODO`, `unimplemented!`, placeholder
  return or ignored argument may be reachable without an in-progress label
  and a fail-closed result. Add `.scratch/` to `.gitignore`.

If a WP reveals that a `NEEDED` item is actually `OBSOLETE` or far larger
than planned, stop and put it to the user with evidence; don't silently
change scope.

### 7.1 Feature-Completeness Hardening & Integration Suites

Close partial implementations in the existing core and verify real-world
feature interactions before claiming completeness:

1. **Close partial core paths** (each tied to `inventory/feature_matrix.tsv`):
   - Expand V3 semantic certification coverage across more stdlib schemes so
     fewer valid constructions stall at `Proofed (V3 Pending)` instead of
     `Baked`.
   - Eliminate `Map<Any, Any>` / missing-domain gaps in L3 correctness
     lowering (e.g., `IPFE`, `ABE`, `BroadcastEnc`, `TraitorTracing`).
   - Ensure every `by <tactic>` that parses is either mechanically verified
     at L3 or clearly tagged and fail-closed as L1/L2-only or unsupported.
   - Add proper rewrite rules where operations were separated for soundness
     (e.g., boolean `And`/`Or`/`Not` vs. bitwise ops) so valid proofs do not
     get stuck.
   - Audit hard structural cutoffs (such as the `depth >= 16` branch cutoff
     in `game_lower.rs`) so legitimate deep games are not rejected
     prematurely.
2. **Actionable unsupported-feature diagnostics:** whenever a feature is
   genuinely unsupported in a given engine or level, report (a) the exact
   construct, (b) why it is not supported, (c) which level/engine handles it
   (if any), and (d) the concrete rewrite/workaround.
3. **Feature-combination tests (`corpus/compositions/`):** test realistic
   multi-feature compositions, not only isolated features --- e.g., nested
   modules + scheme aliases + named/reordered args + tuple destructuring +
   recursion + `match` + closures + multi-round protocols + inline
   `test`/`property` blocks.
4. **End-to-end "golden workflow" specs (`corpus/golden/`):** maintain a
   small set of textbook constructions (e.g., EtM AEAD, Schnorr, ElGamal,
   hybrid KEM-DEM, NSLPK/Lowe, Shamir, and a basic ZK circuit) that pass the
   full pipeline without workarounds:
   `check` → `test` → `attack` → `estimate` → `bake` → `verify-artifact` → `latex`.
5. **Two-layer per-module specialized test suites** (after splitting
   monoliths into focused directories/modules):
   - **Fast colocated unit tests (`#[cfg(test)]`):** millisecond-fast tests
     next to each file covering each function's contract, edge values (`0`,
     `1`, `MAX`, empty, negative, non-prime, etc.), and failure modes so
     `cargo test --lib` stays fast during iteration.
   - **Heavy specialized integration tests (`tests/<module>_*.rs`):**
     property-based tests, fuzzing, differential checks, and adversarial
     mutants targeted at each subsystem directory (e.g., `bound_algebra/`,
     `game_lower/`, `certcheck/core_v3/`, `audit/`), runnable in parallel or
     under nightly/gate profiles.
   - Organize around module invariants and failure classes (not brittle
     1-to-1 mirroring of trivial helpers). For any soundness-critical
     module, pair every directory's tests with at least one negative /
     adversarial case (or an O6 mutant) proving the test kills weakened
     guards.

### 7.2 Language Surface Reduction (Keywords & Operators)

Before the grammar and lexer freeze for the final textbook conformance sweeps
and Spec 23 docs, audit the current keyword and operator surface
(`compiler/crates/proofoven-syntax/src/{keywords,lexer,ast}.rs`: 26 hard
keywords, 32 declaration keywords, 65 contextual keywords, 9 operator words,
plus duplicate symbol/Unicode operators) and propose minimal,
zero-functionality-loss reductions:

1. **Hard keywords (26 -> 22):**
   - Move `forall` / `exists` out of `HARD_KEYWORDS` to contextual parser
     checks (keeping `E_SYN_UNSUPPORTED_QUANTIFIER`).
   - Replace `loop:` with `while true:`.
   - Evaluate dropping `then` from hard keywords (relying on block
     `if c:` / `a if c else b`).
2. **Logical & duplicate operators:**
   - Unify duplicate spellings (`and` vs `&&` vs `∧`, `or` vs `||` vs concat
     `||`/`‖`, `not` vs `!`), resolving the `||` logical-OR vs concatenation
     ambiguity.
   - Decide whether Unicode operator spellings stay as optional lexer aliases
     or formatter/display-only output.
   - Evaluate desugaring the 10 compound assignments
     (`+=`, `-=`, `*=`, `/=`, `%=`, `xor=`, `&=`, `|=`, `<<=`, `>>=`) at
     parse time vs removing them.
3. **Contextual keywords (65 -> ~50):**
   - Demote call-like built-ins (`print`, `log`, `assert`, `time`, `bigo`,
     `plot`, `declassify`, `erase`, `discard`, `leak`, `deliver`) to regular
     prelude/stdlib functions.
   - Merge redundant singular/plural/tense pairs (`input`/`inputs`,
     `realizes`/`realizing`, `require`/`requires`) and evaluate folding
     `measure_proj` into `measure`.
   - **Redundant `for <Proto> realizing <Func>` header on `simulator` declarations (example to simplify):**
     Today `compiler/crates/proofoven-syntax/src/parser.rs` (`parse_simulator_decl`, lines 4222–4256) hard-requires `simulator S for P realizing F:`, forcing users to restate `P realizes F` three times in the same module:
     1. `protocol OTPChannel realizes F_SMT:`
     2. `simulator Sim_OTP for OTPChannel realizing F_SMT:`
     3. `theorem otp_realizes_f_smt ... claim: OTPChannel realizes F_SMT`
     Evaluate (behind the user decision gate, do not assume):
     - making `for P realizing F` optional on `simulator S:` when the target protocol and functionality can be inferred unambiguously from the enclosing module or the referencing `theorem`'s `claim: P realizes F` / `case corrupt(...) using S:` clause; and
     - whenever `for P realizing F` *is* written explicitly, checking in `proofoven-ir/src/typecheck.rs` that it actually matches the declared protocol, functionality, and theorem claim (currently `typecheck.rs` only mentions it in an error hint string).
4. **Optional larger simplifications (propose, do not assume):**
   - Dropping `mut` (currently a complete no-op: `parser.rs` calls
     `self.eat_kw("mut");` and discards it without storing it in the AST) and
     unifying `let` vs plain `x = expr` bindings.
   - Folding bare `~=` (`Indist`) into `===` / `~=_s` / `~=_c`.
   - Keeping `lemma` as a declaration head vs making it an attribute/flag on
     `theorem`.

Rules for this task:
- **User decision gate:** do not unilaterally pick between competing
  syntax/design options. For any change that requires user approval (e.g.,
  `and` vs `&&`, `not` vs `!`, keeping or dropping `let`, `lemma`, `then`,
  Unicode aliases, or compound assignments), stop and ask the user which
  option they prefer with clear trade-offs and a recommendation.
- **Timing:** complete and settle approved reductions **before** running the
  final Boneh--Shoup / Aumasson textbook conformance sweeps (§8) and
  **before** handing the frozen commit to Spec 23.
- **Verification:** any approved cut must update `keywords.rs`,
  parser/lexer, `corpus/`/`examples/`/`tests/`, and
  `scripts/sync_keywords.py --check`, with full test, review, and audit
  sign-off matching Spec 22's rules.

### 7.3 No-Op & Misleading Syntax Audit (Zero Decorative Syntax)

**Problem class (real example found during review):** in
`by stat_tvd (otp_uniform_mask)` inside a `case corrupt(...)` block,
`otp_uniform_mask` is not defined anywhere in `.oven` or stdlib and is not
looked up by the bridge (`certcheck_v3_slices234.rs` infers `OtpUniformMask`
/ `ShamirLinearMask` from the AST shape). Writing `by stat_tvd (banana)` is
silently accepted as long as `banana` is not a declared computational
assumption. While broken math is still rejected by the kernel (not a
soundness hole), this is misleading UX because it looks like a checked lemma
citation when it does nothing.

**Audit scope:** inspect every tactic argument, proof hint, keyword, clause,
annotation, and header option across `parser.rs`, `keywords.rs`, `prover.rs`,
`certcheck_v3_*.rs`, `ir_model.rs`, and `bake.rs` to find any surface syntax
that is parsed and silently ignored or unchecked:

1. **Tactic arguments & hints** (e.g., `by stat_tvd (<arg>)`,
   `by egg (<arg>)`, `by canonicalize (<arg>)`, `by admit("<reason>")`,
   `by reduce (<arg>)`, `by hybrid (<arg>)`, `by forking (<arg>)`,
   `by bad_event (<arg>)`).
2. **Header clauses, modifiers, and annotations** that do not alter runtime,
   proof checking, warnings, or emitted diagnostics.
3. **Built-in / rule names** that appear in `.oven` files, docs, or tests as
   if they were user-visible definitions when they are actually hardcoded
   AST-pattern checks.

**Rule for every finding (no silent decorative syntax):** every piece of
syntax that survives must do real, observable work:
- **Validate & bind** it against a real registry/definition (rejecting
  unknown names like `by stat_tvd (banana)` with a clear error and
  suggestion list), **or**
- **Use it meaningfully** (e.g., narrow tactic search to that rule, bind it
  as a variable, record it in the proof trace/certificate, and cite it in
  error logs when it fails), **or**
- **Remove it / make it optional** (e.g., plain `by stat_tvd` instead of
  requiring a fake hint name).

**User decision gate:** whenever fixing a misleading or no-op syntax item has
more than one reasonable option (e.g., validate against a named rule registry
vs. make the hint optional vs. remove the syntax), stop and ask the user
which option they prefer with clear trade-offs and a recommendation.

**Verification & timing:** add paired negative tests proving that bogus or
unknown hint names and ignored clauses fail closed with a clear diagnostic
(never silently accepted), update `corpus/`/`examples/`/`tests/` and
`docs/`, and complete this audit **before** the final Boneh--Shoup /
Aumasson textbook conformance sweeps (§8) and **before** handing the frozen
commit to Spec 23.

### 7.4 Simulation UX, Lowerer Consistency & Syntax Polish

Grounded in `tests/phase11_slices234/otp_f_smt_sim_v3.oven` and
`compiler/crates/proofoven-lean-bridge/src/certcheck_v3_slices234.rs`.

**A. Implementation / Lowerer Fixes (in scope for Spec 22)**
1. **Resolve scoped `const` / `secparam` values in lowerers instead of
   requiring literals:**
   - Example: `extract_z_modulus_strict`
     (`certcheck_v3_slices234.rs:2317-2336`) only matches `Expr::Int(q)`
     inside `Z(q)` / `ZMod(q)`, rejecting `const Q = 257; pad <-$ Z(Q)`
     even though the syntax allows it.
   - Audit `certcheck_v3_*.rs`, `prover.rs`, and `ir_model.rs` for similar
     literal-only checks and thread the resolved scoped const environment
     through them (failing closed only on genuinely non-constant or
     out-of-range expressions).
2. **No silent unused declarations or decorative syntax:**
   - Warn (or error under `--strict`) on unused `secparam` / `const`
     declarations (e.g., `secparam lambda = 128` in `otp_f_smt_sim_v3.oven`
     is never referenced).
   - Cross-check with §7.3 on unchecked/ignored tactic hints like
     `by stat_tvd (otp_uniform_mask)` where `banana` is silently accepted:
     every hint/clause must be validated against a real registry, used
     meaningfully (in search/trace/error logs), or made optional/removed.
3. **Type / leakage consistency on `functionality` / `simulator`:**
   - Check whether `leakage:` declarations (e.g., `msg_len = len(msg)` when
     `msg` is treated as a scalar in `Z(257)`) are type-checked consistently
     against the protocol's actual message type; fail or warn on mismatches
     rather than treating them as unrelated opaque symbols.

**B. Syntax / Boilerplate Polish (propose options, do NOT decide unilaterally)**
Audit `protocol`/`functionality`/`simulator`/`theorem` syntax for avoidable
friction seen in `otp_f_smt_sim_v3.oven`:
- Standalone `:` on its own line (`protocol P ... \n :`) — **verify in
  `parser.rs` / `fmt.rs` first** whether this is actually required by the
  grammar or just a style/formatting choice in existing `.oven` files before
  proposing any syntax change (do not blindly alter the grammar).
- Inconsistent `:` usage across header clauses (`parties:`, `leakage:`,
  `claim:`, `bound:`, `proof:` vs `threat ...` and `realizes ...`).
- Repeated boilerplate across declarations (`parties:` in both `F` and `P`,
  `realizes` / `realizing` / `claim: P realizes F`, `threat` in both `P`
  and `theorem`).
- Implicit variable scoping in protocols (`pad <-$ Z(257)` shared magically
  at protocol scope; `msg` appearing inside `Sender:` with no explicit input
  parameter).

**C. Out of Scope for Spec 22 (route to Spec 24)**
Keep deep `CoreV3Sim` kernel expansions out of Spec 22 so Spec 22 finishes
cleanly:
- Distinct per-party simulator views (vs reusing one `Sim_OTP` for both
  `corrupt(Sender)` and `corrupt(Receiver)`).
- Full joint `(corrupt_view, honest_output)` correctness checking,
  computational hybrid simulation, straight-line extraction, and
  Forking/Rewinding Lemma.

**D. User Decision Gate & Verification**
- Whenever a fix has multiple valid design choices (e.g., warning vs error
  on unused `secparam`, inline headers vs block headers, explicit
  `Sender(msg):` vs implicit scoping, validating `stat_tvd` hints vs making
  them optional), stop and ask the user which option they prefer with clear
  trade-offs and a recommendation.
- Every accepted change must include positive + negative regression tests,
  update `keywords.rs`, `corpus/`/`examples/`/`tests/`, and
  `scripts/sync_keywords.py --check`, and land **before** the final
  textbook conformance sweeps (§8) and **before** Spec 23 freezes the
  codebase.

==============================================================================
## 8. Phase E --- Textbook conformance sweeps

This is the hardest part and the one most easily faked. Its purpose is to
test whether the **general** language and verifier can handle an independent
body of cryptography, not to add examples that make the tool look complete.

### 8.1 Sources

- **Boneh and Shoup, "A Graduate Course in Applied Cryptography".** A freely
  available textbook draft. Find the authors' current version; record in
  `<book>/sources.md`: exact version/date, URL, and SHA-256 of the file you
  read. If a copy is in `research/`, use it. If licensing permits adding the
  PDF there, do so; otherwise cite it. Do not work from memory: every
  statement, definition, theorem, bound and attack must be traceable to
  section/page/theorem in the actual source. If the source is not available,
  stop and ask the user.
- **Jean-Philippe Aumasson, "Serious Cryptography" (1st edition, 2017, No
  Starch Press).** The book is copyrighted: never commit or scrape its text.
  Use the user's copy; if it is not available, use only what is legally
  available (published table of contents, errata, official excerpts) and
  mark items `UNVERIFIED-SOURCE`; ask the user for the copy. Use the **1st
  edition** (not the later edition) and say so in `sources.md`. Never invent
  page numbers or quotes.
- Store only paraphrased definitions, theorem statements, short attributed
  quotes, and citations. No full text.

### 8.2 What to extract

For each book, build `chapter_map.tsv` from the actual table of contents and
text. Extract **every main-text item** of these kinds:

- `definition` / `notion` (e.g. semantic security, IND-CPA, IND-CCA, MAC
  unforgeability, PRF/PRP, collision resistance, CDH/DDH, random oracle,
  knowledge soundness, commitment hiding/binding, ...);
- `construction` / `scheme` / `protocol` (modes of operation, MACs, hash
  constructions, key exchange, PKE, signatures, secret sharing, ZK
  protocols, commitments, padding schemes, ...);
- `security-statement` (a theorem: construction X is notion N under
  assumptions A with bound B and in model M, including the proof
  technique);
- `attack` / `insecure-claim` (the book states a construction is broken,
  insecure, or subject to an attack);
- `assumption` and `parameter` (what a proof needs; key/group sizes; the
  birthday bound; etc.);
- `concept` (only when it has an operational meaning, e.g. bit security,
  public-key encryption vs symmetric, security levels).

Exercises are optional: take a labelled sample (say, every 10th exercise of
each chapter) and record them as `exercise`; do not attempt all. Say in the
report that exercises were sampled, not exhausted.

For every item, classify whether it is in scope for this sweep:
- in scope: defined or claimed in the main text, and it can be stated with
  the book's own definitions;
- out of scope: historical/side remarks, implementation-engineering advice
  with no cryptographic statement, or items that need an unavailable
  source. Justify.

### 8.3 How a book item is implemented and judged

Write the item as an ordinary `.oven` user program in
`textbooks/<book>/cases/` (plus an `.expect.toml` sidecar). The program must
be written from the book's definition using the language's primitives --- not
from the tool's stdlib shorthand for the very construction under test. (You
may additionally run a stdlib version and compare, but it does not replace
the from-scratch one.) If a construct cannot be expressed, record the
minimal failing `.oven` and the missing construct as a gap; that is a
first-class result.

`.expect.toml` fields: id; source (book, edition, chapter, section, page,
theorem/definition number); kind; the exact book statement being tested
(paraphrased); the mode(s) (`check`, `test`, `bake`, `attack`, game notion,
simulation, `estimate`); expected outcome(s) with the label source (O10:
book); assumptions (from the book, with definitions); model (ROM, GGM, ...);
and the check that verifies the match. Labels are never taken from ProofOven's
output.

Expected results, by kind:

| Book item | What ProofOven must do to "match" |
|---|---|
| definition / notion | The notion is expressible in the notion/assumption library (or as a game) and equivalent to the book's statement. If missing → coverage gap. |
| construction / scheme / protocol | Express it, typecheck it, run it. Correctness tests/KATs from the book or an independent source pass; exact KATs from the book where it gives them. If not expressible → coverage gap with a minimal failing program. |
| security-statement (theorem) | If the theorem lies in the supported proof fragment, `bake` gives PROVED/BAKED with a checked certificate at the stated assumptions and bound. If not supported, UNKNOWN with the correct reason class. It must **never** be BURNT for a theorem the book proves, and never PROVED without a checked derivation. The assumption names and model must match the book's (e.g. DDH in the stated group, PRP, collision resistance, ROM). |
| proof's bound | Compare the bound to the one the book states. A missing hybrid factor, a wrong loss, or a tighter/looser claim without justification is a finding. |
| attack / insecure-claim | The `attack`/`bake` path produces BURNT with a replayable, independently validated witness on fresh random inputs; the advantage is exact or stated with δ. If the book describes a practical attack and ProofOven cannot express/find it → gap. |
| assumption / parameter | The estimate or assumption resolves, applies to the stated object, and (where the book gives a formula, e.g. birthday bound, key-search cost) matches the book's formula with provenance. |
| concept | Expressed, exercised in at least one claim, and the result matches the book's definition. |

Crucial distinction for "strong" primitives:
- No standard primitive (AES, SHA-256, ...) is *proved* secure by the book;
  the book presents it as a standard choice and, where it can, reduces a
  construction to an assumption about the primitive. Therefore the correct
  result for "AES is a PRP" is **not** `PROVED`. Correct outcomes are:
  correctness passes; no false `BURNT`; the primitive is recorded as an
  explicit assumption where a reduction needs it; any *conditional* theorem
  the book states (e.g. CTR is IND-CPA if the block cipher is a PRP, with
  the book's loss) is the thing that may come out PROVED.
- If ProofOven emits PROVED for the primitive itself, or "proves" something
  under an assumption it silently assumed internally, that is a critical
  false positive.
- "Broken" must be distinguished from "weak practice": the book says some
  things are broken with an attack (collisions, ECB, padding oracles,
  nonce reuse, short keys) and some are merely discouraged. Use the book's
  own wording and record which category each item is in. Only the first
  category requires a break.

For "Serious Cryptography" additionally:
- The book is practical and often says "use X, don't use Y". Classify each
  item as: `broken-with-attack`, `weak/avoid`, `standard-strong`,
  `informational`. For `broken-with-attack` the requirement is a replayed
  break; for `standard-strong` the requirements are the "strong" rules
  above; for `weak/avoid` record what the book says and what model would
  exhibit the weakness, without inventing a break the book does not claim.
- The sweep must try to encode each algorithm from the book's description in
  the `.oven` language (from scratch where feasible). If an algorithm cannot
  be written because the language lacks a construct (bit strings, integer
  arithmetic, elliptic curves, ...), that is a language gap to report, not a
  reason to add a hidden built-in.

### 8.4 No hardcoding and no gaming (critical)

The sweep is a test of the language, so it must not become a set of
special-case behaviours.

- The compiler, prover, evaluator, estimator, cryptanalysis and runner must
  not contain references to the books, their scheme names, their chapter
  numbers, corpus paths or expected labels. Inspect the diff of every wave
  and grep for book/scheme names and corpus paths in `compiler/`, `lean/`.
  Any such reference added to make a textbook item pass is a critical finding.
- Built-in primitives (AES, SHA-256, ...) may exist as library code with
  KATs. They must not be used by the verifier to *decide* a security verdict.
  The from-scratch program is the one that is judged for expressibility.
- **Held-back variants.** For each chapter, generate variants that do not
  appear in the book and are not shown to the implementers: renamed clones
  (copy a scheme, change all identifiers), parameter changes (smaller keys,
  wrong group, fewer rounds), compositions of two items from different
  chapters, and a single structural perturbation of a known scheme. Predict
  each expected outcome from the book's theorems (a separate agent writes
  the prediction with the derivation), then run ProofOven. A verdict that
  follows the old name rather than the behaviour is a name-based bug.
- **Renaming.** Programmatic alpha-renaming of every identifier in every
  textbook case; verdicts must be unchanged.
- **Novel designs.** Include schemes/protocols that are not in any book or
  library, built from combinations of book items and perturbations; labels
  by O2, O4 or an independently checked hand argument (spec 17 §8 H).
- **Anti-cheat audit.** The external reviewers and an internal red-team
  subagent are told to assume the sweep cheated and to find it. They may
  not see the implementation notes; they get the corpus and the books.
- **Separation of duties.** The author of a textbook case does not verify
  its label; a second agent checks the sidecar against the book (quote or
  locator), and the orchestrator personally audits all `MISMATCH` rows and a
  random 20% of the rest (100% of the `broken-with-attack` rows).
- **Frozen expectations.** Generate the expectations in a read-only file
  before running the final sweep; the runner may not rewrite them.

### 8.5 Deliverables of the textbook sweep

- `textbooks/<book>/chapter_map.tsv`, `items.tsv`, `cases/`, `novel/`,
  `reports/`:
  - `coverage.md`: chapter by chapter --- items found, in scope, expressible,
    with verdict; every item accounted for (in scope, out of scope with
    reason, or unverified source).
  - `mismatches.md`: every case where ProofOven's **definite** answer
    disagrees with the book, with repro, expected (citation), observed,
    severity, and root cause. Any false PROVED or false BURNT is critical and
    becomes a spec 16/22 fixture.
  - `coverage_gaps.md`: every item not expressible or not analysable, with
    the minimal failing `.oven` and the missing construct.
  - `comparison.md`: the match numbers per book (items, expressible,
    verdict-agree, unknown, mismatch, gap), plus the gap list.
- An entry in the gap register for every gap and mismatch, with disposition.
- `tools/` runners that re-execute the whole book sweep and print the
  counts, and the hardcoding checks.

### 8.6 Order

Safer order: run the sweep after the spec 16/18 P0 fixes and after the
verdict/trust-base waves (so a wrong definite answer is less likely to be
confused with a book gap). Start extraction and corpus authoring earlier in
parallel (read-only for the tool). Do not wait for a perfect verifier: the
sweep is also how the verifier is tested. But never claim a book result before
its case is frozen and its label verified.

==============================================================================
## 9. Phase F --- Re-review, comparison, and the external audit plan

### 9.1 Full re-review of the changes and features

- Diff the final tree against the Phase A baseline (and against the sweep's
  start commit): every change must be accounted for: which WP, which gap,
  which tests. Write `reports/feature_review.md`:
  - every CLI command / flag / API / feature: does it exist, does it work,
    was its claim exercised, is it documented accurately now?
  - removed or re-scoped features and the user decision for each;
  - docs/catalogue/help/diagnostics versus reality (the claims inventory
    re-run; every `DRIFT` closed or accepted); drive CLI docs, diagnostic
    registries, and stdlib catalogs from code (like `cli_docs_parity_tests`)
    and verify runnable doc examples against the fresh release binary so
    nothing advertised is broken or missing;
  - a change log / migration note for users.
- Re-run every manifest and corpus after the final build; the numbers go in
  the report. No number is copied from an earlier run without saying so.

### 9.2 Measured comparison with other tools

Write `reports/comparison.md` --- an honest, measured statement of where
ProofOven stands. Do not say "as reliable as" without numbers.

- Reference tools, at least: EasyCrypt, CertiCrypt (literature if not
  runnable), SSProve, CryptoVerif, Tamarin, ProVerif, Squirrel, hax,
  Lean 4/Rocq/F*/Why3/SMT, Dafny/Kani, SV-COMP (for vocabulary and scoring),
  lattice-estimator. Add others if they are installed. If a tool cannot be
  installed in the allowed footprint, use its published documentation and
  benchmarks and mark the row `LITERATURE-ONLY`, with a citation.
- Install per §12: user-level, total added under about 6 GB, at least 15 GB
  free, record exact versions, install commands, licenses, measured sizes in
  `plan/toolchain.md`. Use GPL tools only as separate processes; never
  vendor or link them. Ask before SageMath/Docker or anything larger.
- Dimensions: model (computational / symbolic / quantum), proof paradigm
  (game hopping, pRHL, simulation/UC, MSR/Horn, ...), uncertainty
  vocabulary, concrete bounds, extraction, attack search, automation,
  trusted base and how its soundness is established, library/benchmarks,
  performance numbers you measured, and what each can express that
  ProofOven cannot (and vice versa).
- Benchmarks on shared items: use the textbook cases and spec 17/22 corpus that
  both sides can express (e.g. a symbolic protocol model in ProofOven and
  Tamarin/ProVerif; a computational proof in ProofOven and EasyCrypt or
  CryptoVerif) and compare the definite answers. Every definite disagreement
  is investigated to a proof of which side is wrong, or recorded as a known
  model difference with a citation. Replay any reference attack trace in
  ProofOven.
- Report the benchmark table with task, expected, each tool's verdict and
  status string, time, timeout/unknown cases, versions. Do not select only
  favourable tasks; publish the whole set and the excluded ones with why.
- The difference register: "what other tools do that ProofOven doesn't"
  (with evidence), "what ProofOven does that they don't" (with evidence),
  and "unmeasured". This feeds the docs' scope and guarantees page.

### 9.3 The full external audit plan

Write `reports/external_audit_plan.md` for the user to execute at the final
gate. It contains:

- The exact commit hash and tree hash to review, and the clean-checkout
  build commands (`cargo build --release ...`, the Lean build, the runners).
- Which external prompts to use: `specs/17-verified-reliability/audit_prompt.md`
  and `red_team_prompt.md`, plus `specs/22-verification-sweep/external/
  audit_addendum.md` and `red_team_addendum.md`. The addenda focus on:
  the gap-register dispositions, the spec 16/18/14 fixes (are they fixed for
  the right reason? any weakened tests?), the product philosophy (is every
  unimplemented path labelled "in progress"/"coming soon" and failing closed,
  and does any labelled one quietly work?), the textbook sweep (is a "match"
  real? is anything hardcoded? are labels from the book?), the comparison
  table (measure, don't trust it), and the docs claims.
- Models: at least one model family different from the implementers' and the
  orchestrator's; run each prompt on more than one model where possible,
  independently (prompt + repository only, no orchestrator/implementer
  notes, no gate report beyond the known-open-issue list).
- Scope and sampling: all open fixtures and all `MISMATCH`/critical cases;
  all `broken-with-attack` textbook items; a random 20% of the other
  textbook cases (selected by the user, not the orchestrator); the full diff
  since the snapshot; any feature with a changed claim.
- Expected report format (findings with repro, evidence, class, severity, and
  "not reproducible" with evidence; the commit and model).
- The triage process: the orchestrator reproduces every finding on a fresh
  build of the gate commit, records confirmed / not reproducible /
  duplicate, adds each confirmed finding as a fixture, reopens the affected
  WP, and asks the user before proceeding. A gate closes only when no
  confirmed critical finding is open, unless the user accepts the risk in
  writing.
- The gate (G-22) is a mandatory STOP for the user to run the reviews.

==============================================================================
## 10. Phase G --- Final report, docs, cleanup

1. Cleanup: dead code and name-based helpers removed by the WPs; no reachable
   `TODO`, `unimplemented!`, placeholder return or ignored argument without
   the in-progress label and a fail-closed result; scratch and worktrees
   deleted; `.scratch/` ignored; no absolute paths, secrets, or machine files
   committed; `examples/` untouched.
2. Full validation on a clean checkout with a fresh release build:
   - `cargo fmt --check`, `cargo clippy -- -D warnings`,
     `cargo test --workspace`;
   - the Lean build with the axiom audit;
   - every manifest (15, 16, 18, 22) and the full spec 17/22 corpus runner
     across modes and engines;
   - the products-philosophy checks: the stub/label scan and its tests
     (`tools/`), every command advertised as working exercised, and every
     in-progress path invoked to confirm it fails closed with its label;
   - the textbook sweeps and their hardcoding checks;
   - the WASM rebuild and website build; every docs code block executed;
   - CI.
3. Re-bake every corpus (`tests/`, `benchmarks/`, `examples/` read-only, docs)
   and diff against the baseline; explain every verdict change in
   `reports/verdict_changes.md`.
4. Docs: the "Scope and guarantees" page; the verdict-meaning and output
   format page; the model statements; the engine and trust-level page; the
   measured parity/comparison limits; the known limitations. Every claim
   backed by a command or a citation.
5. Update `specs/ROADMAP.md` and each affected spec's status with the real
   state, the commit and the date. Leave the specs 01--21 plans as history;
   add a "superseded by spec 22" note where a disposition changed the plan.
6. `reports/final.md`:
   - the gap register outcome (RESOLVED / fixed / re-scoped / obsolete /
     out of scope / accepted), with counts per spec;
   - what remains open and why (with the user's decisions);
   - test/oracle results with numbers: spec 16 and 18 runner counts, corpus
     CERTAIN-wrong (must be 0), uncertainty by reason, SV-COMP score,
     mutation kill rates, engine agreement;
   - textbook sweep numbers per book: items, expressible, match, unknown,
     mismatch (must be 0 definite wrong), gaps;
   - comparison with other tools (measured; unmeasured marked);
   - the external audit results and their disposition;
   - known limitations and what would resolve them.
7. STOP at the final gate (G-22) for the external reviews if not already run.

==============================================================================
## 11. Subagent roles and briefs

Every subagent gets: §1 (principles and oracles), the disposition rule (§2),
the repository context, its exact scope, and the known findings (so it
reports only new ones). Exploration/audit agents are read-only. Write agents
get one worktree each with non-overlapping scopes.

- **Inventory agents** (one per spec, read-only): extract every verifiable
  item; produce register rows with real evidence; propose dispositions.
- **Textbook extractor** (read-only): build the chapter map from the source,
  with locators; never from memory.
- **Textbook case author**: write `.oven` programs and sidecars from the
  book's definitions; no reading of the compiler's expected outcomes or of
  other agents' expected labels; cite the book. Not the same agent as the
  verifier.
- **Textbook verifier**: independently check sidecars against the book and
  the KATs; not the author. Reports mismatches, not fixes.
- **Implementer**: in a worktree, tests first, general fix, family search,
  no test weakening; report commands and outputs.
- **Independent auditor** (O11): re-run the implementer's evidence on a
  fresh build; try to falsify "done"; sign off or reject.
- **Red team** (per WP): gets principles, rubric, corpus, forge tool; no
  implementer notes; goal is any false PROVED/BURNT, hidden uncertainty,
  invariance violation, translation that changes meaning, or a way to make
  the sweep pass by cheating (book names, labels, hardcoding). Every success
  becomes a fixture and reopens the WP. A WP closes only after a full round
  finds nothing new.
- **Comparison agent**: installs/runs reference tools (per §12), records
  exact commands/versions/outputs, fills the benchmark table; does not
  adjust tasks to flatter ProofOven.
- **External reviewers** (user-run): the spec 17 audit and red-team prompts
  plus the spec 22 addenda, on independent model families.

Escalate to the orchestrator instead of guessing when a definition is
ambiguous, when label sources disagree, when a book statement cannot be
located, or when a tool's behaviour is unclear.

==============================================================================
## 12. When to stop and ask the user; tool installs

Ask before:
- approving the Phase C plan (gap dispositions and work packages);
- the final external audit gate (G-22); the orchestrator STOPS and waits;
- removing or changing a user-facing feature, verdict name/meaning, syntax,
  or certificate format (including every competing syntax option in the
  §7.2 Language Surface Reduction, §7.3 No-Op & Misleading Syntax Audit, and
  §7.4 Simulation UX, Lowerer Consistency & Syntax Polish tasks);
- marking anything `ACCEPTED-RISK`, or dropping an item a user relies on;
- softening or removing a documented claim (including parity claims);
- pushing, merging, or any force operation;
- reporting bugs to upstream tool maintainers;
- setting the per-category uncertainty targets and any promotion threshold;
- installing SageMath or a Sage/Docker image, or anything over the limits.

Toolchain installs need no further approval when all hold: user-level
(Homebrew, opam, elan, pip in a venv; no sudo); total added stays under about
6 GB; at least 15 GB of disk remains free. Expected: Tamarin+Maude ~0.5 GB;
opam+OCaml+ProVerif+CryptoVerif ~1 GB; EasyCrypt+Why3+Z3/CVC5/Alt-Ergo
~1--1.5 GB; Lean via elan ~1 GB. Record exact versions, commands and measured
sizes in `plan/toolchain.md`. Reference tools are dev/CI/optional-user
dependencies, never bundled into ProofOven. Check licenses before anything is
shipped. Don't port reference tools to Rust; integrate as separate processes.

Don't ask about routine implementation choices that follow from §1.

==============================================================================
## 13. Reporting cadence

At the end of each phase and wave report: what changed; evidence (commands
and real outputs); register movement (rows resolved/open by disposition);
spec 16/18/14/15 runner counts; corpus CERTAIN-wrong (must be 0), uncertainty
by reason, SV-COMP score; invariance/mutation; engine agreement; textbook
match counts; new findings by severity; decisions needed; what could not be
verified and why. Never state a capability stronger than the measured
evidence.

==============================================================================
## 14. Definition of done

1. The gap register covers every spec 01--21 and every user-facing claim;
   every row has evidence and a disposition; the user has approved the
   dispositions.
2. Every `NEEDED` / `NEEDED-URGENT` WP is done and verified: tests seen to
   fail first; all its oracles; a red-team round with no open finding; an
   independent reviewer reproduced it; no regressions in any manifest.
   Spec 16 and spec 18 runners show zero remaining bugs, or the user
   explicitly accepted each remaining row with the reason.
3. The product philosophy holds (§1.1): every capability is IMPLEMENTED,
   or visibly IN PROGRESS / COMING SOON and fails closed, or ABSENT. No
   reachable stub, placeholder, ignored argument or no-op is unlabelled; no
   in-progress path returns a plausible or certain result; no working path is
   mislabelled as in progress. The stub/label scan and the tests for it pass.
   `reports/in_progress.md` lists every remaining unfinished item.
4. Zero CERTAIN-wrong results across all manifests, the spec 22 corpus and
   the textbook sweeps on a fresh build. No advertised path returns
   PROVED/BAKED without a checked derivation; none returns BURNT without a
   replayed, independently validated witness.
5. The textbook sweeps cover every main-text item of both books in scope:
   items classified, expected outcomes from the book, all definite
   disagreements explained and fixed or accepted, every gap recorded with the
   minimal failing program and a construct-level description. The strong/
   broken distinction is honoured: no unproved primitive is PROVED; every
   broken-with-attack item is broken with a validated witness. The
   no-hardcoding checks pass: renaming invariance, held-back variants, no
   book/scheme/path-specific code in the toolchain, labels not derived from
   ProofOven.
6. The comparison report is measured, says which tools are installed and
   which are literature-only, has no unmeasured parity claim, and lists
   differences in both directions.
7. The external audit plan exists and the external gate has run; no confirmed
   critical finding remains open without the user's written acceptance.
8. The re-review accounts for every change since the snapshot; the docs,
   catalog, help and diagnostics match the implementation (including the
   in-progress labels); the final report is delivered; cleanup and full
   validation are complete.
9. Feature completeness holds within the firm scope boundary:
   `inventory/feature_matrix.tsv` covers every existing syntax construct,
   type, operator, stdlib primitive, tactic, and security notion across all
   12 modes/backends with zero silent partial cells; the `corpus/compositions/`
   combination tests, `corpus/golden/` end-to-end workflow specs, and
   two-layer per-module test suites (`#[cfg(test)]` + `tests/<module>_*.rs`
   with negative/adversarial or O6 mutant coverage on soundness modules) pass
   on a fresh release build; unsupported paths emit actionable diagnostics;
   and new primitives, richer libraries, website work, and studio polish are
   kept cleanly out of scope for later specs (e.g., 20, 21, 23).

==============================================================================
## Appendix A --- Starting snapshot (re-verify; do not trust)

Captured at `8c41b5e` (2026-12-29) before spec 22. It seeds the register, it
is not evidence.

| Spec | Snapshot status |
|---|---|
| 01 language & IR | Partial: parser/layered IR exist; spec 14 open findings (CHK-05 no types in TypedIr, SYN-10 documented syntax absent, quantum syntax, ...) |
| 02 stdlib & assumptions | Partial: open STD-22/23/30--34 (missing namespaces, ZK backends, KAT gaps, defaults) |
| 03 execution, simulation, LaTeX | Partial: evaluator/latex exist; spec 14 opens on scenarios/handlers/leakage/GPU |
| 04 prover & complexity | Partial; soundness not met (spec 15 §0, spec 16 PC/VD/ES) |
| 05 cryptanalysis | Partial; spec 16 AT-* (name-based detectors, fixed probes, asserted advantages), spec 18 8/11 |
| 06 runtime & integrations | Mostly implemented; deferred JIT/packs |
| 07 GUI | Partial: `studio/` Tauri app exists; full composer/heatmap scope not built |
| 08 verification & test suite | Partial; being rebuilt by 15--17/22 |
| 09 Phase 6 | Reported shipped in `028b93d` |
| 10 Phase 7 (`proofoven-certcheck`) | Merged to main in `c8125bb` |
| 10 Phase 8 (self-hosted stdlib) | Present (`proofoven-eval/stdlib/*.oven`), Phase 8b in `f26d169` |
| 11 Phase 9 | Partial: std.lattice exists; Workstream 9.1 VM opts (O1--O6) absent from `proofoven-eval/src/vm.rs` |
| 12 Phase 10 (V2 certs) | Partial; goal not met per ROADMAP (no theorem links V2 to `evalGame`; truncated domains; false BAKED) |
| 13 Phase 11 schemes | Implemented through Step 8b / Wave 9; extension points declared (`W_SCHEME_ROUNDTRIP_UNTESTABLE` etc.) |
| 14 language audit | 205 of 343 boxes ticked; 138 open |
| 15 semantic core | Slice 4 + fail-closed F1--F6; later slices/tactics fail closed |
| 16 soundness remediation | Fixtures only: 40 of 62 still reproduce |
| 17 verified reliability | Prompts only; nothing executed |
| 18 key freshness | Fixtures only: 8 of 11 still reproduce |
| 19 | Does not exist |
| 20 scriptable workbench | Plan only |
| 21 native proof automation | Plan and prompts only |

Command at the snapshot:
`python3 specs/16-soundness-remediation/tools/run_fixtures.py` → 40 of 62;
`python3 specs/18-key-freshness/tools/run_fixtures.py` → 8 of 11.

==============================================================================
## Appendix B --- Schemas

### B.1 Textbook item (`items.tsv`, tab-separated)

    id                  <BOOK>-<chapter>-<nnn> (stable)
    chapter             number and title
    section             number and title
    locator             page / theorem / definition / section anchor
    kind                definition | construction | scheme | protocol |
                        security-statement | attack | insecure-claim |
                        assumption | parameter | concept | exercise
    title
    statement           paraphrased book statement (short quote if needed)
    assumptions         listed, with their group/parameter/model
    model               ROM | GGM | standard model | symbolic | ...
    proof_technique     game hop / reduction / simulation / ...
    claimed_bound       exact if the book gives one, else blank
    verifiability       in-scope | out-of-scope:<reason> | unverified-source
    case_path           textbooks/<book>/cases/<id>.oven
    outcome             PROVED | BURNT | UNKNOWN:<class> | n/a
    match               MATCH | MISMATCH | GAP | UNVERIFIED
    gap_ids             GAP-xxx, ...
    notes

### B.2 Textbook case sidecar (`<id>.expect.toml`)

    id = "BS-09-03"
    source = { book = "boneh-shoup", version = "<as in sources.md>",
               chapter = 9, section = "9.3", locator = "Theorem 9.4" }
    kind = "security-statement"
    statement = "<paraphrase of the theorem/attack>"
    assumptions = ["DDH", ...]            # names the book uses
    model = "standard"
    modes = ["bake"]                      # check, test, bake, attack, ...
    expected = { result = "PROVED" | "BURNT" | "UNKNOWN", ... }
    label_source = "book"                 # book | kat | enum | reference-tool
    verified_by = "independent-agent-id"  # not the author
    notes

### B.3 Evidence file for a register row

    commit, date, command, exit code, relevant stdout/stderr (verbatim),
    model/engine/version, test file and row, and a one-line interpretation.

### B.4 WP in `plan/work_packages.md`

    WP-nn  <title>
    gaps: GAP-xxx ...
    priority: P0 | P1 | P2 | P3     wave: Wn
    requirement: ...
    current evidence: <command/output>
    general fix: ...
    files: ...
    tests: <list, with what fails first>
    oracles: O1..O12 applicable
    red team brief: ...
    auditor brief: ...
    acceptance: <commands + counts>
    fallback / user decision: ...
