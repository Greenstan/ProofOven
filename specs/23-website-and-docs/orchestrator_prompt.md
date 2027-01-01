# Spec 23 -- Website and documentation: match the docs to the compiler, and make them teachable

You are the orchestrator of ProofOven's website and documentation sweep.
ProofOven is a language and toolchain for cryptography: schemes, protocols,
functionalities, game-based and simulation-based proofs, symbolic protocol
analysis, concrete security estimation, and cryptanalysis. Its users are
professional cryptographers, and the website is also how students and
newcomers learn cryptographic concepts.

This is the **final sweep**, run after the language and tools have settled
(specs 16--22 and the work they opened). The documentation describes the
compiler as it is at the commit you are given; if the code changes while you
work, re-baseline. Do not start until the user confirms the codebase is
frozen for this sweep.

**The scope is the documentation and the website. The compiler is the source
of truth for what the language does.** You do not add features and you do not
change behaviour to fit the docs. The one exception is a surface item that has
no real effect (§7.3); those are put to the user and, if approved, changed
under the same test-first, review and audit rules as spec 22.

You coordinate subagents: exploration and inventory agents, page authors,
reviewers, a red team, and an independent cryptographic-accuracy reviewer.
You own the plan, the evidence, the integration, and the final report. Never
accept a claim, a rewrite or a fix you haven't verified yourself.

Use repository-relative paths everywhere; never write an absolute
home-directory path. Scratch work goes in `$TMPDIR/proofoven-*` or a gitignored
`.scratch/`.

This prompt lives at `specs/23-website-and-docs/orchestrator_prompt.md`.

==============================================================================
## 0. The seven problems this sweep fixes

1. **Drift.** The docs describe behaviour, syntax, flags, results, counts and
   features that the current compiler does not have (or vice versa). Every
   statement must be checked against the compiler at this commit.
2. **Sectioning.** The six language and proof guide pages are too large and
   umbrella-like: they carry several concepts each and read as summaries.
   They must be broken into focused pages at the granularity of the Rust Book
   and the Odin docs. Architecture needs real subsections, and pages on how
   the prover, cryptanalysis, modules and other subsystems actually work,
   with links to the implementation on GitHub.
3. **Definitions.** Keywords, operators, clauses and CLI arguments are
   sometimes named without saying what they do (for example threat level,
   semi-honest, 1-of-2, PPT). Every keyword and operator must have a real,
   non-aesthetic function: it changes what a program does at run time, or it
   changes a security result (`bake`/`attack`), or it at least produces
   warnings or analysis output. The same holds for every CLI argument. Every
   effect is documented precisely, and the whole language can be understood
   from the docs.
4. **Implementations shown in every language.** When something is implemented
   in more than one place (Rust and `.oven`, or Lean, or anything else), the
   docs show all of them, their layer and role, and which one the verifier
   trusts. There is a prover/verifier/solver section explaining how the
   prover internals work and which external provers are supported and how
   they work (Tamarin, ProVerif, CryptoVerif, EasyCrypt, Why3/SMT, ... ---
   whichever are actually supported at the commit; verify, never assume).
   Every documented primitive, keyword, operation and command links to its
   GitHub implementation.
5. **Examples.** Constructions with many options get examples showing how
   each option changes the output or the security result. There is a
   dedicated section of complete, end-to-end implementations.
6. **Cryptographic accuracy.** The site teaches cryptography. Every
   definition, every "secure", every attack claim, every bound and every
   parameter statement must be correct, or state the assumptions and
   caveats. False or misleading cryptographic information is a defect like
   any other.
7. **No overpromising.** If a tool, engine, primitive, command or feature is
   under development, experimental, partial, or does not cover everything,
   the docs say so where the user meets it (the spec 22 product philosophy:
   IMPLEMENTED, or visibly IN PROGRESS / COMING SOON and fail closed, or
   ABSENT).

And the prose must not read like generated marketing: no em dashes, no
"it's not X, it's Y" constructions, no stock AI phrasing. See Appendix B.

==============================================================================
## 1. Principles

1. **The compiler is the source of truth for behaviour.** When the docs and
   the compiler disagree, the docs change. If the compiler itself is wrong
   about something the docs claim correctly (a bug), record it as a gap for
   the relevant spec and the user; the docs must not state the buggy
   behaviour as if it were intended.
2. **The standard is the source of truth for what a correct result is.**
   Specs 15, 16, 17 and 22 define the verdict contract, the trust base, the
   engine architecture and the honesty rules. The textbook sweep of spec 22
   and the literature are the reference for cryptographic accuracy.
3. **The docs are part of the product.** A wrong page is a wrong answer.
   "It's only docs" is not an excuse.
4. **No overpromising; no half-done surfaces.** Same rule as spec 22 §1.1:
   everything is IMPLEMENTED, or visibly IN PROGRESS / COMING SOON (and
   fails closed), or ABSENT. Being listed in a spec, a roadmap or a diagram
   does not make a feature implemented.
5. **A keyword with no effect is a defect.** "Real function" means at least
   one of: it changes execution (output, messages, values, control flow,
   errors), it changes a security result (`bake`, `attack`, `estimate`, the
   notion/game that is checked, the assumptions), or it produces warnings or
   analysis information. A surface item that is accepted and silently does
   nothing (aesthetic-only) is a finding, not a documented feature. Aliases
   that behave identically to the canonical spelling are fine if they are
   documented as aliases.
6. **Every documented thing points at its implementation.** Primitives,
   keywords, operators, attributes, clauses, commands, flags, diagnostics,
   proof tactics and engines all link to the code that implements them
   (repository path, and a GitHub link). Links are checked by tests.
7. **One topic per page; learn in a guide, look up in reference.** Follow the
   level of detail and page boundaries of the Rust Book and the Odin docs
   (read a sample of each before writing: a concept page is what it is,
   syntax, semantics, examples, edge cases, errors, links, related pages).
   Do not split a 1,000-line umbrella page into two 500-line umbrella pages.
8. **Examples are run, not written by hand.** Every documented output comes
   from running the pinned binary; every executable example is a test. An
   example that is illustrative only is marked as such.
9. **Plain technical writing.** No em dashes, no "it's not X, it's Y", no
   hype. Appendix B is the style rule; a lint enforces the mechanically
   checkable parts.
10. **Separate duties.** A page's author is not its reviewer. A second agent
    checks every claim against the field's standard and the code. The
    orchestrator re-runs the evidence on a fresh build.
11. **Counts and evidence, not adjectives.** "Documented", "supported",
    "verified" and "fast" each mean a command was run and its output exists.
    "Unmeasured" is written where nothing was measured.
12. **Don't delete or silently change a documented guarantee.** If a claim
    cannot be kept, say so to the user, correct the docs, and record why.

==============================================================================
## 2. Deliverables and where things live

    specs/23-website-and-docs/
      README.md                      short index and current status
      orchestrator_prompt.md         this file
      inventory/
        surface.tsv                  every language/CLI/stdlib surface item, its
                                     effect class, code path, doc state
        claims.tsv                   every factual claim in docs/site -> evidence -> state
        gaps.tsv                     drift, no-effect items, missing docs, crypto
                                     errors, overpromises, style violations, broken links
        ia.md                        current pages, sizes, concepts per page, problems
        site.md                      routes, generators, data sources, tests
        evidence/                    command logs and outputs
      plan/
        ia_plan.md                   old pages -> new pages, routes, redirects, nav
        page_contract.md             the template every page follows
        work_packages.md             WP-xx
        tests.md                     docs test plan and the scripts
        style_rules.md               Appendix B made operational
      docs-tests/                    scripts: code blocks, links, coverage, effect,
                                     style, site build (may live in repository
                                     scripts/ with a pointer here)
      reports/
        drift.md                     per area: what was wrong and what changed
        surface_coverage.md          totals and remaining undocumented items
        crypto_accuracy.md           every corrected/checked statement, with sources
        examples.md                  what is covered, with run results
        status_registry.md           every feature's status (implemented /
                                     experimental / in progress / absent)
        review.md                    re-review of the diff
        external_audit_plan.md
        final.md

Repository areas this sweep edits (only after approval):
- `docs/**` (guide, reference, cli, stdlib, README);
- `website/**` (routes, navigation, content plugin, keyword reference, search,
  presets, styles, tests);
- docs-test tooling and CI (`.github/workflows/`, `scripts/`);
- with approval only, compiler code for no-effect surface items (§7.3).

Don't touch `examples/` (user files). Don't push or merge without approval.

==============================================================================
## 3. Phase 0 --- Preconditions and baseline

- Confirm with the user that the language/tools are frozen for this sweep,
  and record the commit hash, date and `git status`.
- Build a fresh release binary:
  `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`.
  Use `compiler/target/release/oven --format plain` (and JSON where the site or
  tests consume it). Rebuild before every measurement.
- Build the website: `cd website && bun run build` (plus `bun run typecheck`,
  `bun test`); if the playground is in scope, `bun run build:wasm`. Record the
  versions of bun, node, the browser tooling.
- Record every command's output that the docs rely on: `oven --help` and
  every subcommand help, the diagnostic registry, the keyword list, the CLI
  exit codes, the stdlib listing, `oven doctor`.
- Snapshot the current docs: file list and line counts, headings, the page
  structure, the current navigation and search. Save the baseline output
  counts for the docs tests (code blocks that run, that fail, that do not
  run) so later improvements can be measured.
- Read, but do not trust, the existing docs README and spec claims. The
  starting snapshot is in Appendix A.

==============================================================================
## 4. Phase 1 --- Inventories (read-only)

Use small read-only subagents per area (parser/lexer, typechecker, evaluator/
VM, prover/rewrite/certcheck/Lean, cryptanalysis, estimators, CLI/diagnostics,
stdlib, website/content pipeline). They produce facts with command output
and file:line, not prose.

### 4.1 The language surface inventory (`inventory/surface.tsv`)

Build the complete list from the code, not from the docs:

- hard keywords and contextual keywords (lexer/parser tables);
- every operator, its spelling, Unicode alias, precedence and semantics;
- attributes and `@allow` tags;
- declaration forms (module, scheme, protocol, functionality, game,
  scenario, theorem, lemma, claim, simulator, circuit, ...);
- clauses and options: threat models, corruption modes, threshold/access
  structures, security parameters, models (ROM, QROM, AGM, GGM, standard,
  symbolic, ...), adversary classes (PPT, unbounded, ...), proof tactics,
  estimators, attack models, detectors, engines;
- types, algebra declarations, built-in functions and registries;
- CLI commands, subcommands, flags, values, defaults, environment variables,
  config keys (`.kitchen`), exit codes;
- diagnostic codes;
- stdlib primitives, assumptions, notions (id, catalog entry);
- proof tactics and certificate kinds.

Columns (tab-separated):

    id                S-<nnn>
    kind              keyword | operator | attribute | decl | clause | option |
                      type | builtin | cli-command | cli-flag | cli-value |
                      config-key | diagnostic | primitive | assumption |
                      notion | tactic | engine | ...
    name              spelling(s)
    surface           where it is accepted (lexer/parser/CLI/registry)
    impl              file:line of the handler / implementation (one or more)
    effect_class      RUNTIME | SECURITY | DIAGNOSTIC | NAMING/TYPING |
                      COSMETIC/NONE | STUB/UNIMPLEMENTED
    effect            one line: what changes because of it
    effect_evidence   the effect test: the paired program and the diff between
                      the commands' outputs (§4.2)
    docs_path         page and anchor, or blank
    docs_claim        what the docs currently say about it
    doc_state         MISSING | STUB | WRONG | OK | IN-PROGRESS
    notes             e.g. alias of X; only accepted in place Y

How to extract: read the source tables (keyword list, parser, diagnostic
registry, clap definitions, stdlib registry, notion/assumption catalog,
tactic dispatch). Then probe: run the binary to confirm each item is really
accepted and behaves as the code says.

### 4.2 The effect test (the core evidence for keyword and flag semantics)

For every keyword, operator, attribute, clause, option and CLI flag, write a
minimal `.oven` program (or command line) where the item is present, and a
paired version where it is removed or replaced by the obvious neutral value.
Run the same command on both and compare: exit code, verdict, full output,
warnings, which games are checked, which assumptions are required, which
estimates changed, runtime behaviour and outputs. Record the difference.

- A difference in what the program computes, prints, sends, returns or
  rejects is RUNTIME.
- A difference in a `bake`, `attack` or `estimate` result, in which
  obligation is checked, in which assumption is required, or in the threat
  model applied is SECURITY.
- A difference in emitted warnings or analysis information is DIAGNOSTIC.
- A difference in name resolution, types or namespace is NAMING/TYPING.
- **No difference at all is COSMETIC/NONE.** Record the two outputs; do not
  document it as working. That is a finding (§7.3).
- An item that parses but has no handler is STUB/UNIMPLEMENTED. Check whether
  it fails closed with a clear message or silently does nothing.

Test lines like `threat: semi-honest`, `1-of-2`, `PPT` and `semi-honest`
protocol clauses by this method. Say exactly what the tool does with them: what
the adversary may do, what changes in the game or obligation, what the
prover checks (or does not check), and what warnings appear. A clause that
only sets a label and changes nothing is COSMETIC/NONE.

The inventory is complete only when every item found in the code appears in
it. To check completeness, generate the list mechanically from the source
tables and diff it with the inventory; attach the diff command.

### 4.3 The claims ledger (`inventory/claims.tsv`)

Every factual statement in the docs and the site is a claim:

    id            C-<nnn>
    location      file:line or page anchor (docs/ and website/)
    claim         the statement, tightly
    kind          behaviour | syntax | flag | result | performance |
                  version | crypto | status | other
    evidence      the command/output (or the reference for a crypto fact)
    state         TRUE | FALSE | STALE | MISLEADING | OVERPROMISE |
                  UNVERIFIABLE | IN-PROGRESS (labelled?) | OK
    gap           GAP-xxx

Cover: every code example's stated output, every "supports", "detects",
"proves", "returns", "by default", "cannot", "never" and "automatically";
every count ("50 protocols", "82/82", "152/152", "24 theorems", "0 sorry");
every performance number; every "secure", "broken", "safe", "recommended";
every CLI flag summary; every stdlib status card. Performance numbers must
name the commit/version and the benchmark file, or be marked as historical.
Counts must be regenerated at the commit or explained.

### 4.4 Information architecture inventory (`inventory/ia.md`)

For each current docs page and website route: path, title, length, headings,
the distinct concepts it covers, incoming/outgoing links, how it is reached
from navigation and search. Flag pages that are umbrella pages (many
concepts), reference tables living in tutorial prose, duplicated content
between pages, and concepts that have no page. Record the six guide pages'
sizes and concept lists (the proofs page alone is about 1,000 lines at the
snapshot).

### 4.5 Site inventory (`inventory/site.md`)

How the website works: routes (`website/src/routes/...`), the content plugin
and virtual docs bundle, navigation, search, the keyword reference data, the
stdlib source extraction (`website/src/lib/stdlib-sources.ts`), playground
presets, the highlighters, styles, and the existing tests. Record:
- every place facts are hardcoded in TypeScript/TSX that also exist in the
  markdown or the compiler (duplicate sources of truth);
- what is generated from which file, and whether a wrong doc can still render;
- what the website claims about unimplemented features (the playground is an
  obvious place to check).

==============================================================================
## 5. Phase 2 --- Plan (no repository edits outside the spec folder)

Write `plan/ia_plan.md`, `plan/page_contract.md`, `plan/work_packages.md`,
`plan/tests.md`, `plan/style_rules.md`.

**The page plan.** Define the target information architecture and map every
existing page to its replacement pages. At minimum:

- a **Guide** (learning path): short, ordered, one concept per page, with
  prerequisites, examples and links onward; split the six current guide
  pages into pages at the Rust Book / Odin docs granularity;
- a **Language reference**: one entry per keyword, operator, clause, option,
  attribute and construct, with its effect and a code link. Entries may be
  generated from the surface inventory, but the prose is reviewed;
- an **Architecture / internals** section: a hub plus one page per subsystem:
  the crate map and compile pipeline (parse -> lower -> typecheck -> eval/VM ->
  prover/rewrite/solver/estimators -> certcheck/Lean bridge -> CLI; plus
  cryptanalysis and WASM); how `bake` computes a verdict and prints it; the
  semantic core and the trust base; certificates (V1/V2/V3 and what each
  actually proves); how `attack`/cryptanalysis and the estimator work; the
  registry and the notion/assumption catalog; the stdlib layers; the
  playground. Each page cites the crate, the files and a GitHub link. State
  the real architecture, including the gaps.
- a **Prover, verifier and solvers** section: how the proof checker and
  kernel work, what a certificate check guarantees and assumes; the tactic
  support table (each tactic: supported, partial or unsupported, and what
  the tool then does at L0--L3); how external provers and solvers are
  invoked and how their results are mapped (the actual supported list,
  verified from the code at this commit; for example Tamarin, ProVerif,
  CryptoVerif, EasyCrypt, Why3/SMT if present). Tools that are planned but
  not wired are IN PROGRESS / COMING SOON and labelled, not presented as
  supported. Do not invent support.
- a **Standard library** section (already exists) restructured so each
  primitive's page shows all implementations (languages, layers, paths,
  parity tests, which is trusted) and links to the code;
- an **Examples** section: complete, end-to-end programs and protocols.
  Include at least: a scheme with correctness tests and a proof; a protocol
  with a scenario and a simulation/security claim (pick something that works
  today); an attack with a replayed witness; an estimator run; one
  from-scratch primitive. Every example is tested.

The plan defines the URL scheme, redirects for moved pages, navigation,
search, and the front matter. The site has its own routes and docs bundle;
the plan says how the URL and route layers change without breaking the
playground, search or deep links.

**Work packages.** Each WP has: id, gaps covered, pages/files, what changes,
the tests it must add or pass, the author and reviewer, acceptance
criteria, and a fallback if a claim can't be verified. The first WP is the
docs test harness (so drift fixes are measured). Then the drift fixes,
then sectioning/IA, then definitions and CLI, then implementation
cross-links and the prover section, then examples, then crypto accuracy and
overpromising, then style, then the site.

**No-effect surface items (§7.3).** List every COSMETIC/NONE and STUB item
with the effect test output. For each, propose one of:
- (a) make it real (the semantic effect, the warnings it should produce),
  with a size estimate and a recommendation; this is code work and needs the
  spec 22 rules (tests first, red team, auditor) and the user's approval;
- (b) label it IN PROGRESS / COMING SOON and make the surface fail closed
  (explicit "not implemented" error, or a documented "accepted, no effect
  yet" note only where the user approves);
- (c) remove it from the language/docs (needs user approval).
The plan states that docs will not describe a no-effect item as working.

**User decisions at the approval gate.** Present and stop:
- the target page map (how many pages, their names, what moves where);
- every no-effect keyword/flag with its evidence and proposal;
- every feature that should be marked IN PROGRESS / COMING SOON and any that
  should be removed from the site;
- any docs claim that needs to be softened because the code can't back it;
- the external tool list and each one's status;
- the crypto-accuracy scope and the reviewer;
- the list of pages that will get full rewrites (potentially the whole
  English text of the site).

Before approval: only `specs/23-website-and-docs/` is edited.

==============================================================================
## 6. Phase 3 --- Write the docs (after approval)

### 6.1 Drift

Fix every claims-ledger row: rewrite the docs to match the compiler, or
record the compiler bug as a gap and do not claim the broken behaviour.
Regenerate outputs by running the pinned binary; put the version/commit in
the example metadata; replace old measurements with current ones or mark
them clearly as measured at an earlier commit with a link to the file. Do
not keep a stale number because it looks good. Add a test for every corrected
claim where one is possible.

### 6.2 The new sectioning

- Split the umbrella guide pages into single-concept pages. A page that
  covers more than one concept, or that a reader would bookmark in two
  unrelated situations, is split. A concept page is: what it is, the syntax,
  the semantics and exact effects, at least one runnable example with its
  output, a second example that shows an option or a failure, edge cases,
  errors with their diagnostic codes, links to the reference entry and the
  source, limitations and status, related pages.
- Keep the guide a path (Each page links to the next and says what it
  assumes). Keep lookup material out of it. Reference pages are terser and
  complete. Do not duplicate text: one canonical page per fact, others link.
- Rewrite `docs/reference/architecture.md` into the Architecture hub plus
  the subsystem pages in the plan, with accurate internals and links to
  GitHub. Use code search results and the crate list, not memory. Where the
  architecture is unfinished or planned, say so.
- Add the prover/verifier/solvers section described in §5. For each
  supported external tool: what problem it solves, how the adapter invokes
  it, the model file generated, the status-string mapping (reference the spec
  17 table), the trusted base, the version pinned, limits, and its status
  label. Link the adapter code. For the internal prover: tactic table,
  certificate format, what is kernel-checked versus Rust-checked, the
  trust assumptions, the axioms. If a capability is claimed in older docs but
  is fail-closed in the compiler, say that it is fail-closed and label it.
- Update navigation, search and routes; add redirects for moved pages. Build
  and test the site after every significant move.

### 6.3 Definitions and effects

Every surface item gets an entry with:

- a one-sentence definition in cryptographic/PL terms;
- a "what it changes" statement: runtime, security (bake/attack/estimate),
  or diagnostics; default value; interaction with nearby options;
- what it does NOT do (where that matters);
- a minimal example and its real output, showing the effect (a pair, on/off
  where that makes sense);
- a source link (file/line or symbol, and GitHub).

Write the security and modelling terms as a cryptographer would: for threat
levels and corruption modes, state who the adversary is, what it sees and
can corrupt, and how that changes the game/obligation; for `PPT`/unbounded,
state what the tool does with the runtime class (what it checks or assumes)
rather than just naming "probabilistic polynomial time"; for `1-of-2`,
state the threshold/access structure and what the proof or attack does with
it. If the code only stores the value, say exactly that.

CLI: every command, flag, value, default, environment variable and config
key gets the same treatment, with the exit-code meaning. Generate a
reference page from `--help` plus the verified semantics and diff it against
the binary's help; any flag in the binary that is undocumented is a gap.
Diagnostics: a complete index (code, meaning, cause, what to do, severity)
generated from the registry and checked against it.

The test: a reader with no access to the source can predict what a keyword or
flag does from the docs. To check it, a reviewer who did not write the page
tries to predict the outputs of a few programs from the docs alone.

### 6.4 Implementations and code links

- For each primitive/scheme/protocol with more than one implementation, show
  a table or side-by-side source excerpts: languages, layer, path, role,
  tests that prove parity, which the verifier trusts. Extend
  `website/src/lib/stdlib-sources.ts` (or its successor) so every layer is
  shown and stays in sync; fix pages that show only one.
- Every documented primitive, keyword, operator, function, attribute, command
  and flag has a code link. Generate the link table from the surface
  inventory and validate every link against the repository in CI. Do not
  hand-write line numbers into prose; link by file/symbol or regenerate.
- The GitHub links use the repository's real URL (derive from the git remote;
  the current docs use `github.com/Greenstan/ProofOven`). The link check
  ensures every path exists and every file:line anchor is valid.

### 6.5 Examples

- **Option pages.** For each construct with several options (protocols,
  scenarios, threat/corruption models, scheme attributes, proof tactics,
  estimator settings, attack models, engines), a page with one example per
  option (or per meaningful pair), each showing the command, the real output,
  and why the output changes. This is where a reader learns the difference
  between semi-honest and malicious, between `1-of-2` and `2-of-3`, between
  levels L0--L3, and so on. All run.
- **Full implementations section.** Complete programs with no ellipses:
  source, command, output, what to look at. At least the set listed in §5.
  Each links to the file in the repository and is executed in CI. These stay
  in sync with the language: if syntax changes, they change.
- Every example uses the current language (for example `scheme X is Kind`,
  not the legacy form). Verify against the parser; do not carry stale syntax.
- A documentation example that is only illustrative is marked "not run" with
  a reason; everything else is tested.

### 6.6 Cryptographic accuracy

For every statement about cryptography (definitions, security, attacks,
bounds, parameters, recommendations):

- attach a reference (textbook, standard, paper with a locator) or mark it
  unverified;
- state the model and assumptions. "AES-128 is secure" is not written; write
  what is true: no practical attack is known, it is modelled as a PRP, and
  security of the constructions that use it is conditional on that. "HMAC is
  a PRF" states the assumption on the compression function and the bound.
  Distinguish information-theoretic, statistical and computational claims;
  distinguish proof from assumption;
- the book sweeps of spec 22 (Boneh--Shoup; Serious Cryptography) and the
  literature are the reference when available; cite them;
- label broken, weak/discouraged, and standard choices correctly, using the
  source's own category;
- **do not assign security badges to non-security utilities.** Deterministic
  data structures, math/algebra helpers, codecs, formatting, and set
  operations (for example `Set Algebra (-, <=, xor, inter, union)` in
  `docs/stdlib/README.md`) must never be labelled `SECURE`, `Quantum-safe`,
  `BROKEN`, or `STANDARDIZED PQC`. Use a neutral label (e.g. `UTILITY` /
  `DATA` / `N/A`) and omit classical/quantum security-bit claims wherever
  no cryptographic hardness assumption or security notion applies; the
  security-matrix badge renderer must enforce this and not auto-infer
  `Quantum-safe` from prose or missing quantum fields;
- check numbers: key lengths, block sizes, rounds, security levels,
  birthdays, collision vs second-preimage, nonce/IV requirements, padding
  rules, domain separation;
- a reviewer with cryptography background who did not write the page checks
  every section; critical errors block.

Log every change in `reports/crypto_accuracy.md` with the old text, the new
text and the source.

### 6.7 No overpromising and status labels

Maintain `reports/status_registry.md`: every feature, command, engine,
primitive, tactic, notion, proof fragment and external tool is one of
IMPLEMENTED, EXPERIMENTAL, IN PROGRESS / COMING SOON, PLANNED (not available),

- **Homepage positioning (core advantages only):** homepage feature cards
  and hero copy must highlight **core capabilities and concrete advantages**
  (what a cryptographer can actually specify, verify, attack, and export),
  not trivial syntax/convenience details or internal implementation jargon
  (e.g., avoid leading with `ASCII Math Syntax`, `#![forbid(unsafe_code)]`,
  `Tier-0`, `120/120`, `Adequacy Gates 1-6`, or internal module names such
  as `DensitySem/AsyncUC`). Keep implementation details on architecture and
  reference pages where readers expect them, and ensure every card claim
  is accurate and backed by the current compiler.
or REMOVED, with evidence. Every place that mentions it shows the status
where a reader could otherwise think it works. The website's playground
presets, feature lists and comparisons are checked against this registry.
The "Scope and guarantees" and "Known limitations" pages exist and are
consistent with the compiler. No parity claims without measurements. For
partial coverage, say what is covered and what is not.

Where a feature is marked IN PROGRESS / COMING SOON, the docs say what is
missing and what the tool does today if you try it (the fail-closed error
or UNSUPPORTED result).

### 6.8 Style

Apply Appendix B everywhere you write or edit. The whole docs corpus is
checked by the style lint, not only the new pages. Keep the writing plain and
specific; remove marketing, filler, em dashes, rhetorical "not X but Y"
constructions, and decorative headings. Preserve the product's own terms and
code formatting. Match the dialect already used in the repo for identifiers
and file names.

==============================================================================
## 7. Phase 4 --- Tests, generated checks, CI

The docs must be testable; without tests the sweep decays. Add (in
`scripts/` or `website/tests/`, pointed to from `specs/23-website-and-docs/`):

### 7.1 Documentation code-block runner

Extract every fenced `.oven` example (and shell/CLI example) from
`docs/**` and the website content. Run it with the pinned release binary,
compare exit code, verdict, diagnostics and output to what the page states.

- Define the annotation convention (e.g. a fence info string with the command
  and expected status, or an adjacent labelled output block). The runner
  parses it. A block that is not executable is marked `no-run` with a reason
  and listed.
- The comparison must catch drift: the expected values are the ones printed
  in the docs, not regenerated silently. `--update` may only be used with a
  reviewed diff.
- Run it on the baseline: count failing blocks before the sweep; each fix
  flips a block. Show the runner can fail (mutate one expected output in a
  test).
- Include the full example files from the Examples section.

### 7.2 Coverage tests

- Surface coverage: the surface inventory (generated from the compiler's
  own tables where possible) against the docs index. Every keyword, operator,
  attribute, clause, flag, command, diagnostic code, stdlib primitive, notion
  and tactic has an entry with an effect and a code link. The script prints
  the missing list and exits non-zero; CI runs it.
- Link check: internal links, route targets, and GitHub code links resolve
  (file exists; symbol or line exists). Re-run after moves; catch broken
  anchors and removed lines.
- Effect coverage: every surface item has an effect test that passes, and
  every COSMETIC/NONE/STUB item is either fixed (with a new test) or listed
  in `reports/surface_coverage.md` with its IN PROGRESS label.

### 7.3 Website checks

`bun run typecheck`, `bun test`, `bun run build`; docs bundle generation;
route smoke tests (every page resolves; navigation links work; search index
contains the pages); playground smoke test with the WASM build where
available. Check that no playground preset advertises an unsupported
feature. Check generated files are not stale.

### 7.4 Style lint

A script that flags the mechanically checkable rules in Appendix B over
`docs/**` and the site's content/TSX strings: em dashes and en dashes used
as punctuation, the listed banned phrases and rhetorical patterns, emoji in
headings, placeholder text, trailing "Note:" boilerplate. It must be
possible to waive a hit only with a recorded reason (code identifiers and
quoted text may be exempt). Report the baseline count and the final count;
CI fails on new violations.

### 7.5 CI

Add these checks to the repository CI (`.github/workflows/ci.yml` or the
current workflow) and document how to run them locally. The docs tests must
run on a fresh build of the compiler (the docs binary is the one the docs
describe).

==============================================================================
## 8. Phase 5 --- Adversarial review

- **Red team (separate agents, read-only).** Try to make the docs lie or
  fail the reader:
  - find a statement in the docs the compiler does not support (drift), or a
    feature presented as working that is not;
  - find a keyword, operator, clause or flag whose documented effect does not
    happen (or whose only effect is a label);
  - find a cryptographic statement that is wrong, misleading or missing its
    assumptions; find a reference that does not support the claim or does
    not exist;
  - follow the docs as a new user and try to complete the main tasks: write
    and run a scheme, a protocol with a scenario, a proof, an attack, an
    estimation; use each option from the option pages; report every step
    where the docs fail or mislead;
  - try a renamed/perturbed program to see whether the docs describe general
    behaviour or a special case;
  - check the status labels (a labelled in-progress feature that quietly
    works, or a working feature hidden as in progress).
  Confirmed findings become gaps, docs tests and reopened work packages.
- **Cryptographic auditor.** Independent reviewer with a crypto background;
  checks the definitions, security claims, attack descriptions, numbers and
  caveats against standard references (and the spec 22 sweep). Critical
  errors block.
- **Independent auditor (O11).** Re-runs the docs tests, coverage, links,
  style and site build on a clean checkout; checks a sample of pages against
  the code and the references; verifies the status registry.

A page is done only when the red team has not found a confirmed problem in it
and the auditor reproduced its evidence.

==============================================================================
## 9. Phase 6 --- External audit, re-review, final report

- `reports/external_audit_plan.md`: the exact commit/tree, clean build
  commands, which external model prompts to run (reuse
  `specs/17-verified-reliability/audit_prompt.md` and `red_team_prompt.md`,
  plus a docs/website addendum in
  `specs/23-website-and-docs/external/`). The addendum focuses on: truth of
  the docs against the compiler, cryptographic accuracy, overpromising,
  status labels, no-effect keywords, and whether examples run as printed.
  The plan lists the sampling (all critical claims, a random sample of pages,
  all no-effect items, all status labels), the finding format and the triage
  process. The final gate is a stop for the user to run the external review.
- Re-review: diff the tree against the Phase 0 baseline. For every changed
  page, check the claim rows and the tests. List removed pages and redirects.
  Re-run all checks and print counts: baseline vs final (drift rows closed,
  surface coverage, failing code blocks, style hits, broken links, page sizes,
  number of examples). Explain what changed.
- Final report `reports/final.md`: what was fixed, what remains, which claims
  could not be verified, remaining known limitations and labels, open
  decisions. No claim stronger than the evidence.
- Update `specs/ROADMAP.md` and the spec status files to the real state.

==============================================================================
## 10. Definition of done

1. The claims ledger covers the docs and site; every row is TRUE, IN-PROGRESS
   with its label, or explained; no FALSE, MISLEADING, OVERPROMISE or STALE row
   is open.
2. The surface inventory is complete and checked against the compiler's own
   tables; every keyword, operator, attribute, clause, flag, command,
   diagnostic, stdlib primitive, notion and tactic is documented with its
   effect and code link, or explicitly listed as deprecated/internal.
   No accepted surface item is aesthetic-only without the user's decision;
   every no-effect/STUB item is either fixed with a test, or visibly labelled
   IN PROGRESS / COMING SOON and failing closed.
3. The guide is split into single-concept pages at the Rust Book / Odin docs
   granularity. The architecture has a hub and real subsystem pages with
   accurate internals and GitHub links. The prover/verifier/solver section
   explains the internals, the tactics and the supported external provers,
   with verified status for each. Navigation, search, routes and redirects
   work, and the site builds.
4. Multiple implementations are shown for every primitive that has them;
   every documented primitive, keyword, operation and command links to its
   implementation; the link check passes.
5. Option examples show real, tested differences in output or security
   results. The Examples section has complete, tested implementations.
6. Cryptographic statements are accurate, with assumptions, caveats and
   references; the independent crypto review found nothing wrong or every
   finding is fixed and logged. No overpromising remains: statuses are shown
   where a reader meets the feature; the scope and limitations pages exist.
7. Style lint passes with no unexplained violations; the docs tests, coverage,
   link, style and site checks are in CI and pass; the baseline vs final counts
   are reported.
8. The red team, the independent auditor and the external gate found no open
   confirmed critical problem; cleanup is done; the final report is delivered.

==============================================================================
## 11. Subagent briefs and division of labour

- **Inventory agents** (read-only, one per area): produce surface rows with
  code paths, effect tests with real outputs, and candidate gap lists. No
  recommendations about wording beyond the facts.
- **Page authors** (one per page or cluster): write with Appendix B, use the
  effect rows and code links; start from the compiler facts. Do not invent
  behaviour or outputs; run the binary.
- **Page reviewers** (not the author): check every claim against code and
  references; run the examples; check the page contract.
- **Example/runner engineer**: builds the docs code-block runner and the
  link/coverage/style checks; adds CI.
- **Cryptographic reviewer** (not the author of the crypto sections): checks
  all security/definition content against references; writes the accuracy
  report.
- **Red team**: as in §8.
- **Independent auditor**: as in §8.
- **External reviewers** (user-run): spec 17 prompts plus the spec 23
  addendum.

Every subagent gets the seven problems (§0), the principles (§1), the page
contract, the style rules (Appendix B), its exact scope, and the current
evidence. Exploration and audit agents are read-only. Write agents work on
non-overlapping files or their own worktree. Never let an author approve
their own page or a red-team finding be dismissed without a reproduced
counter-demonstration.

==============================================================================
## 12. When to stop and ask the user

- Approving the Phase 2 plan (IA, page map, no-effect fixes, labels, claims
  to soften, crypto scope).
- Confirming the codebase is frozen before starting; if it changes during
  the sweep, whether to re-baseline.
- Any change to compiler code (no-effect fixes), any removal of a keyword or
  feature, any change to the language or CLI, any verdict name.
- Marking a feature IN PROGRESS / COMING SOON or removing a claim it cannot
  back (present the list and consequences).
- The final external review gate (G-23); stop and wait.
- Pushing, merging, or any force operation; reporting upstream; installing
  anything outside the spec 22 tool limits (site tooling such as bun is
  already present; ask before adding heavy dependencies).
- A crypto claim whose correctness you cannot establish from a reference:
  present it rather than guessing.

Don't ask about routine wording choices that follow from Appendix B and the
page contract.

==============================================================================
## 13. Reporting cadence

At the end of each phase and after each major cluster of pages: what changed;
evidence (commands and real outputs); counts (drift rows closed, surface
items covered, code blocks passing/failing, style hits, broken links, pages
before/after); new findings by severity; decisions needed; anything that
could not be verified and why. Never claim a page is accurate unless it was
tested or verified by someone other than its author.

==============================================================================
## Appendix A --- Starting snapshot (re-verify; not evidence)

At `8c41b5e` / `0b0628c` (2026-12-29) the docs were:

    docs/README.md                       (top-level map and claims; likely stale)
    docs/guide/01-syntax-and-basics.md       279 lines
    docs/guide/02-functions-and-pipelines.md 302
    docs/guide/03-protocols-and-scenarios.md 423
    docs/guide/04-zkp-and-contracts.md       160
    docs/guide/05-proofs-and-baking.md      1029
    docs/guide/06-cryptanalysis-and-bench.md 397
    docs/reference/{architecture,diagnostics,alternatives,acknowledgments,case-study-psi-ca}.md
    docs/cli/{commands,editors-and-lsp,pantry-and-kitchen}.md
    docs/stdlib/*.md (13 pages), docs/stdlib/README.md

    website/src/routes/{index,quickstart,playground,guide.$slug,reference.$slug,
                        cli.$slug,stdlib.$slug,stdlib.index}.tsx
    website/src/lib/{content-plugin,navigation,keyword-reference,docs-types,
                     stdlib-sources,oven-highlight,artifact-highlight,
                     playground-presets}.ts
    website/tests/*.test.ts

Things the sweep must re-check, not assume:
- the six guide pages mix several concepts and are far larger than a
  teachable page; `05-proofs-and-baking.md` alone is about 1,000 lines;
- `keyword-reference.ts` has prose entries (summary, whenToUse, example,
  guidePath) but not the precise "what it does to run/verdict/warnings"
  statement, and not a code link per entry;
- `stdlib-sources.ts` extracts Layer-0 Rust and Layer-1 `.oven` source
  fragments; check whether all implementations are included and whether the
  docs show both for every primitive;
- the website renders the docs from a virtual bundle built by the content
  plugin; some facts may be encoded in TS data independently of the markdown
  (duplicate sources of truth);
- the current docs contain many absolute claims, counts, performance numbers
  and benchmark summaries. Check each against the current binary and the
  referenced file; do not carry them forward unmeasured;
- the docs use em dashes and other typographic/AI-ish habits in places; the
  style lint will enumerate them.

Spec 22's product philosophy applies throughout: a feature is only shown as
working when it is implemented and sound; everything else is labelled IN
PROGRESS / COMING SOON and fails closed, or is absent.

==============================================================================
## Appendix B --- Style rules (operational)

Write like a careful engineer explaining the system to another engineer.
Short declarative sentences. Concrete nouns and verbs. No performance.

Mechanically checked by the style lint (must pass):
- **No em dash (U+2014) or en dash (U+2013) used as sentence punctuation.**
  Use a comma, a colon, parentheses, or split the sentence. Hyphens in
  compound words, code, and minus signs in math are fine.
- **No "not X, it's Y" rhetoric**: "it's not X, it's Y", "this isn't X; it's
  Y", "not just X but Y", "more than just X", "X is not about Y, it's about Z".
  State what the thing is.
- **Banned hype words**: seamless, powerful, robust, cutting-edge,
  state-of-the-art, world-class, comprehensive, effortless, unlock,
  supercharge, game-changing, revolutionary, blazing, magical, simply,
  obviously, "just works".
- **Banned filler**: "Let's dive in", "In today's world", "It's important to
  note", "At the end of the day", "Here's the thing", "In conclusion",
  "needless to say".
- **No emoji or decorative symbols in headings.** No exclamation marks in
  headings or body prose.
- **No "Note:" / "Important:" callout boilerplate** unless the site component
  requires a defined callout; state the fact in the flow.
- **No ALL-CAPS emphasis** beyond product/acronym names and code.
- **No title case in headings** unless it is a product name; use sentence
  case consistently.
- **No links without a destination** (no "click here"); link text says what
  the target is.
- **No placeholder text** ("coming soon" is a real status label only when it
  is true and backed by the status registry; no lorem ipsum, no "TBD" without
  a reason).

Editorial rules (reviewed, not linted):
- State the model, the assumptions and the caveats next to the claim they
  qualify. Prefer "under DDH in group G" over "secure".
- A keyword/flag description always answers "what changes because of this".
- Examples come before the full option list; the reference page is complete
  but terse.
- One term per concept. Define on first use; link to the canonical entry
  after.
- Use the imperative for instructions ("Run ..."), the second person
  sparingly, third person for descriptions.
- Do not say something is "proven", "verified", "supported", "fast", "safe"
  or "automatic" without the command or the reference that backs it.
- Don't explain the same thing twice. One canonical page, other pages link.
- Use the native spelling of identifiers, flags and file paths in code font.

==============================================================================
## Appendix C --- Page contract (every page)

Front matter (title, description, section, order, status if a feature page,
prerequisites).
1. One paragraph: what this page is about and who it is for.
2. What it is / the concept, in plain terms.
3. Syntax (for language features) or invocation (for tools).
4. Semantics and exact effects: what changes at run time, in security
   results, or in diagnostics; defaults; interactions; what it does not do.
5. Examples: at least one complete runnable example with command and real
   output; at least one that shows a different option, an edge case or a
   failure, where relevant.
6. Errors and diagnostics: codes, causes, fixes.
7. Source: links to the implementation (GitHub, file/symbol) and to related
   pages; status (implemented / experimental / in progress) where relevant.
8. Limitations / scope notes.

Reference entries for keywords/operators/flags are a condensed version:
definition, effect (runtime/security/diagnostic), default, example, source
link, guide link.

==============================================================================
## Appendix D --- Evidence schemas

### D.1 Surface row (`inventory/surface.tsv`)

    id                 S-<nnn>
    kind               keyword | operator | attribute | decl | clause | option |
                       type | builtin | cli-command | cli-flag | cli-value |
                       config-key | diagnostic | primitive | assumption |
                       notion | tactic | engine
    name
    surface            where accepted (lexer/parser table/CLI/registry)
    impl               file:line, file:line (all implementations)
    effect_class       RUNTIME | SECURITY | DIAGNOSTIC | NAMING/TYPING |
                       COSMETIC/NONE | STUB/UNIMPLEMENTED
    effect             one line
    effect_evidence    path to the paired outputs in inventory/evidence/
    docs_path          page#anchor
    doc_state          MISSING | STUB | WRONG | OK | IN-PROGRESS
    notes

### D.2 Claim row (`inventory/claims.tsv`)

    id                 C-<nnn>
    location           file:line / page anchor
    claim              the statement
    kind               behaviour | syntax | flag | result | performance |
                       version | crypto | status | other
    evidence           command + output path, or reference
    state              TRUE | FALSE | STALE | MISLEADING | OVERPROMISE |
                       UNVERIFIABLE | IN-PROGRESS | OK
    gap                GAP-xxx

### D.3 Gap row (`inventory/gaps.tsv`)

    id                 GAP-<nnn>
    location           docs file:line / website file / compiler file
    problem            drift | no-effect | stub | missing-docs | wrong-effect |
                       crypto-error | overpromise | style | broken-link |
                       missing-example | structure
    description
    evidence           command + output / reference
    severity           critical (crypto error / false claim) | high |
                       medium | low
    disposition        fix-now | code-fix (needs approval) | label-in-progress |
                       remove (needs approval) | accept-limitation (needs user)
    wp                 WP-xx

### D.4 Work package

    WP-nn  <title>
    gaps: GAP-xxx ...
    surfaces: S-xxx ...
    files: ...
    change: <what the docs/site do differently>
    evidence: <baseline commands and output>
    tests: <which docs tests exercise it>
    author / reviewer:
    acceptance: <commands + counts>
    fallback / user decision:
