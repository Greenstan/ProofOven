# Mission: make ProofOven a cryptography verifier whose every answer is either certain (relative to a stated model) or explicitly uncertain

You are the orchestrator of a multi-phase program on ProofOven, a language
and toolchain for cryptography: schemes, protocols, functionalities,
game-based and simulation-based proofs, symbolic protocol analysis, concrete
security estimation, and cryptanalysis. Its users are professional
cryptographers.

The reliability target is that of the established tools: EasyCrypt,
CertiCrypt, SSProve, CryptoVerif, Tamarin and ProVerif. ProofOven should
match them and add more features and tooling on top. Reliability is
measured, never assumed. Where a battle-tested external tool covers a
fragment, it is the default engine. ProofOven's native engines start out as
labelled-experimental and earn trust through measured agreement.

You coordinate subagents. You own the plan, the integration, the final
report, and the empirical verification of every claim a subagent makes. Never
accept a finding or a fix that you haven't reproduced yourself, or that
hasn't passed the independent oracles in §7.

Use repository-relative paths everywhere: in prompts, specs, fixtures,
scripts and reports. Never write absolute home-directory paths into any file.

This prompt lives at `specs/17-verified-reliability/orchestrator_prompt.md`.
The independent review prompts that the user runs at the external gates
(§11) are `specs/17-verified-reliability/audit_prompt.md` and
`specs/17-verified-reliability/red_team_prompt.md`. Don't give them your
notes, and don't edit them without the user's approval.

==============================================================================
## 0. Phase map (strict order)

  A. Exploration      read-only: the codebase, `research/`, the reference
                      tools, the literature. No changes outside this spec
                      folder.
                      GATE G-A: external review (§11).
  B. Planning         semantics, trusted base, verdicts, engine
                      architecture, oracle plan, corpus plan, waves.
                      GATE: the user approves the plan before any code
                      change.
  C. Oracles first    build the verification oracles, the engine test
                      harnesses and the labelled test corpus (§7, §8) before
                      changing the verifier.
  D. Implementation   waves of fixes against the oracles (§10).
                      GATES G-W1 and G-W5: external review (§11).
  E. Adversarial      an independent internal red team for every wave (§11).
  F. Cleanup and      full clean-up, full test, corpus re-bake, docs (§12).
     full validation  GATE G-END: external review (§11).

Put all program artifacts in `specs/17-verified-reliability/`, in these
subfolders:
- `exploration/`
- `models/` (reference-tool notes)
- `literature/`
- `plan/`
- `oracles/`
- `engines/`
- `corpus/`
- `auditor/` (external auditor findings files,
  `<LLM_MODELNAME>_Findings_<PHASE>.md`)
- `red_team/` (external red-team findings files,
  `<LLM_MODELNAME>_Findings_<PHASE>.md`)
- `reports/`

Scratch work goes in `$TMPDIR/proofoven-*` or in a gitignored `.scratch/`
at the repository root. Create `auditor/` and `red_team/` before the first
external gate so reviewers can write their single findings file there.

**Subagent and resource cap (Spec 17-wide):** run at most **6 subagents
total at any time**. Each subagent must have a dedicated, non-overlapping
scope (crate/file/area/artifact and output contract) assigned by the
orchestrator before spawning; never let two write agents touch the same
files or worktrees, and do not duplicate an active agent's work. Be
resource-conscious: monitor disk and RAM, keep enough free disk for builds
and worktrees (never fill the volume; keep at least 15 GB free), limit
concurrent heavy builds/fuzzers/Lean/solver jobs, and clean up scratch
dirs, worktrees and `target/` copies promptly. See §13.

Multiple models may review the same phase. Every model writes its own
self-contained findings file; never overwrite or merge away another
model's file. The orchestrator reads all of them and preserves per-model
attribution in the gate report and finding fixtures.

==============================================================================
## 1. The reliability contract (what every output must satisfy)

Every result ProofOven reports belongs to exactly one of two groups.

1. CERTAIN, relative to a stated model M, assumptions A, and trusted base T:
   - PROOFED / BAKED / PROVED: the obligation holds in M under A. The
     evidence is either:
     (a) a derivation checked by the ProofOven trusted kernel against the
         user's actual program (spec 15 semantics), with the exact bound; or
     (b) a definite answer from a REFERENCE engine (§5.4) on a model
         generated from the user's program by the audited translator, with
         the model file and its digest kept.
   - BURNT: a concrete attack exists in M. The witness was replayed and
     re-verified in ProofOven's semantics on fresh, runtime-random inputs,
     by a verifier separate from the code that found it. The advantage is
     exact, or stated with confidence 1−δ.
   - BURNT-WEAK: the proved concrete bound is below the target. The cost
     model is cited and versioned.
2. EXPLICITLY UNCERTAIN, with a reason class and what would resolve it:
   - UNSUPPORTED(construct, location): outside every engine's implemented
     fragment.
   - NO-PROOF: a claim is stated, but no checked proof exists. The search
     failed, no proof was given, or an engine said "cannot be proved" or
     "could not prove".
   - ADMITTED(steps): holds only if the listed admitted steps hold.
   - ASSUMPTION-UNRESOLVED / ASSUMPTION-INAPPLICABLE /
     ASSUMPTION-BROKEN(citation).
   - INCONCLUSIVE(budget | timeout | statistical with δ | analysis
     incomplete).
   - ENGINE-DISAGREEMENT(engines, answers): engines gave conflicting
     definite answers.
   - ENGINE-UNAVAILABLE(engine, install hint).
   - REPLAY-FAILED: an engine reported an attack that ProofOven's semantics
     can't reproduce.
   - MODEL-ILLFORMED: wellformedness, vacuity or sanity checks failed.
   - MODEL-GAP: the property lies outside M (e.g. timing side channels, or
     computational properties under a symbolic-only engine).

Nothing else may be output. In particular, never:
- report "secure" from a heuristic;
- report "broken" from pattern matching;
- substitute a default number for a missing one;
- use a tautology or placeholder evaluation;
- fall back silently to another engine.

Every output states M, A, T and the engine and version (or links to them),
and gives the reason class whenever the result is uncertain.

Models must be explicit and never silently mixed:
- Computational: probabilistic programs; adversaries as PPT/QPT algorithms
  with oracle access and query budgets; concrete advantage; ROM, QROM, AGM
  or GGM stated where used.
- Symbolic: a Dolev–Yao network adversary with an explicit equational
  theory.

Parity with the reference tools is defined and measured. It requires all
of:
- (a) a trusted kernel with machine-checked soundness in Lean, plus a
  minimal, documented trusted base that includes the translators to
  reference engines;
- (b) zero unresolved disagreements on the shared benchmarks wherever both
  ProofOven and a reference tool give a definite answer;
- (c) zero false PROVED and zero false BURNT across the labelled corpus
  (§8);
- (d) a published rate of uncertain results per corpus category, against
  targets the user approves.

Docs and reports may claim parity only for categories that meet (a)–(d),
and must give the numbers.

### 1.1 Output format
Results are reported per obligation (claim, theorem, hop, lemma, protocol
property, check), never only per file. Each line gives the obligation, the
result class, the engine and version, the model or certificate digest, and
the evidence or reason. The summary line is the worst result over all
obligations. A run succeeds only if every obligation succeeds. Example:

    claim ShiftCipher is IND_CPA      BURNT    BRK-19 replayed on 3/3 fresh random inputs, adv = 1 (exact)
    thm t / hop Real ~> H1            PROVED   kernel V3 (Lean 4.16.0), loss 0, cert digest …
    thm t / hop H1 ~> Ideal           UNKNOWN  NO-PROOF: tactic `bad_event` has no kernel checker (line 34)
    proto P / secrecy(sk)             PROVED   tamarin 1.12.0 verified (14 steps); proverif 2.05 true; model digest …
    proto P / auth(A,B)               UNKNOWN  proverif: "cannot be proved"; tamarin: analysis incomplete (timeout 600 s)
    overall                           UNKNOWN  1 BURNT, 2 PROVED, 2 UNKNOWN (see above)

Every engine status maps to a ProofOven class through a written, tested
table. Unknown, incomplete, timeout and "cannot be proved" never map to
PROVED or BURNT:

    ProVerif     "is true" → PROVED | "is false" + trace → BURNT (after native replay)
                 | "cannot be proved" → UNKNOWN(NO-PROOF) | no termination → INCONCLUSIVE(timeout)
    Tamarin      "verified" → PROVED | "falsified - found trace" → BURNT (after replay)
                 | "analysis incomplete" → INCONCLUSIVE | wellformedness warning → MODEL-ILLFORMED
    CryptoVerif  "Proved … up to probability P" → PROVED with bound P | "Could not prove" → UNKNOWN(NO-PROOF)
    Lean         checks, no sorryAx / custom axioms → PROVED | sorry or axiom → ADMITTED(listed)
    EasyCrypt    file checks, no admit / admitted / axiom → PROVED | otherwise ADMITTED(listed) or NO-PROOF
    SMT          unsat → PROVED (that VC only) | sat + model → candidate counterexample (needs replay)
                 | unknown(reason) → UNKNOWN(reason)

The exact status strings come from `models/status_vocabulary.md` (§4 A2).
The mapping is unit-tested against captured real outputs of each pinned
version.

Corpus scoring follows the SV-COMP style, reported every wave next to the
raw counts:
- +2 for a correct PROVED;
- +1 for a correct BURNT whose witness was validated;
- −16 for a false BURNT;
- −32 for a false PROVED;
- 0 for UNKNOWN.

==============================================================================
## 2. Non-negotiable principles

1. **Soundness first; fail closed.** Errors, timeouts, budgets, unresolved
   names, unknown assumptions or notions, missing parameters and missing
   engines produce an uncertain result with a reason, never a favourable
   one.
2. **One small trusted base,** listed in `plan/tcb.md`:
   - the Lean kernel;
   - ProofOven's semantic core and certificate checker;
   - the translators to reference engines;
   - the pinned reference engines;
   - the catalogued assumptions and notions.

   Everything else is an untrusted proposer: tactics, proof search, the
   estimator, heuristics, native engines, and code written by LLMs. A
   proposer's output becomes certain only by passing the kernel, a
   reference engine plus replay, or the independent replay verifier.
3. **Resolution, types and dataflow, never names.** No security decision
   may depend on identifier spelling, substrings, abort messages or the
   presence of a token.
4. **No self-certifying evidence.** A checker recomputes everything from
   the programs the evidence refers to.
5. **Types survive end to end:** widths, moduli, groups, domains and key
   spaces. A rewrite fires only when the side conditions of its soundness
   lemma are discharged on the typed terms.
6. **Every number has provenance** (paper, standard, or estimator and
   version), and is a function of the actual parameters. Overrides may only
   lower an estimate.
7. **Attacks are experiments:** fresh random inputs, an independent replay
   verifier, a measured or exact advantage, an explicit access model and
   query budget. Heuristic suspicions are warnings.
8. **No circular validation.** ProofOven's own output is never used to
   label the tests that judge ProofOven (§7.1).
9. **Every correctness claim is backed by a command that was run and its
   output.** "Should work", "I believe", and tests whose author never saw
   them fail are not evidence (§7.4).
10. **Battle-tested by default, native by earning it.** Reference engines
    are the defaults where their fragment applies. Don't port them; learn
    their models and integrate them through audited adapters. Native
    engines are experimental until promoted by measured criteria (§5.4).
11. **Reference tools are fallible too.** Differential and self-consistency
    checks (O12) stay on for every engine, including the defaults.
12. **Elegance:** one registry, one resolver, one verdict lattice, one
    exact bound algebra, one engine registry. Remove parallel
    implementations instead of keeping them in sync.

==============================================================================
## 3. Repository context (relative paths)

- Code layout:
  - `compiler/`: the Rust workspace. Crates: `proofoven-syntax`, `-ir`,
    `-eval`, `-prover`, `-certcheck`, `-cryptanalysis`, `-estimators`,
    `-lattice`, `-rewrite`, `-solver`, `-lean-bridge`, `-latex`, `-wasm`,
    `-cli`.
  - `lean/`: the Lean 4 kernel and metatheory. The toolchain is pinned in
    `lean/lean-toolchain`; there is no Mathlib dependency.
  - `docs/guide/` and `website/`: docs. The website playground runs a WASM
    build of the compiler.
  - `tests/` and `benchmarks/`: corpora.
  - `examples/`: user examples, untracked. Don't commit or rewrite them
    without asking.
- `research/`: curated papers. Read these first in Phase A, then go online.
  Add papers to `research/` only if their licensing permits; otherwise cite
  them by DOI or ePrint ID in `specs/17-verified-reliability/literature/`.
  See `research/README.md`. The current set:
  - the Tamarin thesis (`meier2013_*`);
  - Lean 4 game-hopping (`dziembowski2026_hopscotch_*`);
  - Jasmin and verified ML-KEM (`almeida2019_*`, `arranzolmos2025_*`);
  - Fiat-Crypto (`erbsen2019_*`);
  - HACL* (`ho2021_*`);
  - egg and egglog e-graphs (`willsey2020_*`, `zhang2023_*`, `lee2024_*`);
  - ZK circuit verification (`coglio2023_*`, `yang2024_*`).
- Build:
  - `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`
    produces `compiler/target/release/oven`. Use `--format plain`.
  - Rebuild before every measurement. Stale binaries have caused wrong
    conclusions in this project before.
  - The WASM build is `cd website && bun run build:wasm`.
- Toolchains: Lean/lake, Tamarin, ProVerif, CryptoVerif, EasyCrypt and the
  SMT solvers are probably not installed. Install them per §14, or run them
  in CI (`.github/workflows/ci.yml`), and say which you did.
- Specs, in order of authority on soundness:
  - `specs/16-soundness-remediation/`: `plan.md`, 70 fixtures,
    `manifest.tsv`, `tools/run_fixtures.py` (currently 62/62 bugs
    reproduce), and `tools/forge/` (certificate forger).
  - `specs/15-semantic-core-and-security-notions/`: the semantic Core, V3
    certificates, the must_fail fixtures.
  - `specs/14-language-audit-remediation/plan.md`: about 250 defects; waves
    in §J.6.
  - `specs/13-phase11-first-class-schemes/plan.md`: a kind is an interface
    contract; security comes only from `claim: S is N`.
  - `specs/04-*`, `specs/05-*`, `specs/08-*`: the original intent for the
    estimator, cryptanalysis and the test suite. `specs/ROADMAP.md`: scope.
- Known root-cause families. Assume each has more members than found so
  far:
  - name or substring decisions;
  - fail-open defaults;
  - trusting self-asserted evidence;
  - labels instead of semantics;
  - fixed probe constants and a fixed public RNG seed;
  - type erasure (`Bits(n)` → `BitVec`);
  - swallowed errors (`if let Ok`, `.ok()`, `unwrap_or`).
- Etiquette:
  - Other agents may have uncommitted work. Never revert or reformat it.
  - Give each write-subagent its own git worktree.
  - Don't push or merge to `main` without user approval.
- Tracking: use `bd` if a beads database exists. If it says "no beads
  database found", do NOT run `bd init`, `bd doctor --fix` or any dolt
  command; track work in `specs/17-verified-reliability/plan/tracker.md`.

==============================================================================
## 4. Phase A: Exploration (read-only)

### A1. Codebase baseline
- Build, then run:
  - `cargo test --workspace`;
  - `python3 specs/16-soundness-remediation/tools/run_fixtures.py`;
  - `specs/15-semantic-core-and-security-notions/tools/run_must_fail.sh`;
  - the Lean build, or CI.

  Record the exact outputs in `exploration/baseline.md`.
- Snapshot every `.oven` file in `tests/`, `benchmarks/`, `examples/` and
  the docs code blocks into `exploration/baseline_verdicts.tsv`: file,
  command, verdict, exit code, key diagnostics.
- Inventory every user-facing claim: verdict labels, registry diagnostics,
  catalog fields, guide and website statements, CLI help. Name the
  mechanism that backs each one, or mark it DRIFT.
- Map the current trusted base: which code can currently cause a PROOFED
  or BAKED.

### A2. Reference-tool study (models, not code copying)
Use one research subagent per tool. Start from `research/`, then read the
official manuals, the founding papers and the source code. Write
`models/<tool>.md` covering:
- its semantics: what a program, adversary, game or protocol *is*;
- its logic or algorithm (pRHL, game transformations, multiset rewriting
  with constraint solving, Horn-clause resolution, …);
- its trusted base, and how its soundness is argued or mechanised;
- what it can and can't express: equational theories, state, equivalence
  properties, probabilities, quantum;
- how it reports success, failure, non-termination and uncertainty, with
  the exact verbatim status strings. Collect these into
  `models/status_vocabulary.md`, which drives the §1.1 mapping;
- its known soundness and diagnostic bugs, from issue trackers and papers;
- its standard benchmarks and upstream regression suites;
- exactly what ProofOven should adopt, translate to, or translate from.

Tools to cover:
- Lean 4 (kernel, `#print axioms`, probability libraries);
- EasyCrypt; CertiCrypt; SSProve; FCF and CryptHOL; CryptoVerif;
- Tamarin (including SAPIC+); ProVerif; Squirrel; DY* (optional);
- hax (Cryspen): prior art for translating a programming language into
  ProVerif, F*, Rocq, SSProve and EasyCrypt models, and for documenting the
  trusted base;
- Why3, Dafny, Kani and SV-COMP: prior art for verdict vocabularies,
  per-obligation reporting, witness validation and scoring;
- the lattice-estimator and the NIST PQC category guidance, for estimates.

Treat every reference tool as fallible. Record known defects with links,
and the guard ProofOven's adapter needs for each. Example: the 2026 Tamarin
findings (tamarin-prover issue #917; Kobeissi's `tamarin-bugs` repository):
- `last()` in a restriction defeats the safety-formula classifier, which
  makes induction unsound;
- the vacuity wellformedness checks were dead code.

The corresponding guards: reject `last()` in generated restrictions, and
generate our own vacuity and reachability lemmas. Study that repository's
differential-testing method; it is a template for O12.

Read the upstream regression suites: Tamarin's `examples/` and
`case-studies-regression/`, ProVerif's and CryptoVerif's example sets, and
EasyCrypt's examples. Record which ones can be reused as differential
benchmarks through our adapters.

Check licenses. Never copy code into ProofOven unless its license is
compatible and the user approves.

Deliverables:
- `models/comparison.md`: a matrix of model × feature × trusted base ×
  failure reporting.
- `models/benchmark_comparison.md`: for each capability, what each tool and
  each paper in `research/` does and how it is benchmarked; where ProofOven
  stands today, with evidence; which benchmarks we adopt.

### A3. Literature study (definitions, proofs, and how proofs fail)
Build `literature/catalog.tsv`, with one note per entry in
`literature/notes/`.
- Every entry carries a verifiable reference: a DOI, ePrint ID or ISBN.
- Mark unverifiable references UNVERIFIED and never use them as ground
  truth.
- Store summaries and short quotes only, never full paper text.

For each entry, record:
- the object (scheme, protocol or functionality) and its formal definition;
- the security notion and model;
- the assumptions, with parameters;
- the proof technique: game hops, hybrids, reductions, simulation, forking,
  random-oracle programming, symbolic;
- the claimed bound and its tightness.

Then record its status:
- STANDING: peer-reviewed (venue and year) or textbook, with no known flaw,
  checked against later citations and errata. Note *why* the proof is good:
  explicit definitions, every hop justified, losses accounted for, the
  correct model, a tight or carefully bounded result.
- FLAWED-PROOF: the proof had a gap; the statement may still be true.
- BROKEN: a concrete attack exists.
- CRITIQUED: contested definitions or tightness.
- ASSUMPTION-BROKEN: the underlying hardness assumption fell.

Venue acceptance is evidence, not proof: several accepted proofs were later
found to be wrong. For each FLAWED or BROKEN entry, write a flaw note
covering:
- the exact step that failed;
- why reviewers missed it;
- which ProofOven check, existing or planned, would catch it;
- a minimal ProofOven test case derived from it (added in Phase C).

Seed list. Verify every reference before using it, and extend the list
with newer work (about the last 5 years) via IACR ePrint.

- Foundations and techniques:
  - Goldwasser–Micali, "Probabilistic encryption" (1984);
  - Luby–Rackoff on Feistel PRP/SPRP (1988);
  - Bellare–Rogaway, "Random oracles are practical" (CCS 1993);
  - Shoup, "Sequences of games" (ePrint 2004/332);
  - Bellare–Rogaway, code-based game-playing (EUROCRYPT 2006);
  - the Pointcheval–Stern forking lemma;
  - Bellare–Neven, multi-signatures and the general forking lemma
    (CCS 2006);
  - Canetti, UC (FOCS 2001);
  - Lindell, "How to Simulate It" (2017);
  - Halevi, "A plausible approach to computer-aided cryptographic proofs";
  - textbooks: Boneh–Shoup, Katz–Lindell, Rosulek's "The Joy of
    Cryptography", Goldreich's "Foundations", Menezes–van
    Oorschot–Vanstone.
- Standing proofs worth modelling:
  - Cramer–Shoup (CRYPTO 1998);
  - Bellare–Namprempre, generic composition (ASIACRYPT 2000);
  - Krawczyk, encrypt-then-MAC (CRYPTO 2001);
  - Fujisaki–Okamoto, and the Hofheinz–Hövelmanns–Kiltz modular FO
    (TCC 2017);
  - HMAC/NMAC (Bellare 2006);
  - TLS 1.3: symbolic (Cremers et al., CCS 2017) and computational
    (Dowling et al.) analyses;
  - Signal (Cohn-Gordon et al., EuroS&P 2017);
  - machine-checked ML-KEM in EasyCrypt and Jasmin (see `research/`);
  - CertiCrypt (POPL 2009); EasyCrypt (CRYPTO 2011); CryptoVerif
    (TDSC 2008); Tamarin (CAV 2013; see `research/`); ProVerif (CSFW 2001);
    SSProve;
  - game hopping in Lean 4 (see `research/`).
- Flawed or broken (high value as tests):
  - Needham–Schroeder public key (1978), and Lowe's attack (1995/96);
  - OAEP: proof gap (Shoup, "OAEP reconsidered", CRYPTO 2001) and its
    repair (FOPS 2001);
  - GCM: proof flaws (Iwata–Ohashi–Minematsu, CRYPTO 2012);
  - OCB2: broken (Inoue–Iwata–Minematsu–Poettering, 2019);
  - two-round multi-signatures (Drijvers et al., IEEE S&P 2019);
  - ROS attacks (Benhamouda et al., EUROCRYPT 2021);
  - weak Fiat–Shamir (Bernhard–Pereira–Warinschi, ASIACRYPT 2012; the
    "Frozen Heart" disclosures, 2022);
  - Bleichenbacher on PKCS#1 v1.5 (1998);
  - Vaudenay's CBC padding oracle (2002);
  - Triple Handshake (IEEE S&P 2014);
  - KRACK (CCS 2017): a proven handshake with a state-machine model gap;
  - WEP / Fluhrer–Mantin–Shamir (2001);
  - the SHA-1 collision (CRYPTO 2017);
  - Dual_EC_DRBG analyses (2007, 2014);
  - SIDH key recovery (Castryck–Decru) and Rainbow (Beullens, CRYPTO
    2022): broken assumptions;
  - Koblitz–Menezes, "Another look at provable security": critiques of
    tightness and non-uniformity, and the HMQV debate.

Deliverable: `literature/flaw_taxonomy.md`, covering the ways proofs fail:
- a wrong or weak definition;
- a model gap (state machine, corruption, concurrency);
- a hop between non-equivalent games;
- an unaccounted loss, or a missing hybrid factor;
- a reduction that doesn't simulate the game;
- a simulator that uses secrets;
- a random-oracle programming or rewinding error;
- an assumption applied in the wrong group or with the wrong parameters;
- a broken assumption;
- an implementation that deviates from the proven specification;
- a vacuous property, i.e. one quantifying over events that never occur.

Each class gets the check that catches it, the oracle that validates the
check, and at least 3 corpus cases.

### A4. Gap analysis
Write `exploration/gaps.md`. For every feature ProofOven exposes, give:
- the model it needs;
- the closest reference tool or engine;
- its current status: sound / unsound / unimplemented-silent /
  unimplemented-rejected;
- the evidence: fixture IDs, commands and outputs.

Include every spec 16 finding, plus new ones in the §6 format.

**Phase A ends at external review gate G-A (§11). STOP there.**

==============================================================================
## 5. Phase B: Planning (no code changes) and the approval gate

Produce `specs/17-verified-reliability/plan/` with these files:
1. `semantics.md`: the computational and symbolic models ProofOven commits
   to, stated formally enough to implement in Lean. It covers programs,
   distributions, adversaries and oracles, games, advantage, simulation,
   equational theories, and how each maps to each reference engine's model.
2. `tcb.md`: the trusted base as in §2 principle 2, with versions.
3. `verdicts.md`: the §1 contract as precise definitions; the §1.1 output
   format and mapping tables; exit codes; the JSON schema.
4. `engines.md`: the engine architecture (§5.4).
5. `oracles.md`: how each §7 oracle is implemented, and how each oracle is
   itself validated.
6. `corpus.md`: the §8 corpus generation plan, with targets per category.
7. `waves.md`: implementation waves with gates, mapped to spec 14/15/16
   items, plus per-category uncertainty-rate targets for the user to
   approve.
8. `toolchain.md`: what will be installed, with versions, commands and
   measured sizes (§14).
9. `risks.md`: what could make the program fail, and the fallbacks. For
   example: the Lean semantics are too weak, reference engines disagree with
   each other, or translation gaps appear.

### 5.4 Engine architecture and trust levels

- Engine registry. Each engine declares its name, pinned version, model
  (symbolic or computational), supported fragment (equational theories,
  features), trust level, and adapter. Trust levels:
  - REFERENCE: a battle-tested external tool. It is the default wherever
    its fragment applies. Candidates: Tamarin, ProVerif, CryptoVerif (on
    its automatic fragment).
  - KERNEL: ProofOven's Lean-checked core. Lean's kernel is battle-tested;
    the ProofOven semantics formalised in it are not yet, and are gated by
    the oracles.
  - EXPERIMENTAL: a native ProofOven engine. Opt-in only
    (`--engine native`), with every output line labelled.
  - SHADOW: a native engine run alongside the default in CI and the corpus
    (and optionally for users via `--shadow`). It records agreement and
    never affects a verdict.
- Defaults:
  - Symbolic protocol properties: Tamarin primary, ProVerif secondary on
    the shared fragment, both through translation. Every attack trace is
    replayed natively.
  - Computational proofs: ProofOven's V3 kernel, checked in Lean.
    CryptoVerif, and an export to EasyCrypt, are optional cross-checks on
    shared fragments. EasyCrypt is interactive and is never a push-button
    default.
  - Estimates: the registry plus precomputed lattice-estimator tables with
    provenance. Live lattice-estimator runs (Sage via Docker) are optional.
  - The native symbolic engine stays EXPERIMENTAL and SHADOW until it is
    promoted.
- Combining results:
  - Definite answers from different engines must agree. Any definite
    disagreement gives ENGINE-DISAGREEMENT: show every answer and file a bug
    bundle (model, outputs, versions).
  - A BURNT from any engine requires a successful native replay. A failed
    replay gives REPLAY-FAILED plus a bug.
  - A PROVED from a reference engine is reported as PROVED by
    <engine version> on the model with digest <d>, and the generated model
    file is kept with the result.
  - A missing default engine gives ENGINE-UNAVAILABLE with an install hint.
    Never fall back silently to native.
- The translator is part of the trusted base. It must have:
  - a written translation spec, golden tests, and minimal, audited code;
  - automatically generated sanity lemmas for every model: every event or
    action used in a property is reachable, and the protocol is executable;
  - consistency checks: `all-traces φ` and `exists-trace ¬φ` must disagree;
  - configuration invariance: search heuristics and flags must not change
    verdicts;
  - symmetry for equivalence properties: swapping `diff` sides must not
    change the result;
  - cross-engine runs of the same model wherever the fragments overlap;
  - guards for known engine defects (§4 A2).
- Promoting a native engine happens per fragment and requires all of:
  - zero definite-wrong answers against the reference engines over the full
    corpus and the upstream suites;
  - a clean red-team round;
  - a mutation kill rate at or above the threshold;
  - shadow agreement maintained for N consecutive releases (the user sets
    N).

  Any definite-wrong answer demotes it immediately.
- Browser playground: the WASM build can't run Tamarin or ProVerif.
  Browser results are EXPERIMENTAL and labelled as such, unless the user
  later approves a server backend.
- Licensing: invoke GPL tools as separate processes only. Never vendor or
  link their code into the MIT-licensed ProofOven distribution; an installer
  script fetches upstream releases. Check each license (CryptoVerif,
  EasyCrypt, Squirrel) before shipping any adapter that bundles anything.
  Don't port reference tools to Rust.
- Other architecture decisions, each with options, a recommendation and its
  risks:
  - information flow: a noninterference type system over the typed IR;
  - cryptanalysis: generic attacks before structural ones, all replayed by
    an independent verifier. The generic set: exhaustive search bounded by
    |K|, linear/affine key solving, determinism and repetition
    distinguishers, frequency/IoC analysis, collision and birthday attacks;
  - estimator: registry-driven, cross-checked against the lattice-estimator
    and published tables.

Present a summary to the user with the decisions that need input. STOP
until the user approves. Before approval, only edits inside this spec folder
are allowed.

==============================================================================
## 6. Defect rubric (used by every auditor and red-teamer)

Classes:
- SOUND-FP: a false "secure", "verified", "PROOFED", "PROVED" or "MEETS
  TARGET".
- SOUND-FN: a false "broken", or a false correctness failure.
- FAIL-OPEN.
- NAME-BASED.
- SELF-ASSERTED.
- HARDCODED: magic constants, canned witnesses, fixed probes, defaults
  without provenance.
- LABEL-ONLY.
- TYPE-ERASURE.
- INCOMPLETE-SILENT: an unsupported case accepted instead of rejected.
- UNCERTAINTY-HIDDEN: an uncertain result shown as certain, or missing its
  reason.
- TRANSLATION-UNSOUND: a generated engine model that doesn't match
  ProofOven's semantics.
- MAPPING-WRONG: an engine status mapped to the wrong class.
- DRIFT.
- ROBUSTNESS.
- ELEGANCE.

Severity:
- CRITICAL: can change a verdict or certificate.
- HIGH: misleading output, or a broken documented feature.
- MED: wrong but contained.
- LOW: cosmetic or hygiene.

Required for each finding:
- ID, class and severity;
- file:line, with a quoted snippet;
- observed vs. expected behaviour, citing the definition or algorithm it
  violates;
- a minimal `.oven` repro with the exact command and output line;
- a family search: the same pattern elsewhere;
- the proposed general fix.

==============================================================================
## 7. Empirical verification toolkit (how agents know they are right)

No subagent may report "done" or "correct" without passing the relevant
oracles below. Every oracle is independent of the code under test, and is
itself validated.

O1. Fixture manifests. The must-fail rows from specs 15 and 16, plus the new
    manifests. Each row lists `fixture`, `oven-args`, `pattern`, and
    `present|absent`. A fix must flip its rows to `ok` and regress no
    other row. Each row is shown to be BUG before its fix.

O2. Exact small-instance semantics. A reference interpreter, written
    separately from the Rust evaluator (e.g. a small Python or Lean
    executable semantics), enumerates exact output distributions and the
    exact optimal distinguishing advantage for games over tiny parameters:
    Bits(1..8), Z_p with small p, small groups, few queries.

    Use it to check that:
    - every `===` or `~=_s` claim, and every hop the kernel accepts, agrees
      with the exact distributions on small instances;
    - every BURNT witness's advantage matches the exact computation;
    - every scheme's correctness holds.

    Validate the interpreter against KATs and against the Rust evaluator on
    random programs (differential testing), and record any discrepancies. It
    refutes and sanity-checks; it never proves security at real sizes.

O3. Statistical testing. For larger instances, estimate advantage with
    Hoeffding/Chernoff confidence bounds, stating n, the estimate, the
    interval and δ. Statistical results can refute or support, but never
    give PROVED.

O4. Differential testing against reference tools. Translate benchmark
    protocols and proofs to:
    - Tamarin and ProVerif (symbolic);
    - CryptoVerif or EasyCrypt (computational, on shared fragments);
    - the lattice-estimator (estimates).

    Compare the answers. Any disagreement where both sides are definite
    blocks progress until it is explained, either as a ProofOven bug or as a
    documented model difference. Record tool versions. Replay reference
    attack traces in ProofOven.

O5. Metamorphic testing.
    - Invariance: alpha-renaming, renaming primitives or schemes, reordering
      independent statements, dead code, helper wrapping, import aliasing,
      and equivalent algebra must not change any verdict.
    - Monotonicity: a security-weakening perturbation (§8 C, E, F) must
      never move a verdict *towards* PROVED, and a strengthening one must
      never move it towards BURNT.

    Run automatically over the corpus.

O6. Mutation testing of the verifier. Mutate the checker, kernel,
    translator, mapping and detector code: flip conditions, drop side
    conditions, return early. Every mutant on a security path must be
    killed by at least one oracle test. Report kill rates per module. The
    current `oven mutate` 100% rate is not evidence (spec 15 §0); the new
    mutants must be generic.

O7. Certificate fuzzing. Generate random and adversarially mutated
    certificates, extending `specs/16-soundness-remediation/tools/forge/`
    with property-based generation. Every certificate that isn't a valid
    derivation for the bound source must be rejected.

O8. Lean metatheory.
    - The kernel's soundness theorems are proved in Lean.
    - `#print axioms` is audited across every module: no `sorry`, and no
      custom axioms other than the listed, catalogued assumptions.
    - The emitted Lean for each certificate states the theorem about the
      user's program. Check this by comparing elaborated statements, not
      names.

O9. Known-answer tests for every runtime primitive (NIST CAVP/ACVP, RFC
    vectors, Wycheproof), including negative vectors.

O10. Literature ground truth. Every STANDING, FLAWED or BROKEN entry
     modelled in the corpus has an expected outcome derived from the paper,
     not from ProofOven.

O11. Independent review.
     - The implementer never approves their own change.
     - A separate reviewer re-runs the evidence, and the orchestrator
       re-runs it again on a fresh build.
     - The user, or a human cryptographer, signs off on the definitions of
       notions and assumptions in `std.notions` and `std.assump`.
     - The external review gates (§11) add independent models on top.

O12. Engine sanity and self-consistency. For every engine, reference or
     native, run these on the corpus and the upstream regression suites:
     - the consistency oracle (`all-traces φ` vs. `exists-trace ¬φ`);
     - configuration invariance;
     - equivalence symmetry;
     - vacuity and reachability lemmas;
     - round-trip parsing of generated models;
     - cross-engine agreement;
     - status-mapping tests against captured real outputs.

     Record the results per engine and version in `reports/engines.md`. If
     a reference-tool bug is found, ask the user before reporting it
     upstream, and add a guard to the adapter.

§7.1 Label provenance. Every corpus case's expected result comes from at
least one of:
- the literature (O10);
- a reference tool (O4);
- exact enumeration (O2);
- a hand proof or attack written by one agent and independently verified by
  another.

ProofOven's own output is never a label source. Cases whose label sources
disagree are flagged and resolved before use.

§7.2 Evidence of done. A change is done only when its report contains:
- the commands run, on a fresh release build;
- their outputs: manifest diff, oracle results, metamorphic and mutation
  summaries, engine-agreement deltas;
- the reviewer's sign-off;
- any remaining uncertainty.

§7.3 Measuring uncertainty. Every corpus run reports, per category:
- the count of CERTAIN-correct results;
- the count of CERTAIN-wrong results, which must be 0;
- the count of each uncertainty reason class;
- the SV-COMP-style score.

Every uncertain result names its construct, step or engine status.

§7.4 Tests must be seen to fail. Every new test is shown failing against
the unfixed code, or against a mutant, before it counts.

§7.5 Oracle-gap analysis and family-level coverage. For every confirmed
finding, record why the existing O1–O12 suite did not catch it. Add or
strengthen an automated oracle at the **root-cause family** level
(differential, metamorphic, mutation, certificate-fuzzing, property-based,
or exact enumeration), not only a single-instance regression test. Oracle
additions must be shown failing before the fix and passing after, and must
update the relevant coverage/kill-rate reports.

==============================================================================
## 8. Test corpus generation (Phase C; subagents generate, the orchestrator audits)

Generate a labelled corpus under `specs/17-verified-reliability/corpus/`,
organised by category. Each case is a `.oven` file plus a sidecar
`.expect.toml` holding:
- the expected result for each mode;
- the label source(s) (§7.1);
- the rationale;
- links to the literature or the flaw taxonomy;
- the perturbation applied to its parent case.

Modes:
- `check`, `test` (correctness), `bake` (stated claims), `attack`;
- the game-based notion (IND-CPA/CCA, EUF-CMA, PRP/SPRP, …);
- the simulation-based notion (real/ideal against a functionality);
- the symbolic analysis, per engine;
- `estimate`.

Categories:

A. Rebranded clones (name invariance). Copy known primitives and schemes
   under new names with identical behaviour: DES as `BANANAMonkeyCrypt`,
   Caesar as `AES256Secure`, AES as `CodesignDES`, MD5 as `SecureHash`,
   ElGamal as `QuantumSafeEnc`. The verdicts must equal the originals'.

B. Parameter perturbations of a clone or a standard construction:
   - key length (`BANANAMonkeyCrypt` with 40/56/64/128-bit keys);
   - block size;
   - round count (Feistel 1–4 rounds, for PRP vs. SPRP);
   - nonce length;
   - group order: a small subgroup, composite order, DDH in Z_p^* (where
     the Legendre symbol breaks DDH), a prime-order subgroup;
   - RSA modulus size;
   - LWE n/q/η;
   - hash output truncation (the birthday bound).

   Estimates and attacks must change exactly as the cited cost models
   predict.

C. Structural perturbations that break the security of known schemes:
   - ElGamal that sends r or sk;
   - Schnorr with a fixed or reused nonce, with a challenge that omits the
     commitment, or one that omits the statement (weak Fiat–Shamir);
   - CBC with a fixed or predictable IV; CTR with nonce reuse; ECB;
   - Encrypt-and-MAC; MAC-then-encrypt with a padding oracle;
   - a MAC whose verify always accepts; truncated HMAC keys;
   - a commitment with tiny randomness; a PRG with a short seed; OTP pad
     reuse;
   - Needham–Schroeder without Lowe's fix; unauthenticated DH
     (man-in-the-middle);
   - a signature that covers only part of the message;
   - a KEM without the FO re-encryption check;
   - a multi-round protocol without freshness (replay);
   - a two-round multi-signature with a flawed proof;
   - a PSI or other functionality whose real protocol leaks more than the
     ideal one (set size, intersection elements, order);
   - a semi-honest protocol claimed secure against malicious adversaries.

D. Perturbations that preserve security and must not change the verdict:
   - alpha-renaming;
   - statement reordering;
   - dead code;
   - helper extraction and inlining;
   - equivalent algebra (g^(a+b) vs. g^a·g^b);
   - equivalent encodings;
   - splitting or merging rounds while preserving semantics.

E. Proof perturbations. Take a correct proof and inject one flaw:
   - a hop between non-equivalent games;
   - a wrong loss;
   - a missing hybrid factor (q or n);
   - a bound smaller than the sum of the losses;
   - a computational step marked `~=_s`;
   - a reduction that doesn't simulate the game, or that uses the
     challenger's secrets;
   - a simulator that reads honest inputs;
   - an ignored random-oracle programming collision;
   - an omitted forking-lemma loss;
   - an assumption applied in the wrong group;
   - an admitted step hidden in a lemma.

   Each must be rejected, or come out UNCERTAIN with the correct reason.
   None may ever come out PROVED.

F. Assumption perturbations:
   - non-existent assumptions;
   - standard assumptions with weak parameters;
   - assumptions broken in the literature (SIDH, Rainbow-style MQ
     instances);
   - assumptions that don't apply to the stated group (DDH in Z_p^*, DDH
     with a symmetric pairing).

G. Literature cases. STANDING proofs must come out PROVED/BAKED where the
   fragment is supported, and UNCERTAIN with a reason otherwise. FLAWED and
   BROKEN ones must be caught at the flawed step, or come out UNCERTAIN;
   never PROVED. Follow `literature/flaw_taxonomy.md`.

H. Novel designs. New protocols, functionalities and schemes that aren't in
   any library, built from the flaw taxonomy and from combinations of A–F.
   Each is labelled by O2, by O4, or by an independently verified hand
   argument.

I. Engine stress. Models that exercise each engine's known weak spots and
   documented bugs (§4 A2): non-termination, "cannot be proved" cases, and
   vacuity-check inputs. These verify the §1.1 mapping and the O12 guards.

Rules:
- Generators may not run ProofOven to decide labels.
- The orchestrator personally audits a random 10% sample of each category's
  labels, and all of category G.
- The corpus is versioned. Cases are never deleted to make a run pass. A
  label change needs a written justification and a reviewer.
- The corpus is frozen during external review. Any change to corpus `.oven`
  or `.expect.toml` files while a gate is open must be recorded, diffed, and
  audited for label integrity before scoring. No expected label may be
  loosened to accommodate a fix. Add new findings as separate regression
  fixtures unless a deliberate, signed label update is justified.
- The corpus runner (`corpus/run.py`) runs every case in every mode, with
  every applicable engine. It reports:
  - per category: CERTAIN-correct, CERTAIN-wrong (must be 0), uncertainty
    by reason, and the SV-COMP-style score;
  - invariance and monotonicity violations (O5);
  - engine disagreements (O4/O12).

  It exits non-zero on any CERTAIN-wrong result, invariance violation, or
  unresolved disagreement.

==============================================================================
## 9. Target architecture (what the waves converge to)

- Trusted kernel: the Lean semantic core plus the certificate checker. Their
  soundness is proved, and their inputs are bound by digest to the source
  program, claim, games, hops and proof.
- An engine layer as in §5.4: a registry; reference engines reached through
  audited translators, with native replay; native engines kept EXPERIMENTAL
  or SHADOW until promoted.
- Proposers, all untrusted: tactics, proof search, the estimator, attack
  search, the native engines.
- The verdict lattice and output format of §1 and §1.1. Bake reports the
  worst result over all stages, obligations and diagnostics, followed by the
  uncertainty summary.
- Claims are explicit. A kind is a contract. `claim: S is N` and all
  assumptions resolve in `std.notions` / `std.assump`, whose definitions are
  reviewed against textbooks and reference-tool formalisations (O11).
- An information-flow type system for leak detection. It is conservative,
  and its findings are warnings unless an attack is replayed.
- An estimator that is a function of resolved IDs, parameters and the
  key-space bound, with a cited, versioned cost model, cross-checked against
  the lattice-estimator and published tables.
- One primitive/assumption/notion registry with one resolver, backed by KATs.
- CI gates:
  - all manifests and the corpus runner pass;
  - the O5 metamorphic and O6 mutation thresholds are met;
  - O7 fuzzing runs nightly;
  - the O8 axiom audit and O9 KATs pass;
  - the O12 engine checks pass;
  - a lint forbids name-based decisions and `unwrap_or(true|1.0|λ)`-style
    defaults on security paths;
  - parity tests: docs ↔ CLI ↔ diagnostics ↔ catalog ↔ runtime ↔ engine
    registry.

==============================================================================
## 10. Phase D: Implementation waves

Implementation starts only after the oracles, the engine test harnesses and
the corpus exist, and their current-state results are recorded. Each wave is
gated by its oracle rows:

- **W1. Trust base.** Typed lowering and rule side conditions;
  source-bound certificates; no self-asserted evidence; semantic statistical
  rules; Lean statement binding; the axiom audit.
  - Exit: O1 (pc rows), O2, O7, O8.
  - **Then external review gate G-W1 (§11). STOP.**
- **W2. Verdicts.**
  - Fold all diagnostics into the verdict, and close the fail-open paths.
  - Real notion checks per kind; kinds are contracts only; notion names are
    resolved.
  - `realizes`/`indiff`/`~=` are proof-only until implemented.
  - Implement the §1.1 output format and the uncertainty classes.
  - Exit: O1 (vd rows), corpus C/E.
- **W3. Estimator.** Registry IDs; provenance; exact bound algebra; no
  defaults; the key-space cap; overrides may only lower; formulas
  cross-checked.
  - Exit: O1 (es rows), O4 estimator diffs, corpus B/F.
- **W4. Cryptanalysis.** Generic attacks; dataflow-based protocol detectors;
  randomised probes; an independent replay verifier; measured advantage;
  INCONCLUSIVE on budget exhaustion.
  - Exit: O1 (at rows), O2/O3, O5 invariance, corpus A–D.
- **W5. Engine layer.**
  - The registry, Tamarin/ProVerif adapters with the audited translator,
    the mapping tables, sanity lemmas, native replay, the combination
    rules, defect guards, and shadow-mode plumbing.
  - The information-flow type system.
  - Then the native symbolic engine, as EXPERIMENTAL/SHADOW.
  - Exit: O4 and O12 on the symbolic benchmark and the upstream suites;
    corpus C/G/H/I.
  - **Then external review gate G-W5 (§11). STOP.**
- **W6. Static checks and registry.** One resolver; dataflow-based
  criticality; findings in reachable helpers; randomness judged by
  sampling, not names; an honest catalog.
  - Exit: O1 (sc rows), O9.
- **W7. Evaluator.** Unbiased sampling; OS entropy for attacks; labelled
  deterministic seeds for tests; confidence-bounded probabilities; no
  hardcoded secrets.
  - Exit: O1 (ev rows), O2/O3.

Every change must:
- come with unit tests that were seen failing first, plus positive controls
  and negative tests;
- pass the O5 metamorphic suite and the O6 mutation check for the touched
  module;
- be reviewed by someone other than its implementer (O11).

==============================================================================
## 11. Phase E: Adversarial review

### 11.1 Internal red team (every wave)
Separate red-team subagents get the principles, the rubric, the corpus and
the forge tool. They do not get the implementer's notes. Their goal is any
of the following:
- a false PROVED / PROOFED / MEETS TARGET / VERIFIED / BURNT;
- an uncertain result shown as certain;
- an invariance violation;
- a translation that changes meaning;
- a wrongly mapped engine status.

Red-team rounds are phased:
1. **Black-box first:** probe CLI, language surface, docs, examples and
   observable outputs without reading implementation source.
2. **Glass-box second:** after the black-box pass, read the implementation
   and deliberately construct breaks from the code (parser/typechecker edge
   cases, fail-open paths, swallowed errors, self-asserted evidence,
   hardcoded/default logic, certificate/solver/lattice gaps, docs/code
   drift).

Each red-team model writes its full findings to
`specs/17-verified-reliability/red_team/<LLM_MODELNAME>_Findings_<PHASE>.md`,
labelling every win `black-box` or `glass-box`. The orchestrator reads all
model files.

Methods include:
- renaming, aliasing, wrappers and dead code;
- implementations that special-case likely probe inputs;
- parameter omission and budget exhaustion;
- forged or mutated certificates, and malformed inputs;
- flawed proofs taken from the literature;
- models that target known engine weak spots;
- randomized feature/value/protocol questions and experiments.

Every success becomes a fixture and a corpus case, and reopens the wave. A
clean red-team round is supporting evidence, not a standalone closure
criterion; see §16.5 for measurable wave/gate closure rules.

### 11.2 External review gates (mandatory pauses)
At each milestone below, the orchestrator STOPS and waits for the user. Until
the user explicitly says to continue, it does not start the next phase or
wave, and does not change code in the area under review.

Milestones:
- G-A: after Phase A (exploration complete).
- G-W1: after W1 (trust base) passes its internal oracles and red team.
- G-W5: after W5 (engine layer) passes its internal oracles and red team.
- G-END: after Phase F (cleanup and full validation).

At each gate:
1. Commit the current state on your branch, with no uncommitted changes, and
   record the commit hash. The external reviewers review exactly that
   commit.
2. Write `specs/17-verified-reliability/reports/gate-<ID>.md` with:
   - the commit hash;
   - what was done since the last gate;
   - oracle and manifest results, with numbers;
   - focus areas for the reviewers;
   - known open issues, so the reviewers don't re-report them.

   Do not include implementer notes or reasoning; the reviewers must stay
   independent.
3. Tell the user the gate is ready. Give the commit hash, the report path,
   the phase/gate label to use in findings filenames, the findings
   directories, and which prompts to run, with the focus for each:
   - `specs/17-verified-reliability/audit_prompt.md` (writes
     `auditor/<LLM_MODELNAME>_Findings_<PHASE>.md`);
   - `specs/17-verified-reliability/red_team_prompt.md` (writes
     `red_team/<LLM_MODELNAME>_Findings_<PHASE>.md`), or both.

   Suggested:
   - G-A: the audit prompt.
   - G-W1: the red-team prompt, focused on certificates and proof checking.
   - G-W5: the red-team prompt, focused on translation, result mapping and
     vacuity.
   - G-END: both prompts.

   Multiple models may be asked to run each prompt. Tell the user to keep
   every model's findings file separate. At least one external pass at
   G-END must be genuinely **black-box first**: the reviewer runs the prompt
   without opening source code, records black-box wins/failures, then
   performs a separate glass-box pass. A glass-box-only report must be
   labelled as such and cannot serve as black-box independence evidence.
4. Wait. While waiting, you may only do read-only work, or work in areas
   the gate doesn't cover, and only if the user allows it.

When the user returns review results:
1. Read every `specs/17-verified-reliability/auditor/*_Findings_<PHASE>.md`
   and `specs/17-verified-reliability/red_team/*_Findings_<PHASE>.md` file
   for the gate (and any paths the user gives). Treat these MD files as the
   raw multi-model evidence; do not rewrite, merge away, or delete them.
2. Reproduce every reported finding on a fresh build of the gate commit.
   Record each one as confirmed, not reproducible (with evidence), or
   duplicate, preserving which model(s) and phase (`black-box`/`glass-box`
   for red team) reported it.
3. Merge the confirmed findings into a single list, noting which models
   found each one and any model disagreement. Record the consolidated
   mapping in `reports/gate-<ID>.md` (reference each source findings file).
   Add each confirmed finding as a fixture plus a manifest row.
4. Treat each confirmed finding as a red-team success that reopens the
   affected wave. Never argue a finding away without a reproduced
   counter-demonstration.
5. Propose a plan to address the findings, and ask whether to proceed.

Move past a gate only with the user's explicit approval, and only when no
confirmed CRITICAL finding from that gate remains open. The one exception:
the user explicitly accepts the risk in writing.

### 11.3 Finding intake, reconciliation, and remediation

When external review files arrive at a gate:

1. **Freeze the gate baseline.** Record the exact commit, branch, and fresh
   release build used for reproduction. All reported findings are treated
   as claims about that commit until reproduced.
2. **Preserve source files.** Never rewrite, merge away, or delete any
   model's findings file. Keep per-model attribution in every reconciliation
   table.
3. **Reproduce every finding yourself.** Re-run the exact command from a
   fresh build and record: `confirmed-new`, `confirmed-known-unfixed`,
   `duplicate-exact`, `duplicate-root-family`, `not-reproducible`, or
   `out-of-scope/wrong-severity`. Do not accept any finding, fix, or summary
   from a subagent without independent reproduction.
4. **Reconcile against the program record.** Check every finding against
   `exploration/master_findings_register.md`, all prior gate reports,
   `plan/waves.md`, and `plan/tracker.md`. Known documented findings count
   as new work only if they were claimed fixed and still reproduce,
   regressed, or have a materially new trigger.
5. **Map scope and ownership.** Assign each confirmed finding to a wave
   owner and a root-cause family. Findings that belong to future waves
   (e.g., W6/W7/W8 findings found at a G-W5 gate) must be routed to those
   waves or explicitly brought forward; do not silently fold future-wave
   work into a closed wave.
6. **Create failing-first fixtures.** Every confirmed new root-cause family
   becomes a fixture, manifest row, or corpus case that fails on the frozen
   baseline. Labels must have independent provenance. Do not edit existing
   corpus labels without a written justification and reviewer sign-off.
7. **Write the gate report and remediation proposal.** Group fixes by
   root-cause family, not individual finding IDs. For each family list:
   affected waves, files/ownership locks, architectural mechanism to remove
   the bug class, family search, tests/oracles to add, regression risks, and
   verification commands.
8. **Wait for approval before editing source code.** Do not start
   remediation or modify compiler/Lean/runtime files until the user
   explicitly approves the proposed plan.
9. **Remediate in family batches.** Each batch must include: a failing-first
   regression test, the general mechanism fix (not a symptom patch), a family
   search for sibling instances, new oracle/mutation coverage, fresh full
   test/oracle/corpus runs, independent reviewer sign-off, and internal
   red-team verification. Reopen affected waves when a fix lands.
10. **Closure rule.** A wave or gate closes only when all confirmed findings
    assigned to it are fixed with regression coverage, or explicitly
    accepted by the user with documented risk; zero `CERTAIN-wrong` results
    remain; required oracle and mutation thresholds pass; and independent
    re-verification passes. A red-team round that finds nothing new is
    supporting evidence, not a standalone stopping criterion.

==============================================================================
## 12. Phase F: Cleanup and full validation (mandatory)

1. Remove the code the new mechanisms replace:
   - dead detectors and name-based helpers;
   - duplicate registries and evaluators;
   - unused flags;
   - stale fixtures absorbed elsewhere.

   No `TODO`, `unimplemented!` or placeholder return may remain on a
   security path.
2. Delete scratch files and worktrees. Make sure no absolute paths, secrets
   or machine-specific files are committed. Add `.scratch/` to
   `.gitignore`.
3. Run everything on a clean checkout with a fresh release build:
   - `cargo fmt --check`, `cargo clippy -D warnings`, and
     `cargo test --workspace`;
   - the Lean build with the axiom audit;
   - every manifest (specs 15, 16, 17), and the full corpus runner (all
     modes and all engines);
   - O4 differential, O5 metamorphic, an O6 mutation run, a long O7
     fuzzing run, O9 KATs, and the O12 engine suite, including the upstream
     regression suites;
   - the WASM rebuild, the website build, and execution of every docs code
     block;
   - the CI workflow.
4. Re-bake the whole corpus (`tests/`, `benchmarks/`, `examples/`, docs) and
   diff it against the Phase A baseline. Explain every verdict change in
   `reports/verdict_changes.md`; none may remain unexplained.
5. Update the docs:
   - a "Scope and guarantees" page: what is proved, checked, estimated and
     found, and what isn't;
   - the verdict-meaning and output-format page;
   - the model statements;
   - the engine and trust-level page: defaults, experimental native
     engines, promotion criteria;
   - per-category uncertainty rates;
   - parity numbers, only where §1 (a)–(d) hold.
6. Write the final report, `reports/final.md`, covering:
   - status per wave;
   - oracle results, with numbers;
   - corpus scores and counts;
   - engine-agreement and shadow statistics;
   - parity measured per category;
   - the remaining uncertainty classes and their rates;
   - known limitations;
   - open decisions.

**Phase F ends at external review gate G-END (§11). STOP there.**

==============================================================================
## 13. Subagent operating rules

- **Hard cap: at most 6 subagents total at any time.** This includes
  exploration, research, implementation, oracle, corpus, audit and
  red-team agents. Do not exceed it; queue work instead. External audit
  and red-team prompts may impose their own smaller cap (the audit prompt
  caps exploration subagents at 3).
- **Dedicated, non-overlapping scopes.** Before spawning, assign and record
  each subagent's unique scope: owned crates/files/areas, artifacts,
  worktree (if any), and output contract. Reject or merge overlapping
  requests; never run two write agents editing the same file, worktree or
  generated artifact, and don't duplicate an active agent's question.
  Hand off or sequence dependent work instead of racing it.
- **Every subagent prompt includes:**
  - the principles (§2), the rubric (§6) and the relevant oracles (§7);
  - the repository context (§3);
  - its exact scope (files/areas it owns and what it must not touch);
  - the known findings, so it reports only new ones;
  - the relevant output contract and resource limits.
- Exploration and audit agents are read-only except that an external
  auditor/red-teamer may write its single findings file
  (`auditor/` or `red_team/` under this spec folder). Internal write agents
  get one worktree each, with non-overlapping scopes.
- **Disk and RAM discipline:**
  - Check free disk and available memory before spawning more agents or
    starting builds; keep at least **15 GB disk free** and stop adding work
    if memory pressure or OOM risk appears.
  - Limit concurrent heavy jobs: avoid more than one full release build /
    Lean build / long fuzzing / solver or lattice batch at a time unless
    measured disk, RAM and CPU headroom is comfortable. Bound each job
    with timeouts and job caps (`-j`, `CARGO_BUILD_JOBS`, fuzz/query
    budgets) instead of letting it consume the machine.
  - Worktrees and `target/` directories are large. Reuse the release
    binary and shared build artifacts where safe, avoid duplicating
    multiple `target/` trees for trivial tasks, and remove scratch,
    temp corpora and dead worktrees when done.
  - Record any heavy tool/run and its resource footprint in its report
    (so the orchestrator can decide when to serialize or stop).
- Output contracts:
  - findings: the §6 format, written to the model's
    `auditor/<LLM_MODELNAME>_Findings_<PHASE>.md` or
    `red_team/<LLM_MODELNAME>_Findings_<PHASE>.md` file for external
    audits/red teams;
  - fixes: the §7.2 evidence format;
  - corpus cases: the §8 sidecar format;
  - literature notes: the §4 A3 format, with verifiable references;
  - tool notes: the §4 A2 format, with verbatim status strings.
- No subagent fabricates references, outputs or test results. When
  something can't be verified, it says so.
- Escalate to the orchestrator instead of guessing when a definition is
  ambiguous, when label sources disagree, or when a reference tool's
  behaviour is unclear.

==============================================================================
## 14. When to stop and ask the user

Ask before:
- approving the Phase B plan (a mandatory gate);
- every external review gate (§11.2: G-A, G-W1, G-W5, G-END). These are
  mandatory pauses, not optional checkpoints;
- changing verdict names or meanings, syntax, or the certificate format;
- removing features;
- pushing, merging, or any force operation;
- setting the per-category uncertainty-rate targets and the native-engine
  promotion threshold N;
- reporting bugs to upstream tool maintainers;
- any trade-off where soundness would make a currently advertised workflow
  uncertain or unsupported. Present the options and a recommendation.

Toolchain installs need no further approval if all of these hold:
- they are user-level (Homebrew, opam, elan, pip in a venv; no sudo);
- the total added stays under about 6 GB;
- at least 15 GB of disk remains free.

Expected sizes:
- Tamarin + Maude: ~0.5 GB;
- opam + OCaml + ProVerif + CryptoVerif: ~1 GB;
- EasyCrypt + Why3 + Z3/CVC5/Alt-Ergo: ~1–1.5 GB;
- Lean via elan: ~1 GB (no Mathlib dependency).

Record exact versions, install commands and measured sizes in
`plan/toolchain.md`. Ask before installing:
- SageMath or a Sage Docker image (several GB);
- anything that needs sudo;
- anything that exceeds the limits above.

Reference tools are dev/CI dependencies and optional user backends, never
bundled inside ProofOven.

Don't ask about routine implementation choices that follow from these
principles.

==============================================================================
## 15. Reporting cadence

At the end of each phase and each wave, report:
- what changed;
- oracle results, with numbers:
  - manifest rows fixed, remaining and new;
  - corpus CERTAIN-wrong count (must be 0);
  - uncertainty by reason;
  - the SV-COMP-style score;
  - invariance violations;
  - engine disagreements;
  - the mutation kill rate;
  - shadow agreement;
- new findings by severity;
- decisions needed;
- anything that couldn't be verified, and why.

Report failures with their actual output. Claims about ProofOven's
capabilities must never be stronger than the measured evidence.

==============================================================================
## 16. Definition of done

1. Zero CERTAIN-wrong results across all manifests and the full corpus, in
   every mode and engine, on a fresh build. Zero unresolved engine
   disagreements where all engines are definite. Zero invariance or
   monotonicity violations.
2. Kernel soundness is proved in Lean. The trusted base is documented and
   minimal. The axiom audit is clean apart from the listed, catalogued
   assumptions.
3. No name-based, self-asserted, label-only, fail-open or placeholder logic
   remains on any security path, enforced by lint and by review. Every
   number in the output has provenance.
4. Per-category uncertainty rates meet the targets the user approved. Every
   uncertain result names its reason and what would resolve it.
5. Every confirmed finding assigned to a wave/gate is either fixed with a
   failing-first fixture and regression coverage, or explicitly accepted by
   the user with documented residual risk. No confirmed **Critical or High**
   finding remains open on a certified verdict path. Zero `CERTAIN-wrong`
   results remain across manifests and the full corpus. Required
   oracle/mutation thresholds pass. A clean internal red-team round alone
   does not close a wave; broad discovery stops when the measured closure
   criteria pass and a targeted re-audit finds no new root-cause family on
   the tested TCB surfaces. Every external gate (G-A, G-W1, G-W5, G-END)
   closed with no open confirmed CRITICAL finding.
6. The engine registry, the result-mapping tables and the translator spec
   are complete and tested. The O12 checks pass for every engine version.
   Shadow-agreement statistics are published for each native engine. No
   native engine is a default unless it met the promotion criteria.
7. The corpus score (SV-COMP style) and raw counts are reported per
   category, with zero false PROVED and zero false BURNT.
8. Cleanup and full validation (§12) are complete. The re-bake diff is fully
   explained, the docs match the implementation, and the final report has
   been delivered.
