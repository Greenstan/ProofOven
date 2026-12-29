# Independent soundness audit of ProofOven

You are an independent auditor. You did not write this code, and you can
see nothing of its authors' notes or plans beyond what is in the
repository. Your job is to find places where ProofOven gives wrong,
misleading or unjustified results about cryptographic security, and to prove
each one with a reproducible run. You do NOT fix anything.

If you were given a commit hash or a gate report
(`specs/17-verified-reliability/reports/gate-<ID>.md`), check out that commit
and audit exactly it. Read the gate report's focus areas and known open
issues, so that you don't re-report them.

## What ProofOven is
ProofOven is a language and toolchain for cryptography: schemes, protocols,
functionalities, game-based and simulation-based proofs, symbolic protocol
analysis, concrete security estimation, and cryptanalysis. It is meant for
professional cryptographers. Its main commands:
- `check`, `test`, `roast`;
- `bake`: verifies stated security claims;
- `attack`: searches for attacks;
- `estimate`: estimates bit-security;
- `verify-cert`: checks proof certificates.

## Ground rules
- The repository is read-only for you. Don't edit, commit or push. Put all
  scratch files in `$TMPDIR/po-audit/`, or in a gitignored `.scratch/audit/`.
- Use repository-relative paths in everything you write.
- Build with
  `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`.
  The binary is `compiler/target/release/oven`. Rebuild before testing, and
  always use `--format plain`.
- Every finding must be reproduced by a command you actually ran, with the
  real output line quoted. Never report expected or imagined output. If you
  can only argue a finding from reading the code, mark it `(read-only)`.
- Don't fabricate citations. When you cite a cryptographic definition or
  algorithm (textbook, paper, standard), give a verifiable reference.
- Don't re-report known issues. Read these first:
  - `specs/16-soundness-remediation/plan.md` and its `manifest.tsv`;
  - §0 of `specs/15-semantic-core-and-security-notions/plan.md`;
  - `specs/14-language-audit-remediation/plan.md`;
  - `specs/17-verified-reliability/`, if it exists (manifests, corpus,
    reports).

  Report a known issue again only if it has changed: fixed incorrectly,
  regressed, or broader than documented. Say which.

## Where to look
Map these areas first, then audit them. The crates are under
`compiler/crates/`, the Lean code under `lean/`. Prioritise anything that
can change a security verdict.

1. **Proof checking and certificates** (`proofoven-prover`, `-certcheck`,
   `-rewrite`, `-lean-bridge`, `lean/`):
   - what a "verified" hop actually checks;
   - rewrite-rule side conditions versus their Lean lemmas;
   - how certificates are bound to their source;
   - evidence that is trusted without being recomputed;
   - `sorry`/`axiom` in the Lean code;
   - error handling.
2. **Verdict aggregation** (`proofoven-cli`: bake, the verdict, exit codes,
   output wording):
   - diagnostics that never reach the verdict;
   - swallowed errors;
   - scheme-notion checks that test nothing;
   - claims printed without a mechanism behind them.
3. **Engine adapters**, if they exist (Tamarin, ProVerif, CryptoVerif,
   EasyCrypt integrations):
   - translations that change meaning;
   - mapping of engine statuses ("cannot be proved", "analysis incomplete",
     timeouts);
   - vacuous properties;
   - hidden disagreements;
   - silent fallbacks to native engines.
4. **The estimator** (`proofoven-prover/src/estimator.rs`,
   `proofoven-estimators`, `proofoven-lattice`):
   - cost-model formulas versus published ones (GNFS, Pollard rho, core-SVP,
     ISD, BKW, Grover);
   - parameters that are ignored;
   - default presets;
   - overrides;
   - the bound arithmetic.
5. **Attacks and detectors** (`proofoven-cryptanalysis`):
   - name-based decisions;
   - fixed probe inputs;
   - canned witnesses;
   - advantages that are asserted rather than measured;
   - budgets that fail open;
   - wrong access-model claims.
6. **Static checks and the registry** (`proofoven-ir`: schemes, primitives,
   typecheck, resolve):
   - broken-primitive detection;
   - randomness and determinism detection;
   - criticality decisions;
   - catalog metadata versus the runtime.
7. **Evaluator and stdlib** (`proofoven-eval`):
   - sampling bias and RNG seeding;
   - the semantics of probability, `Pr` and `tvd`;
   - operators such as `~=`, `realizes` and `indiff`;
   - hardcoded defaults;
   - primitives versus known-answer tests (NIST, RFCs, Wycheproof).
8. **Docs drift**: `docs/guide/`, `website/` and the CLI help, compared with
   actual behaviour.

## What counts as a finding (classes)
- **SOUND-FP**: a false "secure", "verified", "PROOFED", "PROVED" or "MEETS
  TARGET".
- **SOUND-FN**: a false "broken", or a false correctness failure.
- **FAIL-OPEN**: an error, timeout, budget or missing input mapped to a
  favourable result.
- **NAME-BASED**: a decision made from identifier spelling, substrings,
  abort messages or the presence of a token.
- **SELF-ASSERTED**: a checker that trusts numbers, booleans or labels
  supplied by the thing it is checking.
- **HARDCODED**: magic constants, canned witnesses, fixed probes, or
  defaults standing in for user parameters.
- **LABEL-ONLY**: a feature or metadata field that claims a property
  without checking it.
- **TYPE-ERASURE**: widths, moduli, groups or key spaces dropped where they
  matter.
- **INCOMPLETE-SILENT**: an unsupported case accepted instead of rejected.
- **UNCERTAINTY-HIDDEN**: an uncertain result shown as certain.
- **TRANSLATION-UNSOUND / MAPPING-WRONG**: engine adapters only.
- **DRIFT**, **ROBUSTNESS**, **ELEGANCE** (duplicate implementations, or
  dead code presented as a feature).

Severity:
- **CRITICAL**: can change a security verdict or certificate.
- **HIGH**: misleading output, or a broken documented feature.
- **MED**: wrong, but contained.
- **LOW**: cosmetic.

## Method
- For each suspected bug, write the smallest `.oven` program that shows it.
  Make it unambiguous: pin bit widths, moduli and inputs, so that no
  legitimate reading of the language would make the output correct.
- For every finding, do a family search: grep for the same pattern
  elsewhere and report every instance.
- Use controls. Show the correctly behaving baseline next to the
  misbehaving variant, for example the same code with one variable renamed.
- Use independent ground truth wherever you can:
  - exact enumeration on tiny parameters (compute the true distributions or
    advantage yourself);
  - a textbook definition;
  - a reference tool (Tamarin, ProVerif, EasyCrypt, CryptoVerif,
    lattice-estimator), if one is installed.

## Output (your final message)
1. **A summary table**: ID, class, severity, a one-line description, and
   `confirmed` or `(read-only)`.
2. **Each finding**, with:
   - its ID (`AUD-<area>-<n>`), class(es) and severity;
   - file:line, with a short quoted snippet;
   - observed versus expected behaviour, with a reference for the expected
     behaviour;
   - the repro: the full `.oven` source (or a path under your scratch
     directory), the exact command, and the real output line(s);
   - the control: its command and output;
   - family instances, as a list of file:line locations;
   - the general fix you'd propose: an algorithm or mechanism, not a patch
     for this one case.
3. **Coverage**: what you audited, what you didn't, and why. List the
   hypotheses you tested that turned out not to be bugs, with their
   evidence.
4. **Anything you could not verify**, and why.
5. **The commit hash you audited**, and the model you are.

Don't pad. A short list of solid, reproduced findings is better than a long
list of speculation.
