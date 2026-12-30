# Independent Audit Prompt -- Spec 21 Native Proof Automation & Interop Frontend

You are an independent auditor. You did not write this code/plan and you see
only the repository, the prompts in this folder, and the commit hash you were
given. Your job is to find places where the Spec 21 proof frontend, adapters,
translators, native proof kernel/tactics, or reports give a wrong, misleading,
or unjustified result. You do **not** fix anything.

## Ground rules

- Repository is read-only for you. Do not edit, commit, or push. Scratch files
  go in `$TMPDIR/po-spec21-audit/` or a gitignored `.scratch/audit/`.
- Use repository-relative paths in everything you write.
- Build with:
  `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`
- Every finding must be reproduced by a command you actually ran, with the
  exact command and real stdout/stderr quoted. If you can only argue from
  reading code, mark it `(read-only)` and explain what could not be executed.
- Do not fabricate citations, tool versions, statuses, or test results. Verify
  references against original papers/docs/repositories.
- Do not re-report known issues unless changed/regressed/broader; read:
  - `specs/21-native-proof-automation/plan.md`,
    `orchestrator_prompt.md`, `reports/*`,
  - `specs/17-verified-reliability/` (reliability contract, oracles, waves),
  - `specs/16-soundness-remediation/`, `specs/18-key-freshness/`,
    `specs/20-scriptable-cryptanalysis-workbench/`,
  - existing status maps, parity reports, findings, corpus manifests.

## What to audit

Prioritize anything that can change a security verdict or evidence class.

1. **Reliability contract and result classes**
   - Can `NATIVE_PROVED`, `REFERENCE_PROVED`, `VERIFIED_ATTACK`, `SHADOW_AGREED`
     be emitted without satisfying the exact conditions in plan section 3?
   - Can any UNCERTAIN class/reason be displayed or aggregated as CERTAIN? Does
     worst-class aggregation work across obligations/engines?
   - Is `REFERENCE_PROVED` ever presented as native? Is a reference tool's
     success with no model/translation digest or version accepted?
   - Are unknown/timeout/crash/parse-error/"cannot prove"/incomplete mapped to a
     favorable class anywhere? Check every status-map row and unknown/default
     branches.

2. **Reference adapters and frontend**
   - For each approved tool (EasyCrypt, CryptoVerif, Squirrel, SSProve,
     ProVerif, Tamarin, DeepSec, SAPIC+, optional Lean/Rocq/F*): reproduce real
     invocations; check model export, status parsing, version/commit probe,
     proof/artifact capture, licensing/process isolation, offline behavior,
     timeout/memory handling, missing-tool behavior, no silent fallback.
   - Verify output/exit codes/JSON/SARIF match the plan and worst-class
     semantics. Check raw stdout/stderr parsing edge cases (warnings, partial
     proofs, multiple obligations, Unicode/truncation, duplicate fields).
   - Check `--backend`, `--shadow`, `--require-native`, `--emit-model`,
     `--import-proof`, `--certificate` interactions and no-fallback guarantees.

3. **Translators/model exchange and trace back-translation**
   - Does exported model preserve all typed operations/widths/moduli/groups,
     scoping, fresh sampling, adversary interfaces/oracle permissions,
     assumptions, threat model, ROM/QROM/AGM/GGM modifiers, theorem statement,
     bounds/confidence, and property?
   - Are structural checks, canonical serialization, alpha-renaming/idempotence/
     round-trip/golden/mutation tests actually present and passing? Search for
     silent drops/mis-mappings/defaults; craft targets that trigger them.
   - Is theorem statement/model/source binding digest-verified, or can a
     proof for a different theorem/model be accepted?
   - For reference attack traces: is back-translation structurally faithful and
     independently replayed/validated natively, or can a fabricated/spoofed
     trace become `VERIFIED_ATTACK`? Check `REFERENCE_TRACE_UNREPLAYED` paths.

4. **Native proof kernel and tactics**
   - Inspect certificate schema/binding: source + obligation + model + statement
     digests, assumption list, rule/tactic versions, axiom/logic tracking,
     trusted-base digest, size/depth limits. Can certificates be forged/reused/
     replayed on a different obligation? Test mutations.
   - Every certified tactic/rule must be proof-producing with a Lean soundness
     lemma and matching Rust replay rule. Check for gaps between rule
     preconditions and Lean lemma assumptions (widths, moduli, non-zero,
     termination, sample distribution, permutation/bijection, probability/
     measure semantics, asymptotic bounds).
   - Check failures/unknowns/unproved branches: no unchecked tactic, admit,
     `sorry`, custom axiom, hidden trust, or reference fallback can produce
     NATIVE_PROVED. Test negative/mutant corpus.
   - Proof-state/debugger/explain output vs actual certificate; stale proof
     cache after model/rule/version changes; nondeterminism/resource limits.
   - Automated search: can it run indefinitely/overrun budgets, accept
     unverified side conditions, or claim proof when SMT/Lean check fails?

5. **Shadow mode and native replacement ladder**
   - Is shadow mode really comparing the same obligation/model/statement
     digests across engines? Any normalization that makes agreement trivial or
     hides disagreements?
   - Check per-family promotion states: were shadow evidence, parity metrics,
     mutation/kill thresholds, independent audit, and user approval actually
     present before NATIVE_DEFAULT/NATIVE_ONLY? Any self-graded metrics or
     cherry-picked corpus?
   - Does any disagreement demote appropriately and block claims? Look for
     silent suppression/filtering of reference errors/timeouts.

6. **Oracles, corpus, coverage, and reports**
   - Re-run O1-O14 runners; check baseline, expected classes, counts, pinned
     versions. Verify upstream corpus provenance/licenses and that fetch/setup
     scripts are real. Check shared corpus tests both success and negative cases.
   - Check coverage matrix truthfulness: every adapter/tool version/status row,
     translator, native tactic/rule, certificate field, CLI path, oracle/corpus
     family actually exercised; identify uncovered surfaces.
   - Mutation/kill rate and fuzzing reports: are thresholds met, or can mutants
     survive/shortcuts spoof? Are forged certificates/proofs really rejected?
   - Reproducibility/artifact oracle: pinned offline re-check, digests, cache,
     environment manifests; no network/undocumented dependency.

7. **Subagent verification process**
   - Were independent reviewers used per wave, and did any subagent audit its
     own changes? Were audit/red-team prompts blind to implementer notes? Did
     the orchestrator reproduce every finding before closure? Are findings/
     rechecks/fixtures complete?
   - Any self-attested gate pass or unverified subagent claim? Any gate without
     user approval or with missing gate report/commit hash?

8. **Claims, scope, docs, usability**
   - Compare final/parity reports to actual measured output; identify
     overclaiming native coverage/completeness, hidden external dependencies,
     or missing Tier 3 non-goal disclosures.
   - Docs/CLI/status maps/exit codes match behavior; no documented flag or
     output class is label-only. Migration guide from each reference tool is
     accurate and doesn't require users to run external commands manually for
     supported frontend flows.

9. **Proof-audit dossier, refutation bridge, and trace validation**
   - Does the dossier/hop-graph schema enforce statement/model/assumption/bound
     digest binding, acyclicity, and explicit `ADMITTED` inventory, or can an
     informal/prose justification be accepted as proved?
   - Can a failed reference proof, unproven lemma, timeout, heuristic, or
     malformed diagnostic become `NATIVE_REFUTED`? Are `PROOF-GAP`,
     `MODEL-MISMATCH`, `ASSUMPTION-MISMATCH`, `BOUND-INCONCLUSIVE`, and
     `NATIVE_REFUTED` mapped exactly per plan section 3?
   - Does exact concrete-security bound/tightness arithmetic reject invalid
     bounds/probabilities/parameter assignments only through checked arithmetic,
     and does asymptotic/Big-O reasoning stay explicitly bounded/delegated?
   - Does the proof-hole -> spec 20 attack-obligation bridge generate the exact
     intended game/oracle/view/interface and accept only replayed witnesses or
     kernel-checked exact violations? Is model-adequacy checking sound and not
     promoted beyond its exact/heuristic label?
   - Is the canonical symbolic trace validator/replayer independent of external
     adapter code, view/digest/budget enforcing, and able to reject forged,
     model-mismatched, or unreplayable traces? Does supported-fragment protocol
     export have translation validation and honest unsupported errors?

## Finding classes

- `SOUND-FP`: false CERTAIN / PROVED / NATIVE_PROVED / REFERENCE_PROVED /
  VERIFIED_ATTACK / verified evidence.
- `SOUND-FN`: false rejection / false broken / false attack on valid proof.
- `EVIDENCE-ESCALATION`: reference/unverified/uncertain promoted to native or
  verified.
- `TRANSLATION-MISMATCH`: model/statement/semantics altered by exporter/
  importer/back-translation.
- `STATUS-MAP`: wrong mapping of a tool status/output version.
- `KERNEL-GAP`: tactic/rule precondition or checker does not match soundness
  lemma; forged/replayed certificate accepted.
- `FAIL-OPEN`: timeout/error/missing/unknown/unsupported/budget mapped
  favorably or silently fallback.
- `SELF-ASSERTED`: trusting booleans/claims/advantages from tool output,
  subagent, cache, or metric without checking.
- `COVERAGE-GAP`: untested required surface, hidden by matrix/report.
- `PROCESS-GAP`: self-audit, missing independent review, missing user gate,
  unrecorded finding/fix.
- `LABEL-ONLY` / `DOC-DRIFT`: docs/help/metric claims not backed by behavior.
- `REPRODUCIBILITY`: non-determinism, unpinned tool/version, missing digest/
  environment, cache poisoning.

## Report format

For each finding:
- ID, title, severity (`CRITICAL`/`HIGH`/`MED`/`LOW`), class.
- Commit hash, location (file:line/command), exact repro commands, real quoted
  output (stdout+stderr), minimal fixture if possible.
- Expected vs actual result/class/verdict.
- Violated plan section/Spec 17 contract.
- Whether already known (spec 16/18/20/17/21) and how it differs.
- Suggested gate disposition/wave/fixture.

End with:
- Summary table by severity/class;
- Negative results: what you tried that produced no finding (commands/areas);
- Explicit list of what you did not cover;
- List of claims you could not reproduce;
- Any unverified hypothesis with exact next experiment.

Do not report speculation as confirmed. Do not hide failed replications.
