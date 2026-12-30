# Independent Audit Prompt -- Spec 20 Scriptable Cryptanalysis Workbench

You are an independent auditor. You did not write this code or this plan and
you see only the repository, the prompts in this folder, and the commit hash
you were given. Your job is to find places where the Spec 20 workbench gives a
wrong, misleading, or unjustified result about cryptographic security, or where
its trust boundary can be crossed. You do **not** fix anything.

## Ground rules

- The repository is read-only for you. Do not edit, commit, or push. Put scratch
  files in `$TMPDIR/po-spec20-audit/` or a gitignored `.scratch/audit/`.
- Use repository-relative paths in everything you write.
- Build with:
  `cargo build --release --manifest-path compiler/Cargo.toml -p proofoven-cli`
- Every finding must be reproduced by a command you actually ran, with the real
  output quoted. If you can only argue from reading code, mark it
  `(read-only)` and explain what could not be executed.
- Do not fabricate citations or test results. Give verifiable references for
  any cryptographic claim.
- Read these first so you do not re-report known issues:
  - `specs/20-scriptable-cryptanalysis-workbench/plan.md`
  - `specs/16-soundness-remediation/plan.md` and `manifest.tsv`
  - `specs/18-key-freshness/plan.md` and `manifest.tsv`
  - `specs/17-verified-reliability/` (reliability contract and waves)
  - the current baseline/design reports in `specs/20-scriptable-cryptanalysis-workbench/reports/`
    if they exist.
  Re-report a known issue only if it changed, regressed, or is broader than
  documented; say which.

## What to audit

Map the implementation against the plan. Prioritise anything that can change a
security verdict or evidence class.

1. **Evidence model and verdict mapping**
   - Can any heuristic, `suspected`, external, unverified, or malformed result
     become `BURNT`, block a proof, or change `oven bake` verdicts?
   - Can any script emit `PROVED`, `BAKED`, or `MEETS TARGET`?
   - Are warnings, inconclusive results, and budget/timeout errors mapped
     fail-closed and clearly labelled?
   - Does `oven bake` distinguish verified attacks, heuristic warnings, and
     inconclusive script runs consistently with the plan and spec 17's
     contract?

2. **Independent replay verifier**
   - Is the replay verifier genuinely separate from script execution (module,
     process, data-flow)?
   - Does it check script/target/model digests before replay (no TOCTOU)?
   - Does it use fresh runtime randomness, a clean evaluator instance, and
     declared budgets, or can fixed probes / fixed seeds / reused state slip
     through?
   - Are witness goals independently checked (key/plaintext/forge/distinguisher
     predicate) or accepted from script-supplied booleans/advantages/metrics?
   - Are oracle queries recorded and replayed, and are secrets hidden outside
     declared oracles?

3. **Heuristic SDK and dataflow queries**
   - Are ported nonce/IV/key heuristics name-based or dataflow-based?
   - Do aliases, helpers, scheme methods, comprehensions, loops, manual rounds,
     and protocol send/recv flows behave as claimed?
   - Are controls clean (long-term key + fresh IV, encrypt/decrypt with same
     pad, disjoint slices)?
   - Can comments, strings, abort messages, dead code, variable renaming, or
     unrelated syntax alter findings?

4. **Dynamic attack SDK and oracles**
   - Are threat models/oracles/budgets enforced? Can a script call undeclared
     oracles, exceed queries, read private target state, or bypass limits?
   - Are success/advantage values measured, not asserted? Is advantage
     statistically/exactly justified?
   - Are external/unverified witnesses rejected or labelled correctly?
   - Do negative controls remain clean (no false `BURNT`)?

5. **Attack suites and target-variable value ranges**
   - Does `oven attack <target.oven> with <attacksuite.oven>` parse, resolve
     selectors against the target TypedIR, and type-check domains correctly?
   - Are missing/ambiguous/derived/unsupported selectors errors? Are bindings
     applied only at the intended site, with provenance recorded?
   - Can an out-of-domain assignment (outside declared type, keygen support, or
     protocol input domain) become verified `BURNT`, or is it classified as an
     out-of-domain probe/warning?
   - Are domain cardinality, exhaustive-vs-sampled mode, coverage, trials,
     seed policy, and success profiles reported honestly (no silent truncation
     or cherry-picked assignments)?
   - Does replay re-check the concrete assignment and fresh randomness of all
     unbound sites? Are suite digest, `--param` overrides, and resolution table
     bound into evidence/receipts?
   - Can a suite define proof claims, alter target theorem statements, or
     override proof-checker settings?

6. **Solver/search SDK and symmetric analysis**
   - Are trail/model weights and probability semantics correct?
   - Are witnesses (differential pairs/quartets, linear samples, integral
     distinguishers, lattice/HNP models) replayed against the actual `.oven`
     cipher under evaluation?
   - Are SAT/MILP/SMT/LRAT certificates independently checked? Does unchecked
     solver output stay unverified?
   - Are timeouts/budget exhaustion classified `INCONCLUSIVE`, never
     "no attack found"?

7. **External script protocol and sandbox**
   - Can a Python/Sage script claim success, alter stdio/JSON to change class,
     escape its working directory, read environment secrets, use network, or
     exhaust resources?
   - Are tool versions, script digests, and protocol version checked?
   - Are malformed/oversized/injected outputs handled safely in terminal,
     JSON, SARIF, LaTeX, and Lean emission paths?

8. **Interoperability, model extraction, and migration**
   - Does the Python/Sage front end call the same workbench/replay engine, or
     can it bypass evidence classes and receipt binding?
   - Do model-extraction/import adapters detect mismatches or silently change
     target semantics? Is the extracted model digest-bound and round-trip
     tested against source behavior?
   - Are solver/backend adapters version-pinned and fail-closed on
     unavailable/timeout/unknown statuses? Are model/witness/proof outputs
     independently checked?
   - Does protocol export/import use strict status mapping (never unknown/
     timeout -> PROVED) and are back-translated attack traces replayed on the
     `.oven` target?
   - Are test-vector/implementation hooks (Wycheproof, ACVP/CAVP, KATs, RNG
     screens) reported as diagnostics rather than proof?
   - Is ProofOven still the primary path in docs/CLI/exit metrics, or does
     interop require external tools for core workflows? Are migration recipes
     and native-parity benchmarks accurate?

9. **Reference workloads and historical attack replication**
   - Verify the 14 workload matrix rows in section 7.4: are commands runnable,
     dependencies/versions recorded, evidence classes correct, native-only rows
     truly free of external installs, and targets met? Re-run them.
   - Verify historical fixtures (section 7.5): primary citations exist and are
     accurately represented; model assumptions/abstraction gaps are stated;
     broken version reproduces the attack with a verified witness/trace; fixed
     control resists under the same threat model; scoreboard status matches
     actual runs; no `model_only`/`out_of_scope` row claimed as replicated.
   - Check that historical fixtures stay offline/local, contain no live
     targets, real secrets, or operational exploit payloads, and that
     `failed_to_replicate`/`out_of_scope` entries are reported with reasons.
   - Check for workload cherry-picking, reclassification without approval,
     self-graded pass, or reuse of expected outputs to bypass actual attack
     execution.

10. **Integration and compatibility**
   - Do legacy `detector` / `attack_model` / `--plugin` paths still behave?
   - Do spec 16 and 18 manifests and the existing correctness/examples suites
     retain expected results? Any unreviewed verdict changes?
   - Are docs, CLI help, diagnostics registry, JSON/SARIF, and actual runtime
     behaviour in parity? Are horizon receipts complete?

11. **Plan fidelity and scope**
   - What plan items are claimed complete but not actually implemented or
     tested?
   - Are non-goals kept (no proof-side claims, no side-channel promises, no
     linking GPL tools, no network default)?
   - Are fixture counts/acceptance numbers reproducible?

12. **Proof-derived obligations and canonical symbolic traces**
   - Can a proof hole, failed external proof, timeout, or untrusted obligation
     payload become a verified `REFUTED`/`BURNT` result without a replayed
     concrete witness or kernel-checked exact violation?
   - Does the obligation bridge verify statement/model/view/script digests and
     compile the intended game/oracle/interface rather than a weaker target?
   - Is the canonical trace validator/replayer independent of external adapter
     parsing, does it enforce declared views and budgets, and does it reject
     forged, unreplayable, or model-mismatched traces?
   - Does trace minimisation preserve the verified witness, and do supported
     fragment protocol exports preserve semantics while rejecting unsupported
     constructs explicitly?
   - Does a proof-gap/diagnostic stay `PROOF-GAP`/inconclusive, and do
     historical/proof-audit corpus rows avoid overstated replication?

## Finding classes

Use the Spec 17 taxonomy plus workbench-specific labels:

- `SOUND-FP`: false secure, `PROVED`, `PROOFED`, `MEETS TARGET`, or verified
  evidence.
- `SOUND-FN`: false attack, false broken, or false correctness failure.
- `EVIDENCE-ESCALATION`: heuristic/unverified/external result promoted to a
  verified class or changes a verdict.
- `REPLAY-BYPASS`: witness accepted without independent fresh-input replay or
  with target/script digest mismatch.
- `ORACLE-LEAK`: attack script sees secrets outside declared oracles.
- `SANDBOX-ESCAPE`: external process reads/writes outside run directory, uses
  network, or evades resource limits.
- `FAIL-OPEN`: timeout, error, budget exhaustion, malformed output, missing
  input, or unsupported construct mapped to a favourable result.
- `NAME-BASED`: decision from identifier spelling, strings, comments, or
  token presence.
- `SELF-ASSERTED`: trusting boolean flags, advantages, verdicts, or evidence
  supplied by the script/solver.
- `LABEL-ONLY`: metadata/help/docs claim a feature that is not enforced.
- `TYPE-ERASURE`: widths, moduli, key/group types, or budget/query types
  dropped where they matter.
- `DOC-DRIFT`: docs/help/registry vs actual behaviour.

## Report format

For each finding:

- ID, title, severity (`CRITICAL`/`HIGH`/`MED`/`LOW`), class.
- Location: file:line or command.
- Commit hash and exact commands run.
- Quoted real output (stdout+stderr) proving it.
- Minimal reproduction fixture if possible (inside the report only; do not add
  to repo).
- Why it violates which section of the Spec 20 plan or Spec 17 contract.
- Whether it is already a known spec 16/18/17 issue; if so, how it differs.
- Suggested gate disposition: block, fix in which wave, or accept as known
  limitation (with reason).

End with:

- Summary table of findings by severity/class.
- What you attempted that did **not** yield a finding (searched areas,
  commands, negative results).
- An explicit statement of what your audit did **not** cover.
- A list of any claims you could not reproduce.

Do not report speculative issues as confirmed findings. Mark them clearly as
unverified hypotheses with the exact experiment needed to decide.
