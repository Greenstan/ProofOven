# Spec 17: Verified Reliability Program

> **Status:** Planned, 2026-12-29. Nothing in this folder has been executed yet.
> **Builds on:** spec 16 (`specs/16-soundness-remediation/`, 62 reproduced
> soundness bugs), spec 15 (semantic core, V3 certificates), spec 14 (language
> audit), spec 13 (first-class schemes).

The goal is that every ProofOven answer is either **certain**, relative to a
stated model, assumptions and trusted base, or **explicitly uncertain** with
a reason. Reliability is measured against EasyCrypt, CertiCrypt, SSProve,
CryptoVerif, Tamarin and ProVerif, never assumed. Battle-tested external
tools are the default engines where their fragment applies. ProofOven's
native engines start out experimental and earn trust through measured
agreement.

## Prompts

| File | Give it to | Purpose |
|---|---|---|
| [`orchestrator_prompt.md`](orchestrator_prompt.md) | The orchestrator model (planned: Gemini Neon High, with Gemini Carbon checkpoints) | Runs the whole program: exploration, planning, oracles, corpus, implementation waves, red team, cleanup. Stops at the approval gate and at every external review gate. Reads multi-model findings from `auditor/` and `red_team/`. |
| [`audit_prompt.md`](audit_prompt.md) | Independent models (e.g. Gemini Carbon, Claude, DeepSeek) | Applied-cryptographer audit of feature-set, correctness, soundness and clarity. Up to 3 exploration subagents, randomized question/testing exploration, full 14-crate coverage incl. syntax/solver/lattice/docs drift. Writes `auditor/<LLM_MODELNAME>_Findings_<PHASE>.md`. |
| [`red_team_prompt.md`](red_team_prompt.md) | Independent models (e.g. Gemini Carbon, Claude, DeepSeek) | Adversarial attempts to make ProofOven give a wrong or deceptive answer. Two phases: black-box first, then glass-box using implementation knowledge. Writes `red_team/<LLM_MODELNAME>_Findings_<PHASE>.md`. |

## Suggested model roles

- **Orchestrator: Gemini Neon High.** Use Gemini Carbon reviews at the
  high-stakes points: the Phase B plan (semantics, trusted base, engine
  architecture), the W1 and W5 designs (Lean kernel, certificate binding,
  translator), and the resolution of label and engine disagreements.
- **Subagents:**
  - Carbon for kernel, translator and red-team work;
  - Neon for most implementation and audits;
  - Helium for bulk and mechanical work;
  - Deep Research for finding papers (references are still verified).
- **External reviewers:** run the audit and red-team prompts on at least one
  model family other than the orchestrator's, e.g. Carbon, Claude and
  DeepSeek. Give them only the prompt and the repository; no orchestrator
  reports or implementer notes.

## External review gates

The orchestrator **stops** at each gate and waits for the user. It does not
start the next phase or wave until the user explicitly approves.

| Gate | When | Run |
|---|---|---|
| G-A | After Phase A (exploration) | Audit prompt, on all external models |
| G-W1 | After W1 (trust base) | Red-team prompt, focused on certificates and proof checking |
| G-W5 | After W5 (engine layer) | Red-team prompt, focused on translation, result mapping and vacuity |
| G-END | After Phase F (cleanup and full validation) | Both prompts, on all external models |

At each gate:
- The orchestrator commits, records the commit hash, and writes
  `reports/gate-<ID>.md`.
- You run the prompts against that commit and return the results.
- The orchestrator reproduces every finding, adds the confirmed ones as
  fixtures, reopens the affected wave, and asks before continuing.

## Folder layout (created by the program)

    exploration/   baseline runs, verdict snapshot, claims inventory, gap analysis
    models/        reference-tool notes, status vocabulary, comparison and benchmark matrices
    literature/    paper catalog, notes, flaw taxonomy
    plan/          semantics, tcb, verdicts, engines, oracles, corpus, waves, toolchain, risks, tracker
    oracles/       oracle implementations and their validation
    engines/       engine adapters' specs and test harnesses
    corpus/        labelled test corpus (.oven + .expect.toml) and run.py
    auditor/       external auditor findings: <LLM_MODELNAME>_Findings_<PHASE>.md
    red_team/      external red-team findings: <LLM_MODELNAME>_Findings_<PHASE>.md
    reports/       gate reports, engine reports, verdict changes, final report

Multiple models may run the audit or red-team prompts at the same gate; each
writes its own findings file and the orchestrator reads and reconciles all
of them into the gate report.

Orchestrator resource rules: **at most 6 subagents total at any time**,
each with a dedicated non-overlapping scope; monitor disk/RAM, keep at
least 15 GB free, serialize heavy builds/fuzzers/solvers as needed, and
clean up scratch/worktrees/target trees promptly.
