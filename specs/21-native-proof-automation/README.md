# Spec 21: Native Proof Automation and Reference-Tool Interop Frontend

> **Status:** Planned, 2026-12-29. Nothing in this folder has been executed yet.

Spec 21 makes ProofOven the single frontend for proof work: it exports models
to, invokes, maps the results of, and imports proofs/traces from the major
cryptographic proof tools (EasyCrypt, CryptoVerif, Squirrel, SSProve, ProVerif,
Tamarin, DeepSec, SAPIC+, optional Lean/Rocq/F*) while growing native
ProofOven proof kernels, tactics, and proof-producing automation for feasible
and reliable fragments. It also provides native proof-audit primitives—a
structured proof dossier/hop graph, exact concrete-security bound/tightness
checks, model-adequacy checks, a shared proof-hole -> attack-obligation bridge
with Spec 20, and independent symbolic-trace validation/replay. Native engines
earn trust through shadow/differential parity against the reference tools and
independent audits; external proof/symbolic tools stay optional exporters and
oracles, not required core dependencies.

## Files

- [`plan.md`](plan.md) -- full plan, architecture, tiers, oracles, phases,
  gates, exit criteria, risks.
- [`orchestrator_prompt.md`](orchestrator_prompt.md) -- implementation and
  verification prompt for the orchestrator agent (subagents explicitly
  allowed for full coverage).
- [`audit_prompt.md`](audit_prompt.md) -- independent soundness audit prompt.
- [`red_team_prompt.md`](red_team_prompt.md) -- adversarial red-team prompt.

## Gates

| Gate | Point |
|---|---|
| G-21-A | after Phase A exploration/baseline |
| G-21-B | after Phase B design/scope approval |
| G-21-C | after Phase C oracles/corpus built |
| G-21-D | after Phase D interop frontend/adapters |
| G-21-E | after Phase E native kernel/tactics |
| G-21-F | before/after native-only promotions and adversarial verification |
| G-21-G | final cleanup/validation audit |

At every gate the orchestrator commits, writes `reports/gate-21-<ID>.md`, and
stops for user approval.
