# ProofOven Language Audit Repro Fixtures (TOOL-24)

This directory archives the 320 red-team and regression `.oven` reproducer files captured during the ProofOven language audit (Spec 14 TOOL-24). These files intentionally trigger parser, typechecker, evaluator, protocol, prover, stdlib, and CLI edge cases, and are tracked separately from `tests/` in the corpus sweep harness (`scripts/corpus_sweep.py`, corpus section `audit_repros`).

## Subdirectory Index

| Subdirectory | `.oven` Files | Focus Area |
|---|---:|---|
| `audit-1/` | 81 | Lexer, parser, attributes, operators, quantum syntax, and grammar edge cases |
| `audit-2/` | 60 | Evaluator, bytecode VM, literals, bench constructs, and expression semantics |
| `audit-3/` | 53 | Declarations, modules, schemes, imports, structs/enums/sboxes, and static checks |
| `audit-4/` | 36 | Protocols, scenarios, functionalities, party isolation, and ZK contracts |
| `audit-5/` | 43 | Security prover, game hops, tactics, bounds, lemmas, and certificate soundness |
| `audit-6/` | 12 | Standard library primitives, KATs, advanced schemes, and stdlib imports |
| `audit-7/` | 24 | CLI commands, kitchen/project layout, properties, plugins, and tooling edge cases |
| `verify/` | 11 | Cross-check verification repros (`f^-1`, `Z_n`, `decreases`, unproved claims) |
| **Total** | **320** | |

## Usage

Run the corpus sweep harness against the committed baseline:

```bash
python3 scripts/corpus_sweep.py --check-baseline
```

To inspect only the archived audit fixtures:

```bash
python3 scripts/corpus_sweep.py --corpus audit_repros
```
