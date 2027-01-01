# ProofOven Spec 17 Oracles (`O1`–`O12`)

This directory contains the executable independent verification oracles (`O1`–`O9`, `O12`) plus provenance mappings for the two non-scripted governance/ground-truth oracles (`O10`, `O11`). See [`../plan/oracles.md`](../plan/oracles.md) for the full anti-circularity policy and self-validation contract.

| Oracle | Implementation / Location | Type | Purpose |
|---|---|---|---|
| **O1** | `run_o1.py` + `o1_*.tsv` + `fixtures/` | Script | Regression manifests for confirmed findings (`w1_w4`, `w5_w8`, `gw5`). |
| **O2** | `o2_small_semantics.py` | Script | Exact `fractions.Fraction` small-parameter semantics, `oven roast` differential checks, and brute-force entropy / TVD / ZK witness soundness checks (`--check-bounds`). |
| **O3** | `o3_statistical.py` | Script | Hoeffding / Clopper–Pearson statistical confidence intervals for empirical attacks and sampling bias. |
| **O4** | `o4_differential.py` + `estimator_tables/` | Script | Reference-tool and provenance-tagged estimator differential checks (NIST SP 800-57, FIPS 203/204, lattice/classical bounds). |
| **O5** | `o5_metamorphic.py` | Script | Metamorphic invariance (alpha-renaming, decoys) and security monotonicity checks. |
| **O6** | `o6_mutate_verifier.py` + `o6_verifier_mutants.json` | Script | Isolated worktree verifier self-mutation harness (supports per-mutant `oracle_cmd` and `--target-dir`). |
| **O7** | `o7_cert_fuzzer.py` | Script | Property-based adversarial certificate fuzzer across V1, V2, V3, V3Correct, LRAT, and `--source` bindings. |
| **O8** | `o8_lean_audit.py` | Script | Lean 4 build, environment axiom audit, and elaborated theorem-statement checks. |
| **O9** | `o9_kats.py` | Script | NIST CAVP/ACVP, RFC, and Wycheproof positive/negative cryptographic KAT suite. |
| **O10** | `../literature/catalog.tsv` + `../corpus/G_literature/` | Non-script (Ground Truth) | Peer-reviewed literature ground truth backing Categories `C`, `F`, and `G` `.expect.toml` labels. Not an executable Python script under `oracles/`; audited directly against `../literature/notes/*.md`. |
| **O11** | `../reports/` (wave & phase review records) | Non-script (Governance) | Independent diff-reviewer sign-off, internal red-team rounds, and user approval of `std.notions`/`std.assump`. Not an executable Python script under `oracles/`. |
| **O12** | `o12_engine_sanity.py` | Script | Tamarin, ProVerif, Z3, and native engine consistency, vacuity, symmetry, and status-parser sanity checks. |
