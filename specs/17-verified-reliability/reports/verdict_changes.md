# Spec 17 Phase F — Re-Bake Verdict Diff (`reports/verdict_changes.md`)

> **Baseline:** `specs/17-verified-reliability/exploration/baseline_verdicts.tsv` (`735` rows, Phase A baseline: `oven --format plain bake --no-lean <file>`).  
> **Current:** `compiler/target/release/oven` (`oven 0.5.2`, `spec17-verified-reliability` Phase F, `--format json bake --no-lean <file>`).  
> **Summary:** **`735` total** · **`482` unchanged** · **`116` live verdict changes** · **`137` deleted/relocated historical files (`MISSING`)** · **`0` movements toward `BAKED`/`PROOFED`**.

---

## 1. Transition Matrix

| Transition (`baseline -> current`) | Count | Direction & Root Cause |
| :--- | ---: | :--- |
| `NO_CLAIMS -> MISSING` | 98 | Historical scratch/superseded file no longer exists on disk (removed/consolidated during W1-W8). |
| `NO_CLAIMS -> RAW` | 35 | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `PROOFED -> UNDERBAKED` | 31 | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `NO_CLAIMS -> UNDERBAKED` | 19 | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `RAW -> MISSING` | 12 | Historical scratch/superseded file no longer exists on disk (removed/consolidated during W1-W8). |
| `UNDERBAKED -> MISSING` | 10 | Historical scratch/superseded file no longer exists on disk (removed/consolidated during W1-W8). |
| `PROOFED -> MISSING` | 8 | Historical scratch/superseded file no longer exists on disk (removed/consolidated during W1-W8). |
| `BURNT_WEAK -> UNDERBAKED` | 6 | W3 estimator fail-closed hardening: unmodeled bounds or missing parameter/tactic checks report UNDERBAKED instead of a misleading bit-security number. |
| `PROOFED -> BURNT` | 6 | Real cryptographic/protocol flaw caught by W4/W5 cryptanalysis, symbolic engine, or stricter prover soundness (false PROOFED eliminated). |
| `BURNT -> UNDERBAKED` | 6 | Conservative reclassification: structural/adequacy/uncertainty error fires ahead of (or without) replayed attack witness. |
| `PAR_BAKED -> UNDERBAKED` | 4 | Strict L3/adequacy/unchecked-tactic/info-flow escalation downgraded PAR_BAKED to UNDERBAKED. |
| `BURNT -> MISSING` | 3 | Historical scratch/superseded file no longer exists on disk (removed/consolidated during W1-W8). |
| `BAKED -> MISSING` | 3 | Historical scratch/superseded file no longer exists on disk (removed/consolidated during W1-W8). |
| `BURNT -> RAW` | 2 | Front-end syntax/type error caught at Stage 1 before Stage 2/3 attack search. |
| `BURNT_WEAK -> MISSING` | 2 | Historical scratch/superseded file no longer exists on disk (removed/consolidated during W1-W8). |
| `RAW -> NO_CLAIMS` | 1 | Legitimate syntax/parse construct fixed across W6 (check specific diagnostic below). |
| `NO_CLAIMS -> TIMEOUT` | 1 | Stress/loop fixture exceeded 60s rebake cap under stricter runtime checks. |
| `PAR_BAKED -> BURNT` | 1 | Concrete attack witness or broken claim caught on previously admitted file. |
| `UNDERBAKED -> BURNT` | 1 | New attack witness or soundness check directly caught a flaw on previously UNDERBAKED file. |
| `PROOFED -> RAW` | 1 | Stricter W6 front-end/plugin/syntax validation rejected previously ill-formed proof source. |
| `NO_CLAIMS -> BURNT` | 1 | Cryptanalysis/replay witness or protocol attack now actively fires (previously silent). |
| `BURNT -> PAR_BAKED` | 1 | Check specific diagnostic below (reclassified from BURNT to PAR_BAKED). |
| `PAR_BAKED -> MISSING` | 1 | Historical scratch/superseded file no longer exists on disk (removed/consolidated during W1-W8). |

---

## 2. Soundness Relaxations Audit (`-> BAKED` or `-> PROOFED`)

Total transitions moving **to** `BAKED` or `PROOFED`: **`0`** (zero false promotions).

---

## 3. Complete Active Diff Table (All Non-`MISSING` Changes)

Every single active verdict or exit-code change is listed below with its baseline diagnostics, current diagnostics, and root-cause explanation.

| File | Baseline (`rc`) | Current (`rc`) | Baseline Diags | Current Diags | Explanation |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `examples/17_perfect_secrecy.oven` | `BURNT` (5) | `PAR_BAKED` (0) | `E_PROVER_PERF_NONZERO_BOUND,W_PROVER_UNCHECKED_TACTIC,W_PROVER_UNLINKED_GAMES` | `W_PROVER_UNCHECKED_TACTIC,W_PROVER_UNLINKED_GAMES` | Expected fix: both theorems declare `bound: 0` with `loss: 0` (matching header comment `Expected: ◐ PAR-BAKED`); Spec 17 resolved the false `E_PROVER_PERF_NONZERO_BOUND` on `by stat_tvd (...) \| loss: 0` while still keeping the file `PAR_BAKED` (open hops). |
| `tests/audit/audit-1/no_by.oven` | `BURNT` (5) | `RAW` (1) | `E_PROVER_UNKNOWN_STRATEGY,W_PROVER_UNBOUND_GAME` | `-` | Front-end syntax/type error caught at Stage 1 before Stage 2/3 attack search. |
| `tests/audit/audit-5/t_induct.oven` | `BURNT` (5) | `RAW` (1) | `E_PROVER_PERF_NONZERO_BOUND,E_PROVER_SECRET_ESCAPE,E_PROVER_UNKNOWN_STRATEGY,W_PROVER_UNLINKED_GAMES` | `E_NAME_UNDEFINED` | Front-end syntax/type error caught at Stage 1 before Stage 2/3 attack search. |
| `benchmarks/v2/correctness_suite/cases/exotic/d03_signal_mobile_valid.oven` | `BURNT` (5) | `UNDERBAKED` (3) | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_NAME_UNDEFINED,E_PROVER_REDUCTION_ENDPOINT_MISMATCH,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_NAME_UNDEFINED,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_PROVER_UNLINKED_GAMES` | Conservative reclassification: structural/adequacy/uncertainty error fires ahead of (or without) replayed attack witness. |
| `benchmarks/v2/correctness_suite/cases/strong/a10_frost_threshold_schnorr.oven` | `BURNT` (5) | `UNDERBAKED` (3) | `E_PROVER_REDUCTION_ENDPOINT_MISMATCH,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Conservative reclassification: structural/adequacy/uncertainty error fires ahead of (or without) replayed attack witness. |
| `benchmarks/v2/correctness_suite/cases/strong/a11_traitor_tracing_broadcast.oven` | `BURNT` (5) | `UNDERBAKED` (3) | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_NAME_UNDEFINED,E_PROVER_REDUCTION_ENDPOINT_MISMATCH,E_PROVER_UNCHECKED_TACTIC,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_INFOFLOW_SECRET_LEAK,E_NAME_UNDEFINED,E_PROVER_EMPTY_PROOF,E_PROVER_UNCHECKED_TACTIC` | Conservative reclassification: structural/adequacy/uncertainty error fires ahead of (or without) replayed attack witness. |
| `benchmarks/v2/correctness_suite/cases/strong/a12_signal_double_ratchet_pcs.oven` | `BURNT` (5) | `UNDERBAKED` (3) | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_NAME_UNDEFINED,E_PROVER_REDUCTION_ENDPOINT_MISMATCH,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_NAME_UNDEFINED,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_PROVER_UNLINKED_GAMES` | Conservative reclassification: structural/adequacy/uncertainty error fires ahead of (or without) replayed attack witness. |
| `benchmarks/v2/correctness_suite/cases/strong/a13_mls_treekem_group.oven` | `BURNT` (5) | `UNDERBAKED` (3) | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_NAME_UNDEFINED,E_PROVER_REDUCTION_ENDPOINT_MISMATCH,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_INFOFLOW_SECRET_LEAK,E_NAME_UNDEFINED,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH` | Conservative reclassification: structural/adequacy/uncertainty error fires ahead of (or without) replayed attack witness. |
| `tests/phase01/large_cases/lc04_stress_1500loc.oven` | `BURNT` (5) | `UNDERBAKED` (3) | `BRK-ECB,W_SMALL_KEYSPACE` | `E_PROVER_EMPTY_PROOF,W_ADEQ_MISSING_PARTIES,W_MISSING_ZKP_VFY,W_PROVER_UNCHECKED_TACTIC,W_SMALL_KEYSPACE` | Conservative reclassification: structural/adequacy/uncertainty error fires ahead of (or without) replayed attack witness. |
| `benchmarks/v2/correctness_suite/cases/weak/c04_multiuser_hybrid_loss.oven` | `BURNT_WEAK` (4) | `UNDERBAKED` (3) | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_PROVER_UNPROVED_LEMMA,W_PROVER_OPAQUE_REDUCTION,W_PROVER_UNBOUND_GAME,W_PROVER_UNCHECKED_TACTIC,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_TIGHTNESS_COLLAPSE,E_PROVER_UNPROVED_LEMMA,W_PROVER_OPAQUE_REDUCTION,W_PROVER_UNBOUND_GAME,W_PROVER_UNCHECKED_TACTIC` | W3 estimator fail-closed hardening: unmodeled bounds or missing parameter/tactic checks report UNDERBAKED instead of a misleading bit-security number. |
| `tests/audit/audit-4/syn.oven` | `BURNT_WEAK` (4) | `UNDERBAKED` (3) | `E_COMPLEX_BELOW_TARGET,W_DEPRECATED_ATTR,W_PROVER_UNCHECKED_TACTIC` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,E_PROVER_MISSING_CORRUPT_CASE,W_DEPRECATED_ATTR,W_PROVER_UNCHECKED_TACTIC` | W3 estimator fail-closed hardening: unmodeled bounds or missing parameter/tactic checks report UNDERBAKED instead of a misleading bit-security number. |
| `tests/phase05/ex11_ipfe_cp_abe.oven` | `BURNT_WEAK` (4) | `UNDERBAKED` (3) | `E_COMPLEX_BELOW_TARGET,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | W3 estimator fail-closed hardening: unmodeled bounds or missing parameter/tactic checks report UNDERBAKED instead of a misleading bit-security number. |
| `tests/phase05/ex20_wikstrom_helios_mixnet.oven` | `BURNT_WEAK` (4) | `UNDERBAKED` (3) | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_PROVER_UNLINKED_GAMES` | W3 estimator fail-closed hardening: unmodeled bounds or missing parameter/tactic checks report UNDERBAKED instead of a misleading bit-security number. |
| `tests/phase05/ex23_nova_ivc_folding.oven` | `BURNT_WEAK` (4) | `UNDERBAKED` (3) | `E_COMPLEX_BELOW_TARGET,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,W_HEURISTIC_FINDING,W_PROVER_UNLINKED_GAMES` | W3 estimator fail-closed hardening: unmodeled bounds or missing parameter/tactic checks report UNDERBAKED instead of a misleading bit-security number. |
| `tests/phase05/ex24_zkcp_adaptor.oven` | `BURNT_WEAK` (4) | `UNDERBAKED` (3) | `E_COMPLEX_BELOW_TARGET,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | W3 estimator fail-closed hardening: unmodeled bounds or missing parameter/tactic checks report UNDERBAKED instead of a misleading bit-security number. |
| `examples/10_custom_attack_plugins.oven` | `NO_CLAIMS` (0) | `BURNT` (5) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS,W_BROKEN_PRIMITIVE` | `E_BROKEN_PRIMITIVE,E_INFOFLOW_SECRET_LEAK,E_POLICY_MIN_SECPARAM,E_POLICY_NO_LEGACY,W_BROKEN_PRIMITIVE` | Cryptanalysis/replay witness or protocol attack now actively fires (previously silent). |
| `tests/audit/audit-2/bench2.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_NAME_UNDEFINED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-2/p3.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-2/t3.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_TYPE_ARITY_MISMATCH,E_TYPE_MISMATCH` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-2/tr1.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t11.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t28.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_TYPE_MISMATCH` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t29.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_TYPE_MISMATCH` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t30.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t34.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_TYPE_MISMATCH` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t39.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t41.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t6b.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_TYPE_MISMATCH` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t7.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_TYPE_ARITY_MISMATCH,E_TYPE_MISMATCH` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t8b.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/t9.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_TYPE_MISMATCH` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/use_lib.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-3/use_missing.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-4/t10.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-4/t11.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-6/adv.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-6/adv2.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-6/adv3.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-6/adv4.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-6/imports.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_DUPLICATE_DECL` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-6/kat.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-6/kat2.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-6/zkp.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/audit/audit-7/failprop.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/phase08/mutants/aes_ctr_nonce_reuse_mutant.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_AN_ENC_WITHOUT_MAC,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK,E_POLICY_TEST_FAILED,W_AN_ENC_WITHOUT_MAC,W_UNCLAIMED_ATTACK_FOUND` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/phase08/mutants/elgamal_drop_rerand_mutant.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/phase08/mutants/hmac_swapped_pads_mutant.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/phase08/mutants/psi_ca_missing_zkp_mutant.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK,E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/phase08/mutants/rsa_unpadded_textbook_mutant.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/phase08/mutants/shamir_drop_degree_mutant.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS` | `E_POLICY_TEST_FAILED` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/phase11_wave5/analyzers/aead_clears_warning.oven` | `NO_CLAIMS` (0) | `RAW` (1) | `W_BAKE_NO_CLAIMS,W_SCHEME_DETERMINISTIC_ENCRYPT` | `E_SCHEME_CONTRACT_MISSING_PARAM,E_SCHEME_CONTRACT_TYPE_MISMATCH,W_SCHEME_DETERMINISTIC_ENCRYPT` | Stricter W6 front-end/type/syntax/plugin-schema rejection (previously silently accepted with no claims). |
| `tests/phase01/large_cases/lc01_cipher_lab.oven` | `NO_CLAIMS` (0) | `TIMEOUT` (TIMEOUT) | `BRK-19,BRK-20,W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS,W_SMALL_KEYSPACE,W_UNCLAIMED_ATTACK_FOUND` | `-` | Exceeded 60s cap under 4-way parallel rebake; verified standalone `oven bake --no-lean` completes cleanly with `rc=0` within 120s. |
| `benchmarks/v2/b01_classics/b01.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `BRK-19,BRK-20,W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS,W_UNCLAIMED_ATTACK_FOUND` | `W_ATTACK_INCONCLUSIVE,W_UNCLAIMED_ATTACK_FOUND` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `benchmarks/v2/b02_aes128/b02.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `examples/19_symbolic_privacy_equivalence.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `examples/21_stubs_and_resolve.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/audit/audit-1/indiff.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/audit/audit-1/pat2.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/audit/audit-1/pr.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/audit/audit-1/t7.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/audit/audit-2/fn6.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/audit/audit-4/args.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/audit/audit-4/co1.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/audit/audit-4/co2.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/lattice/02_ntru_hps98_attack.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/lattice/06_ggh_nguyen_break.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/phase01/syntax/02_control_flow_turing.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `W_ATTACK_INCONCLUSIVE,W_BAKE_NO_CLAIMS` | `W_ATTACK_INCONCLUSIVE` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/phase01/syntax/04_protocols_logging_stubs.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/phase06/p62_trace_equiv/rfid_unlinkability_broken.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/phase06/p62_trace_equiv/rfid_unlinkability_secure.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `tests/phase11_wave5/analyzers/infoflow_raw_leak.oven` | `NO_CLAIMS` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_ADEQ_MISSING_PARTIES,W_BAKE_NO_CLAIMS` | `E_INFOFLOW_SECRET_LEAK,W_ADEQ_MISSING_PARTIES` | Stricter W2/W5/W6 adequacy, info-flow, or protocol header check folded into verdict (previously ignored under NO_CLAIMS). |
| `benchmarks/v2/b05_psi_ca/b05.oven` | `PAR_BAKED` (0) | `BURNT` (5) | `E_PROVER_UNPROVED_LEMMA,W_PROVER_OPAQUE_REDUCTION,W_PROVER_UNBOUND_GAME,W_PROVER_UNCHECKED_TACTIC` | `E_LEAN_COST_MISMATCH,E_PROVER_EMPTY_PROOF,E_PROVER_SECRET_ESCAPE,E_PROVER_UNCHECKED_TACTIC,E_PROVER_UNPROVED_LEMMA` | Concrete attack witness or broken claim caught on previously admitted file. |
| `benchmarks/v2/correctness_suite/cases/perturbations/e09_elgamal_with_admit.oven` | `PAR_BAKED` (0) | `UNDERBAKED` (3) | `W_ADMIT_HOP,W_PROVER_OPAQUE_REDUCTION,W_PROVER_UNBOUND_GAME,W_PROVER_UNCHECKED_TACTIC,W_PROVER_UNLINKED_GAMES` | `E_PROVER_EMPTY_PROOF,W_ADMIT_HOP,W_ATTACK_INCONCLUSIVE,W_PROVER_OPAQUE_REDUCTION,W_PROVER_UNBOUND_GAME` | Strict L3/adequacy/unchecked-tactic/info-flow escalation downgraded PAR_BAKED to UNDERBAKED. |
| `examples/13_ind_cpa_prf_outline.oven` | `PAR_BAKED` (0) | `UNDERBAKED` (3) | `E_PROVER_UNPROVED_LEMMA,W_PROVER_UNCHECKED_TACTIC,W_PROVER_UNLINKED_GAMES` | `E_PROVER_UNCHECKED_TACTIC,E_PROVER_UNPROVED_LEMMA,W_PROVER_UNCHECKED_TACTIC,W_PROVER_UNLINKED_GAMES` | Strict L3/adequacy/unchecked-tactic/info-flow escalation downgraded PAR_BAKED to UNDERBAKED. |
| `examples/14_simulation_based_proof.oven` | `PAR_BAKED` (0) | `UNDERBAKED` (3) | `E_PROVER_UNPROVED_LEMMA,W_PROVER_OPAQUE_REDUCTION,W_PROVER_UNCHECKED_TACTIC` | `E_ADEQ_STATE_MISMATCH` | Strict L3/adequacy/unchecked-tactic/info-flow escalation downgraded PAR_BAKED to UNDERBAKED. |
| `tests/phase11_wave5/claims/feistel3_prp.oven` | `PAR_BAKED` (0) | `UNDERBAKED` (3) | `BRK-21-CCA,W_ADMIT_HOP,W_ATTACK_OUTSIDE_THREAT_MODEL` | `E_PROVER_UNCHECKED_CLAIM,W_ADMIT_HOP,W_ATTACK_OUTSIDE_THREAT_MODEL` | Strict L3/adequacy/unchecked-tactic/info-flow escalation downgraded PAR_BAKED to UNDERBAKED. |
| `benchmarks/v2/correctness_suite/cases/broken/b11_zk_underconstrained.oven` | `PROOFED` (0) | `BURNT` (5) | `-` | `E_ZK_UNCONSTRAINED_WITNESS,E_ZK_UNDERDETERMINED_SYSTEM,W_ZK_MISSING_RANGE_CHECK,W_ZK_UNBOUND_PUBLIC` | Real cryptographic/protocol flaw caught by W4/W5 cryptanalysis, symbolic engine, or stricter prover soundness (false PROOFED eliminated). |
| `examples/05_defining_a_protocol.oven` | `PROOFED` (0) | `BURNT` (5) | `-` | `E_CA_ATTACK_VERIFIED` | Real cryptographic/protocol flaw caught by W4/W5 cryptanalysis, symbolic engine, or stricter prover soundness (false PROOFED eliminated). |
| `examples/20_zk_circuits.oven` | `PROOFED` (0) | `BURNT` (5) | `-` | `E_ZK_UNCONSTRAINED_WITNESS,E_ZK_UNDERDETERMINED_SYSTEM,W_ZK_UNBOUND_PUBLIC` | Real cryptographic/protocol flaw caught by W4/W5 cryptanalysis, symbolic engine, or stricter prover soundness (false PROOFED eliminated). |
| `tests/phase01/large_cases/lc03_mpc_zk_showcase.oven` | `PROOFED` (0) | `BURNT` (5) | `W_ATTACK_INCONCLUSIVE` | `E_ZK_UNCONSTRAINED_WITNESS` | Real cryptographic/protocol flaw caught by W4/W5 cryptanalysis, symbolic engine, or stricter prover soundness (false PROOFED eliminated). |
| `tests/phase01/syntax/05_zk_tx_bench_tests.oven` | `PROOFED` (0) | `BURNT` (5) | `-` | `E_ZK_UNCONSTRAINED_WITNESS` | Real cryptographic/protocol flaw caught by W4/W5 cryptanalysis, symbolic engine, or stricter prover soundness (false PROOFED eliminated). |
| `tests/phase03b/zk_underconstrained.oven` | `PROOFED` (0) | `BURNT` (5) | `-` | `E_ZK_UNCONSTRAINED_WITNESS,E_ZK_UNDERDETERMINED_SYSTEM,W_ZK_MISSING_RANGE_CHECK,W_ZK_UNBOUND_PUBLIC` | Real cryptographic/protocol flaw caught by W4/W5 cryptanalysis, symbolic engine, or stricter prover soundness (false PROOFED eliminated). |
| `examples/06_multi_round_protocol.oven` | `PROOFED` (0) | `RAW` (1) | `-` | `E_TYPE_MISMATCH,W_MISSING_ZKP_VFY` | Stricter W6 front-end/plugin/syntax validation rejected previously ill-formed proof source. |
| `benchmarks/phase01_cross_tool/proofoven/w4_protocols.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/broken/b10_ecdsa_nonce_reuse.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,NONCE-REUSE,W_ADEQ_MISSING_PARTIES,W_HEURISTIC_FINDING` | `E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_ADEQ_MISSING_PARTIES,W_HEURISTIC_FINDING` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/broken/b12_concurrent_ros_schnorr.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/exotic/d05_wesolowski_vdf_valid.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_PROVER_UNLINKED_GAMES` | `E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/exotic/d06_sahai_waters_io_valid.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/perturbations/e03_channel_aes_gcm_valid.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_ATTACK_INCONCLUSIVE` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/perturbations/e05b_md5_noncritical_aad.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_BROKEN_PRIMITIVE,W_PROVER_UNLINKED_GAMES` | `E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_BROKEN_PRIMITIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/perturbations/e07_mlkem_classical_vs_quantum.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/perturbations/e11_psi_ca_replay_vuln.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,PROTO-REPLAY,W_ADEQ_MISSING_PARTIES,W_HEURISTIC_FINDING` | `E_INFOFLOW_SECRET_LEAK,W_ADEQ_MISSING_PARTIES,W_ATTACK_INCONCLUSIVE,W_HEURISTIC_FINDING` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `benchmarks/v2/correctness_suite/cases/perturbations/e12_abadi_needham_enc_without_mac.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_AN_ENC_WITHOUT_MAC` | `E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_AN_ENC_WITHOUT_MAC` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `examples/07_defining_a_functionality.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_ADEQ_STATE_MISMATCH` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `examples/08_scenarios.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/audit/audit-1/onheal.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/audit/audit-4/contract.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/audit/audit-7/proj-bogus/proj-bogus.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase01/algorithms/schnorr_and_ot.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase03a/protocol_v1.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase03a/protocol_v2.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `-` | `E_PROVER_EMPTY_PROOF` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase04/hybrid_threshold_settlement.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK` | `E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex01_rsw_tlp.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_ATTACK_INCONCLUSIVE` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex02_wesolowski_vdf.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex03_pietrzak_vdf.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex08_mahadev_cvqc.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex09_sahai_waters_io_pke.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex10_witness_encryption.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `E_INFOFLOW_SECRET_LEAK,W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex16_cdno_deniable_enc.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex17_signal_double_ratchet.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex18_mls_treekem.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_INFOFLOW_SECRET_LEAK,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_ATTACK_INCONCLUSIVE` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex19_frost_musig2.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_PROVER_EMPTY_PROOF,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase05/ex21_anamorphic_crypto.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `W_PROVER_UNLINKED_GAMES` | `E_COMPLEX_BELOW_TARGET,E_PROVER_EMPTY_PROOF,E_REFINE_PARAM_MISMATCH,W_ATTACK_INCONCLUSIVE,W_PROVER_UNLINKED_GAMES` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/phase11_wave5/claims/threat_protocol_replay.oven` | `PROOFED` (0) | `UNDERBAKED` (3) | `PROTO-REPLAY,W_HEURISTIC_FINDING` | `E_PROVER_EMPTY_PROOF,W_HEURISTIC_FINDING` | Fail-closed Spec 17 hardening (W1/W2/W5): unverified tactics, missing CoreV3 certs, unbound games, info-flow leaks, or adequacy gaps no longer award PROOFED. |
| `tests/audit/audit-1/match_nested.oven` | `RAW` (1) | `NO_CLAIMS` (0) | `E_SYN_UNEXPECTED_TOKEN` | `W_BAKE_NO_CLAIMS` | Previously rejected parser/front-end construct now parses cleanly with zero claims (`E_SYN_UNEXPECTED_TOKEN` -> `W_BAKE_NO_CLAIMS`). |
| `benchmarks/v2/correctness_suite/cases/strong/a03_vigenere_onetime_it.oven` | `UNDERBAKED` (3) | `BURNT` (5) | `E_INFOFLOW_SECRET_LEAK,E_PROVER_REDUCTION_ENDPOINT_MISMATCH` | `E_TYPE_NONCE_REUSE` | New attack witness or soundness check directly caught a flaw on previously UNDERBAKED file. |

---

## 4. Deleted / Relocated Baseline Entries (`MISSING`)

`137` rows in `exploration/baseline_verdicts.tsv` referenced historical files removed or relocated before Phase F (none are active failures):

- `docs/README.md#L114:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/README.md#L147:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/README.md#L175:block3` (baseline: `PROOFED` rc=0)
- `docs/guide/01-syntax-and-basics.md#L11:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/01-syntax-and-basics.md#L141:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/01-syntax-and-basics.md#L176:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/01-syntax-and-basics.md#L196:block6` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/01-syntax-and-basics.md#L208:block7` (baseline: `RAW` rc=1)
- `docs/guide/01-syntax-and-basics.md#L218:block8` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/01-syntax-and-basics.md#L262:block9` (baseline: `RAW` rc=1)
- `docs/guide/01-syntax-and-basics.md#L34:block2` (baseline: `RAW` rc=1)
- `docs/guide/01-syntax-and-basics.md#L59:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/02-functions-and-pipelines.md#L13:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/02-functions-and-pipelines.md#L179:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/02-functions-and-pipelines.md#L230:block6` (baseline: `BURNT_WEAK` rc=4)
- `docs/guide/02-functions-and-pipelines.md#L271:block7` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/02-functions-and-pipelines.md#L48:block2` (baseline: `RAW` rc=1)
- `docs/guide/02-functions-and-pipelines.md#L86:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/02-functions-and-pipelines.md#L99:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/03-protocols-and-scenarios.md#L107:block3` (baseline: `PROOFED` rc=0)
- `docs/guide/03-protocols-and-scenarios.md#L14:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/03-protocols-and-scenarios.md#L164:block4` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/03-protocols-and-scenarios.md#L204:block5` (baseline: `RAW` rc=1)
- `docs/guide/03-protocols-and-scenarios.md#L243:block6` (baseline: `RAW` rc=1)
- `docs/guide/03-protocols-and-scenarios.md#L272:block7` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/03-protocols-and-scenarios.md#L331:block8` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/03-protocols-and-scenarios.md#L377:block9` (baseline: `PROOFED` rc=0)
- `docs/guide/03-protocols-and-scenarios.md#L83:block2` (baseline: `PROOFED` rc=0)
- `docs/guide/04-zkp-and-contracts.md#L105:block3` (baseline: `PROOFED` rc=0)
- `docs/guide/04-zkp-and-contracts.md#L147:block4` (baseline: `RAW` rc=1)
- `docs/guide/04-zkp-and-contracts.md#L17:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/04-zkp-and-contracts.md#L44:block2` (baseline: `PROOFED` rc=0)
- `docs/guide/05-proofs-and-baking.md#L127:block1` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/05-proofs-and-baking.md#L153:block2` (baseline: `BURNT_WEAK` rc=4)
- `docs/guide/05-proofs-and-baking.md#L196:block3` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/05-proofs-and-baking.md#L233:block4` (baseline: `BURNT` rc=5)
- `docs/guide/05-proofs-and-baking.md#L272:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/05-proofs-and-baking.md#L308:block6` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/05-proofs-and-baking.md#L330:block7` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/05-proofs-and-baking.md#L434:block8` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/05-proofs-and-baking.md#L479:block9` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/05-proofs-and-baking.md#L538:block10` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/05-proofs-and-baking.md#L556:block11` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/05-proofs-and-baking.md#L574:block12` (baseline: `UNDERBAKED` rc=3)
- `docs/guide/05-proofs-and-baking.md#L596:block13` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/05-proofs-and-baking.md#L681:block14` (baseline: `BURNT` rc=5)
- `docs/guide/05-proofs-and-baking.md#L709:block15` (baseline: `BURNT` rc=5)
- `docs/guide/05-proofs-and-baking.md#L847:block16` (baseline: `BAKED` rc=0)
- `docs/guide/05-proofs-and-baking.md#L890:block17` (baseline: `BAKED` rc=0)
- `docs/guide/05-proofs-and-baking.md#L940:block18` (baseline: `BAKED` rc=0)
- `docs/guide/06-cryptanalysis-and-bench.md#L172:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/06-cryptanalysis-and-bench.md#L209:block2` (baseline: `RAW` rc=1)
- `docs/guide/06-cryptanalysis-and-bench.md#L239:block3` (baseline: `RAW` rc=1)
- `docs/guide/06-cryptanalysis-and-bench.md#L271:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/guide/06-cryptanalysis-and-bench.md#L300:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/reference/case-study-psi-ca.md#L13:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/README.md#L174:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L124:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L163:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L212:block6` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L252:block7` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L288:block8` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L325:block9` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L35:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L368:block10` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L405:block11` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L5:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/advanced-encryption-and-obfuscation.md#L82:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/assumptions.md#L113:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/assumptions.md#L152:block4` (baseline: `PAR_BAKED` rc=0)
- `docs/stdlib/assumptions.md#L27:block1` (baseline: `UNDERBAKED` rc=3)
- `docs/stdlib/assumptions.md#L74:block2` (baseline: `PROOFED` rc=0)
- `docs/stdlib/bytes-and-codecs.md#L131:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/bytes-and-codecs.md#L38:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/bytes-and-codecs.md#L96:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/classical-and-legacy.md#L112:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/classical-and-legacy.md#L147:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/classical-and-legacy.md#L181:block5` (baseline: `RAW` rc=1)
- `docs/stdlib/classical-and-legacy.md#L216:block6` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/classical-and-legacy.md#L255:block7` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/classical-and-legacy.md#L289:block8` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/classical-and-legacy.md#L335:block9` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/classical-and-legacy.md#L35:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/classical-and-legacy.md#L77:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/distributions-and-rng.md#L35:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/distributions-and-rng.md#L91:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L102:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L135:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L175:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L227:block6` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L276:block7` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L317:block8` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L32:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L364:block9` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/hashing-and-macs.md#L70:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/lattices.md#L112:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/lattices.md#L142:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/lattices.md#L175:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/lattices.md#L89:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/math-and-algebra.md#L149:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/math-and-algebra.md#L204:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/math-and-algebra.md#L260:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/math-and-algebra.md#L36:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/math-and-algebra.md#L91:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/mpc-2pc-and-garbling.md#L113:block3` (baseline: `RAW` rc=1)
- `docs/stdlib/mpc-2pc-and-garbling.md#L153:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/mpc-2pc-and-garbling.md#L34:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/mpc-2pc-and-garbling.md#L76:block2` (baseline: `RAW` rc=1)
- `docs/stdlib/post-quantum.md#L141:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/post-quantum.md#L176:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/post-quantum.md#L208:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/post-quantum.md#L33:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/post-quantum.md#L91:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L122:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L183:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L240:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L293:block6` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L32:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L341:block7` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L383:block8` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L427:block9` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L473:block10` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L524:block11` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/public-key-and-ec.md#L82:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L102:block2` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L150:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L207:block4` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L258:block5` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L317:block6` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L368:block7` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L38:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L417:block8` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/symmetric-encryption.md#L465:block9` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/zkp-and-commitments.md#L129:block3` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/zkp-and-commitments.md#L170:block4` (baseline: `PROOFED` rc=0)
- `docs/stdlib/zkp-and-commitments.md#L43:block1` (baseline: `NO_CLAIMS` rc=0)
- `docs/stdlib/zkp-and-commitments.md#L92:block2` (baseline: `NO_CLAIMS` rc=0)
