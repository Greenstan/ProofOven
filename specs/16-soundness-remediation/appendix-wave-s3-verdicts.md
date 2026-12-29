# Appendix — Spec 16 Wave S3 estimator / VD-06 / VD-09 corpus review (§J.5)

Generated 2026-12-29 for the Wave S3 worktree. Baseline is commit `7061e91`
(release binary built from the unmodified tree); new results are from the working
tree with the Wave S3 changes. Scope is every tracked `.oven` file under
`benchmarks/`, `tests/`, `compiler/crates/proofoven-eval/stdlib/`, and the root
`syn*.oven` files (592 files). Each file was run with:

```bash
oven bake --no-lean --format json <file>
```

`--no-lean` keeps verdicts independent of Lean availability; the estimator values and
D2/VD rules are still applied. The 65 Spec 16 acceptance fixtures were also swept
separately for review below.

## Summary

- **Bake verdict changes in the 592-file corpus:** 0 (none).
- **Estimator complexity changes in the corpus:** 78 theorem estimate(s) across 77 file(s).
- **Diagnostic-only changes (same verdict):** 30 file(s); mostly newly surfaced `E_NAME_UNDEFINED` / `E_REFINE_PARAM_MISMATCH` / `E_COMPLEX_*` evidence for symbols or parameters that were previously silently defaulted.
- **Spec 16 fixture verdict/estimate changes:** 17 fixture(s), all expected from ES-01..ES-10, VD-06 and D2.
- **`oven check` baseline changes:** 2 intentional VD-09 resolution fixes (`tests/corpus/baseline.json` updated accordingly).

## Estimator complexity changes (old → new)

All 592 corpus files retained their bake verdict; these are the reviewed estimator
changes behind unchanged verdicts (primarily exact-bound/statistical fixes, MLWE
`eta` re-estimation, honest missing-symbol failures, and D2 uncertified-L3 handling).

| File | Theorem | Old estimate | New estimate |
| :--- | :--- | :--- | :--- |
| `benchmarks/v2/b10_formal_symbolic/b10_protocols.oven` | `signal_dr_fs_pcs` | Computational / 128.0 b | Computational / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/exotic/d01_bb84_qkd_valid.oven` | `bb84_finite_key_security` | Computational / 128.0 b | Computational / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/exotic/d03_signal_mobile_valid.oven` | `signal_mobile_pcs_security` | Computational / 128.0 b | Computational / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/must_not_bake/f02_stat_requires_ddh.oven` | `stat_bypass_via_requires` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/must_not_bake/f03_check_bound_false.oven` | `false_check_bound` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/must_not_bake/f04_unproved_lemma.oven` | `cites_unproved_lemma` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/perturbations/e07_mlkem_classical_vs_quantum.oven` | `mlkem768_regime_test` | Computational / 164.0 b | Computational / 164.3 b |
| `benchmarks/v2/correctness_suite/cases/perturbations/e08_otp_classical_vs_quantum.oven` | `otp_unconditional_regime_test` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/strong/a01_otp_perfect_it.oven` | `otp_perfect_secrecy` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/strong/a02_shamir_3of5_it.oven` | `shamir_3of5_perfect_it` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/strong/a03_vigenere_onetime_it.oven` | `vigenere_onetime_perfect_secrecy` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/strong/a09_mlkem768_fo_qrom.oven` | `mlkem768_fo_ind_cca_qrom` | Computational / 164.0 b | Computational / 164.3 b |
| `benchmarks/v2/correctness_suite/cases/strong/a11_traitor_tracing_broadcast.oven` | `traitor_tracing_broadcast_security` | Computational / 128.0 b | Computational / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/strong/a12_signal_double_ratchet_pcs.oven` | `double_ratchet_fs_pcs` | Computational / 128.0 b | Computational / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/strong/a13_mls_treekem_group.oven` | `mls_treekem_cgka_security` | Computational / 128.0 b | Computational / 0.0 b |
| `benchmarks/v2/correctness_suite/cases/strong/a14_cgks_it_pir.oven` | `cgks_perfect_it_privacy` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `compiler/crates/proofoven-eval/stdlib/aes_modes.oven` | `aes_modes_ind_cpa_security` | Computational / 128.0 b | Computational / 0.0 b |
| `compiler/crates/proofoven-eval/stdlib/classical.oven` | `otp_perfect_secrecy` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `compiler/crates/proofoven-eval/stdlib/legacy_modes.oven` | `cbc_mac_fixed_length_prf` | Computational / 128.0 b | Computational / 0.0 b |
| `compiler/crates/proofoven-eval/stdlib/pq_tlp.oven` | `lattice_tlp_pq_security` | Computational / 164.0 b | Computational / 164.3 b |
| `compiler/crates/proofoven-eval/stdlib/rsa_padding.oven` | `rsa_oaep_pss_security` | Computational / 149.7 b | Computational / 0.0 b |
| `compiler/crates/proofoven-eval/stdlib/shamir.oven` | `shamir_perfect_privacy` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_admit_l2.oven` | `admitted` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_badevent.oven` | `totally_false_bound` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_bound_cheat3.oven` | `bound_cheat3` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_cb_max.oven` | `cb_max_skip` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_checks_skip.oven` | `check_bound_skip` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_egg_otp.oven` | `egg_otp_bogus` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_egg_rule.oven` | `egg_bogus_rw` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_egg_zero.oven` | `egg_zero_loss_bogus` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_empty.oven` | `empty_theorem` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_hcoeff.oven` | `hcoeff_garbage` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_indiff_fakesim.oven` | `indiff_fake` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_indiff_small.oven` | `indiff_small_loss` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_induct.oven` | `induct_test` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_is_it.oven` | `stat_bypass2` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_lean.oven` | `lean_test` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_lemma.oven` | `uses_fake_lemma` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_no_proof_nobound.oven` | `no_proof_nobound` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_patch.oven` | `patch_ignored` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_patch2.oven` | `patch_expr` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_perf_bypass.oven` | `perf_bypass` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/audit/audit-5/t_qrom.oven` | `qrom_hop` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_realizes_indiff.oven` | `indiff_cheat` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_realizes_indiff.oven` | `realizes_cheat` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_simm.oven` | `sim_cheat` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_stat_bypass.oven` | `stat_bypass` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_statequiv.oven` | `not_equivalent_at_all` | StatisticalIT / 128.0 b | StatisticalIT / 256.0 b |
| `tests/audit/audit-5/t_unknown_strats.oven` | `tree_forking_test` | Computational / 64.0 b | Computational / 0.0 b |
| `tests/audit/audit-5/t_unproved_decl.oven` | `trivially_self` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/phase05/basic_01_otp_shamir_it.oven` | `otp_shamir_it_security` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/phase05/basic_02_elgamal_schnorr_fs.oven` | `elgamal_schnorr_fs_security` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase05/basic_03_psi_ca_and_mlkem768.oven` | `mlkem768_transport_pq_security` | Computational / 164.0 b | Computational / 164.3 b |
| `tests/phase05/basic_04_traitor_tracing_and_broadcast.oven` | `traitor_tracing_broadcast_security` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase05/ex03_pietrzak_vdf.oven` | `pietrzak_vdf_halving_security` | Computational / 128.0 b | Computational / 132.0 b |
| `tests/phase05/ex04_bb84_qkd.oven` | `bb84_finite_key_security` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase05/ex05_e91_entanglement_qkd.oven` | `e91_device_independent_security` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase05/ex06_quantum_money.oven` | `quantum_money_unforgeability` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase05/ex07_quantum_copy_protection.oven` | `quantum_copy_protection_anti_piracy` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase05/ex08_mahadev_cvqc.oven` | `mahadev_cvqc_soundness` | Computational / 164.0 b | Computational / 164.3 b |
| `tests/phase05/ex12_path_oram.oven` | `path_oram_access_pattern_obliviousness` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase05/ex13_garbled_ram.oven` | `gram_oblivious_simulation` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase05/ex14_cgks_it_pir.oven` | `cgks_perfect_it_privacy` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/phase05/ex22_ppml_fhe_mpc_dp.oven` | `ppml_sim_cdp_composition` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase06/p65_paradigms/even_mansour_hcoeff.oven` | `even_mansour_hcoeff_l3` | StatisticalIT / 255.0 b | StatisticalIT / 0.0 b |
| `tests/phase06/p65_paradigms/kzg_eval_agm.oven` | `kzg_eval_binding_agm_l3` | Computational / 128.0 b | Computational / 0.0 b |
| `tests/phase06/p65_paradigms/md_unchopped_indiff_broken.oven` | `md_unchopped_indiff_broken` | StatisticalIT / 256.0 b | StatisticalIT / 0.0 b |
| `tests/phase06/p65_paradigms/sponge_keccak_indiff.oven` | `sponge_keccak_indiff_l3` | StatisticalIT / 256.0 b | StatisticalIT / 0.0 b |
| `tests/phase10_v2/ec01_otp_perfect_secrecy.oven` | `otp_perfect_secrecy` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/phase10_v2/ec05_fo_mlkem_ind_cca2.oven` | `fo_mlkem768_ind_cca2` | Computational / 136.0 b | Computational / 102.0 b |
| `tests/phase10_v2/ec07_cbc_mac_fixed_len_prf.oven` | `cbc_mac_fixed_len_prf` | Computational / 248.0 b | Computational / 0.0 b |
| `tests/phase10_v2/ec08_sponge_indifferentiability.oven` | `sponge_keccak_indiff` | StatisticalIT / 512.0 b | StatisticalIT / 0.0 b |
| `tests/phase10_v2/ec09_chop_md_indifferentiability.oven` | `chop_md_indiff` | StatisticalIT / 256.0 b | StatisticalIT / 0.0 b |
| `tests/phase10_v2/ec10_shamir_secret_sharing.oven` | `shamir_threshold_perfect_secrecy` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/phase10_v2/ec11_even_mansour_hcoeff.oven` | `even_mansour_prp_hcoeff` | StatisticalIT / 255.0 b | StatisticalIT / 0.0 b |
| `tests/phase11_slices234/otp_f_smt_sim_v3.oven` | `otp_realizes_f_smt` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |
| `tests/phase11_slices234/prf_mac_euf_cma_v3.oven` | `prf_mac_euf_cma` | Computational / 124.0 b | Computational / 124.0 b |
| `tests/phase11_slices234/shamir_2of3_sim_v3.oven` | `shamir_2of3_passive` | PerfectIT / ∞ (IT) | StatisticalIT / 0.0 b |

## Spec 16 fixture changes (old → new)

17 of the 65 Spec 16 fixtures changed under `bake --no-lean`; all are expected from ES-01..ES-10, VD-06 and D2.

| Fixture | Old verdict | New verdict | Old estimator | New estimator |
| :--- | :--- | :--- | :--- | :--- |
| `es01_tiny_bound_dropped.oven` | ParBaked | BurntWeak | t: StatisticalIT / 256.0 b | t: StatisticalIT / 100.0 b |
| `es02_override_grover_lwe.oven` | ParBaked | Underbaked | t: Computational / 2048.0 b | t: Computational / 0.0 b |
| `es02_override_grover_rsa.oven` | ParBaked | Underbaked | t: Computational / 4096.0 b | t: Computational / 0.0 b |
| `es03_mlwe_eta_ignored.oven` | ParBaked | ParBaked | t: Computational / 181.0 b | t: Computational / 448.8 b |
| `es04_property_name.oven` | ParBaked | Underbaked | t: Computational / 128.0 b | t: Computational / 0.0 b |
| `es04_std_assump_fake.oven` | ParBaked | Underbaked | t: Computational / 128.0 b | t: Computational / 0.0 b |
| `es05_fake_entanglement.oven` | ParBaked | ParBaked | t: Computational / 128.0 b | t: Computational / 0.0 b |
| `es06_ddh_default_p256.oven` | ParBaked | Underbaked | t: Computational / 128.0 b | t: Computational / 0.0 b |
| `es07_missing_qh.oven` | ParBaked | Underbaked | t: StatisticalIT / 128.0 b | t: StatisticalIT / 0.0 b |
| `es07_typo_factor.oven` | ParBaked | Underbaked | t: Computational / 181.0 b | t: Computational / 0.0 b |
| `es08_generic_default.oven` | Underbaked | Underbaked | t: Computational / 0.0 b | t: Computational / 0.0 b |
| `es08_nonsense_name_override.oven` | Underbaked | Underbaked | t: Computational / 0.0 b | t: Computational / 0.0 b |
| `es09_theorem_16bit_key.oven` | ParBaked | BurntWeak | weak_key_prp: Computational / 128.0 b | weak_key_prp: Computational / 16.0 b |
| `es10_admit_nobound_inf.oven` | ParBaked | BurntWeak | t: PerfectIT / ∞ (IT) | t: StatisticalIT / 0.0 b |
| `pc01_otp_onebit.oven` | Proofed | Proofed | weak_key_is_perfect: PerfectIT / ∞ (IT) | weak_key_is_perfect: StatisticalIT / 0.0 b |
| `pc01_otp_width_egg.oven` | Proofed | Proofed | one_bit_key_is_perfect: PerfectIT / ∞ (IT) | one_bit_key_is_perfect: StatisticalIT / 0.0 b |
| `vd06_scheme_notion_reduction_unchecked.oven` | Proofed | Underbaked | elgamal_cpa: Computational / 128.0 b | elgamal_cpa: Computational / 128.0 b |

Notes on the fixture changes:
- `es01`/`es09`/`es10` now expose the real tiny-bound/keyspace/missing-bound limits instead of `λ`/`∞ (IT)` defaults.
- `es02`/`es04`/`es06`/`es07` now fail closed (`Underbaked`) on fabricated overrides, unknown assumptions, missing parameters, and undefined symbols.
- `es03` recomputes MLWE from `(n,k,q,eta)` rather than an `eta`-independent anchor; `es05` labels local unmodeled assumptions conditional/unverified.
- `es08_generic_default` / `es08_nonsense_name_override` keep 0 proven bits but now resolve only via exact catalog IDs and fail closed with explicit unknown-argument errors instead of generic 128-bit defaults.
- `vd06` no longer claims `✓ verified`; the opaque reduction is reported as unchecked/underbaked.
- `pc01` changes only its estimate (`∞ (IT)` → 0.0 b unestablished) because those L3 theorems are uncertified under `--no-lean` per D2.
## `oven check` baseline changes (VD-09)

| File | Old check result | New check result |
| :--- | :--- | :--- |
| `tests/phase11_wave5/claims/not_a_notion.oven` | ok (0 errors) | fail / Underbaked (`E_PROVER_UNKNOWN_NOTION`) |
| `tests/phase11_wave5/claims/unknown_scheme.oven` | ok (0 errors) | fail / Underbaked (`E_PROVER_UNBOUND_GAME`) |

These files explicitly state the expected failure in their header comments; before
VD-09, `oven check` skipped claim-notion/scheme resolution and recorded `ok` in the
corpus baseline. `tests/corpus/baseline.json` now records the resolved failures.

## Diagnostics-only changes in the bake sweep

| File | Verdict (unchanged) | Added/changed error diagnostics |
| :--- | :--- | :--- |
| `benchmarks/v2/b10_formal_symbolic/b10_protocols.oven` | Burnt | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `benchmarks/v2/correctness_suite/cases/exotic/d01_bb84_qkd_valid.oven` | Underbaked | added `E_COMPLEX_BELOW_TARGET` |
| `benchmarks/v2/correctness_suite/cases/exotic/d03_signal_mobile_valid.oven` | Burnt | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `benchmarks/v2/correctness_suite/cases/strong/a11_traitor_tracing_broadcast.oven` | Burnt | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `benchmarks/v2/correctness_suite/cases/strong/a12_signal_double_ratchet_pcs.oven` | Burnt | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `benchmarks/v2/correctness_suite/cases/strong/a13_mls_treekem_group.oven` | Burnt | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `compiler/crates/proofoven-eval/stdlib/aes_modes.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `compiler/crates/proofoven-eval/stdlib/legacy_modes.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `compiler/crates/proofoven-eval/stdlib/rsa_padding.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `tests/audit/audit-5/t_empty.oven` | Underbaked | added `E_COMPLEX_BELOW_TARGET` |
| `tests/audit/audit-5/t_no_proof_nobound.oven` | Underbaked | added `E_COMPLEX_BELOW_TARGET` |
| `tests/audit/audit-5/t_unknown_strats.oven` | Burnt | added `E_NAME_UNDEFINED`; removed `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `tests/phase05/basic_02_elgamal_schnorr_fs.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `tests/phase05/basic_04_traitor_tracing_and_broadcast.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `tests/phase05/ex04_bb84_qkd.oven` | Underbaked | added `E_COMPLEX_BELOW_TARGET` |
| `tests/phase05/ex05_e91_entanglement_qkd.oven` | Underbaked | added `E_COMPLEX_BELOW_TARGET` |
| `tests/phase05/ex06_quantum_money.oven` | Underbaked | added `E_COMPLEX_BELOW_TARGET` |
| `tests/phase05/ex07_quantum_copy_protection.oven` | Underbaked | added `E_COMPLEX_BELOW_TARGET` |
| `tests/phase05/ex12_path_oram.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `tests/phase05/ex13_garbled_ram.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `tests/phase05/ex22_ppml_fhe_mpc_dp.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_TIGHTNESS_COLLAPSE` |
| `tests/phase06/p65_paradigms/even_mansour_hcoeff.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `tests/phase06/p65_paradigms/kzg_eval_agm.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `tests/phase06/p65_paradigms/md_unchopped_indiff_broken.oven` | Burnt | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `tests/phase06/p65_paradigms/sponge_keccak_indiff.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `tests/phase10_v2/ec05_fo_mlkem_ind_cca2.oven` | Underbaked | added `E_COMPLEX_BELOW_TARGET` |
| `tests/phase10_v2/ec07_cbc_mac_fixed_len_prf.oven` | Underbaked | added `E_REFINE_PARAM_MISMATCH`, `E_COMPLEX_BELOW_TARGET` |
| `tests/phase10_v2/ec08_sponge_indifferentiability.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `tests/phase10_v2/ec09_chop_md_indifferentiability.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
| `tests/phase10_v2/ec11_even_mansour_hcoeff.oven` | Underbaked | added `E_NAME_UNDEFINED`, `E_COMPLEX_BELOW_TARGET` |
