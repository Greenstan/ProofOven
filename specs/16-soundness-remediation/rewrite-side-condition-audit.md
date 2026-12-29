# Spec 16 / PC-01 — Rewrite-Rule Side-Condition Audit

All 152 rules from `rule_manifest()` in `proofoven-rewrite/src/rules.rs` are listed below exactly once. The audit covers the implicit side conditions of each Lean soundness lemma, what is checked on live egraph application, and what is independently re-checked by `engine::replay_trace_with_facts`.

## General findings

- **Typed widths/moduli are carried through lowering** (`$bits$N`, `$zq$Q`, `$zqstar$Q`, `$bvlit$W$raw`, typed sample binders) and enforced by both the live guards and independent trace replay.
- **Unknown distribution width/modulus fails closed** for OTP/add/mul/gexp/dead-sample/KEM-implicit-reject. An untyped free game-input symbol (`m` in `x xor m`) follows the language default message width of 128 bits; all explicit/typed widths must satisfy key width >= message width (XOR) or equal modulus (ZMod).
- **Width-changing rewrites are rejected**: known widths/moduli among matched operands must agree in `SortGuard` and in the replay-wide domain conflict guard.
- **Purely width-polymorphic algebraic identities** (e.g. XOR commutativity) accept unknown width because they hold at every common width; they still require sort compatibility and matching known widths/moduli.
- **No new diagnostic codes were added**: rejected distributional game/hint hops use existing diagnostics; protocol-level OTP/mask hint precondition failures fail closed as `E_PROVER_UNCHECKED_TACTIC` (Underbaked), and direct game-lowering failures use `E_PROVER_REWRITE_FAIL` (Burnt).

## Rule groups

### Typed distributional mask/blindness guards (live egg + trace replay) (9)

Checked conditions: `is_sym(?k)`, `!free_in(?k, ?m/body/ct)`, multiplicity `count(?k, body) == 1`, typed uniform distribution (`BitVec(n)` / `ZMod(q)` / `ZqStar(q)`), mask present, key-width >= message-width (XOR), equal modulus (add/gexp), and for `rw_mul_mask_left_elim` a known non-zero unit constant multiplier coprime to q. `rw_kem_implicit_reject_uniform` requires a typed positive BitVec sample independent of the ciphertext.

Rules: `rw_add_mask_elim`, `rw_add_mask_left_elim`, `rw_dead_sample_elim`, `rw_dead_sample_elim_zq`, `rw_gexp_blind`, `rw_kem_implicit_reject_uniform`, `rw_mul_mask_left_elim`, `rw_otp_mask_elim`, `rw_xor_mask_left_elim`

### Structural distributional guards (3)

`rw_sample_commute`: distinct bare symbols, neither free in the other distribution; `rw_sample_unused_elim`: non-uniform `?d` and binder not free in body; `rw_itree_reject_uniform`: structural uniform-rejection identity over the `U` token (not a width-dependent mask elimination).

Rules: `rw_itree_reject_uniform`, `rw_sample_commute`, `rw_sample_unused_elim`

### Relational / stateful fact guards (7)

Requires distinct symbols plus Datalog-derived `fresh`/`indep`/`disjoint`/`pure` facts tracked across saturation rounds, plus free-variable checks; `rw_itree_reject_unroll` is bounded one-shot per e-class.

Rules: `rw_frame_disjoint_table_swap`, `rw_frame_fresh_comm`, `rw_frame_indep_drop_unused`, `rw_game_alpha_rename`, `rw_game_dead_assign_elim`, `rw_itree_reject_unroll`, `rw_presample_reprogram_disjoint`

### Distinct-symbol / tag guards (3)

Requires the two compared tag/symbol atoms to be distinct bare symbols.

Rules: `rw_aead_aad_mismatch_reject`, `rw_ro_domain_sep_comm`, `rw_ro_domain_split`

### Algebraic sort + known-width/modulus guards (103)

Executable guards are `SortGuard` (per-rule BitVec/ZMod/Group/Pkg sort compatibility; known widths and moduli among root+bound vars must agree), `RotGuard` (BitVec root/value + shift in Unknown/ZMod/BitVec), and `MbaExpandGuard` (BitVec sort + bounded explosion guard). Constants 0/1 are polymorphic; no rule matches operands of two different known widths/moduli. Implicit semantic assumptions for the mixed group/ring/homomorphic rules: pairing bilinearity, group/ring laws, Paillier/ElGamal/GM homomorphism and rerandomization correctness, Pedersen homomorphism/zero, NTT/INTT inverse pair, LWE sample definition, Goldreich-Levin bit at r=0, AGM representation algebra. These are definitional Lean lemmas with no additional AST-decidable precondition; replay enforces the same sort/domain guard.

Rules: `rw_add_assoc`, `rw_add_comm`, `rw_add_zero_right`, `rw_agm_linear_rep_expand`, `rw_agm_pairing_poly_check`, `rw_bv_and_absorb_or`, `rw_bv_and_assoc`, `rw_bv_and_comm`, `rw_bv_and_idemp`, `rw_bv_and_mask_idemp`, `rw_bv_and_zero`, `rw_bv_demorgan_and`, `rw_bv_demorgan_or`, `rw_bv_not_inv`, `rw_bv_or_absorb_and`, `rw_bv_or_assoc`, `rw_bv_or_comm`, `rw_bv_or_idemp`, `rw_bv_or_zero`, `rw_bv_rotl_rotr_inv`, `rw_bv_rotl_zero`, `rw_bv_rotr_zero`, `rw_bv_shl_zero`, `rw_bv_shr_zero`, `rw_bv_sub_self`, `rw_bv_xor_cancel_left`, `rw_bv_xor_cancel_right`, `rw_bv_xor_not_left`, `rw_bv_xor_not_right`, `rw_commit_pedersen_hom`, `rw_commit_pedersen_zero`, `rw_elgamal_mul_hom`, `rw_elgamal_rerand_dec`, `rw_gexp_add`, `rw_gexp_mul`, `rw_gexp_zero`, `rw_gl_bit_zero`, `rw_gm_rerand_dec`, `rw_gm_xor_hom`, `rw_gmul_assoc`, `rw_gmul_comm`, `rw_gmul_id_right`, `rw_gmul_inv_right`, `rw_grp_exp_mul_dist`, `rw_grp_exp_neg`, `rw_grp_exp_one`, `rw_grp_exp_zero`, `rw_grp_inv_id`, `rw_grp_inv_inv`, `rw_grp_mul_id_left`, `rw_grp_mul_inv_left`, `rw_grp_mul_inv_self`, `rw_intt_ntt_inv`, `rw_intt_zero`, `rw_lwe_sample_add_zero`, `rw_mba_add_not_cancel`, `rw_mba_add_to_xor_and`, `rw_mba_and_or_sum`, `rw_mba_neg_to_not_inc`, `rw_mba_not_to_neg_dec`, `rw_mba_or_to_xor_and`, `rw_mba_rotl_rotr_cancel`, `rw_mba_rotr_rotl_cancel`, `rw_mba_sub_to_xor_andnot`, `rw_mba_xor_and_to_add`, `rw_mba_xor_double_and`, `rw_mba_xor_to_or_sub_and`, `rw_mod_add_neg_left`, `rw_mod_add_zero`, `rw_mod_add_zero_left`, `rw_mod_dist_left`, `rw_mod_dist_right`, `rw_mod_mul_one`, `rw_mod_mul_one_left`, `rw_mod_mul_zero`, `rw_mod_mul_zero_left`, `rw_mod_neg_inv`, `rw_mod_neg_zero`, `rw_mod_sub_cancel`, `rw_mod_sub_self`, `rw_mod_sub_zero`, `rw_mul_assoc`, `rw_mul_comm`, `rw_mul_one_right`, `rw_ntt_add_hom`, `rw_ntt_intt_inv`, `rw_ntt_zero`, `rw_paillier_add_hom`, `rw_paillier_rerand_dec`, `rw_pairing_bilin_left`, `rw_pairing_bilin_right`, `rw_pairing_id_left`, `rw_pairing_id_right`, `rw_pairing_inv_left`, `rw_pairing_inv_right`, `rw_pairing_mul_left`, `rw_sub_self`, `rw_xor_assoc`, `rw_xor_cancel_right`, `rw_xor_comm`, `rw_xor_self`, `rw_xor_zero_left`, `rw_xor_zero_right`

### Unguarded algebraic definitional lemmas (2)

Structural definitional lemmas; their semantic side condition (td is the inverse/pk pair and the group is abelian etc.) is carried by the abstract TDP operator signature rather than an AST guard.

Rules: `rw_tdp_eval_invert`, `rw_tdp_invert_eval`

### Ideal-model / oracle definitional lemmas (10)

Definitional ideal-model identities: lazy/eager/consistent RO and presampled tapes, H-coefficient EM/CBC/sponge/chop/sim-permutation definitions. No AST-decidable typed side condition; replay checks exact pattern/structural application only.

Rules: `rw_hcoeff_cbc_iv_xor`, `rw_hcoeff_em_key_mask`, `rw_indiff_md_chop_domain`, `rw_indiff_sim_lazy_perm`, `rw_indiff_sponge_absorb_pad`, `rw_presample_ro_commit`, `rw_presample_tape_advance`, `rw_ro_consistent_repeat`, `rw_ro_lazy_eager`, `rw_ro_presample`

### Package/composition definitional lemmas (15)

Composition/package identities plus typed `SortGuard::Pkg` on SSP/package operators. Implicit structural preconditions: same key/nonce/aad in AEAD roundtrip and AAD-mismatch patterns, matching KEM keypair association, FO derandomization with RO, PRF/PRG stretch equivalence, hybrid identity, AGM/KZG/GGM model definitions. Where sorted (`rw_ssp_*`, `rw_pkg_seq_*`, `rw_hybrid_step_id`) the Pkg sort guard and replay check apply.

Rules: `rw_aead_enc_dec_roundtrip`, `rw_agm_kzg_eval_open`, `rw_fo_derand_enc_equiv`, `rw_ggm_blind_handle_iso`, `rw_hcoeff_good_bad_split`, `rw_hybrid_step_id`, `rw_kem_encaps_decaps_roundtrip`, `rw_pkg_seq_assoc`, `rw_pkg_seq_id_left`, `rw_pkg_seq_id_right`, `rw_prf_prg_stretch_equiv`, `rw_ssp_comp_assoc`, `rw_ssp_comp_id_left`, `rw_ssp_comp_id_right`, `rw_ssp_par_comm`

