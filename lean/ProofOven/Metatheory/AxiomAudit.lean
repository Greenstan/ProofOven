/-
  ProofOven.Metatheory.AxiomAudit
  Compile-time Lean 4 axiom hygiene audit verifying every theorem in
  `ProofOven.Metatheory.RewriteSoundness`, `ProofOven.Kernel.TreeForking`,
  and `ProofOven.Measure` uses only Lean's standard classical axioms
  (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms.
-/

import Lean
import ProofOven.Metatheory.RewriteSoundness
import ProofOven.Kernel.TreeForking
import ProofOven.Kernel.CryptoExpr
import ProofOven.Kernel.PRHL
import ProofOven.Kernel.HopProof
import ProofOven.Kernel.HCoeff
import ProofOven.Kernel.Indiff
import ProofOven.Kernel.Agm
import ProofOven.Kernel.GameIr
import ProofOven.Kernel.HopProofV2
import ProofOven.Kernel.AsyncUC
import ProofOven.Kernel.CoreV3
import ProofOven.Kernel.CoreV3Mac
import ProofOven.Kernel.CoreV3Sim
import ProofOven.Kernel.CoreV3Hybrid
import ProofOven.Kernel.CoreV3Correct
import ProofOven.Metatheory.GameIrSoundness
import ProofOven.Interop.AeneasCertCheck
import ProofOven.Interop.EcosystemBridges
import ProofOven.Measure
import ProofOven.Quantum
import ProofOven.DensitySem

namespace ProofOven.Metatheory.AxiomAudit

/-!
## Tier-B `ProofOven.Measure` Axiom Audit Witnesses
These thin re-export witnesses keep `ProofOven.Kernel` strictly isolated from Tier-B
`ProofOven.Measure`, while ensuring `oven audit-axioms` also exercises live `#print axioms`
verification on every core `ProofOven.Measure` theorem.
-/

theorem measure_dp_post_processing_audit
    {D α β : Type} (E : ProofOven.Measure.ExpEnvelope) (Adj : D → D → Prop)
    (M : D → ProofOven.Measure.SMeasure α) (f : α → β) (g : ProofOven.Measure.DPGuarantee)
    (hM : ProofOven.Measure.SatisfiesDP E Adj M g) :
    ProofOven.Measure.SatisfiesDP E Adj (fun d => (M d).pushforward f) g :=
  ProofOven.Measure.dp_post_processing E Adj M f g hM

theorem measure_dp_basic_composition_audit
    {D α β : Type} (E : ProofOven.Measure.ExpEnvelope) (Adj : D → D → Prop)
    (M₁ : D → ProofOven.Measure.SMeasure α) (M₂ : D → ProofOven.Measure.SMeasure β)
    (g₁ g₂ : ProofOven.Measure.DPGuarantee)
    (h₁ : ProofOven.Measure.SatisfiesDP E Adj M₁ g₁)
    (h₂ : ProofOven.Measure.SatisfiesDP E Adj M₂ g₂) :
    ProofOven.Measure.SatisfiesRectDP E Adj M₁ M₂ (ProofOven.Measure.DPGuarantee.seqAdd g₁ g₂) :=
  ProofOven.Measure.dp_basic_composition E Adj M₁ M₂ g₁ g₂ h₁ h₂

theorem measure_dp_parallel_composition_audit
    {D₁ D₂ α β : Type} (E : ProofOven.Measure.ExpEnvelope)
    (Adj₁ : D₁ → D₁ → Prop) (Adj₂ : D₂ → D₂ → Prop)
    (M₁ : D₁ → ProofOven.Measure.SMeasure α) (M₂ : D₂ → ProofOven.Measure.SMeasure β)
    (g₁ g₂ : ProofOven.Measure.DPGuarantee)
    (h₁ : ProofOven.Measure.SatisfiesDP E Adj₁ M₁ g₁)
    (h₂ : ProofOven.Measure.SatisfiesDP E Adj₂ M₂ g₂) :
    ProofOven.Measure.SatisfiesRectDP E (ProofOven.Measure.PartitionAdj Adj₁ Adj₂)
      (fun d => M₁ d.1) (fun d => M₂ d.2) (ProofOven.Measure.DPGuarantee.parMax g₁ g₂) :=
  ProofOven.Measure.dp_parallel_composition E Adj₁ Adj₂ M₁ M₂ g₁ g₂ h₁ h₂

theorem measure_laplace_scale_sufficient_audit
    (Δ ε b : ProofOven.Kernel.NonNegRat) (hε : 0 < ε.num)
    (hb : ProofOven.Measure.ratDivPos Δ ε hε ≤ b) :
    Δ ≤ b.mul ε :=
  ProofOven.Measure.laplace_scale_sufficient Δ ε b hε hb

theorem measure_laplace_mech_budget_sound_audit
    (m : ProofOven.Measure.LaplaceMech) (ε : ProofOven.Kernel.NonNegRat) (hε : 0 < ε.num)
    (hb : ProofOven.Measure.ratDivPos m.sensitivity ε hε ≤ m.scale) :
    m.privacyLoss ≤ ε :=
  ProofOven.Measure.laplace_mech_budget_sound m ε hε hb

theorem measure_gaussian_sigma_sufficient_audit
    (m : ProofOven.Measure.GaussianMech) (ε : ProofOven.Kernel.NonNegRat) (hε : 0 < ε.num)
    (hσ : ProofOven.Measure.ratDivPos
            (m.logBound.mul (m.l2Sensitivity.mul m.l2Sensitivity)) (ε.mul ε)
            (Nat.mul_pos hε hε) ≤ m.sigma.mul m.sigma) :
    m.logBound.mul (m.l2Sensitivity.mul m.l2Sensitivity) ≤
      (m.sigma.mul m.sigma).mul (ε.mul ε) :=
  ProofOven.Measure.gaussian_sigma_sufficient m ε hε hσ

theorem measure_ckks_depth_noise_sound_audit
    (b : ProofOven.Measure.CkksNoiseBudget) (h : b.checkBudget = true) :
    ∀ ℓ, ℓ ≤ b.depth → b.noiseAtLevel ℓ ≤ b.decryptionThreshold :=
  ProofOven.Measure.ckks_depth_noise_sound b h

theorem measure_ckks_depth_noise_closed_form_sound_audit
    (b : ProofOven.Measure.CkksNoiseBudget)
    (hα : ProofOven.Kernel.NonNegRat.one ≤ b.levelFactor)
    (hclosed : b.closedFormNoise b.depth ≤ b.decryptionThreshold) :
    ∀ ℓ, ℓ ≤ b.depth → b.noiseAtLevel ℓ ≤ b.decryptionThreshold :=
  ProofOven.Measure.ckks_depth_noise_closed_form_sound b hα hclosed

end ProofOven.Metatheory.AxiomAudit

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let thms : List Name := [
    -- Stratum 1 (20)
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_zero_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_zero_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_self_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_cancel_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_zero_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_sub_self_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mul_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mul_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mul_one_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gmul_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gmul_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gmul_id_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gmul_inv_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gexp_add_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gexp_mul_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gexp_zero_sound,
    -- Stratum 2 (6)
    `ProofOven.Metatheory.RewriteSoundness.rw_otp_mask_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_mask_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gexp_blind_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_dead_sample_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_dead_sample_elim_zq_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_sample_commute_sound,
    -- Stratum 3 (3)
    `ProofOven.Metatheory.RewriteSoundness.rw_ro_lazy_eager_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ro_presample_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ro_domain_split_sound,
    -- Stratum 4 (4)
    `ProofOven.Metatheory.RewriteSoundness.rw_ssp_comp_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ssp_comp_id_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ssp_comp_id_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ssp_par_comm_sound,
    -- Phase 4A: BitVec / XOR / Masking / ARX (8)
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_and_idemp_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_or_idemp_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_and_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_or_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_xor_cancel_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_xor_cancel_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_rotl_rotr_inv_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_not_inv_sound,
    -- Phase 4A: Modular Arithmetic, Group & Pairing (12)
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_add_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_mul_one_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_mul_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_neg_inv_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_sub_self_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_sub_cancel_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_inv_inv_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_mul_inv_self_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_exp_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_exp_one_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pairing_bilin_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pairing_bilin_right_sound,
    -- Phase 4A: TDP, NTT, Homomorphic & General Sampling (8)
    `ProofOven.Metatheory.RewriteSoundness.rw_tdp_eval_invert_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_tdp_invert_eval_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ntt_intt_inv_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_intt_ntt_inv_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_paillier_add_hom_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gm_xor_hom_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_elgamal_mul_hom_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_sample_unused_elim_sound,
    -- Phase 4A: Stateful RO / AEAD / KEM / Package Seq (4)
    `ProofOven.Metatheory.RewriteSoundness.rw_ro_consistent_repeat_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_aead_enc_dec_roundtrip_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_kem_encaps_decaps_roundtrip_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pkg_seq_assoc_sound,
    -- Phase 4B: BitVec / Masking / Shift / DeMorgan / ARX (16)
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_and_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_or_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_and_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_or_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_and_absorb_or_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_or_absorb_and_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_demorgan_and_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_demorgan_or_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_xor_not_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_xor_not_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_rotl_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_rotr_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_shl_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_shr_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_and_mask_idemp_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_bv_sub_self_sound,
    -- Phase 4B: Modular Ring / Field / Group / Pairing (18)
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_add_zero_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_mul_one_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_mul_zero_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_sub_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_neg_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_add_neg_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_dist_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mod_dist_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_mul_id_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_inv_id_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_mul_inv_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_exp_mul_dist_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_grp_exp_neg_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pairing_inv_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pairing_inv_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pairing_id_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pairing_id_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pairing_mul_left_sound,
    -- Phase 4B: Commitments / NTT / LWE / Masking / Rerand / GL (13)
    `ProofOven.Metatheory.RewriteSoundness.rw_commit_pedersen_hom_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_commit_pedersen_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ntt_add_hom_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ntt_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_intt_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_lwe_sample_add_zero_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_mask_left_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_mask_left_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mul_mask_left_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_paillier_rerand_dec_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_elgamal_rerand_dec_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gm_rerand_dec_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gl_bit_zero_sound,
    -- Phase 4B: Stateful Package / Oracle / AEAD / KEM / FO / QROM (8)
    `ProofOven.Metatheory.RewriteSoundness.rw_pkg_seq_id_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_pkg_seq_id_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_aead_aad_mismatch_reject_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_kem_implicit_reject_uniform_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ro_domain_sep_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_fo_derand_enc_equiv_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_prf_prg_stretch_equiv_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_hybrid_step_id_sound,
    -- Phase 6: MBA (12)
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_add_to_xor_and_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_xor_and_to_add_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_or_to_xor_and_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_xor_to_or_sub_and_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_sub_to_xor_andnot_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_neg_to_not_inc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_not_to_neg_dec_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_add_not_cancel_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_and_or_sum_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_xor_double_and_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_rotl_rotr_cancel_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mba_rotr_rotl_cancel_sound,
    -- Phase 6: Relational Frames / Presampling / ITree / Game AST (10)
    `ProofOven.Metatheory.RewriteSoundness.rw_frame_fresh_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_frame_disjoint_table_swap_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_frame_indep_drop_unused_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_presample_ro_commit_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_presample_tape_advance_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_presample_reprogram_disjoint_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_itree_reject_unroll_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_itree_reject_uniform_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_game_alpha_rename_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_game_dead_assign_elim_sound,
    -- Phase 6: H-Coeff / Indiff / AGM / GGM (10)
    `ProofOven.Metatheory.RewriteSoundness.rw_hcoeff_good_bad_split_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_hcoeff_em_key_mask_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_hcoeff_cbc_iv_xor_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_indiff_sponge_absorb_pad_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_indiff_md_chop_domain_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_indiff_sim_lazy_perm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_agm_linear_rep_expand_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_agm_pairing_poly_check_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_agm_kzg_eval_open_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ggm_blind_handle_iso_sound,
    -- Phase 6: Zero-TCB CryptoExpr / HopProof / PRHL / HCoeff / Indiff / Agm
    `ProofOven.Kernel.CryptoExpr.matchPat_sound,
    `ProofOven.Kernel.CryptoExpr.applyRuleRoot_sound,
    `ProofOven.Kernel.CryptoExpr.applyRuleAt_sound,
    `ProofOven.Kernel.CryptoExpr.replayCryptoExprSteps_sound,
    `ProofOven.Kernel.CryptoExpr.evalExpr_alpha_rename_letBind,
    `ProofOven.Kernel.CryptoExpr.evalExpr_dead_letBind,
    `ProofOven.Kernel.CryptoExpr.guardedCanonicalTableValid_non_trivial,
    `ProofOven.Kernel.checkCryptoExprHopChain_sound,
    `ProofOven.Kernel.hop_chain_crypto_expr_sound,
    `ProofOven.Kernel.hop_chain_reduction_sound,
    `ProofOven.Kernel.reduction_endpoint_trace_sound,
    `ProofOven.Kernel.reduction_endpoint_traces_sound,
    `ProofOven.Kernel.hop_chain_reduction_endpoints_sound,
    -- KI-02 Part 3: Commutative Probability + State Monad
    `ProofOven.Metatheory.RewriteSoundness.rw_effect_sample_swap_sound,
    `ProofOven.Kernel.prhl_presample_ro_swap,
    `ProofOven.Kernel.prhl_presample_reprogram_disjoint,
    `ProofOven.Kernel.reject_sample_unroll,
    `ProofOven.Kernel.reject_sample_accept_uniform,
    `ProofOven.Kernel.sample_ntt_almost_sure_bound,
    `ProofOven.Kernel.HCoeff.h_coeff_bound,
    `ProofOven.Kernel.HCoeff.h_coeff_two_sided_bound,
    `ProofOven.Kernel.HCoeff.chi_squared_tvd_bound,
    `ProofOven.Kernel.HCoeff.even_mansour_hcoeff_bound,
    `ProofOven.Kernel.HCoeff.aes_gcm_hcoeff_bound,
    `ProofOven.Kernel.Indiff.indiff_composition,
    `ProofOven.Kernel.Indiff.indiff_trans,
    `ProofOven.Kernel.Indiff.sponge_capacity_indiff_bound,
    `ProofOven.Kernel.Indiff.merkle_damgard_chop_indiff_bound,
    `ProofOven.Kernel.Agm.poly_root_count_le_deg,
    `ProofOven.Kernel.Agm.schwartz_zippel_bound,
    `ProofOven.Kernel.Agm.evalLinComb_gexp_powers,
    `ProofOven.Kernel.Agm.algRep_srs_extract,
    `ProofOven.Kernel.Agm.kzg_eval_binding_agm,
    `ProofOven.Kernel.Agm.bls_multisig_agm_sound,
    -- Phase 3b: ProofOven.Kernel.TreeForking
    `ProofOven.Kernel.TreeForking.sum_sq_ge_sq_sum_div,
    `ProofOven.Kernel.TreeForking.sumDistinctPairs_add_sumNat,
    `ProofOven.Kernel.TreeForking.bellare_neven_pairs_bound,
    `ProofOven.Kernel.TreeForking.bellare_neven_forking_core,
    `ProofOven.Kernel.TreeForking.schnorr_rewinding_extraction_sound,
    `ProofOven.Kernel.TreeForking.bellare_neven_forking_rat,
    `ProofOven.Kernel.TreeForking.witnessTree_leafCount_eq_prod,
    `ProofOven.Kernel.TreeForking.tree_forking_depth_bound,
    `ProofOven.Kernel.TreeForking.checkTreeForkingClaim_sound,
    -- Phase 3b: ProofOven.Measure (isolated Tier-B)
    `ProofOven.Measure.dp_post_processing,
    `ProofOven.Measure.dp_basic_composition,
    `ProofOven.Measure.dp_parallel_composition,
    `ProofOven.Measure.laplace_scale_sufficient,
    `ProofOven.Measure.laplace_mech_budget_sound,
    `ProofOven.Measure.gaussian_sigma_sufficient,
    `ProofOven.Measure.CkksNoiseBudget.noiseAtLevel_mono,
    `ProofOven.Measure.CkksNoiseBudget.noiseAtLevel_le_closedForm,
    `ProofOven.Measure.ckks_depth_noise_sound,
    `ProofOven.Measure.ckks_depth_noise_closed_form_sound,
    -- Phase 10: ProofCertificateV2 (GameIr / HopProofV2 / GameIrSoundness / AeneasCertCheck)
    `ProofOven.Kernel.Domain.sampleSize_pos,
    `ProofOven.Kernel.GameIr.listsDisjoint_sound,
    `ProofOven.Kernel.GameIr.inlineAllOracleCalls_isolated,
    `ProofOven.Kernel.pow2Nat_pos,
    `ProofOven.Kernel.PrBadProof.checkBound_sound,
    `ProofOven.Metatheory.GameIrSoundness.iterAddRatBound_le_scale,
    `ProofOven.Metatheory.GameIrSoundness.prhl_bijective_sample_sound,
    `ProofOven.Metatheory.GameIrSoundness.program_equiv_step_sound,
    `ProofOven.Metatheory.GameIrSoundness.program_equiv_sound,
    `ProofOven.Metatheory.GameIrSoundness.bad_event_v2_fail_closed,
    `ProofOven.Metatheory.GameIrSoundness.identical_until_bad_non_vacuous,
    `ProofOven.Metatheory.GameIrSoundness.reduction_v2_sound,
    `ProofOven.Metatheory.GameIrSoundness.hybrid_lift_v2_sound,
    `ProofOven.Metatheory.GameIrSoundness.statistical_v2_sound,
    `ProofOven.Metatheory.GameIrSoundness.checkHopChainV2_sound,
    `ProofOven.Interop.AeneasCertCheck.refinement_soundness,
    -- S17-A-12: CoreV3* modules (CoreV3, CoreV3Mac, CoreV3Sim, CoreV3Hybrid, CoreV3Correct)
    `ProofOven.Kernel.CoreV3.checkReductionCertV3_sound,
    `ProofOven.Kernel.CoreV3.checkReductionCertV3_ddh_linked_sound,
    `ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_sound,
    `ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_unified_sound,
    `ProofOven.Kernel.CoreV3Sim.checkSimCertV3_sound,
    `ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound,
    `ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_bit_guess_sound,
    `ProofOven.Kernel.CoreV3Correct.checkProof_sound,
    `ProofOven.Kernel.CoreV3Correct.checkProof_sound_nonEmpty,
    -- AsyncUC two-port UC theorems + non-vacuity witness (`R2-LEAN-07`)
    `ProofOven.Kernel.AsyncUC.async_uc_refl,
    `ProofOven.Kernel.AsyncUC.async_uc_trans,
    `ProofOven.Kernel.AsyncUC.async_uc_dummy_adversary,
    `ProofOven.Kernel.AsyncUC.async_uc_composition_theorem,
    `ProofOven.Kernel.AsyncUC.async_uc_multi_session_hybrid,
    `ProofOven.Kernel.AsyncUC.broken_secret_leak_not_uc_realizes,
    -- DensitySem / Quantum / EcosystemBridges (`R2-LEAN-09`, `R2-LEAN-10`)
    `ProofOven.DensitySem.traceDist_self,
    `ProofOven.DensitySem.traceDist_symm,
    `ProofOven.DensitySem.traceDist_triangle,
    `ProofOven.DensitySem.cq_post_processing_non_expansive,
    `ProofOven.DensitySem.orthogonal_pure_states_traceDist_one,
    `ProofOven.DensitySem.sc_o2h_density_sound,
    `ProofOven.DensitySem.unruh_o2h_density_sound,
    `ProofOven.DensitySem.fo_kem_cca_density_discharge,
    `ProofOven.Quantum.AuditedQromLayer1.fo_qrom_ind_cca_bound,
    `ProofOven.Interop.DiscreteGaussBound.compose_sigma_gt_both
  ]
  for thm in thms do
    if !env.contains thm then
      throwError "missing theorem in environment: {thm}"
    let axioms := ((CollectAxioms.collect thm).run env).run {} |>.2.axioms
    for ax in axioms do
      if !allowed.contains ax then
        throwError "forbidden axiom {ax} used by {thm}"
