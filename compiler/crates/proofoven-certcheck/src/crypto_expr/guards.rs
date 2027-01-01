use super::subst::{extract_canonical_key_pair_id, has_free_var, has_sample, is_pure_public_const};
use super::types::{CryptoConst, CryptoExpr};
use std::collections::BTreeMap;

/// Capture / freshness / purity / distinct-constant side-condition guard mirroring
/// `CryptoExpr.lean`'s `evalSideCond` (`R2-LEAN-01`, `R3-PRV-05`, `R3-PRV-11`, `KI-02`).
pub(super) fn check_binder_freshness(
    rule_id: &str,
    subst: &BTreeMap<String, CryptoExpr>,
) -> bool {
    let resolve = |meta: &str| -> CryptoExpr {
        subst
            .get(meta)
            .cloned()
            .unwrap_or_else(|| CryptoExpr::Var(meta.to_string()))
    };
    let not_free = |binder: &str, metavar: &str| -> bool {
        !has_free_var(binder, &resolve(metavar))
    };
    let pure_meta = |metavar: &str| -> bool { !has_sample(&resolve(metavar)) };
    let distinct_const = |a: &str, b: &str| -> bool {
        match (resolve(a), resolve(b)) {
            (CryptoExpr::Const(CryptoConst::Sym(s1)), CryptoExpr::Const(CryptoConst::Sym(s2))) => {
                s1 != s2
            }
            (CryptoExpr::Const(CryptoConst::Zero), CryptoExpr::Const(CryptoConst::One))
            | (CryptoExpr::Const(CryptoConst::One), CryptoExpr::Const(CryptoConst::Zero)) => true,
            _ => false,
        }
    };
    let unit_const = |m: &str| -> bool {
        matches!(resolve(m), CryptoExpr::Const(CryptoConst::One))
    };
    let is_fresh_frame = |m: &str| -> bool {
        matches!(resolve(m), CryptoExpr::App(f, _) if f == "fresh_frame")
    };
    let is_unused_frame = |m: &str| -> bool {
        matches!(resolve(m), CryptoExpr::App(f, _) if f == "unused_frame")
    };
    let is_indep_reject_param = |m: &str| -> bool {
        match resolve(m) {
            CryptoExpr::App(f, args) if f == "indep_reject_param" && args.len() == 1 => {
                is_pure_public_const(&args[0])
            }
            _ => false,
        }
    };
    let distinct_var_meta = |a: &str, b: &str| -> bool {
        match (resolve(a), resolve(b)) {
            (CryptoExpr::Var(va), CryptoExpr::Var(vb)) => va != vb,
            _ => false,
        }
    };
    let var_meta_not_free_in = |var_meta: &str, target_meta: &str| -> bool {
        match resolve(var_meta) {
            CryptoExpr::Var(v) => !has_free_var(&v, &resolve(target_meta)),
            _ => false,
        }
    };
    let key_pair_meta = |pk_meta: &str, sk_meta: &str| -> bool {
        match (resolve(pk_meta), resolve(sk_meta)) {
            (CryptoExpr::Var(pk_name), CryptoExpr::Var(sk_name)) => {
                match (
                    extract_canonical_key_pair_id(pk_meta, &pk_name),
                    extract_canonical_key_pair_id(sk_meta, &sk_name),
                ) {
                    (Some(a), Some(b)) => a == b,
                    _ => false,
                }
            }
            _ => false,
        }
    };

    match rule_id {
        // Pure-metavariable algebraic / MBA / crypto rules — 1-to-1 match with `CryptoExpr.lean`
        // (`R2-LEAN-01`, `RT-W1-7`, `W1-P2-09`).
        "rw_xor_self"
        | "rw_sub_self"
        | "rw_gmul_inv_right"
        | "rw_mod_sub_self"
        | "rw_grp_mul_inv_self"
        | "rw_bv_and_absorb_or"
        | "rw_bv_or_absorb_and"
        | "rw_mod_add_neg_left"
        | "rw_mod_dist_left"
        | "rw_grp_mul_inv_left"
        | "rw_grp_exp_mul_dist" => pure_meta("a"),
        "rw_xor_cancel_right" | "rw_mod_sub_cancel" => pure_meta("b"),
        "rw_mod_dist_right" => pure_meta("c"),
        "rw_gexp_add" => pure_meta("g"),
        "rw_pairing_mul_left" => pure_meta("h"),
        "rw_bv_rotl_rotr_inv" | "rw_mba_rotl_rotr_cancel" | "rw_mba_rotr_rotl_cancel" => {
            pure_meta("k")
        }
        "rw_bv_and_mask_idemp" => pure_meta("m"),
        "rw_indiff_sim_lazy_perm" => pure_meta("P"),
        "rw_paillier_add_hom" | "rw_gm_xor_hom" | "rw_elgamal_mul_hom" => pure_meta("sk"),
        "rw_bv_and_idemp"
        | "rw_bv_or_idemp"
        | "rw_bv_sub_self"
        | "rw_mba_add_not_cancel" => pure_meta("x"),
        "rw_bv_xor_cancel_right" | "rw_bv_xor_cancel_left" => pure_meta("y"),
        "rw_mba_add_to_xor_and"
        | "rw_mba_xor_and_to_add"
        | "rw_mba_or_to_xor_and"
        | "rw_mba_xor_to_or_sub_and"
        | "rw_mba_sub_to_xor_andnot"
        | "rw_mba_and_or_sum"
        | "rw_mba_xor_double_and" => pure_meta("x") && pure_meta("y"),
        "rw_aead_enc_dec_roundtrip" => pure_meta("k") && pure_meta("n") && pure_meta("ad"),
        "rw_fo_derand_enc_equiv" => pure_meta("pk") && pure_meta("m"),
        // Key-pair provenance guarded rules (`DEEP-KRN-13`, `W1-P2-10`)
        "rw_tdp_eval_invert" | "rw_tdp_invert_eval" => key_pair_meta("pk", "td"),
        "rw_kem_encaps_decaps_roundtrip" => {
            key_pair_meta("pk", "sk") && pure_meta("pk") && pure_meta("r")
        }
        "rw_paillier_rerand_dec" | "rw_elgamal_rerand_dec" | "rw_gm_rerand_dec" => {
            key_pair_meta("pk", "sk") && pure_meta("pk") && pure_meta("c") && pure_meta("r")
        }
        // Binder-bearing distributional & game rules
        "rw_otp_mask_elim"
        | "rw_add_mask_elim"
        | "rw_xor_mask_left_elim"
        | "rw_add_mask_left_elim" => not_free("k", "m"),
        "rw_mul_mask_left_elim" => not_free("k", "m") && unit_const("m"),
        "rw_gexp_blind" => not_free("r", "g") && not_free("r", "x"),
        "rw_dead_sample_elim" | "rw_dead_sample_elim_zq" => not_free("k", "body"),
        "rw_sample_unused_elim" => not_free("x", "body"),
        "rw_kem_implicit_reject_uniform" => not_free("s", "ct") && pure_meta("ct"),
        "rw_hcoeff_cbc_iv_xor" => not_free("iv", "k") && not_free("iv", "m"),
        "rw_game_dead_assign_elim" => not_free("x", "b") && pure_meta("r"),
        "rw_game_alpha_rename" => not_free("x", "b") && not_free("y", "b"),
        // Distinct-constant & frame-state guarded rules
        "rw_aead_aad_mismatch_reject" => {
            distinct_const("ad1", "ad2") && pure_meta("k") && pure_meta("n") && pure_meta("m")
        }
        "rw_frame_disjoint_table_swap" => distinct_const("k1", "k2"),
        "rw_presample_reprogram_disjoint" => distinct_const("kv", "k"),
        "rw_presample_tape_advance" => pure_meta("k") && pure_meta("val"),
        "rw_frame_fresh_comm" => is_fresh_frame("s1") && is_fresh_frame("s2"),
        "rw_frame_indep_drop_unused" => is_unused_frame("s") && pure_meta("s"),
        "rw_itree_reject_uniform" => pure_meta("rs") && is_indep_reject_param("k"),
        "rw_agm_linear_rep_expand" => pure_meta("srs"),
        // KI-02 Part 3 / W1-P2-08: rw_effect_sample_swap
        "rw_effect_sample_swap" => {
            distinct_var_meta("x", "y")
                && var_meta_not_free_in("x", "e")
                && var_meta_not_free_in("y", "D")
        }
        _ => true,
    }
}
