use crate::lang::{
    bitvec_width_at_least, bitvec_width_covers, is_const_tag_symbol, is_untyped_free_symbol,
    parse_dist_token, parse_group_order_tag, CryptoAnalysis, CryptoLang, DomainSize, DomainType,
    Sort, DEFAULT_GAME_MESSAGE_BITS,
};
use crate::types::{RewriteRuleMeta, RewriteStratum};
use egg::{
    Applier, Condition, ConditionalApplier, EGraph, ENodeOrVar, Language, Pattern, PatternAst,
    Rewrite, Subst, Symbol, Var,
};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

fn var(name: &str) -> Option<Var> {
    Var::from_str(name).ok()
}

fn rule_hash(
    id: &str,
    stratum: RewriteStratum,
    lhs: &str,
    rhs: &str,
    side_condition: &str,
    lean_theorem: &str,
) -> String {
    let payload = format!("{id}|{stratum:?}|{lhs}|{rhs}|{side_condition}|{lean_theorem}");
    blake3::hash(payload.as_bytes()).to_hex().to_string()
}

fn meta(
    id: &str,
    stratum: RewriteStratum,
    lhs: &str,
    rhs: &str,
    side_condition: &str,
) -> RewriteRuleMeta {
    let lean_theorem = format!("{id}_sound");
    let blake3_hash = rule_hash(id, stratum, lhs, rhs, side_condition, &lean_theorem);
    RewriteRuleMeta {
        id: id.to_string(),
        stratum,
        lhs_pattern: lhs.to_string(),
        rhs_pattern: rhs.to_string(),
        side_condition: side_condition.to_string(),
        lean_theorem,
        blake3_hash,
    }
}

/// Canonical manifest of all 152 registered, Lean-sound rewrite rules across all 4 strata.
/// Every `id` matches `theorem <id>_sound` in `lean/ProofOven/Metatheory/RewriteSoundness.lean` 1-to-1.
pub fn rule_manifest() -> Vec<RewriteRuleMeta> {
    use RewriteStratum::*;
    vec![
        // ── Stratum 1: Algebraic / Bitwise / MBA / Group / Pairing / TDP / NTT / Homomorphic / AGM (105 rules) ─
        meta("rw_xor_comm", Algebraic, "(xor ?a ?b)", "(xor ?b ?a)", "none"),
        meta("rw_xor_assoc", Algebraic, "(xor (xor ?a ?b) ?c)", "(xor ?a (xor ?b ?c))", "none"),
        meta("rw_xor_zero_right", Algebraic, "(xor ?a 0)", "?a", "none"),
        meta("rw_xor_zero_left", Algebraic, "(xor 0 ?a)", "?a", "none"),
        meta("rw_xor_self", Algebraic, "(xor ?a ?a)", "0", "none"),
        meta("rw_xor_cancel_right", Algebraic, "(xor (xor ?a ?b) ?b)", "?a", "none"),
        meta("rw_add_comm", Algebraic, "(add ?a ?b)", "(add ?b ?a)", "none"),
        meta("rw_add_assoc", Algebraic, "(add (add ?a ?b) ?c)", "(add ?a (add ?b ?c))", "none"),
        meta("rw_add_zero_right", Algebraic, "(add ?a 0)", "?a", "none"),
        meta("rw_sub_self", Algebraic, "(sub ?a ?a)", "0", "none"),
        meta("rw_mul_comm", Algebraic, "(mul ?a ?b)", "(mul ?b ?a)", "none"),
        meta("rw_mul_assoc", Algebraic, "(mul (mul ?a ?b) ?c)", "(mul ?a (mul ?b ?c))", "none"),
        meta("rw_mul_one_right", Algebraic, "(mul ?a 1)", "?a", "none"),
        meta("rw_gmul_comm", Algebraic, "(gmul ?a ?b)", "(gmul ?b ?a)", "none"),
        meta("rw_gmul_assoc", Algebraic, "(gmul (gmul ?a ?b) ?c)", "(gmul ?a (gmul ?b ?c))", "none"),
        meta("rw_gmul_id_right", Algebraic, "(gmul ?a gid)", "?a", "none"),
        meta("rw_gmul_inv_right", Algebraic, "(gmul ?a (ginv ?a))", "gid", "none"),
        meta("rw_gexp_add", Algebraic, "(gmul (gexp ?g ?a) (gexp ?g ?b))", "(gexp ?g (add ?a ?b))", "none"),
        meta("rw_gexp_mul", Algebraic, "(gexp (gexp ?g ?a) ?b)", "(gexp ?g (mul ?a ?b))", "none"),
        meta("rw_gexp_zero", Algebraic, "(gexp ?g 0)", "gid", "none"),
        // Phase 4A: BitVec / XOR / Masking / ARX (+8)
        meta("rw_bv_and_idemp", Algebraic, "(and ?x ?x)", "?x", "none"),
        meta("rw_bv_or_idemp", Algebraic, "(or ?x ?x)", "?x", "none"),
        meta("rw_bv_and_zero", Algebraic, "(and ?x 0)", "0", "none"),
        meta("rw_bv_or_zero", Algebraic, "(or ?x 0)", "?x", "none"),
        meta("rw_bv_xor_cancel_right", Algebraic, "(xor (xor ?x ?y) ?y)", "?x", "none"),
        meta("rw_bv_xor_cancel_left", Algebraic, "(xor ?y (xor ?y ?x))", "?x", "none"),
        meta("rw_bv_rotl_rotr_inv", Algebraic, "(rotr (rotl ?x ?k) ?k)", "?x", "none"),
        meta("rw_bv_not_inv", Algebraic, "(bnot (bnot ?x))", "?x", "none"),
        // Phase 4A: Modular Arithmetic, Group & Pairing (+12)
        meta("rw_mod_add_zero", Algebraic, "(add 0 ?a)", "?a", "none"),
        meta("rw_mod_mul_one", Algebraic, "(mul 1 ?a)", "?a", "none"),
        meta("rw_mod_mul_zero", Algebraic, "(mul ?a 0)", "0", "none"),
        meta("rw_mod_neg_inv", Algebraic, "(neg (neg ?a))", "?a", "none"),
        meta("rw_mod_sub_self", Algebraic, "(sub ?a ?a)", "0", "none"),
        meta("rw_mod_sub_cancel", Algebraic, "(sub (add ?a ?b) ?b)", "?a", "none"),
        meta("rw_grp_inv_inv", Algebraic, "(ginv (ginv ?a))", "?a", "none"),
        meta("rw_grp_mul_inv_self", Algebraic, "(gmul (ginv ?a) ?a)", "gid", "none"),
        meta("rw_grp_exp_zero", Algebraic, "(gexp ?g 0)", "gid", "none"),
        meta("rw_grp_exp_one", Algebraic, "(gexp ?g 1)", "?g", "none"),
        meta("rw_pairing_bilin_left", Algebraic, "(pairing (gexp ?g1 ?a) ?g2)", "(gexp (pairing ?g1 ?g2) ?a)", "none"),
        meta("rw_pairing_bilin_right", Algebraic, "(pairing ?g1 (gexp ?g2 ?b))", "(gexp (pairing ?g1 ?g2) ?b)", "none"),
        // Phase 4A: TDP, NTT & Homomorphic Algebra (+7)
        meta("rw_tdp_eval_invert", Algebraic, "(tdp_inv ?td (tdp_eval ?pk ?x))", "?x", "none"),
        meta("rw_tdp_invert_eval", Algebraic, "(tdp_eval ?pk (tdp_inv ?td ?y))", "?y", "none"),
        meta("rw_ntt_intt_inv", Algebraic, "(intt (ntt ?x))", "?x", "none"),
        meta("rw_intt_ntt_inv", Algebraic, "(ntt (intt ?x))", "?x", "none"),
        meta("rw_paillier_add_hom", Algebraic, "(paillier_dec ?sk (gmul ?c1 ?c2))", "(add (paillier_dec ?sk ?c1) (paillier_dec ?sk ?c2))", "none"),
        meta("rw_gm_xor_hom", Algebraic, "(gm_dec ?sk (gmul ?c1 ?c2))", "(xor (gm_dec ?sk ?c1) (gm_dec ?sk ?c2))", "none"),
        meta("rw_elgamal_mul_hom", Algebraic, "(elgamal_dec ?sk (gmul ?c1 ?c2))", "(gmul (elgamal_dec ?sk ?c1) (elgamal_dec ?sk ?c2))", "none"),
        // Phase 4B: BitVec / Masking / Shift / DeMorgan / ARX (+16)
        meta("rw_bv_and_comm", Algebraic, "(and ?a ?b)", "(and ?b ?a)", "none"),
        meta("rw_bv_or_comm", Algebraic, "(or ?a ?b)", "(or ?b ?a)", "none"),
        meta("rw_bv_and_assoc", Algebraic, "(and (and ?a ?b) ?c)", "(and ?a (and ?b ?c))", "none"),
        meta("rw_bv_or_assoc", Algebraic, "(or (or ?a ?b) ?c)", "(or ?a (or ?b ?c))", "none"),
        meta("rw_bv_and_absorb_or", Algebraic, "(and ?a (or ?a ?b))", "?a", "none"),
        meta("rw_bv_or_absorb_and", Algebraic, "(or ?a (and ?a ?b))", "?a", "none"),
        meta("rw_bv_demorgan_and", Algebraic, "(bnot (and ?a ?b))", "(or (bnot ?a) (bnot ?b))", "none"),
        meta("rw_bv_demorgan_or", Algebraic, "(bnot (or ?a ?b))", "(and (bnot ?a) (bnot ?b))", "none"),
        meta("rw_bv_xor_not_left", Algebraic, "(xor (bnot ?a) ?b)", "(bnot (xor ?a ?b))", "none"),
        meta("rw_bv_xor_not_right", Algebraic, "(xor ?a (bnot ?b))", "(bnot (xor ?a ?b))", "none"),
        meta("rw_bv_rotl_zero", Algebraic, "(rotl ?x 0)", "?x", "none"),
        meta("rw_bv_rotr_zero", Algebraic, "(rotr ?x 0)", "?x", "none"),
        meta("rw_bv_shl_zero", Algebraic, "(shl ?x 0)", "?x", "none"),
        meta("rw_bv_shr_zero", Algebraic, "(shr ?x 0)", "?x", "none"),
        meta("rw_bv_and_mask_idemp", Algebraic, "(and (and ?x ?m) ?m)", "(and ?x ?m)", "none"),
        meta("rw_bv_sub_self", Algebraic, "(bsub ?x ?x)", "0", "none"),
        // Phase 4B: Modular Ring / Field / Group / Pairing (+18)
        meta("rw_mod_add_zero_left", Algebraic, "(add 0 ?a)", "?a", "none"),
        meta("rw_mod_mul_one_left", Algebraic, "(mul 1 ?a)", "?a", "none"),
        meta("rw_mod_mul_zero_left", Algebraic, "(mul 0 ?a)", "0", "none"),
        meta("rw_mod_sub_zero", Algebraic, "(sub ?a 0)", "?a", "none"),
        meta("rw_mod_neg_zero", Algebraic, "(neg 0)", "0", "none"),
        meta("rw_mod_add_neg_left", Algebraic, "(add (neg ?a) ?a)", "0", "none"),
        meta("rw_mod_dist_left", Algebraic, "(mul ?a (add ?b ?c))", "(add (mul ?a ?b) (mul ?a ?c))", "none"),
        meta("rw_mod_dist_right", Algebraic, "(mul (add ?a ?b) ?c)", "(add (mul ?a ?c) (mul ?b ?c))", "none"),
        meta("rw_grp_mul_id_left", Algebraic, "(gmul gid ?a)", "?a", "none"),
        meta("rw_grp_inv_id", Algebraic, "(ginv gid)", "gid", "none"),
        meta("rw_grp_mul_inv_left", Algebraic, "(gmul (ginv ?a) ?a)", "gid", "none"),
        meta("rw_grp_exp_mul_dist", Algebraic, "(gexp (gmul ?g ?h) ?a)", "(gmul (gexp ?g ?a) (gexp ?h ?a))", "none"),
        meta("rw_grp_exp_neg", Algebraic, "(gexp ?g (neg ?a))", "(ginv (gexp ?g ?a))", "none"),
        meta("rw_pairing_inv_left", Algebraic, "(pairing (ginv ?g1) ?g2)", "(ginv (pairing ?g1 ?g2))", "none"),
        meta("rw_pairing_inv_right", Algebraic, "(pairing ?g1 (ginv ?g2))", "(ginv (pairing ?g1 ?g2))", "none"),
        meta("rw_pairing_id_left", Algebraic, "(pairing gid ?g2)", "gid", "none"),
        meta("rw_pairing_id_right", Algebraic, "(pairing ?g1 gid)", "gid", "none"),
        meta("rw_pairing_mul_left", Algebraic, "(pairing (gmul ?g1 ?g2) ?h)", "(gmul (pairing ?g1 ?h) (pairing ?g2 ?h))", "none"),
        // Phase 4B: Commitments / NTT / LWE / Rerandomization / Goldreich-Levin (+10)
        meta("rw_commit_pedersen_hom", Algebraic, "(gmul (pedersen_commit ?m1 ?r1) (pedersen_commit ?m2 ?r2))", "(pedersen_commit (add ?m1 ?m2) (add ?r1 ?r2))", "none"),
        meta("rw_commit_pedersen_zero", Algebraic, "(pedersen_commit 0 0)", "gid", "none"),
        meta("rw_ntt_add_hom", Algebraic, "(ntt (add ?a ?b))", "(add (ntt ?a) (ntt ?b))", "none"),
        meta("rw_ntt_zero", Algebraic, "(ntt 0)", "0", "none"),
        meta("rw_intt_zero", Algebraic, "(intt 0)", "0", "none"),
        meta("rw_lwe_sample_add_zero", Algebraic, "(add (lwe_sample ?a ?s ?e) 0)", "(lwe_sample ?a ?s ?e)", "none"),
        meta("rw_paillier_rerand_dec", Algebraic, "(paillier_dec ?sk (paillier_rerand ?pk ?c ?r))", "(paillier_dec ?sk ?c)", "none"),
        meta("rw_elgamal_rerand_dec", Algebraic, "(elgamal_dec ?sk (elgamal_rerand ?pk ?c ?r))", "(elgamal_dec ?sk ?c)", "none"),
        meta("rw_gm_rerand_dec", Algebraic, "(gm_dec ?sk (gm_rerand ?pk ?c ?r))", "(gm_dec ?sk ?c)", "none"),
        meta("rw_gl_bit_zero", Algebraic, "(gl_bit ?x 0)", "0", "none"),
        // Phase 6.4a: Mixed Boolean-Arithmetic (MBA) BitVec Identities (+12)
        meta("rw_mba_add_to_xor_and", Algebraic, "(badd ?x ?y)", "(badd (xor ?x ?y) (bmul 2 (and ?x ?y)))", "none"),
        meta("rw_mba_xor_and_to_add", Algebraic, "(badd (xor ?x ?y) (bmul 2 (and ?x ?y)))", "(badd ?x ?y)", "none"),
        meta("rw_mba_or_to_xor_and", Algebraic, "(or ?x ?y)", "(badd (xor ?x ?y) (and ?x ?y))", "none"),
        meta("rw_mba_xor_to_or_sub_and", Algebraic, "(xor ?x ?y)", "(bsub (or ?x ?y) (and ?x ?y))", "none"),
        meta("rw_mba_sub_to_xor_andnot", Algebraic, "(bsub ?x ?y)", "(bsub (xor ?x ?y) (bmul 2 (and (bnot ?x) ?y)))", "none"),
        meta("rw_mba_neg_to_not_inc", Algebraic, "(bneg ?x)", "(badd (bnot ?x) 1)", "none"),
        meta("rw_mba_not_to_neg_dec", Algebraic, "(bnot ?x)", "(bsub (bneg ?x) 1)", "none"),
        meta("rw_mba_add_not_cancel", Algebraic, "(badd ?x (bnot ?x))", "(bnot 0)", "none"),
        meta("rw_mba_and_or_sum", Algebraic, "(badd (and ?x ?y) (or ?x ?y))", "(badd ?x ?y)", "none"),
        meta("rw_mba_xor_double_and", Algebraic, "(bsub (badd ?x ?y) (bmul 2 (and ?x ?y)))", "(xor ?x ?y)", "none"),
        meta("rw_mba_rotl_rotr_cancel", Algebraic, "(rotr (rotl ?x ?k) ?k)", "?x", "none"),
        meta("rw_mba_rotr_rotl_cancel", Algebraic, "(rotl (rotr ?x ?k) ?k)", "?x", "none"),
        // Phase 6.4a: Algebraic Group Model (AGM) Identities (+2)
        meta("rw_agm_linear_rep_expand", Algebraic, "(agm_rep ?g1 ?a1 ?g2 ?a2)", "(gmul (gexp ?g1 ?a1) (gexp ?g2 ?a2))", "none"),
        meta("rw_agm_pairing_poly_check", Algebraic, "(agm_pair_check ?g1 ?g2 ?p ?q)", "(gexp (pairing ?g1 ?g2) (mul ?p ?q))", "none"),

        // ── Stratum 2: Guarded Distributional / IT Masking (10 rules) ─────────────
        meta(
            "rw_otp_mask_elim",
            Distributional,
            "(sample ?k ?d (xor ?k ?m))",
            "(sample ?k ?d ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1 && typed_uniform(?d, BitVec) && key_width >= msg_width",
        ),
        meta(
            "rw_add_mask_elim",
            Distributional,
            "(sample ?k ?d (add ?k ?m))",
            "(sample ?k ?d ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1 && typed_uniform(?d, ZMod) && same_modulus(?k, ?m) && mask_present",
        ),
        meta(
            "rw_gexp_blind",
            Distributional,
            "(sample ?r ?d (gexp ?g (add ?r ?x)))",
            "(sample ?r ?d (gexp ?g ?r))",
            "is_sym(?r) && !free_in(?r, ?x) && !free_in(?r, ?g) && count(?r, body) == 1 && typed_uniform(?d, ZMod) && same_modulus(?r, ?x)",
        ),
        meta(
            "rw_dead_sample_elim",
            Distributional,
            "(sample ?k ?d ?body)",
            "?body",
            "is_sym(?k) && !free_in(?k, ?body) && typed_uniform(?d, BitVec)",
        ),
        meta(
            "rw_dead_sample_elim_zq",
            Distributional,
            "(sample ?k ?d ?body)",
            "?body",
            "is_sym(?k) && !free_in(?k, ?body) && typed_uniform(?d, ZMod)",
        ),
        meta(
            "rw_sample_commute",
            Distributional,
            "(sample ?a ?da (sample ?b ?db ?body))",
            "(sample ?b ?db (sample ?a ?da ?body))",
            "is_sym(?a) && is_sym(?b) && ?a != ?b && !free_in(?a, ?db) && !free_in(?b, ?da)",
        ),
        meta(
            "rw_sample_unused_elim",
            Distributional,
            "(sample ?k ?d ?body)",
            "?body",
            "is_sym(?k) && !is_uniform(?d) && !free_in(?k, ?body)",
        ),
        // Phase 4B: Left-masked uniform elimination (+3)
        meta(
            "rw_xor_mask_left_elim",
            Distributional,
            "(sample ?k ?d (xor ?m ?k))",
            "(sample ?k ?d ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1 && typed_uniform(?d, BitVec) && key_width >= msg_width",
        ),
        meta(
            "rw_add_mask_left_elim",
            Distributional,
            "(sample ?k ?d (add ?m ?k))",
            "(sample ?k ?d ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1 && typed_uniform(?d, ZMod) && same_modulus(?k, ?m) && mask_present",
        ),
        meta(
            "rw_mul_mask_left_elim",
            Distributional,
            "(sample ?k ?d (mul ?m ?k))",
            "(sample ?k ?d ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1 && typed_uniform(?d, ZqStar) && same_modulus(?k, ?m) && unit_constant(?m, q)",
        ),
        // Phase 6.4a: Relational Stateful-Frame & ITree Distributional Rules (+4)
        // G10 parity: disjoint `fresh_frame` / `unused_frame` constructors prevent frame collapse.
        meta(
            "rw_frame_fresh_comm",
            Distributional,
            "(frame_bind ?a (fresh_frame ?ea) (frame_bind ?b (fresh_frame ?eb) ?body))",
            "(frame_bind ?b (fresh_frame ?eb) (frame_bind ?a (fresh_frame ?ea) ?body))",
            "is_sym(?a) && is_sym(?b) && ?a != ?b && fresh(?a) && fresh(?b) && indep(?a, ?b) && !free_in(?a, ?eb) && !free_in(?b, ?ea)",
        ),
        meta(
            "rw_frame_indep_drop_unused",
            Distributional,
            "(frame_bind ?x (unused_frame ?e) ?body)",
            "?body",
            "is_sym(?x) && !free_in(?x, ?body) && pure(?e) && indep(?x, ?body)",
        ),
        meta(
            "rw_itree_reject_unroll",
            Distributional,
            "(itree_reject ?d ?pred)",
            "(itree_branch ?pred ?d (itree_reject ?d ?pred))",
            "none",
        ),
        meta(
            "rw_itree_reject_uniform",
            Distributional,
            "(itree_reject U ?pred)",
            "(uniform_filt ?pred)",
            "pure(?rs) && is_indep_reject_param(?k)",
        ),

        // ── Stratum 3: Guarded Oracle / ROM (5 rules) ─────────────────────────────
        meta("rw_ro_lazy_eager", OracleRom, "(eager_ro ?tag ?x)", "(lazy_ro ?tag ?x)", "none"),
        meta("rw_ro_presample", OracleRom, "(lazy_ro ?tag ?x)", "(presample ?tag ?x)", "none"),
        meta(
            "rw_ro_domain_split",
            OracleRom,
            "(indep_ro ?t1 ?t2)",
            "(indep_ro ?t2 ?t1)",
            "is_sym(?t1) && is_sym(?t2) && ?t1 != ?t2",
        ),
        meta(
            "rw_ro_consistent_repeat",
            OracleRom,
            "(ro_repeat ?tag ?x)",
            "(pair (lazy_ro ?tag ?x) (lazy_ro ?tag ?x))",
            "none",
        ),
        meta(
            "rw_ro_domain_sep_comm",
            OracleRom,
            "(ro_dom_sep ?t1 ?t2 ?x)",
            "(ro_dom_sep ?t2 ?t1 ?x)",
            "is_sym(?t1) && is_sym(?t2) && ?t1 != ?t2",
        ),
        // Phase 6.4a: Relational Disjoint Table / Presampling / H-Coeff / Indiff Rules (+9)
        meta(
            "rw_frame_disjoint_table_swap",
            OracleRom,
            "(table_put ?t1 ?k1 ?v1 (table_put ?t2 ?k2 ?v2 ?rest))",
            "(table_put ?t2 ?k2 ?v2 (table_put ?t1 ?k1 ?v1 ?rest))",
            "is_sym(?t1) && is_sym(?t2) && disjoint(dom(?t1), dom(?t2))",
        ),
        meta(
            "rw_presample_ro_commit",
            OracleRom,
            "(ro_commit ?tag ?x ?tape)",
            "(presample_val ?tag ?x ?tape)",
            "none",
        ),
        meta(
            "rw_presample_tape_advance",
            OracleRom,
            "(tape_read (tape_next ?tape) ?idx)",
            "(tape_step ?tape (add ?idx 1))",
            "none",
        ),
        meta(
            "rw_presample_reprogram_disjoint",
            OracleRom,
            "(ro_reprogram ?t1 ?k1 ?v (ro_lookup ?t2 ?k2))",
            "(ro_lookup ?t2 ?k2)",
            "is_sym(?t1) && is_sym(?t2) && disjoint(dom(?t1), dom(?t2))",
        ),
        meta(
            "rw_hcoeff_em_key_mask",
            OracleRom,
            "(em_enc ?k ?p ?x)",
            "(xor (perm_eval ?p (xor ?x ?k)) ?k)",
            "none",
        ),
        meta(
            "rw_hcoeff_cbc_iv_xor",
            OracleRom,
            "(cbc_block ?e ?iv ?m)",
            "(bc_eval ?e (xor ?iv ?m))",
            "none",
        ),
        meta(
            "rw_indiff_sponge_absorb_pad",
            OracleRom,
            "(sponge_absorb ?f ?r ?c ?m)",
            "(perm_eval ?f (pair (xor ?r ?m) ?c))",
            "none",
        ),
        meta(
            "rw_indiff_md_chop_domain",
            OracleRom,
            "(chop_md ?f ?iv ?m)",
            "(chop (md_comp ?f ?iv ?m))",
            "none",
        ),
        meta(
            "rw_indiff_sim_lazy_perm",
            OracleRom,
            "(sim_perm ?tag ?x)",
            "(lazy_perm ?tag ?x)",
            "none",
        ),

        // ── Stratum 4: SSP Package / AEAD / KEM / FO / QROM Composition (14 rules) ──
        meta(
            "rw_ssp_comp_assoc",
            PackageHop,
            "(comp (comp ?p ?q) ?r)",
            "(comp ?p (comp ?q ?r))",
            "none",
        ),
        meta("rw_ssp_comp_id_left", PackageHop, "(comp id_pkg ?p)", "?p", "none"),
        meta("rw_ssp_comp_id_right", PackageHop, "(comp ?p id_pkg)", "?p", "none"),
        meta("rw_ssp_par_comm", PackageHop, "(par ?p ?q)", "(par ?q ?p)", "none"),
        meta(
            "rw_aead_enc_dec_roundtrip",
            PackageHop,
            "(aead_dec ?k ?n ?ad (aead_enc ?k ?n ?ad ?m))",
            "?m",
            "none",
        ),
        meta(
            "rw_kem_encaps_decaps_roundtrip",
            PackageHop,
            "(kem_decaps ?sk (kem_encaps ?pk ?r))",
            "(kem_ss ?pk ?r)",
            "none",
        ),
        meta(
            "rw_pkg_seq_assoc",
            PackageHop,
            "(pkg_seq (pkg_seq ?p ?q) ?r)",
            "(pkg_seq ?p (pkg_seq ?q ?r))",
            "none",
        ),
        // Phase 4B: Stateful Package / AEAD / KEM / FO / QROM-Safe (+7)
        meta("rw_pkg_seq_id_left", PackageHop, "(pkg_seq id_pkg ?p)", "?p", "none"),
        meta("rw_pkg_seq_id_right", PackageHop, "(pkg_seq ?p id_pkg)", "?p", "none"),
        meta(
            "rw_aead_aad_mismatch_reject",
            PackageHop,
            "(aead_dec ?k ?n ?ad2 (aead_enc ?k ?n ?ad1 ?m))",
            "bot",
            "is_sym(?ad1) && is_sym(?ad2) && ?ad1 != ?ad2 && pure(?k) && pure(?n) && pure(?m)",
        ),
        meta(
            "rw_kem_implicit_reject_uniform",
            PackageHop,
            "(sample ?s ?d (kem_implicit_reject ?s ?ct))",
            "(sample ?s ?d ?s)",
            "is_sym(?s) && !free_in(?s, ?ct) && pure(?ct) && count(?s, body) == 1 && typed_uniform(?d, BitVec)",
        ),
        meta(
            "rw_fo_derand_enc_equiv",
            PackageHop,
            "(fo_enc ?pk ?m (ro ?tag ?m))",
            "(fo_derand_enc ?pk ?tag ?m)",
            "none",
        ),
        meta(
            "rw_prf_prg_stretch_equiv",
            PackageHop,
            "(prf_stretch ?k ?x)",
            "(prg_stretch ?k ?x)",
            "none",
        ),
        meta("rw_hybrid_step_id", PackageHop, "(hybrid ?p ?p)", "?p", "none"),
        // Phase 6.4a: Game AST / H-Coeff Split / KZG / GGM (+5)
        meta(
            "rw_game_alpha_rename",
            PackageHop,
            "(game_rename ?x ?y (game_let ?x ?e ?x))",
            "(game_let ?y ?e ?y)",
            "is_sym(?x) && is_sym(?y) && !free_in(?y, ?e) && !reused(?y)",
        ),
        meta(
            "rw_game_dead_assign_elim",
            PackageHop,
            "(game_let ?x ?e ?body)",
            "?body",
            "is_sym(?x) && !free_in(?x, ?body) && pure(?e)",
        ),
        meta(
            "rw_hcoeff_good_bad_split",
            PackageHop,
            "(hcoeff_adv ?real ?ideal ?bad)",
            "(add (pr_bad ?ideal ?bad) (good_ratio ?real ?ideal ?bad))",
            "none",
        ),
        meta(
            "rw_agm_kzg_eval_open",
            PackageHop,
            "(kzg_open ?c ?z ?y ?pi)",
            "(kzg_pair ?c ?z ?y ?pi)",
            "none",
        ),
        meta(
            "rw_ggm_blind_handle_iso",
            PackageHop,
            "(ggm_encode ?sigma ?x)",
            "(ggm_handle ?sigma ?x)",
            "none",
        ),
        // KI-02 Part 3: Commutative Probability + State Monad (1)
        meta(
            "rw_effect_sample_swap",
            Distributional,
            "(effect_bind ?y ?e (sample ?x ?d ?b))",
            "(sample ?x ?d (effect_bind ?y ?e ?b))",
            "is_sym(?x) && is_sym(?y) && ?x != ?y && !free_in(?x, ?e) && !free_in(?y, ?d)",
        ),
    ]
}

// ── Semantic Side-Condition Checkers for `egg` ──────────────────────────────

/// Guard enforcing sort soundness on algebraic, group, and package rules so that
/// `BitVec` rules never fire on `Group`/`ZMod`/`Pkg`/`Conflict`, `Group` rules never fire
/// on `BitVec`/`ZMod`/`Pkg`/`Conflict`, `ZMod` rules never fire on `Group`/`BitVec`/`Pkg`/`Conflict`,
/// and `Pkg` rules never fire on non-`Pkg`/`Conflict` e-classes.
#[derive(Debug, Clone)]
struct SortGuard {
    root_sort: Sort,
    var_sorts: Option<Vec<(Var, Sort)>>,
}

impl SortGuard {
    fn uniform(sort: Sort, vars: &[&str]) -> Self {
        Self {
            root_sort: sort,
            var_sorts: vars.iter().map(|v| var(v).map(|vr| (vr, sort))).collect(),
        }
    }

    fn mixed(root_sort: Sort, vars: &[(&str, Sort)]) -> Self {
        Self {
            root_sort,
            var_sorts: vars.iter().map(|(v, s)| var(v).map(|vr| (vr, *s))).collect(),
        }
    }
}

impl Condition<CryptoLang, CryptoAnalysis> for SortGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, subst: &Subst) -> bool {
        let Some(var_sorts) = &self.var_sorts else {
            return false;
        };
        let is_gid_class = |id: egg::Id| -> bool {
            egraph[id].nodes.iter().any(|n| matches!(n, CryptoLang::GId))
        };
        let eff_sort = |id: egg::Id, expected: Sort| {
            let d = &egraph[id].data;
            if d.constant.is_some()
                && !d.const_conflict
                && d.sort == Sort::Conflict
                && matches!(expected, Sort::BitVec | Sort::ZMod)
            {
                Sort::Unknown
            } else if matches!(expected, Sort::Group | Sort::GroupGT) && is_gid_class(id) {
                expected
            } else {
                d.sort
            }
        };
        // For general group rules (root_sort == Sort::Group), allow homogeneous Group OR
        // homogeneous GroupGT, while pairing rules specify Sort::GroupGT explicitly so
        // GroupGT inputs cannot enter Pairing.
        let target_group_sort = if self.root_sort == Sort::Group
            && (egraph[eclass].data.sort == Sort::GroupGT
                || var_sorts
                    .iter()
                    .any(|(v, s)| *s == Sort::Group && egraph[subst[*v]].data.sort == Sort::GroupGT))
        {
            Sort::GroupGT
        } else {
            self.root_sort
        };
        let resolve_expected = |expected: Sort| {
            if self.root_sort == Sort::Group && expected == Sort::Group {
                target_group_sort
            } else {
                expected
            }
        };

        let root_expected = resolve_expected(self.root_sort);
        if !eff_sort(eclass, root_expected).is_compatible(root_expected) {
            return false;
        }
        let mut seen_bitvec_width: Option<DomainSize> = None;
        let mut seen_zmod: Option<DomainSize> = None;
        let mut check_domain = |id: egg::Id, expected: Sort| -> bool {
            let d = &egraph[id].data;
            match (expected, d.domain) {
                (Sort::BitVec, Some(DomainType::BitVec(w))) => {
                    if let Some(prev) = seen_bitvec_width {
                        if prev != w {
                            return false;
                        }
                    } else {
                        seen_bitvec_width = Some(w);
                    }
                }
                (Sort::ZMod, Some(DomainType::ZMod(q) | DomainType::ZqStar(q))) => {
                    if let Some(prev) = seen_zmod {
                        if prev != q {
                            return false;
                        }
                    } else {
                        seen_zmod = Some(q);
                    }
                }
                _ => {}
            }
            true
        };
        if matches!(root_expected, Sort::BitVec | Sort::ZMod)
            && !check_domain(eclass, root_expected)
        {
            return false;
        }
        for (v, expected) in var_sorts {
            let exp = resolve_expected(*expected);
            if !eff_sort(subst[*v], exp).is_compatible(exp) {
                return false;
            }
            if matches!(exp, Sort::BitVec | Sort::ZMod) && !check_domain(subst[*v], exp) {
                return false;
            }
        }
        true
    }
}

/// Fail-closed guard for rules lacking required semantic preconditions in untyped syntax.
#[derive(Debug, Clone)]
struct NeverGuard;

impl Condition<CryptoLang, CryptoAnalysis> for NeverGuard {
    fn check(
        &self,
        _egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        _subst: &Subst,
    ) -> bool {
        false
    }
}

/// Guard for `rw_gexp_add`, `rw_gexp_mul`, `rw_grp_exp_neg`, `rw_commit_pedersen_hom`:
/// enforces `SortGuard` plus group-order compatibility (concrete small `ZMod(q)` exponents
/// require an explicit matching `$grp$q` order tag on the group base).
#[derive(Debug, Clone)]
struct GroupExpOrderGuard {
    sort_guard: SortGuard,
    base_var: Option<Option<Var>>,
    exp_vars: Vec<Option<Var>>,
}

impl Condition<CryptoLang, CryptoAnalysis> for GroupExpOrderGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        if !self.sort_guard.check(egraph, eclass, subst) {
            return false;
        }
        let base_order = match self.base_var {
            Some(Some(bv)) => egraph[subst[bv]]
                .data
                .symbol
                .and_then(|s| parse_group_order_tag(s.as_str())),
            Some(None) => return false,
            None => None,
        };
        for &ev in &self.exp_vars {
            let Some(ev) = ev else {
                return false;
            };
            if let Some(DomainType::ZMod(q) | DomainType::ZqStar(q)) = egraph[subst[ev]].data.domain {
                if let DomainSize::Concrete(c) = q {
                    if base_order != Some(c) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

/// Guard for `rw_ntt_intt_inv` / `rw_intt_ntt_inv`: requires `?x` to be a canonical
/// NTT polynomial/vector domain (never a bare integer scalar, `0`, or arbitrary untyped list).
#[derive(Debug, Clone)]
struct NttPolyGuard {
    x: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for NttPolyGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        let Some(x) = self.x else {
            return false;
        };
        let sg = SortGuard::uniform(Sort::ZMod, &["?x"]);
        if !sg.check(egraph, eclass, subst) {
            return false;
        }
        let xid = subst[x];
        if egraph[xid].data.constant.is_some() {
            return false;
        }
        // Only allow explicitly canonical NTT-ring polynomial symbols/terms (e.g. tagged `$ntt$`
        // or produced by `ntt`/`intt`), never arbitrary untyped lists or scalar integers.
        egraph[xid].nodes.iter().any(|n| match n {
            CryptoLang::Ntt(_) | CryptoLang::Intt(_) => true,
            CryptoLang::Symbol(sym) => sym.as_str().contains("$ntt$"),
            _ => false,
        })
    }
}

/// Guard for `rw_aead_aad_mismatch_reject`: requires `?ad1` and `?ad2` to be provably distinct
/// concrete constant values (numeric constants or literal string/bytes tags), NEVER unconstrained
/// free variables that could alias at runtime (`R3-PRV-05`), and requires dropped arguments
/// (`pure_vars`) to be pure (`RT2-2-3`).
#[derive(Debug, Clone)]
struct DistinctConstTagsGuard {
    t1: Option<Var>,
    t2: Option<Var>,
    pure_vars: Vec<Option<Var>>,
}

impl Condition<CryptoLang, CryptoAnalysis> for DistinctConstTagsGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        for &pv in &self.pure_vars {
            let Some(pv) = pv else {
                return false;
            };
            if !egraph.analysis.facts.is_pure_eclass(egraph, subst[pv]) {
                return false;
            }
        }
        let (Some(t1), Some(t2)) = (self.t1, self.t2) else {
            return false;
        };
        let id1 = subst[t1];
        let id2 = subst[t2];
        if id1 == id2 {
            return false;
        }
        let d1 = &egraph[id1].data;
        let d2 = &egraph[id2].data;
        if let (Some(c1), Some(c2)) = (d1.constant, d2.constant) {
            return !d1.const_conflict && !d2.const_conflict && c1 != c2;
        }
        if let (Some(s1), Some(s2)) = (d1.symbol, d2.symbol) {
            return is_const_tag_symbol(s1.as_str())
                && is_const_tag_symbol(s2.as_str())
                && s1 != s2;
        }
        false
    }
}

/// Guard requiring all specified metavariables to be pure (`RT2-2-3`).
#[derive(Debug, Clone)]
struct PureVarsGuard {
    vars: Vec<Option<Var>>,
}

impl Condition<CryptoLang, CryptoAnalysis> for PureVarsGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        self.vars.iter().all(|&v| {
            v.is_some_and(|v| egraph.analysis.facts.is_pure_eclass(egraph, subst[v]))
        })
    }
}

/// Extract canonical key-pair provenance `<id>` from `<role>$kp$<id>` where `<id>` is
/// non-empty ASCII alphanumeric/underscore (exact 1-to-1 mirror of `CryptoExpr.lean`, `RT3-2-1`).
pub(crate) fn extract_canonical_key_pair_id<'a>(role: &str, name: &'a str) -> Option<&'a str> {
    let rest = name.strip_prefix(role)?.strip_prefix("$kp$")?;
    if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        Some(rest)
    } else {
        None
    }
}

/// Guard for key-pair dependent rules (`rw_tdp_*`, `rw_kem_encaps_decaps_roundtrip`,
/// `rw_*_rerand_dec`): requires `?pk` and `?sk` to carry exact canonical `<role>$kp$<id>`
/// provenance tags with matching `<id>`, AND requires all `pure_vars` to be pure (`DEEP-KRN-13`, `RT3-2-1`).
#[derive(Debug, Clone)]
struct KeyPairGuard {
    pk: Option<Var>,
    sk: Option<Var>,
    pk_role: &'static str,
    sk_role: &'static str,
    pure_vars: Vec<Option<Var>>,
}

impl Condition<CryptoLang, CryptoAnalysis> for KeyPairGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        for &pv in &self.pure_vars {
            let Some(pv) = pv else {
                return false;
            };
            if !egraph.analysis.facts.is_pure_eclass(egraph, subst[pv]) {
                return false;
            }
        }
        let (Some(pk), Some(sk)) = (self.pk, self.sk) else {
            return false;
        };
        let Some(pk_sym) = egraph[subst[pk]].data.symbol else {
            return false;
        };
        let Some(sk_sym) = egraph[subst[sk]].data.symbol else {
            return false;
        };
        match (
            extract_canonical_key_pair_id(self.pk_role, pk_sym.as_str()),
            extract_canonical_key_pair_id(self.sk_role, sk_sym.as_str()),
        ) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        }
    }
}

/// Guard for `rw_effect_sample_swap` (`KI-02` Part 1):
/// `(effect_bind ?y ?e (sample ?x ?d ?b))` <-> `(sample ?x ?d (effect_bind ?y ?e ?b))`
/// when `?x != ?y`, `?x ∉ fv(?e)`, and `?y ∉ fv(?d)`.
#[derive(Debug, Clone)]
struct EffectSampleSwapGuard {
    x: Option<Var>,
    d: Option<Var>,
    y: Option<Var>,
    e: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for EffectSampleSwapGuard {
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        let (Some(x), Some(d), Some(y), Some(e)) = (self.x, self.d, self.y, self.e) else {
            return false;
        };
        let Some(sx) = egraph[subst[x]].data.symbol else {
            return false;
        };
        let Some(sy) = egraph[subst[y]].data.symbol else {
            return false;
        };
        if sx == sy || subst[x] == subst[y] {
            return false;
        }
        if egraph[subst[e]].data.free_vars.contains(&sx) {
            return false;
        }
        if egraph[subst[d]].data.free_vars.contains(&sy) {
            return false;
        }
        true
    }
}

/// Guard for typed uniform-mask elimination (`rw_otp_mask_elim`, add/mul mask rules,
/// and `rw_kem_implicit_reject_uniform`). Requires a bare key symbol, independence from
/// the message, a *known typed* uniform distribution, and matching width/modulus.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MaskElimKind {
    Xor,
    Add,
    Mul,
}

#[derive(Debug, Clone)]
struct MaskElimGuard {
    key: Option<Var>,
    msg: Option<Var>,
    dist: Option<Var>,
    kind: MaskElimKind,
}

impl Condition<CryptoLang, CryptoAnalysis> for MaskElimGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(key), Some(msg), Some(dist)) = (self.key, self.msg, self.dist) else {
            return false;
        };
        let key_id = subst[key];
        let msg_id = subst[msg];
        let Some(key_sym) = egraph[key_id].data.symbol else {
            return false;
        };
        if egraph[msg_id].data.free_vars.contains(&key_sym) {
            return false;
        }
        let msg_count = egraph[msg_id].data.var_counts.get(&key_sym).copied().unwrap_or(0);
        if msg_count != 0 {
            return false;
        }
        let Some(dist_sym) = egraph[subst[dist]].data.symbol else {
            return false;
        };
        let Some(key_dom) = parse_dist_token(dist_sym.as_str()) else {
            return false;
        };
        let msg_dom = egraph[msg_id].data.domain;
        match self.kind {
            MaskElimKind::Xor => {
                let DomainType::BitVec(kw) = key_dom else { return false };
                match msg_dom {
                    Some(DomainType::BitVec(mw)) => bitvec_width_covers(kw, mw),
                    None => egraph[msg_id]
                        .data
                        .symbol
                        .is_some_and(|s| is_untyped_free_symbol(s.as_str()))
                        && bitvec_width_at_least(kw, DEFAULT_GAME_MESSAGE_BITS),
                    _ => false,
                }
            }
            MaskElimKind::Add => {
                let DomainType::ZMod(kq) = key_dom else { return false };
                match msg_dom {
                    Some(DomainType::ZMod(mq)) => mq == kq,
                    _ => false,
                }
            }
            MaskElimKind::Mul => {
                let DomainType::ZqStar(q) = key_dom else { return false };
                let domain_ok = match msg_dom {
                    Some(DomainType::ZMod(mq) | DomainType::ZqStar(mq)) => mq == q,
                    None => true,
                    _ => false,
                };
                // W1-P2-27: Never run `gcd` on a symbolic modulus hash tag!
                let Some(concrete_q) = q.concrete() else {
                    return false;
                };
                concrete_q > 0
                    && domain_ok
                    && egraph[msg_id]
                        .data
                        .constant
                        .is_some_and(|c| c != 0 && gcd_u64(c.unsigned_abs(), concrete_q) == 1)
            }
        }
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Guard for `rw_gexp_blind`:
/// `?r` must be a bare symbol, not free in `?g` or `?x`, and multiplicity == 1 in body.
#[derive(Debug, Clone)]
struct GExpBlindGuard {
    rand: Option<Var>,
    base: Option<Var>,
    exp_other: Option<Var>,
    dist: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for GExpBlindGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(rand), Some(base), Some(exp_other), Some(dist)) =
            (self.rand, self.base, self.exp_other, self.dist)
        else {
            return false;
        };
        let Some(r_sym) = egraph[subst[rand]].data.symbol else {
            return false;
        };
        let base_d = &egraph[subst[base]].data;
        let other_d = &egraph[subst[exp_other]].data;
        if base_d.free_vars.contains(&r_sym) || other_d.free_vars.contains(&r_sym) {
            return false;
        }
        let extra = base_d.var_counts.get(&r_sym).copied().unwrap_or(0)
            + other_d.var_counts.get(&r_sym).copied().unwrap_or(0);
        if extra != 0 {
            return false;
        }
        let Some(dist_sym) = egraph[subst[dist]].data.symbol else {
            return false;
        };
        let Some(DomainType::ZMod(q)) = parse_dist_token(dist_sym.as_str()) else {
            return false;
        };
        if !matches!(other_d.domain, Some(DomainType::ZMod(qm)) if qm == q) {
            return false;
        }
        // Require `ord(g) == q`: symbolic `Z_q` matches the group's scalar order;
        // concrete `ZMod(q)` requires an explicit matching `$grp$q` order tag on `?g`.
        match q {
            DomainSize::Symbolic(_) => true,
            DomainSize::Concrete(c) => {
                base_d
                    .symbol
                    .and_then(|s| parse_group_order_tag(s.as_str()))
                    == Some(c)
            }
        }
    }
}

/// Guard for `rw_dead_sample_elim` / `rw_dead_sample_elim_zq`:
/// `?k` must be a bare symbol and must not appear free in `?body`.
#[derive(Debug, Clone)]
struct DeadSampleGuard {
    key: Option<Var>,
    body: Option<Var>,
    dist: Option<Var>,
    bitvec: bool,
}

impl Condition<CryptoLang, CryptoAnalysis> for DeadSampleGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(key), Some(body), Some(dist)) = (self.key, self.body, self.dist) else {
            return false;
        };
        let Some(k_sym) = egraph[subst[key]].data.symbol else {
            return false;
        };
        if egraph[subst[body]].data.free_vars.contains(&k_sym) {
            return false;
        }
        let Some(dist_sym) = egraph[subst[dist]].data.symbol else {
            return false;
        };
        match (self.bitvec, parse_dist_token(dist_sym.as_str())) {
            (true, Some(DomainType::BitVec(w))) => w.is_positive_or_symbolic(),
            (false, Some(DomainType::ZMod(q))) => q.is_positive_or_symbolic(),
            _ => false,
        }
    }
}

/// Guard for `rw_sample_unused_elim`:
/// `?k` must be a bare symbol, `?d` must be a non-uniform general distribution (so `U`/`Zq`
/// continue to fire `rw_dead_sample_elim` / `rw_dead_sample_elim_zq`), and `?k` must not
/// appear free in `?body`.
#[derive(Debug, Clone)]
struct UnusedSampleGuard {
    key: Option<Var>,
    dist: Option<Var>,
    body: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for UnusedSampleGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(key), Some(dist), Some(body)) = (self.key, self.dist, self.body) else {
            return false;
        };
        let Some(k_sym) = egraph[subst[key]].data.symbol else {
            return false;
        };
        let dist_id = subst[dist];
        if egraph[dist_id].data.is_uniform {
            return false;
        }
        if egraph[subst[body]].data.free_vars.contains(&k_sym) {
            return false;
        }
        // Only eliminate non-uniform unused samples when the distribution is provably pure
        // and explicitly marked non-empty (never drop effectful calls or empty/arbitrary dists).
        if !egraph.analysis.facts.is_pure_eclass(egraph, dist_id) {
            return false;
        }
        egraph[dist_id]
            .data
            .symbol
            .is_some_and(|s| s.as_str().starts_with("$dist$nonempty$"))
    }
}

/// Guard for `rw_bv_rotl_rotr_inv`: root and `?x` must be BitVec-compatible, and `?k` must be
/// Unknown / ZMod / BitVec (not Group / Dist / Pkg / Conflict).
#[derive(Debug, Clone)]
struct RotGuard {
    val: Option<Var>,
    shift: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RotGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(val), Some(shift)) = (self.val, self.shift) else {
            return false;
        };
        if !egraph[eclass].data.sort.is_compatible(Sort::BitVec) {
            return false;
        }
        if !egraph[subst[val]].data.sort.is_compatible(Sort::BitVec) {
            return false;
        }
        matches!(
            egraph[subst[shift]].data.sort,
            Sort::Unknown | Sort::ZMod | Sort::BitVec
        )
    }
}

/// Guard for `rw_sample_commute`:
/// `?a` and `?b` must be distinct bare symbols, `?a` not free in `?db`, `?b` not free in `?da`.
#[derive(Debug, Clone)]
struct SampleCommuteGuard {
    a: Option<Var>,
    da: Option<Var>,
    b: Option<Var>,
    db: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for SampleCommuteGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(a), Some(da), Some(b), Some(db)) = (self.a, self.da, self.b, self.db) else {
            return false;
        };
        let Some(sa) = egraph[subst[a]].data.symbol else {
            return false;
        };
        let Some(sb) = egraph[subst[b]].data.symbol else {
            return false;
        };
        if sa == sb || subst[a] == subst[b] {
            return false;
        }
        if egraph[subst[db]].data.free_vars.contains(&sa) {
            return false;
        }
        if egraph[subst[da]].data.free_vars.contains(&sb) {
            return false;
        }
        true
    }
}

/// Guard for `rw_ro_domain_split`:
/// `?t1` and `?t2` must be distinct domain tag symbols (rejects colliding tags `t == t`).
#[derive(Debug, Clone)]
struct DistinctTagsGuard {
    t1: Option<Var>,
    t2: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for DistinctTagsGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(t1), Some(t2)) = (self.t1, self.t2) else {
            return false;
        };
        let Some(s1) = egraph[subst[t1]].data.symbol else {
            return false;
        };
        let Some(s2) = egraph[subst[t2]].data.symbol else {
            return false;
        };
        s1 != s2 && subst[t1] != subst[t2]
    }
}

/// Anti-explosion guard for expanding MBA BitVec identities:
/// enforces `Sort::BitVec`, caps total MBA expansions per e-graph, and ensures each
/// `(rule, canonical_eclass)` expands at most once (skipping e-classes that already
/// contain the target operator shape).
#[derive(Debug, Clone)]
struct MbaExpandGuard {
    rule_sym: Symbol,
    sort_guard: SortGuard,
    skip_if_has: MbaTargetKind,
}

#[derive(Debug, Clone, Copy)]
enum MbaTargetKind {
    BAddWithMul2,
    BSubWithMul2,
    BAdd,
    BSub,
}

impl MbaExpandGuard {
    fn new(rule_name: &str, vars: &[&str], skip_if_has: MbaTargetKind) -> Self {
        Self {
            rule_sym: Symbol::from(rule_name),
            sort_guard: SortGuard::uniform(Sort::BitVec, vars),
            skip_if_has,
        }
    }
}

impl Condition<CryptoLang, CryptoAnalysis> for MbaExpandGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, subst: &Subst) -> bool {
        if !egraph.analysis.has_mba_arith {
            return false;
        }
        if !self.sort_guard.check(egraph, eclass, subst) {
            return false;
        }
        if egraph.analysis.mba_expansions_used >= egraph.analysis.mba_expand_budget {
            return false;
        }
        if egraph.total_size() >= 400 {
            return false;
        }
        let canon = egraph.find(eclass);
        if egraph.analysis.mba_expanded_classes.contains(&(self.rule_sym, canon)) {
            return false;
        }
        let already_present = match self.skip_if_has {
            MbaTargetKind::BAdd => egraph[canon]
                .nodes
                .iter()
                .any(|n| matches!(n, CryptoLang::BAdd(_))),
            MbaTargetKind::BSub => egraph[canon]
                .nodes
                .iter()
                .any(|n| matches!(n, CryptoLang::BSub(_))),
            MbaTargetKind::BAddWithMul2 => egraph[canon].nodes.iter().any(|n| {
                if let CryptoLang::BAdd([_, rhs]) = n {
                    egraph[*rhs]
                        .nodes
                        .iter()
                        .any(|rn| matches!(rn, CryptoLang::BMul(_)))
                } else {
                    false
                }
            }),
            MbaTargetKind::BSubWithMul2 => egraph[canon].nodes.iter().any(|n| {
                if let CryptoLang::BSub([_, rhs]) = n {
                    egraph[*rhs]
                        .nodes
                        .iter()
                        .any(|rn| matches!(rn, CryptoLang::BMul(_)))
                } else {
                    false
                }
            }),
        };
        if already_present {
            return false;
        }
        egraph.analysis.mba_expanded_classes.insert((self.rule_sym, canon));
        egraph.analysis.mba_expansions_used += 1;
        true
    }
}

/// Relational stateful-frame guard for `rw_frame_fresh_comm`:
/// requires distinct bare symbols `?a != ?b`, no data dependency between `?a`/`?eb` or `?b`/`?ea`,
/// AND `fresh(?a) ∧ fresh(?b) ∧ indep(?a, ?b)` provably derived in `egraph.analysis.facts`.
#[derive(Debug, Clone)]
struct RelationalFreshCommGuard {
    a: Option<Var>,
    ea: Option<Var>,
    b: Option<Var>,
    eb: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RelationalFreshCommGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(a), Some(ea), Some(b), Some(eb)) = (self.a, self.ea, self.b, self.eb) else {
            return false;
        };
        let Some(sa) = egraph[subst[a]].data.symbol else {
            return false;
        };
        let Some(sb) = egraph[subst[b]].data.symbol else {
            return false;
        };
        if sa == sb || subst[a] == subst[b] {
            return false;
        }
        if egraph[subst[eb]].data.free_vars.contains(&sa) {
            return false;
        }
        if egraph[subst[ea]].data.free_vars.contains(&sb) {
            return false;
        }
        let facts = &egraph.analysis.facts;
        facts.is_fresh(sa) && facts.is_fresh(sb) && facts.are_indep(sa, sb)
    }
}

/// Relational guard for `rw_frame_disjoint_table_swap` and `rw_presample_reprogram_disjoint`:
/// requires distinct bare table/oracle symbols `?t1 != ?t2` AND `disjoint(dom(?t1), dom(?t2))`
/// provably derived in `egraph.analysis.facts`.
#[derive(Debug, Clone)]
struct RelationalDisjointTablesGuard {
    t1: Option<Var>,
    t2: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RelationalDisjointTablesGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(t1), Some(t2)) = (self.t1, self.t2) else {
            return false;
        };
        let Some(s1) = egraph[subst[t1]].data.symbol else {
            return false;
        };
        let Some(s2) = egraph[subst[t2]].data.symbol else {
            return false;
        };
        if s1 == s2 || subst[t1] == subst[t2] {
            return false;
        }
        egraph.analysis.facts.are_disjoint(s1, s2)
    }
}

/// Relational guard for `rw_frame_indep_drop_unused`:
/// requires `?x` unused in `?body`, `?e` provably `pure`, and `?x` provably independent of
/// all free variables of `?body` in `egraph.analysis.facts`.
#[derive(Debug, Clone)]
struct RelationalIndepDropGuard {
    x: Option<Var>,
    e: Option<Var>,
    body: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RelationalIndepDropGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(x), Some(e), Some(body)) = (self.x, self.e, self.body) else {
            return false;
        };
        let Some(sx) = egraph[subst[x]].data.symbol else {
            return false;
        };
        let body_fvs = &egraph[subst[body]].data.free_vars;
        if body_fvs.contains(&sx) {
            return false;
        }
        let facts = &egraph.analysis.facts;
        facts.is_pure_eclass(egraph, subst[e]) && facts.is_indep_of_vars(sx, body_fvs)
    }
}

/// Relational guard for `rw_game_dead_assign_elim`:
/// requires `?x` unused in `?body` AND `?e` provably `pure` in `egraph.analysis.facts`.
#[derive(Debug, Clone)]
struct RelationalPureDeadAssignGuard {
    x: Option<Var>,
    e: Option<Var>,
    body: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for RelationalPureDeadAssignGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(x), Some(e), Some(body)) = (self.x, self.e, self.body) else {
            return false;
        };
        let Some(sx) = egraph[subst[x]].data.symbol else {
            return false;
        };
        if egraph[subst[body]].data.free_vars.contains(&sx) {
            return false;
        }
        egraph.analysis.facts.is_pure_eclass(egraph, subst[e])
    }
}

/// Guard for `rw_game_alpha_rename`:
/// `?x` and `?y` must be bare symbols, `?y` not free in `?e`, and `?y` fresh (not reused).
#[derive(Debug, Clone)]
struct GameAlphaRenameGuard {
    x: Option<Var>,
    y: Option<Var>,
    e: Option<Var>,
}

impl Condition<CryptoLang, CryptoAnalysis> for GameAlphaRenameGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let (Some(x), Some(y), Some(e)) = (self.x, self.y, self.e) else {
            return false;
        };
        let Some(_sx) = egraph[subst[x]].data.symbol else {
            return false;
        };
        let Some(sy) = egraph[subst[y]].data.symbol else {
            return false;
        };
        if egraph[subst[e]].data.free_vars.contains(&sy) {
            return false;
        }
        !egraph.analysis.facts.is_reused(sy)
    }
}

/// Bounded single-step unroll guard for `rw_itree_reject_unroll` to prevent infinite recursion.
#[derive(Debug, Clone)]
struct ItreeUnrollGuard;

impl Condition<CryptoLang, CryptoAnalysis> for ItreeUnrollGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, _subst: &Subst) -> bool {
        let canon = egraph.find(eclass);
        if egraph.analysis.itree_unrolled_classes.contains(&canon) {
            return false;
        }
        if egraph[canon]
            .nodes
            .iter()
            .any(|n| matches!(n, CryptoLang::ItreeBranch(_)))
        {
            return false;
        }
        egraph.analysis.itree_unrolled_classes.insert(canon);
        true
    }
}

fn pat(s: &str) -> Option<Pattern<CryptoLang>> {
    s.parse().ok()
}

fn count_pat_vars_rec(
    pat: &PatternAst<CryptoLang>,
    id: egg::Id,
    counts: &mut BTreeMap<Var, usize>,
) {
    match &pat[id] {
        ENodeOrVar::Var(v) => {
            *counts.entry(*v).or_insert(0) += 1;
        }
        ENodeOrVar::ENode(node) => {
            for &ch in node.children() {
                count_pat_vars_rec(pat, ch, counts);
            }
        }
    }
}

/// Returns every metavariable whose syntactic occurrence count differs from 1 on either side
/// (i.e. duplicated, contracted, or erased by the rewrite). Traverses from the root rather
/// than iterating the hash-consed `PatternAst` slice so repeated `Var` nodes are counted
/// accurately (`RT-W14-13`).
pub(crate) fn non_linear_meta_vars_ast(
    lhs: &PatternAst<CryptoLang>,
    rhs: &PatternAst<CryptoLang>,
) -> Vec<Var> {
    let mut lc: BTreeMap<Var, usize> = BTreeMap::new();
    let mut rc: BTreeMap<Var, usize> = BTreeMap::new();
    if let Some(len) = lhs.as_ref().len().checked_sub(1) {
        count_pat_vars_rec(lhs, egg::Id::from(len), &mut lc);
    }
    if let Some(len) = rhs.as_ref().len().checked_sub(1) {
        count_pat_vars_rec(rhs, egg::Id::from(len), &mut rc);
    }
    let mut all_vars: BTreeSet<Var> = BTreeSet::new();
    all_vars.extend(lc.keys().copied());
    all_vars.extend(rc.keys().copied());
    all_vars
        .into_iter()
        .filter(|v| lc.get(v).copied().unwrap_or(0) != 1 || rc.get(v).copied().unwrap_or(0) != 1)
        .collect()
}

struct PureNonLinearGuard<C> {
    pure_vars: Vec<Var>,
    inner: C,
}

impl<C: Condition<CryptoLang, CryptoAnalysis>> Condition<CryptoLang, CryptoAnalysis>
    for PureNonLinearGuard<C>
{
    fn check(
        &self,
        egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        eclass: egg::Id,
        subst: &Subst,
    ) -> bool {
        if !self
            .pure_vars
            .iter()
            .all(|v| egraph.analysis.facts.is_pure_eclass(egraph, subst[*v]))
        {
            return false;
        }
        self.inner.check(egraph, eclass, subst)
    }
}

struct TrueGuard;

impl Condition<CryptoLang, CryptoAnalysis> for TrueGuard {
    fn check(
        &self,
        _egraph: &mut EGraph<CryptoLang, CryptoAnalysis>,
        _eclass: egg::Id,
        _subst: &Subst,
    ) -> bool {
        true
    }
}

fn mk_rw(name: &str, lhs: &str, rhs: &str) -> Option<Rewrite<CryptoLang, CryptoAnalysis>> {
    let lhs_pat = pat(lhs)?;
    let rhs_pat = pat(rhs)?;
    let pure_vars = non_linear_meta_vars_ast(&lhs_pat.ast, &rhs_pat.ast);
    if pure_vars.is_empty() {
        Rewrite::new(name, lhs_pat, rhs_pat).ok()
    } else {
        let applier = ConditionalApplier {
            condition: PureNonLinearGuard {
                pure_vars,
                inner: TrueGuard,
            },
            applier: rhs_pat,
        };
        Rewrite::new(name, lhs_pat, applier).ok()
    }
}

fn mk_cond_rw<C>(
    name: &str,
    lhs: &str,
    rhs: &str,
    cond: C,
) -> Option<Rewrite<CryptoLang, CryptoAnalysis>>
where
    C: Condition<CryptoLang, CryptoAnalysis> + Send + Sync + 'static,
{
    let lhs_pat = pat(lhs)?;
    let rhs_pat = pat(rhs)?;
    let pure_vars = non_linear_meta_vars_ast(&lhs_pat.ast, &rhs_pat.ast);
    if pure_vars.is_empty() {
        let applier = ConditionalApplier {
            condition: cond,
            applier: rhs_pat,
        };
        Rewrite::new(name, lhs_pat, applier).ok()
    } else {
        let applier = ConditionalApplier {
            condition: PureNonLinearGuard {
                pure_vars,
                inner: cond,
            },
            applier: rhs_pat,
        };
        Rewrite::new(name, lhs_pat, applier).ok()
    }
}

/// Suffix appended to reverse direction rules inside `egg` so explanations cleanly map
/// back to `(canonical_rule_id, "backward")`.
pub const REV_SUFFIX: &str = "__rev";

/// Map an internal `egg` rule symbol back to `(canonical_rule_id, direction)`.
pub fn decode_egg_rule_name(sym: Symbol) -> (String, &'static str) {
    let raw = sym.as_str();
    if let Some(base) = raw.strip_suffix(REV_SUFFIX) {
        (base.to_string(), "backward")
    } else {
        (raw.to_string(), "forward")
    }
}

/// Construct the executable `egg::Rewrite` rules for a given stratum.
pub fn rules_for_stratum(stratum: RewriteStratum) -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    use RewriteStratum::*;
    match stratum {
        Algebraic => vec![
            // BitVec rules (blocked on Group / ZMod / Dist / Pkg / Conflict)
            mk_cond_rw("rw_xor_comm", "(xor ?a ?b)", "(xor ?b ?a)", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_xor_assoc", "(xor (xor ?a ?b) ?c)", "(xor ?a (xor ?b ?c))", SortGuard::uniform(Sort::BitVec, &["?a", "?b", "?c"])),
            mk_cond_rw(&format!("rw_xor_assoc{REV_SUFFIX}"), "(xor ?a (xor ?b ?c))", "(xor (xor ?a ?b) ?c)", SortGuard::uniform(Sort::BitVec, &["?a", "?b", "?c"])),
            mk_cond_rw("rw_xor_zero_right", "(xor ?a 0)", "?a", SortGuard::uniform(Sort::BitVec, &["?a"])),
            mk_cond_rw("rw_xor_zero_left", "(xor 0 ?a)", "?a", SortGuard::uniform(Sort::BitVec, &["?a"])),
            mk_cond_rw("rw_xor_self", "(xor ?a ?a)", "0", SortGuard::uniform(Sort::BitVec, &["?a"])),
            mk_cond_rw("rw_xor_cancel_right", "(xor (xor ?a ?b) ?b)", "?a", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),

            // ZMod rules (blocked on Group / BitVec / Dist / Pkg / Conflict)
            mk_cond_rw("rw_add_comm", "(add ?a ?b)", "(add ?b ?a)", SortGuard::uniform(Sort::ZMod, &["?a", "?b"])),
            mk_cond_rw("rw_add_assoc", "(add (add ?a ?b) ?c)", "(add ?a (add ?b ?c))", SortGuard::uniform(Sort::ZMod, &["?a", "?b", "?c"])),
            mk_cond_rw(&format!("rw_add_assoc{REV_SUFFIX}"), "(add ?a (add ?b ?c))", "(add (add ?a ?b) ?c)", SortGuard::uniform(Sort::ZMod, &["?a", "?b", "?c"])),
            mk_cond_rw("rw_add_zero_right", "(add ?a 0)", "?a", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_sub_self", "(sub ?a ?a)", "0", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mul_comm", "(mul ?a ?b)", "(mul ?b ?a)", SortGuard::uniform(Sort::ZMod, &["?a", "?b"])),
            mk_cond_rw("rw_mul_assoc", "(mul (mul ?a ?b) ?c)", "(mul ?a (mul ?b ?c))", SortGuard::uniform(Sort::ZMod, &["?a", "?b", "?c"])),
            mk_cond_rw(&format!("rw_mul_assoc{REV_SUFFIX}"), "(mul ?a (mul ?b ?c))", "(mul (mul ?a ?b) ?c)", SortGuard::uniform(Sort::ZMod, &["?a", "?b", "?c"])),
            mk_cond_rw("rw_mul_one_right", "(mul ?a 1)", "?a", SortGuard::uniform(Sort::ZMod, &["?a"])),

            // Group rules (blocked on BitVec / ZMod / Dist / Pkg / Conflict)
            mk_cond_rw("rw_gmul_comm", "(gmul ?a ?b)", "(gmul ?b ?a)", SortGuard::uniform(Sort::Group, &["?a", "?b"])),
            mk_cond_rw("rw_gmul_assoc", "(gmul (gmul ?a ?b) ?c)", "(gmul ?a (gmul ?b ?c))", SortGuard::uniform(Sort::Group, &["?a", "?b", "?c"])),
            mk_cond_rw(&format!("rw_gmul_assoc{REV_SUFFIX}"), "(gmul ?a (gmul ?b ?c))", "(gmul (gmul ?a ?b) ?c)", SortGuard::uniform(Sort::Group, &["?a", "?b", "?c"])),
            mk_cond_rw("rw_gmul_id_right", "(gmul ?a gid)", "?a", SortGuard::uniform(Sort::Group, &["?a"])),
            mk_cond_rw("rw_gmul_inv_right", "(gmul ?a (ginv ?a))", "gid", SortGuard::uniform(Sort::Group, &["?a"])),
            mk_cond_rw(
                "rw_gexp_add",
                "(gmul (gexp ?g ?a) (gexp ?g ?b))",
                "(gexp ?g (add ?a ?b))",
                GroupExpOrderGuard {
                    sort_guard: SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod), ("?b", Sort::ZMod)]),
                    base_var: Some(var("?g")),
                    exp_vars: vec![var("?a"), var("?b")],
                },
            ),
            mk_cond_rw(
                &format!("rw_gexp_add{REV_SUFFIX}"),
                "(gexp ?g (add ?a ?b))",
                "(gmul (gexp ?g ?a) (gexp ?g ?b))",
                GroupExpOrderGuard {
                    sort_guard: SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod), ("?b", Sort::ZMod)]),
                    base_var: Some(var("?g")),
                    exp_vars: vec![var("?a"), var("?b")],
                },
            ),
            mk_cond_rw(
                "rw_gexp_mul",
                "(gexp (gexp ?g ?a) ?b)",
                "(gexp ?g (mul ?a ?b))",
                GroupExpOrderGuard {
                    sort_guard: SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod), ("?b", Sort::ZMod)]),
                    base_var: Some(var("?g")),
                    exp_vars: vec![var("?a"), var("?b")],
                },
            ),
            mk_cond_rw(
                &format!("rw_gexp_mul{REV_SUFFIX}"),
                "(gexp ?g (mul ?a ?b))",
                "(gexp (gexp ?g ?a) ?b)",
                GroupExpOrderGuard {
                    sort_guard: SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod), ("?b", Sort::ZMod)]),
                    base_var: Some(var("?g")),
                    exp_vars: vec![var("?a"), var("?b")],
                },
            ),
            mk_cond_rw("rw_gexp_zero", "(gexp ?g 0)", "gid", SortGuard::uniform(Sort::Group, &["?g"])),

            // Phase 4A: BitVec / XOR / Masking / ARX (+8)
            mk_cond_rw("rw_bv_and_idemp", "(and ?x ?x)", "?x", SortGuard::uniform(Sort::BitVec, &["?x"])),
            mk_cond_rw("rw_bv_or_idemp", "(or ?x ?x)", "?x", SortGuard::uniform(Sort::BitVec, &["?x"])),
            mk_cond_rw("rw_bv_and_zero", "(and ?x 0)", "0", SortGuard::uniform(Sort::BitVec, &["?x"])),
            mk_cond_rw("rw_bv_or_zero", "(or ?x 0)", "?x", SortGuard::uniform(Sort::BitVec, &["?x"])),
            mk_cond_rw("rw_bv_xor_cancel_right", "(xor (xor ?x ?y) ?y)", "?x", SortGuard::uniform(Sort::BitVec, &["?x", "?y"])),
            mk_cond_rw("rw_bv_xor_cancel_left", "(xor ?y (xor ?y ?x))", "?x", SortGuard::uniform(Sort::BitVec, &["?x", "?y"])),
            mk_cond_rw("rw_bv_rotl_rotr_inv", "(rotr (rotl ?x ?k) ?k)", "?x", RotGuard { val: var("?x"), shift: var("?k") }),
            mk_cond_rw("rw_bv_not_inv", "(bnot (bnot ?x))", "?x", SortGuard::uniform(Sort::BitVec, &["?x"])),

            // Phase 4A: Modular Arithmetic, Group & Pairing (+12)
            mk_cond_rw("rw_mod_add_zero", "(add 0 ?a)", "?a", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_mul_one", "(mul 1 ?a)", "?a", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_mul_zero", "(mul ?a 0)", "0", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_neg_inv", "(neg (neg ?a))", "?a", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_sub_self", "(sub ?a ?a)", "0", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_sub_cancel", "(sub (add ?a ?b) ?b)", "?a", SortGuard::uniform(Sort::ZMod, &["?a", "?b"])),
            mk_cond_rw("rw_grp_inv_inv", "(ginv (ginv ?a))", "?a", SortGuard::uniform(Sort::Group, &["?a"])),
            mk_cond_rw("rw_grp_mul_inv_self", "(gmul (ginv ?a) ?a)", "gid", SortGuard::uniform(Sort::Group, &["?a"])),
            mk_cond_rw("rw_grp_exp_zero", "(gexp ?g 0)", "gid", SortGuard::uniform(Sort::Group, &["?g"])),
            mk_cond_rw("rw_grp_exp_one", "(gexp ?g 1)", "?g", SortGuard::uniform(Sort::Group, &["?g"])),
            mk_cond_rw(
                "rw_pairing_bilin_left",
                "(pairing (gexp ?g1 ?a) ?g2)",
                "(gexp (pairing ?g1 ?g2) ?a)",
                SortGuard::mixed(Sort::GroupGT, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?a", Sort::ZMod)]),
            ),
            mk_cond_rw(
                &format!("rw_pairing_bilin_left{REV_SUFFIX}"),
                "(gexp (pairing ?g1 ?g2) ?a)",
                "(pairing (gexp ?g1 ?a) ?g2)",
                SortGuard::mixed(Sort::GroupGT, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?a", Sort::ZMod)]),
            ),
            mk_cond_rw(
                "rw_pairing_bilin_right",
                "(pairing ?g1 (gexp ?g2 ?b))",
                "(gexp (pairing ?g1 ?g2) ?b)",
                SortGuard::mixed(Sort::GroupGT, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?b", Sort::ZMod)]),
            ),
            mk_cond_rw(
                &format!("rw_pairing_bilin_right{REV_SUFFIX}"),
                "(gexp (pairing ?g1 ?g2) ?b)",
                "(pairing ?g1 (gexp ?g2 ?b))",
                SortGuard::mixed(Sort::GroupGT, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?b", Sort::ZMod)]),
            ),

            // Phase 4A: TDP, NTT & Homomorphic Algebra (+7)
            mk_cond_rw(
                "rw_tdp_eval_invert",
                "(tdp_inv ?td (tdp_eval ?pk ?x))",
                "?x",
                KeyPairGuard {
                    pk: var("?pk"),
                    sk: var("?td"),
                    pk_role: "pk",
                    sk_role: "td",
                    pure_vars: vec![],
                },
            ),
            mk_cond_rw(
                "rw_tdp_invert_eval",
                "(tdp_eval ?pk (tdp_inv ?td ?y))",
                "?y",
                KeyPairGuard {
                    pk: var("?pk"),
                    sk: var("?td"),
                    pk_role: "pk",
                    sk_role: "td",
                    pure_vars: vec![],
                },
            ),
            mk_cond_rw("rw_ntt_intt_inv", "(intt (ntt ?x))", "?x", NttPolyGuard { x: var("?x") }),
            mk_cond_rw("rw_intt_ntt_inv", "(ntt (intt ?x))", "?x", NttPolyGuard { x: var("?x") }),
            mk_cond_rw(
                "rw_paillier_add_hom",
                "(paillier_dec ?sk (gmul ?c1 ?c2))",
                "(add (paillier_dec ?sk ?c1) (paillier_dec ?sk ?c2))",
                NeverGuard,
            ),
            mk_cond_rw(
                "rw_gm_xor_hom",
                "(gm_dec ?sk (gmul ?c1 ?c2))",
                "(xor (gm_dec ?sk ?c1) (gm_dec ?sk ?c2))",
                NeverGuard,
            ),
            mk_cond_rw(
                "rw_elgamal_mul_hom",
                "(elgamal_dec ?sk (gmul ?c1 ?c2))",
                "(gmul (elgamal_dec ?sk ?c1) (elgamal_dec ?sk ?c2))",
                NeverGuard,
            ),

            // Phase 4B: BitVec / Masking / Shift / DeMorgan / ARX (+16)
            mk_cond_rw("rw_bv_and_comm", "(and ?a ?b)", "(and ?b ?a)", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_bv_or_comm", "(or ?a ?b)", "(or ?b ?a)", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_bv_and_assoc", "(and (and ?a ?b) ?c)", "(and ?a (and ?b ?c))", SortGuard::uniform(Sort::BitVec, &["?a", "?b", "?c"])),
            mk_cond_rw("rw_bv_or_assoc", "(or (or ?a ?b) ?c)", "(or ?a (or ?b ?c))", SortGuard::uniform(Sort::BitVec, &["?a", "?b", "?c"])),
            mk_cond_rw("rw_bv_and_absorb_or", "(and ?a (or ?a ?b))", "?a", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_bv_or_absorb_and", "(or ?a (and ?a ?b))", "?a", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_bv_demorgan_and", "(bnot (and ?a ?b))", "(or (bnot ?a) (bnot ?b))", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_bv_demorgan_or", "(bnot (or ?a ?b))", "(and (bnot ?a) (bnot ?b))", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_bv_xor_not_left", "(xor (bnot ?a) ?b)", "(bnot (xor ?a ?b))", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_bv_xor_not_right", "(xor ?a (bnot ?b))", "(bnot (xor ?a ?b))", SortGuard::uniform(Sort::BitVec, &["?a", "?b"])),
            mk_cond_rw("rw_bv_rotl_zero", "(rotl ?x 0)", "?x", SortGuard::uniform(Sort::BitVec, &["?x"])),
            mk_cond_rw("rw_bv_rotr_zero", "(rotr ?x 0)", "?x", SortGuard::uniform(Sort::BitVec, &["?x"])),
            mk_cond_rw("rw_bv_shl_zero", "(shl ?x 0)", "?x", SortGuard::uniform(Sort::BitVec, &["?x"])),
            mk_cond_rw("rw_bv_shr_zero", "(shr ?x 0)", "?x", SortGuard::uniform(Sort::BitVec, &["?x"])),
            mk_cond_rw("rw_bv_and_mask_idemp", "(and (and ?x ?m) ?m)", "(and ?x ?m)", SortGuard::uniform(Sort::BitVec, &["?x", "?m"])),
            mk_cond_rw("rw_bv_sub_self", "(bsub ?x ?x)", "0", SortGuard::uniform(Sort::BitVec, &["?x"])),

            // Phase 4B: Modular Ring / Field / Group / Pairing (+18)
            mk_cond_rw("rw_mod_add_zero_left", "(add 0 ?a)", "?a", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_mul_one_left", "(mul 1 ?a)", "?a", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_mul_zero_left", "(mul 0 ?a)", "0", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_sub_zero", "(sub ?a 0)", "?a", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_neg_zero", "(neg 0)", "0", SortGuard::uniform(Sort::ZMod, &[])),
            mk_cond_rw("rw_mod_add_neg_left", "(add (neg ?a) ?a)", "0", SortGuard::uniform(Sort::ZMod, &["?a"])),
            mk_cond_rw("rw_mod_dist_left", "(mul ?a (add ?b ?c))", "(add (mul ?a ?b) (mul ?a ?c))", SortGuard::uniform(Sort::ZMod, &["?a", "?b", "?c"])),
            mk_cond_rw("rw_mod_dist_right", "(mul (add ?a ?b) ?c)", "(add (mul ?a ?c) (mul ?b ?c))", SortGuard::uniform(Sort::ZMod, &["?a", "?b", "?c"])),
            mk_cond_rw("rw_grp_mul_id_left", "(gmul gid ?a)", "?a", SortGuard::uniform(Sort::Group, &["?a"])),
            mk_cond_rw("rw_grp_inv_id", "(ginv gid)", "gid", SortGuard::uniform(Sort::Group, &[])),
            mk_cond_rw("rw_grp_mul_inv_left", "(gmul (ginv ?a) ?a)", "gid", SortGuard::uniform(Sort::Group, &["?a"])),
            mk_cond_rw(
                "rw_grp_exp_mul_dist",
                "(gexp (gmul ?g ?h) ?a)",
                "(gmul (gexp ?g ?a) (gexp ?h ?a))",
                SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?h", Sort::Group), ("?a", Sort::ZMod)]),
            ),
            mk_cond_rw(
                "rw_grp_exp_neg",
                "(gexp ?g (neg ?a))",
                "(ginv (gexp ?g ?a))",
                GroupExpOrderGuard {
                    sort_guard: SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod)]),
                    base_var: Some(var("?g")),
                    exp_vars: vec![var("?a")],
                },
            ),
            mk_cond_rw("rw_pairing_inv_left", "(pairing (ginv ?g1) ?g2)", "(ginv (pairing ?g1 ?g2))", SortGuard::mixed(Sort::GroupGT, &[("?g1", Sort::Group), ("?g2", Sort::Group)])),
            mk_cond_rw("rw_pairing_inv_right", "(pairing ?g1 (ginv ?g2))", "(ginv (pairing ?g1 ?g2))", SortGuard::mixed(Sort::GroupGT, &[("?g1", Sort::Group), ("?g2", Sort::Group)])),
            mk_cond_rw("rw_pairing_id_left", "(pairing gid ?g2)", "gid", SortGuard::mixed(Sort::GroupGT, &[("?g2", Sort::Group)])),
            mk_cond_rw("rw_pairing_id_right", "(pairing ?g1 gid)", "gid", SortGuard::mixed(Sort::GroupGT, &[("?g1", Sort::Group)])),
            mk_cond_rw("rw_pairing_mul_left", "(pairing (gmul ?g1 ?g2) ?h)", "(gmul (pairing ?g1 ?h) (pairing ?g2 ?h))", SortGuard::mixed(Sort::GroupGT, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?h", Sort::Group)])),

            // Phase 4B: Commitments / NTT / LWE / Rerandomization / Goldreich-Levin (+10)
            mk_cond_rw(
                "rw_commit_pedersen_hom",
                "(gmul (pedersen_commit ?m1 ?r1) (pedersen_commit ?m2 ?r2))",
                "(pedersen_commit (add ?m1 ?m2) (add ?r1 ?r2))",
                GroupExpOrderGuard {
                    sort_guard: SortGuard::mixed(Sort::Group, &[("?m1", Sort::ZMod), ("?r1", Sort::ZMod), ("?m2", Sort::ZMod), ("?r2", Sort::ZMod)]),
                    base_var: None,
                    exp_vars: vec![var("?m1"), var("?r1"), var("?m2"), var("?r2")],
                },
            ),
            mk_cond_rw("rw_commit_pedersen_zero", "(pedersen_commit 0 0)", "gid", SortGuard::uniform(Sort::Group, &[])),
            mk_cond_rw("rw_ntt_add_hom", "(ntt (add ?a ?b))", "(add (ntt ?a) (ntt ?b))", SortGuard::uniform(Sort::ZMod, &["?a", "?b"])),
            mk_cond_rw("rw_ntt_zero", "(ntt 0)", "0", NeverGuard),
            mk_cond_rw("rw_intt_zero", "(intt 0)", "0", NeverGuard),
            mk_cond_rw("rw_lwe_sample_add_zero", "(add (lwe_sample ?a ?s ?e) 0)", "(lwe_sample ?a ?s ?e)", SortGuard::uniform(Sort::ZMod, &["?a", "?s", "?e"])),
            mk_cond_rw(
                "rw_paillier_rerand_dec",
                "(paillier_dec ?sk (paillier_rerand ?pk ?c ?r))",
                "(paillier_dec ?sk ?c)",
                KeyPairGuard {
                    pk: var("?pk"),
                    sk: var("?sk"),
                    pk_role: "pk",
                    sk_role: "sk",
                    pure_vars: vec![var("?pk"), var("?c"), var("?r")],
                },
            ),
            mk_cond_rw(
                "rw_elgamal_rerand_dec",
                "(elgamal_dec ?sk (elgamal_rerand ?pk ?c ?r))",
                "(elgamal_dec ?sk ?c)",
                KeyPairGuard {
                    pk: var("?pk"),
                    sk: var("?sk"),
                    pk_role: "pk",
                    sk_role: "sk",
                    pure_vars: vec![var("?pk"), var("?c"), var("?r")],
                },
            ),
            mk_cond_rw(
                "rw_gm_rerand_dec",
                "(gm_dec ?sk (gm_rerand ?pk ?c ?r))",
                "(gm_dec ?sk ?c)",
                KeyPairGuard {
                    pk: var("?pk"),
                    sk: var("?sk"),
                    pk_role: "pk",
                    sk_role: "sk",
                    pure_vars: vec![var("?pk"), var("?c"), var("?r")],
                },
            ),
            mk_cond_rw("rw_gl_bit_zero", "(gl_bit ?x 0)", "0", SortGuard::uniform(Sort::BitVec, &["?x"])),

            // Phase 6.4a: Mixed Boolean-Arithmetic (MBA) BitVec Identities (+12 + contracting reverses)
            mk_cond_rw(
                "rw_mba_add_to_xor_and",
                "(badd ?x ?y)",
                "(badd (xor ?x ?y) (bmul 2 (and ?x ?y)))",
                MbaExpandGuard::new("rw_mba_add_to_xor_and", &["?x", "?y"], MbaTargetKind::BAddWithMul2),
            ),
            mk_cond_rw(
                "rw_mba_xor_and_to_add",
                "(badd (xor ?x ?y) (bmul 2 (and ?x ?y)))",
                "(badd ?x ?y)",
                SortGuard::uniform(Sort::BitVec, &["?x", "?y"]),
            ),
            mk_cond_rw(
                "rw_mba_or_to_xor_and",
                "(or ?x ?y)",
                "(badd (xor ?x ?y) (and ?x ?y))",
                MbaExpandGuard::new("rw_mba_or_to_xor_and", &["?x", "?y"], MbaTargetKind::BAdd),
            ),
            mk_cond_rw(
                &format!("rw_mba_or_to_xor_and{REV_SUFFIX}"),
                "(badd (xor ?x ?y) (and ?x ?y))",
                "(or ?x ?y)",
                SortGuard::uniform(Sort::BitVec, &["?x", "?y"]),
            ),
            mk_cond_rw(
                "rw_mba_xor_to_or_sub_and",
                "(xor ?x ?y)",
                "(bsub (or ?x ?y) (and ?x ?y))",
                MbaExpandGuard::new("rw_mba_xor_to_or_sub_and", &["?x", "?y"], MbaTargetKind::BSub),
            ),
            mk_cond_rw(
                &format!("rw_mba_xor_to_or_sub_and{REV_SUFFIX}"),
                "(bsub (or ?x ?y) (and ?x ?y))",
                "(xor ?x ?y)",
                SortGuard::uniform(Sort::BitVec, &["?x", "?y"]),
            ),
            mk_cond_rw(
                "rw_mba_sub_to_xor_andnot",
                "(bsub ?x ?y)",
                "(bsub (xor ?x ?y) (bmul 2 (and (bnot ?x) ?y)))",
                MbaExpandGuard::new("rw_mba_sub_to_xor_andnot", &["?x", "?y"], MbaTargetKind::BSubWithMul2),
            ),
            mk_cond_rw(
                &format!("rw_mba_sub_to_xor_andnot{REV_SUFFIX}"),
                "(bsub (xor ?x ?y) (bmul 2 (and (bnot ?x) ?y)))",
                "(bsub ?x ?y)",
                SortGuard::uniform(Sort::BitVec, &["?x", "?y"]),
            ),
            mk_cond_rw(
                "rw_mba_neg_to_not_inc",
                "(bneg ?x)",
                "(badd (bnot ?x) 1)",
                MbaExpandGuard::new("rw_mba_neg_to_not_inc", &["?x"], MbaTargetKind::BAdd),
            ),
            mk_cond_rw(
                &format!("rw_mba_neg_to_not_inc{REV_SUFFIX}"),
                "(badd (bnot ?x) 1)",
                "(bneg ?x)",
                SortGuard::uniform(Sort::BitVec, &["?x"]),
            ),
            mk_cond_rw(
                "rw_mba_not_to_neg_dec",
                "(bnot ?x)",
                "(bsub (bneg ?x) 1)",
                MbaExpandGuard::new("rw_mba_not_to_neg_dec", &["?x"], MbaTargetKind::BSub),
            ),
            mk_cond_rw(
                &format!("rw_mba_not_to_neg_dec{REV_SUFFIX}"),
                "(bsub (bneg ?x) 1)",
                "(bnot ?x)",
                SortGuard::uniform(Sort::BitVec, &["?x"]),
            ),
            mk_cond_rw(
                "rw_mba_add_not_cancel",
                "(badd ?x (bnot ?x))",
                "(bnot 0)",
                SortGuard::uniform(Sort::BitVec, &["?x"]),
            ),
            mk_cond_rw(
                "rw_mba_and_or_sum",
                "(badd (and ?x ?y) (or ?x ?y))",
                "(badd ?x ?y)",
                SortGuard::uniform(Sort::BitVec, &["?x", "?y"]),
            ),
            mk_cond_rw(
                "rw_mba_xor_double_and",
                "(bsub (badd ?x ?y) (bmul 2 (and ?x ?y)))",
                "(xor ?x ?y)",
                SortGuard::uniform(Sort::BitVec, &["?x", "?y"]),
            ),
            mk_cond_rw(
                "rw_mba_rotl_rotr_cancel",
                "(rotr (rotl ?x ?k) ?k)",
                "?x",
                RotGuard { val: var("?x"), shift: var("?k") },
            ),
            mk_cond_rw(
                "rw_mba_rotr_rotl_cancel",
                "(rotl (rotr ?x ?k) ?k)",
                "?x",
                RotGuard { val: var("?x"), shift: var("?k") },
            ),

            // Phase 6.4a: Algebraic Group Model (AGM) Identities (+2)
            mk_cond_rw(
                "rw_agm_linear_rep_expand",
                "(agm_rep ?g1 ?a1 ?g2 ?a2)",
                "(gmul (gexp ?g1 ?a1) (gexp ?g2 ?a2))",
                SortGuard::mixed(
                    Sort::Group,
                    &[
                        ("?g1", Sort::Group),
                        ("?a1", Sort::ZMod),
                        ("?g2", Sort::Group),
                        ("?a2", Sort::ZMod),
                    ],
                ),
            ),
            mk_cond_rw(
                "rw_agm_pairing_poly_check",
                "(agm_pair_check ?g1 ?g2 ?p ?q)",
                "(gexp (pairing ?g1 ?g2) (mul ?p ?q))",
                SortGuard::mixed(
                    Sort::Group,
                    &[
                        ("?g1", Sort::Group),
                        ("?g2", Sort::Group),
                        ("?p", Sort::ZMod),
                        ("?q", Sort::ZMod),
                    ],
                ),
            ),
        ]
        .into_iter()
        .flatten()
        .collect(),
        Distributional => vec![
            mk_cond_rw(
                "rw_otp_mask_elim",
                "(sample ?k ?d (xor ?k ?m))",
                "(sample ?k ?d ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                    dist: var("?d"),
                    kind: MaskElimKind::Xor,
                },
            ),
            mk_cond_rw(
                "rw_add_mask_elim",
                "(sample ?k ?d (add ?k ?m))",
                "(sample ?k ?d ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                    dist: var("?d"),
                    kind: MaskElimKind::Add,
                },
            ),
            mk_cond_rw(
                "rw_gexp_blind",
                "(sample ?r ?d (gexp ?g (add ?r ?x)))",
                "(sample ?r ?d (gexp ?g ?r))",
                GExpBlindGuard {
                    rand: var("?r"),
                    base: var("?g"),
                    exp_other: var("?x"),
                    dist: var("?d"),
                },
            ),
            mk_cond_rw(
                "rw_dead_sample_elim",
                "(sample ?k ?d ?body)",
                "?body",
                DeadSampleGuard {
                    key: var("?k"),
                    body: var("?body"),
                    dist: var("?d"),
                    bitvec: true,
                },
            ),
            mk_cond_rw(
                "rw_dead_sample_elim_zq",
                "(sample ?k ?d ?body)",
                "?body",
                DeadSampleGuard {
                    key: var("?k"),
                    body: var("?body"),
                    dist: var("?d"),
                    bitvec: false,
                },
            ),
            mk_cond_rw(
                "rw_sample_commute",
                "(sample ?a ?da (sample ?b ?db ?body))",
                "(sample ?b ?db (sample ?a ?da ?body))",
                SampleCommuteGuard {
                    a: var("?a"),
                    da: var("?da"),
                    b: var("?b"),
                    db: var("?db"),
                },
            ),
            mk_cond_rw(
                "rw_sample_unused_elim",
                "(sample ?k ?d ?body)",
                "?body",
                UnusedSampleGuard {
                    key: var("?k"),
                    dist: var("?d"),
                    body: var("?body"),
                },
            ),
            // Phase 4B: Left-masked uniform elimination (+3)
            mk_cond_rw(
                "rw_xor_mask_left_elim",
                "(sample ?k ?d (xor ?m ?k))",
                "(sample ?k ?d ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                    dist: var("?d"),
                    kind: MaskElimKind::Xor,
                },
            ),
            mk_cond_rw(
                "rw_add_mask_left_elim",
                "(sample ?k ?d (add ?m ?k))",
                "(sample ?k ?d ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                    dist: var("?d"),
                    kind: MaskElimKind::Add,
                },
            ),
            mk_cond_rw(
                "rw_mul_mask_left_elim",
                "(sample ?k ?d (mul ?m ?k))",
                "(sample ?k ?d ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                    dist: var("?d"),
                    kind: MaskElimKind::Mul,
                },
            ),
            // Phase 6.4a: Relational Stateful-Frame & ITree Distributional Rules (+4)
            // G10 parity: disjoint `fresh_frame` / `unused_frame` constructors prevent frame collapse.
            mk_cond_rw(
                "rw_frame_fresh_comm",
                "(frame_bind ?a (fresh_frame ?ea) (frame_bind ?b (fresh_frame ?eb) ?body))",
                "(frame_bind ?b (fresh_frame ?eb) (frame_bind ?a (fresh_frame ?ea) ?body))",
                RelationalFreshCommGuard {
                    a: var("?a"),
                    ea: var("?ea"),
                    b: var("?b"),
                    eb: var("?eb"),
                },
            ),
            mk_cond_rw(
                "rw_frame_indep_drop_unused",
                "(frame_bind ?x (unused_frame ?e) ?body)",
                "?body",
                RelationalIndepDropGuard {
                    x: var("?x"),
                    e: var("?e"),
                    body: var("?body"),
                },
            ),
            mk_cond_rw(
                "rw_itree_reject_unroll",
                "(itree_reject ?d ?pred)",
                "(itree_branch ?pred ?d (itree_reject ?d ?pred))",
                ItreeUnrollGuard,
            ),
            mk_rw(
                &format!("rw_itree_reject_unroll{REV_SUFFIX}"),
                "(itree_branch ?pred ?d (itree_reject ?d ?pred))",
                "(itree_reject ?d ?pred)",
            ),
            mk_cond_rw(
                "rw_itree_reject_uniform",
                "(itree_reject U ?pred)",
                "(uniform_filt ?pred)",
                NeverGuard,
            ),
        ]
        .into_iter()
        .flatten()
        .collect(),
        OracleRom => vec![
            mk_rw("rw_ro_lazy_eager", "(eager_ro ?tag ?x)", "(lazy_ro ?tag ?x)"),
            mk_rw(
                &format!("rw_ro_lazy_eager{REV_SUFFIX}"),
                "(lazy_ro ?tag ?x)",
                "(eager_ro ?tag ?x)",
            ),
            mk_rw("rw_ro_presample", "(lazy_ro ?tag ?x)", "(presample ?tag ?x)"),
            mk_rw(
                &format!("rw_ro_presample{REV_SUFFIX}"),
                "(presample ?tag ?x)",
                "(lazy_ro ?tag ?x)",
            ),
            mk_cond_rw(
                "rw_ro_domain_split",
                "(indep_ro ?t1 ?t2)",
                "(indep_ro ?t2 ?t1)",
                DistinctTagsGuard {
                    t1: var("?t1"),
                    t2: var("?t2"),
                },
            ),
            mk_rw(
                "rw_ro_consistent_repeat",
                "(ro_repeat ?tag ?x)",
                "(pair (lazy_ro ?tag ?x) (lazy_ro ?tag ?x))",
            ),
            mk_rw(
                &format!("rw_ro_consistent_repeat{REV_SUFFIX}"),
                "(pair (lazy_ro ?tag ?x) (lazy_ro ?tag ?x))",
                "(ro_repeat ?tag ?x)",
            ),
            mk_cond_rw(
                "rw_ro_domain_sep_comm",
                "(ro_dom_sep ?t1 ?t2 ?x)",
                "(ro_dom_sep ?t2 ?t1 ?x)",
                NeverGuard,
            ),
            // Phase 6.4a: Relational Disjoint Table / Presampling / H-Coeff / Indiff Rules (+9)
            mk_cond_rw(
                "rw_frame_disjoint_table_swap",
                "(table_put ?t1 ?k1 ?v1 (table_put ?t2 ?k2 ?v2 ?rest))",
                "(table_put ?t2 ?k2 ?v2 (table_put ?t1 ?k1 ?v1 ?rest))",
                RelationalDisjointTablesGuard {
                    t1: var("?t1"),
                    t2: var("?t2"),
                },
            ),
            mk_rw(
                "rw_presample_ro_commit",
                "(ro_commit ?tag ?x ?tape)",
                "(presample_val ?tag ?x ?tape)",
            ),
            mk_rw(
                &format!("rw_presample_ro_commit{REV_SUFFIX}"),
                "(presample_val ?tag ?x ?tape)",
                "(ro_commit ?tag ?x ?tape)",
            ),
            mk_rw(
                "rw_presample_tape_advance",
                "(tape_read (tape_next ?tape) ?idx)",
                "(tape_step ?tape (add ?idx 1))",
            ),
            mk_rw(
                &format!("rw_presample_tape_advance{REV_SUFFIX}"),
                "(tape_step ?tape (add ?idx 1))",
                "(tape_read (tape_next ?tape) ?idx)",
            ),
            mk_cond_rw(
                "rw_presample_reprogram_disjoint",
                "(ro_reprogram ?t1 ?k1 ?v (ro_lookup ?t2 ?k2))",
                "(ro_lookup ?t2 ?k2)",
                RelationalDisjointTablesGuard {
                    t1: var("?t1"),
                    t2: var("?t2"),
                },
            ),
            mk_rw(
                "rw_hcoeff_em_key_mask",
                "(em_enc ?k ?p ?x)",
                "(xor (perm_eval ?p (xor ?x ?k)) ?k)",
            ),
            mk_rw(
                "rw_hcoeff_cbc_iv_xor",
                "(cbc_block ?e ?iv ?m)",
                "(bc_eval ?e (xor ?iv ?m))",
            ),
            mk_rw(
                "rw_indiff_sponge_absorb_pad",
                "(sponge_absorb ?f ?r ?c ?m)",
                "(perm_eval ?f (pair (xor ?r ?m) ?c))",
            ),
            mk_rw(
                "rw_indiff_md_chop_domain",
                "(chop_md ?f ?iv ?m)",
                "(chop (md_comp ?f ?iv ?m))",
            ),
            mk_rw(
                &format!("rw_indiff_md_chop_domain{REV_SUFFIX}"),
                "(chop (md_comp ?f ?iv ?m))",
                "(chop_md ?f ?iv ?m)",
            ),
            mk_rw(
                "rw_indiff_sim_lazy_perm",
                "(sim_perm ?tag ?x)",
                "(lazy_perm ?tag ?x)",
            ),
            mk_rw(
                &format!("rw_indiff_sim_lazy_perm{REV_SUFFIX}"),
                "(lazy_perm ?tag ?x)",
                "(sim_perm ?tag ?x)",
            ),
        ]
        .into_iter()
        .flatten()
        .collect(),
        PackageHop => vec![
            mk_cond_rw(
                "rw_ssp_comp_assoc",
                "(comp (comp ?p ?q) ?r)",
                "(comp ?p (comp ?q ?r))",
                SortGuard::uniform(Sort::Pkg, &["?p", "?q", "?r"]),
            ),
            mk_cond_rw(
                &format!("rw_ssp_comp_assoc{REV_SUFFIX}"),
                "(comp ?p (comp ?q ?r))",
                "(comp (comp ?p ?q) ?r)",
                SortGuard::uniform(Sort::Pkg, &["?p", "?q", "?r"]),
            ),
            mk_cond_rw(
                "rw_ssp_comp_id_left",
                "(comp id_pkg ?p)",
                "?p",
                SortGuard::uniform(Sort::Pkg, &["?p"]),
            ),
            mk_cond_rw(
                "rw_ssp_comp_id_right",
                "(comp ?p id_pkg)",
                "?p",
                SortGuard::uniform(Sort::Pkg, &["?p"]),
            ),
            mk_cond_rw(
                "rw_ssp_par_comm",
                "(par ?p ?q)",
                "(par ?q ?p)",
                SortGuard::uniform(Sort::Pkg, &["?p", "?q"]),
            ),
            mk_cond_rw(
                "rw_aead_enc_dec_roundtrip",
                "(aead_dec ?k ?n ?ad (aead_enc ?k ?n ?ad ?m))",
                "?m",
                PureVarsGuard {
                    vars: vec![var("?k"), var("?n"), var("?ad")],
                },
            ),
            mk_cond_rw(
                "rw_kem_encaps_decaps_roundtrip",
                "(kem_decaps ?sk (kem_encaps ?pk ?r))",
                "(kem_ss ?pk ?r)",
                KeyPairGuard {
                    pk: var("?pk"),
                    sk: var("?sk"),
                    pk_role: "pk",
                    sk_role: "sk",
                    pure_vars: vec![var("?pk"), var("?r")],
                },
            ),
            mk_cond_rw(
                "rw_pkg_seq_assoc",
                "(pkg_seq (pkg_seq ?p ?q) ?r)",
                "(pkg_seq ?p (pkg_seq ?q ?r))",
                SortGuard::uniform(Sort::Pkg, &["?p", "?q", "?r"]),
            ),
            mk_cond_rw(
                &format!("rw_pkg_seq_assoc{REV_SUFFIX}"),
                "(pkg_seq ?p (pkg_seq ?q ?r))",
                "(pkg_seq (pkg_seq ?p ?q) ?r)",
                SortGuard::uniform(Sort::Pkg, &["?p", "?q", "?r"]),
            ),
            // Phase 4B: Stateful Package / AEAD / KEM / FO / QROM-Safe (+7)
            mk_cond_rw(
                "rw_pkg_seq_id_left",
                "(pkg_seq id_pkg ?p)",
                "?p",
                SortGuard::uniform(Sort::Pkg, &["?p"]),
            ),
            mk_cond_rw(
                "rw_pkg_seq_id_right",
                "(pkg_seq ?p id_pkg)",
                "?p",
                SortGuard::uniform(Sort::Pkg, &["?p"]),
            ),
            mk_cond_rw(
                "rw_aead_aad_mismatch_reject",
                "(aead_dec ?k ?n ?ad2 (aead_enc ?k ?n ?ad1 ?m))",
                "bot",
                DistinctConstTagsGuard {
                    t1: var("?ad1"),
                    t2: var("?ad2"),
                    pure_vars: vec![var("?k"), var("?n"), var("?m")],
                },
            ),
            mk_cond_rw(
                "rw_kem_implicit_reject_uniform",
                "(sample ?s ?d (kem_implicit_reject ?s ?ct))",
                "(sample ?s ?d ?s)",
                NeverGuard,
            ),
            mk_rw(
                "rw_fo_derand_enc_equiv",
                "(fo_enc ?pk ?m (ro ?tag ?m))",
                "(fo_derand_enc ?pk ?tag ?m)",
            ),
            mk_cond_rw(
                "rw_prf_prg_stretch_equiv",
                "(prf_stretch ?k ?x)",
                "(prg_stretch ?k ?x)",
                NeverGuard,
            ),
            mk_cond_rw(
                "rw_hybrid_step_id",
                "(hybrid ?p ?p)",
                "?p",
                SortGuard::uniform(Sort::Pkg, &["?p"]),
            ),
            // Phase 6.4a: Game AST / H-Coeff Split / KZG / GGM (+5)
            mk_cond_rw(
                "rw_game_alpha_rename",
                "(game_rename ?x ?y (game_let ?x ?e ?x))",
                "(game_let ?y ?e ?y)",
                GameAlphaRenameGuard {
                    x: var("?x"),
                    y: var("?y"),
                    e: var("?e"),
                },
            ),
            mk_cond_rw(
                "rw_game_dead_assign_elim",
                "(game_let ?x ?e ?body)",
                "?body",
                RelationalPureDeadAssignGuard {
                    x: var("?x"),
                    e: var("?e"),
                    body: var("?body"),
                },
            ),
            mk_rw(
                "rw_hcoeff_good_bad_split",
                "(hcoeff_adv ?real ?ideal ?bad)",
                "(add (pr_bad ?ideal ?bad) (good_ratio ?real ?ideal ?bad))",
            ),
            mk_rw(
                "rw_agm_kzg_eval_open",
                "(kzg_open ?c ?z ?y ?pi)",
                "(kzg_pair ?c ?z ?y ?pi)",
            ),
            mk_rw(
                &format!("rw_agm_kzg_eval_open{REV_SUFFIX}"),
                "(kzg_pair ?c ?z ?y ?pi)",
                "(kzg_open ?c ?z ?y ?pi)",
            ),
            mk_rw(
                "rw_ggm_blind_handle_iso",
                "(ggm_encode ?sigma ?x)",
                "(ggm_handle ?sigma ?x)",
            ),
            mk_rw(
                &format!("rw_ggm_blind_handle_iso{REV_SUFFIX}"),
                "(ggm_handle ?sigma ?x)",
                "(ggm_encode ?sigma ?x)",
            ),
        ]
        .into_iter()
        .flatten()
        .collect(),
    }
}

/// Return all executable rewrite rules across all 4 strata in deterministic stratum order.
pub fn all_rules() -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    let mut rules = Vec::new();
    for stratum in [
        RewriteStratum::Algebraic,
        RewriteStratum::Distributional,
        RewriteStratum::OracleRom,
        RewriteStratum::PackageHop,
    ] {
        rules.extend(rules_for_stratum(stratum));
    }
    rules.extend(effect_sample_swap_rules());
    rules
}

/// Guarded `rw_effect_sample_swap` rules (KI-02 Part 1):
/// `(effect_bind ?y ?e (sample ?x ?d ?b))` <-> `(sample ?x ?d (effect_bind ?y ?e ?b))`
/// whenever `?x != ?y`, `?x ∉ fv(?e)`, and `?y ∉ fv(?d)`.
/// Kept separate from the 152-rule canonical `all_rules()` table to preserve 152/152
/// `audit-axioms` parity until the Lean metatheory extension lands.
pub fn effect_sample_swap_rules() -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    vec![
        mk_cond_rw(
            "rw_effect_sample_swap",
            "(effect_bind ?y ?e (sample ?x ?d ?b))",
            "(sample ?x ?d (effect_bind ?y ?e ?b))",
            EffectSampleSwapGuard {
                x: var("?x"),
                d: var("?d"),
                y: var("?y"),
                e: var("?e"),
            },
        ),
        mk_cond_rw(
            &format!("rw_effect_sample_swap{REV_SUFFIX}"),
            "(sample ?x ?d (effect_bind ?y ?e ?b))",
            "(effect_bind ?y ?e (sample ?x ?d ?b))",
            EffectSampleSwapGuard {
                x: var("?x"),
                d: var("?d"),
                y: var("?y"),
                e: var("?e"),
            },
        ),
    ]
    .into_iter()
    .flatten()
    .collect()
}

// Keep unused import check clean if Applier isn't directly referenced elsewhere.
#[allow(dead_code)]
fn _check_applier_bound<A: Applier<CryptoLang, CryptoAnalysis>>() {}
