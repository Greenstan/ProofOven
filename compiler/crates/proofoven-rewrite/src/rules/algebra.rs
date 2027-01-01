use super::builders::{mk_cond_rw, var, REV_SUFFIX};
use super::guards_basic::{GroupExpOrderGuard, KeyPairGuard, NeverGuard, NttPolyGuard, SortGuard};
use super::guards_relational::RotGuard;
use crate::lang::{CryptoAnalysis, CryptoLang, Sort};
use egg::Rewrite;

pub(super) fn algebraic_base_rules() -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    vec![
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
    ]
    .into_iter()
    .flatten()
    .collect()
}
