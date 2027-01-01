use super::builders::{mk_cond_rw, var, REV_SUFFIX};
use super::guards_basic::SortGuard;
use super::guards_relational::{MbaExpandGuard, MbaTargetKind, RotGuard};
use crate::lang::{CryptoAnalysis, CryptoLang, Sort};
use egg::Rewrite;

pub(super) fn mba_agm_rules() -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    vec![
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
    .collect()
}
