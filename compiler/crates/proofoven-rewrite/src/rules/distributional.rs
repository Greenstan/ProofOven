use super::builders::{mk_cond_rw, mk_rw, var, REV_SUFFIX};
use super::guards_basic::{EffectSampleSwapGuard, MaskElimGuard, MaskElimKind, NeverGuard};
use super::guards_relational::{
    DeadSampleGuard, GExpBlindGuard, ItreeUnrollGuard, RelationalFreshCommGuard,
    RelationalIndepDropGuard, SampleCommuteGuard, UnusedSampleGuard,
};
use crate::lang::{CryptoAnalysis, CryptoLang};
use egg::Rewrite;

pub(super) fn distributional_rules() -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    vec![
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
    .collect()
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
