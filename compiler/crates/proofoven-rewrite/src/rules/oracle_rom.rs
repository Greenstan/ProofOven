use super::builders::{mk_cond_rw, mk_rw, var, REV_SUFFIX};
use super::guards_basic::NeverGuard;
use super::guards_relational::{DistinctTagsGuard, RelationalDisjointTablesGuard};
use crate::lang::{CryptoAnalysis, CryptoLang};
use egg::Rewrite;

pub(super) fn oracle_rom_rules() -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    vec![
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
    .collect()
}
