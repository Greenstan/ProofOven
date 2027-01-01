use super::builders::{mk_cond_rw, mk_rw, var, REV_SUFFIX};
use super::guards_basic::{DistinctConstTagsGuard, KeyPairGuard, NeverGuard, PureVarsGuard, SortGuard};
use super::guards_relational::{GameAlphaRenameGuard, RelationalPureDeadAssignGuard};
use crate::lang::{CryptoAnalysis, CryptoLang, Sort};
use egg::Rewrite;

pub(super) fn package_hop_rules() -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    vec![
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
    .collect()
}
