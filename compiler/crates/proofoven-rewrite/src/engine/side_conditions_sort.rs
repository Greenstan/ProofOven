use super::side_conditions::{get_bare_sym, get_var_id};
use crate::lang::{
    infer_subtree_domain, infer_subtree_sort, parse_group_order_tag, subtree_free_vars,
    CryptoLang, DomainSize, DomainType, Sort,
};
use crate::relational::RelationalFactStore;
use egg::{Id, RecExpr, Var};
use std::collections::BTreeMap;

pub(super) fn check_sort_and_relational_side_condition(
    rule_id: &str,
    expr: &RecExpr<CryptoLang>,
    env: &BTreeMap<Var, Id>,
    before: &RecExpr<CryptoLang>,
    active_env: &BTreeMap<Var, Id>,
    facts: Option<&RelationalFactStore>,
) -> bool {
    match rule_id {
        "rw_xor_comm"
        | "rw_xor_assoc"
        | "rw_xor_zero_right"
        | "rw_xor_zero_left"
        | "rw_xor_self"
        | "rw_xor_cancel_right"
        | "rw_bv_and_idemp"
        | "rw_bv_or_idemp"
        | "rw_bv_and_zero"
        | "rw_bv_or_zero"
        | "rw_bv_xor_cancel_right"
        | "rw_bv_xor_cancel_left"
        | "rw_bv_not_inv"
        | "rw_bv_and_comm"
        | "rw_bv_or_comm"
        | "rw_bv_and_assoc"
        | "rw_bv_or_assoc"
        | "rw_bv_and_absorb_or"
        | "rw_bv_or_absorb_and"
        | "rw_bv_demorgan_and"
        | "rw_bv_demorgan_or"
        | "rw_bv_xor_not_left"
        | "rw_bv_xor_not_right"
        | "rw_bv_rotl_zero"
        | "rw_bv_rotr_zero"
        | "rw_bv_shl_zero"
        | "rw_bv_shr_zero"
        | "rw_bv_and_mask_idemp"
        | "rw_bv_sub_self"
        | "rw_gl_bit_zero"
        | "rw_mba_add_to_xor_and"
        | "rw_mba_xor_and_to_add"
        | "rw_mba_or_to_xor_and"
        | "rw_mba_xor_to_or_sub_and"
        | "rw_mba_sub_to_xor_andnot"
        | "rw_mba_neg_to_not_inc"
        | "rw_mba_not_to_neg_dec"
        | "rw_mba_add_not_cancel"
        | "rw_mba_and_or_sum"
        | "rw_mba_xor_double_and" => {
            active_env
                .values()
                .all(|&id| infer_subtree_sort(expr, id).is_compatible(Sort::BitVec))
        }
        "rw_bv_rotl_rotr_inv" | "rw_mba_rotl_rotr_cancel" | "rw_mba_rotr_rotl_cancel" => {
            let x_ok = get_var_id(active_env, "?x")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::BitVec));
            let k_ok = get_var_id(active_env, "?k").is_some_and(|id| {
                matches!(
                    infer_subtree_sort(expr, id),
                    Sort::Unknown | Sort::ZMod | Sort::BitVec
                )
            });
            x_ok && k_ok
        }
        "rw_add_comm"
        | "rw_add_assoc"
        | "rw_add_zero_right"
        | "rw_sub_self"
        | "rw_mul_comm"
        | "rw_mul_assoc"
        | "rw_mul_one_right"
        | "rw_mod_add_zero"
        | "rw_mod_mul_one"
        | "rw_mod_mul_zero"
        | "rw_mod_neg_inv"
        | "rw_mod_sub_self"
        | "rw_mod_sub_cancel"
        | "rw_mod_add_zero_left"
        | "rw_mod_mul_one_left"
        | "rw_mod_mul_zero_left"
        | "rw_mod_sub_zero"
        | "rw_mod_neg_zero"
        | "rw_mod_add_neg_left"
        | "rw_mod_dist_left"
        | "rw_mod_dist_right"
        | "rw_ntt_add_hom"
        | "rw_lwe_sample_add_zero" => {
            active_env
                .values()
                .all(|&id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod))
        }
        "rw_gmul_comm"
        | "rw_gmul_assoc"
        | "rw_gmul_id_right"
        | "rw_gmul_inv_right"
        | "rw_gexp_zero"
        | "rw_grp_inv_inv"
        | "rw_grp_mul_inv_self"
        | "rw_grp_exp_zero"
        | "rw_grp_exp_one"
        | "rw_grp_mul_id_left"
        | "rw_grp_inv_id"
        | "rw_grp_mul_inv_left"
        | "rw_commit_pedersen_zero" => {
            let has_gt = active_env
                .values()
                .any(|&id| infer_subtree_sort(expr, id) == Sort::GroupGT);
            let target = if has_gt { Sort::GroupGT } else { Sort::Group };
            active_env.values().all(|&id| {
                if target == Sort::GroupGT && matches!(expr[id], CryptoLang::GId) {
                    true
                } else {
                    infer_subtree_sort(expr, id).is_compatible(target)
                }
            })
        }
        "rw_pairing_inv_left"
        | "rw_pairing_inv_right"
        | "rw_pairing_id_left"
        | "rw_pairing_id_right"
        | "rw_pairing_mul_left" => {
            active_env
                .values()
                .all(|&id| infer_subtree_sort(expr, id).is_compatible(Sort::Group))
        }
        "rw_gexp_add" | "rw_gexp_mul" => {
            let Some(g_id) = get_var_id(active_env, "?g") else { return false };
            let Some(a_id) = get_var_id(active_env, "?a") else { return false };
            let Some(b_id) = get_var_id(active_env, "?b") else { return false };
            let g_ok = infer_subtree_sort(expr, g_id).is_any_group();
            let a_ok = infer_subtree_sort(expr, a_id).is_compatible(Sort::ZMod);
            let b_ok = infer_subtree_sort(expr, b_id).is_compatible(Sort::ZMod);
            if !(g_ok && a_ok && b_ok) {
                return false;
            }
            let base_order = get_bare_sym(expr, g_id).and_then(|s| parse_group_order_tag(s.as_str()));
            for eid in [a_id, b_id] {
                if let Some(DomainType::ZMod(q) | DomainType::ZqStar(q)) = infer_subtree_domain(expr, eid) {
                    if let DomainSize::Concrete(c) = q {
                        if base_order != Some(c) {
                            return false;
                        }
                    }
                }
            }
            true
        }
        "rw_grp_exp_mul_dist" => {
            let g_ok = get_var_id(active_env, "?g")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_any_group());
            let h_ok = get_var_id(active_env, "?h")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_any_group());
            let a_ok = get_var_id(active_env, "?a")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod));
            g_ok && h_ok && a_ok
        }
        "rw_grp_exp_neg" => {
            let Some(g_id) = get_var_id(active_env, "?g") else { return false };
            let Some(a_id) = get_var_id(active_env, "?a") else { return false };
            if !(infer_subtree_sort(expr, g_id).is_any_group()
                && infer_subtree_sort(expr, a_id).is_compatible(Sort::ZMod))
            {
                return false;
            }
            let base_order = get_bare_sym(expr, g_id).and_then(|s| parse_group_order_tag(s.as_str()));
            if let Some(DomainType::ZMod(q) | DomainType::ZqStar(q)) = infer_subtree_domain(expr, a_id) {
                if let DomainSize::Concrete(c) = q {
                    if base_order != Some(c) {
                        return false;
                    }
                }
            }
            true
        }
        "rw_commit_pedersen_hom" => {
            ["?m1", "?r1", "?m2", "?r2"].iter().all(|v| {
                get_var_id(active_env, v).is_some_and(|id| {
                    if !infer_subtree_sort(expr, id).is_compatible(Sort::ZMod) {
                        return false;
                    }
                    if let Some(DomainType::ZMod(q) | DomainType::ZqStar(q)) = infer_subtree_domain(expr, id) {
                        q.is_symbolic()
                    } else {
                        true
                    }
                })
            })
        }
        "rw_pairing_bilin_left" => {
            let g1_ok = get_var_id(active_env, "?g1")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group));
            let g2_ok = get_var_id(active_env, "?g2")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group));
            let a_ok = get_var_id(active_env, "?a")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod));
            g1_ok && g2_ok && a_ok
        }
        "rw_pairing_bilin_right" => {
            let g1_ok = get_var_id(active_env, "?g1")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group));
            let g2_ok = get_var_id(active_env, "?g2")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group));
            let b_ok = get_var_id(active_env, "?b")
                .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod));
            g1_ok && g2_ok && b_ok
        }
        "rw_ssp_comp_assoc"
        | "rw_ssp_comp_id_left"
        | "rw_ssp_comp_id_right"
        | "rw_ssp_par_comm"
        | "rw_pkg_seq_assoc"
        | "rw_pkg_seq_id_left"
        | "rw_pkg_seq_id_right"
        | "rw_hybrid_step_id" => {
            active_env
                .values()
                .all(|&id| infer_subtree_sort(expr, id).is_compatible(Sort::Pkg))
        }
        "rw_agm_linear_rep_expand" => {
            let g_ok = ["?g1", "?g2"].iter().all(|v| {
                get_var_id(active_env, v)
                    .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group))
            });
            let a_ok = ["?a1", "?a2"].iter().all(|v| {
                get_var_id(active_env, v)
                    .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod))
            });
            g_ok && a_ok
        }
        "rw_agm_pairing_poly_check" => {
            let g_ok = ["?g1", "?g2"].iter().all(|v| {
                get_var_id(active_env, v)
                    .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::Group))
            });
            let p_ok = ["?p", "?q"].iter().all(|v| {
                get_var_id(active_env, v)
                    .is_some_and(|id| infer_subtree_sort(expr, id).is_compatible(Sort::ZMod))
            });
            g_ok && p_ok
        }
        "rw_frame_fresh_comm" => {
            let (Some(a_id), Some(b_id), Some(ea_id), Some(eb_id)) = (
                get_var_id(env, "?a"),
                get_var_id(env, "?b"),
                get_var_id(env, "?ea"),
                get_var_id(env, "?eb"),
            ) else {
                return false;
            };
            let (Some(sa), Some(sb)) = (get_bare_sym(before, a_id), get_bare_sym(before, b_id)) else {
                return false;
            };
            if sa == sb
                || subtree_free_vars(before, eb_id).contains(&sa)
                || subtree_free_vars(before, ea_id).contains(&sb)
            {
                return false;
            }
            if let Some(f) = facts {
                f.is_fresh(sa) && f.is_fresh(sb) && f.are_indep(sa, sb)
            } else {
                false
            }
        }
        "rw_frame_disjoint_table_swap" | "rw_presample_reprogram_disjoint" => {
            let (Some(t1_id), Some(t2_id)) =
                (get_var_id(active_env, "?t1"), get_var_id(active_env, "?t2"))
            else {
                return false;
            };
            let (Some(s1), Some(s2)) = (get_bare_sym(expr, t1_id), get_bare_sym(expr, t2_id)) else {
                return false;
            };
            if s1 == s2 {
                return false;
            }
            if let Some(f) = facts {
                f.are_disjoint(s1, s2)
            } else {
                false
            }
        }
        "rw_frame_indep_drop_unused" => {
            let (Some(x_id), Some(e_id), Some(body_id)) = (
                get_var_id(active_env, "?x"),
                get_var_id(active_env, "?e"),
                get_var_id(active_env, "?body"),
            ) else {
                return false;
            };
            let Some(sx) = get_bare_sym(expr, x_id) else {
                return false;
            };
            let body_fv = subtree_free_vars(expr, body_id);
            if body_fv.contains(&sx) {
                return false;
            }
            if let Some(f) = facts {
                f.is_pure_subtree(expr, e_id) && f.is_indep_of_vars(sx, &body_fv)
            } else {
                false
            }
        }
        "rw_game_dead_assign_elim" => {
            let (Some(x_id), Some(e_id), Some(body_id)) = (
                get_var_id(active_env, "?x"),
                get_var_id(active_env, "?e"),
                get_var_id(active_env, "?body"),
            ) else {
                return false;
            };
            let Some(sx) = get_bare_sym(expr, x_id) else {
                return false;
            };
            if subtree_free_vars(expr, body_id).contains(&sx) {
                return false;
            }
            if let Some(f) = facts {
                f.is_pure_subtree(expr, e_id)
            } else {
                RelationalFactStore::new().is_pure_subtree(expr, e_id)
            }
        }
        "rw_game_alpha_rename" => {
            let (Some(x_id), Some(y_id), Some(e_id)) = (
                get_var_id(active_env, "?x"),
                get_var_id(active_env, "?y"),
                get_var_id(active_env, "?e"),
            ) else {
                return false;
            };
            let (Some(_sx), Some(sy)) = (get_bare_sym(expr, x_id), get_bare_sym(expr, y_id)) else {
                return false;
            };
            if subtree_free_vars(expr, e_id).contains(&sy) {
                return false;
            }
            if let Some(f) = facts {
                !f.is_reused(sy)
            } else {
                false
            }
        }
        _ => true,
    }
}
