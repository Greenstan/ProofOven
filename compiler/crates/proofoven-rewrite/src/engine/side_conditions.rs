use super::side_conditions_sort::check_sort_and_relational_side_condition;
use crate::lang::{
    bitvec_width_at_least, bitvec_width_covers, infer_dist_domain, infer_subtree_domain,
    infer_subtree_sort, is_const_tag_symbol, is_untyped_free_symbol, parse_group_order_tag,
    subtree_free_vars, subtree_var_counts, CryptoLang, DomainSize, DomainType, Sort,
    DEFAULT_GAME_MESSAGE_BITS,
};
use crate::relational::RelationalFactStore;
use crate::rules::{extract_canonical_key_pair_id, non_linear_meta_vars_ast};
use egg::{Id, PatternAst, RecExpr, Symbol, Var};
use std::collections::BTreeMap;

pub(super) fn get_var_id(env: &BTreeMap<Var, Id>, name: &str) -> Option<Id> {
    let v: Var = name.parse().ok()?;
    env.get(&v).copied()
}

pub(super) fn get_bare_sym(expr: &RecExpr<CryptoLang>, id: Id) -> Option<Symbol> {
    match expr[id] {
        CryptoLang::Symbol(s) => Some(s),
        _ => None,
    }
}

fn gcd_u64_replay(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_rule_side_condition(
    rule_id: &str,
    direction: &str,
    src_pat: &PatternAst<CryptoLang>,
    dst_pat: &PatternAst<CryptoLang>,
    before: &RecExpr<CryptoLang>,
    env: &BTreeMap<Var, Id>,
    after: &RecExpr<CryptoLang>,
    after_env: &BTreeMap<Var, Id>,
    facts: Option<&RelationalFactStore>,
) -> bool {
    let (expr, active_env) = if direction == "forward" {
        (before, env)
    } else {
        (after, after_env)
    };
    // Unified purity invariant for every non-linear (duplicating, contracting, or erasing)
    // rewrite rule (`RT-W14-13`), matching `rules::PureNonLinearGuard` 1-to-1.
    let pure_vars = non_linear_meta_vars_ast(src_pat, dst_pat);
    if !pure_vars.is_empty() {
        let empty_facts = RelationalFactStore::new();
        let active_facts = facts.unwrap_or(&empty_facts);
        if !pure_vars.iter().all(|v| {
            active_env
                .get(v)
                .is_some_and(|&id| active_facts.is_pure_subtree(expr, id))
        }) {
            return false;
        }
    }
    // Typed-domain conflict guard shared by single-domain algebraic / package rewrite rules:
    // known bit widths / moduli among matched operands must agree; unknown domains stay
    // unknown. Distributional rules manage their own typed side conditions (e.g. OTP key
    // width may exceed the message width), and heterogeneous multi-argument primitive rules
    // (such as AEAD with 128-bit key + 96-bit nonce + arbitrary AAD/message) legitimately
    // take distinct bit widths across different parameter slots.
    let skip_uniform_width_check = matches!(
        rule_id,
        "rw_otp_mask_elim"
            | "rw_add_mask_elim"
            | "rw_xor_mask_left_elim"
            | "rw_add_mask_left_elim"
            | "rw_mul_mask_left_elim"
            | "rw_gexp_blind"
            | "rw_dead_sample_elim"
            | "rw_dead_sample_elim_zq"
            | "rw_sample_commute"
            | "rw_sample_unused_elim"
            | "rw_frame_fresh_comm"
            | "rw_frame_indep_drop_unused"
            | "rw_itree_reject_unroll"
            | "rw_itree_reject_uniform"
            | "rw_kem_implicit_reject_uniform"
            | "rw_effect_sample_swap"
            | "rw_aead_enc_dec_roundtrip"
            | "rw_aead_aad_mismatch_reject"
            | "rw_kem_encaps_decaps_roundtrip"
            | "rw_ro_consistent"
            | "rw_ro_domain_split"
            | "rw_ro_lazy_eager"
            | "rw_ro_reprogram_hit"
            | "rw_ro_reprogram_miss"
            | "rw_prf_eval_consistent"
    );
    if !skip_uniform_width_check {
        let mut bv_width: Option<DomainSize> = None;
        let mut zm_mod: Option<DomainSize> = None;
        for &id in active_env.values() {
            if let Some(dom) = infer_subtree_domain(expr, id) {
                match dom {
                    DomainType::BitVec(w) => {
                        if let Some(prev) = bv_width {
                            if prev != w {
                                return false;
                            }
                        } else {
                            bv_width = Some(w);
                        }
                    }
                    DomainType::ZMod(q) | DomainType::ZqStar(q) => {
                        if let Some(prev) = zm_mod {
                            if prev != q {
                                return false;
                            }
                        } else {
                            zm_mod = Some(q);
                        }
                    }
                }
            }
        }
    }
    match rule_id {
        "rw_otp_mask_elim"
        | "rw_xor_mask_left_elim"
        | "rw_add_mask_elim"
        | "rw_add_mask_left_elim"
        | "rw_mul_mask_left_elim" => {
            let Some(k_id) = get_var_id(active_env, "?k") else { return false };
            let Some(m_id) = get_var_id(active_env, "?m") else { return false };
            let Some(d_id) = get_var_id(active_env, "?d") else { return false };
            let Some(k_sym) = get_bare_sym(expr, k_id) else { return false };
            let fv = subtree_free_vars(expr, m_id);
            let counts = subtree_var_counts(expr, m_id);
            if fv.contains(&k_sym) || counts.get(&k_sym).copied().unwrap_or(0) != 0 {
                return false;
            }
            let Some(key_dom) = infer_dist_domain(expr, d_id) else {
                return false;
            };
            let msg_dom = infer_subtree_domain(expr, m_id);
            match rule_id {
                "rw_otp_mask_elim" | "rw_xor_mask_left_elim" => {
                    let DomainType::BitVec(kw) = key_dom else { return false };
                    match msg_dom {
                        Some(DomainType::BitVec(mw)) => bitvec_width_covers(kw, mw),
                        None => matches!(expr[m_id], CryptoLang::Symbol(s) if is_untyped_free_symbol(s.as_str()))
                            && bitvec_width_at_least(kw, DEFAULT_GAME_MESSAGE_BITS),
                        _ => false,
                    }
                }
                "rw_add_mask_elim" | "rw_add_mask_left_elim" => {
                    let DomainType::ZMod(kq) = key_dom else { return false };
                    matches!(msg_dom, Some(DomainType::ZMod(mq)) if mq == kq)
                }
                "rw_mul_mask_left_elim" => {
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
                    if !domain_ok || concrete_q == 0 {
                        return false;
                    }
                    // Invertibility check when the message multiplier is a known constant.
                    let constant = match &expr[m_id] {
                        CryptoLang::Const(c) => Some(*c),
                        CryptoLang::One => Some(1),
                        CryptoLang::Zero => Some(0),
                        _ => None,
                    };
                    constant
                        .is_some_and(|c| c != 0 && gcd_u64_replay(c.unsigned_abs(), concrete_q) == 1)
                }
                _ => false,
            }
        }
        "rw_kem_implicit_reject_uniform"
        | "rw_prf_prg_stretch_equiv"
        | "rw_ro_domain_sep_comm"
        | "rw_itree_reject_uniform"
        | "rw_ntt_zero"
        | "rw_intt_zero"
        | "rw_paillier_add_hom"
        | "rw_gm_xor_hom"
        | "rw_elgamal_mul_hom" => false,
        "rw_tdp_eval_invert" | "rw_tdp_invert_eval" => {
            let (Some(pk_id), Some(td_id)) =
                (get_var_id(active_env, "?pk"), get_var_id(active_env, "?td"))
            else {
                return false;
            };
            let (Some(pk_s), Some(td_s)) = (get_bare_sym(expr, pk_id), get_bare_sym(expr, td_id))
            else {
                return false;
            };
            match (
                extract_canonical_key_pair_id("pk", pk_s.as_str()),
                extract_canonical_key_pair_id("td", td_s.as_str()),
            ) {
                (Some(x), Some(y)) => x == y,
                _ => false,
            }
        }
        "rw_kem_encaps_decaps_roundtrip" => {
            let (Some(pk_id), Some(sk_id)) =
                (get_var_id(active_env, "?pk"), get_var_id(active_env, "?sk"))
            else {
                return false;
            };
            let (Some(pk_s), Some(sk_s)) = (get_bare_sym(expr, pk_id), get_bare_sym(expr, sk_id))
            else {
                return false;
            };
            let kp_ok = match (
                extract_canonical_key_pair_id("pk", pk_s.as_str()),
                extract_canonical_key_pair_id("sk", sk_s.as_str()),
            ) {
                (Some(x), Some(y)) => x == y,
                _ => false,
            };
            let pure_check = |id: Id| {
                if let Some(f) = facts {
                    f.is_pure_subtree(expr, id)
                } else {
                    RelationalFactStore::new().is_pure_subtree(expr, id)
                }
            };
            kp_ok
                && ["?pk", "?r"]
                    .iter()
                    .all(|v| get_var_id(active_env, v).is_some_and(pure_check))
        }
        "rw_paillier_rerand_dec" | "rw_elgamal_rerand_dec" | "rw_gm_rerand_dec" => {
            let (Some(pk_id), Some(sk_id)) =
                (get_var_id(active_env, "?pk"), get_var_id(active_env, "?sk"))
            else {
                return false;
            };
            let (Some(pk_s), Some(sk_s)) = (get_bare_sym(expr, pk_id), get_bare_sym(expr, sk_id))
            else {
                return false;
            };
            let kp_ok = match (
                extract_canonical_key_pair_id("pk", pk_s.as_str()),
                extract_canonical_key_pair_id("sk", sk_s.as_str()),
            ) {
                (Some(x), Some(y)) => x == y,
                _ => false,
            };
            let pure_check = |id: Id| {
                if let Some(f) = facts {
                    f.is_pure_subtree(expr, id)
                } else {
                    RelationalFactStore::new().is_pure_subtree(expr, id)
                }
            };
            kp_ok
                && ["?pk", "?c", "?r"]
                    .iter()
                    .all(|v| get_var_id(active_env, v).is_some_and(pure_check))
        }
        "rw_ntt_intt_inv" | "rw_intt_ntt_inv" => {
            let Some(x_id) = get_var_id(active_env, "?x") else { return false };
            if !infer_subtree_sort(expr, x_id).is_compatible(Sort::ZMod) {
                return false;
            }
            match &expr[x_id] {
                CryptoLang::Ntt(_) | CryptoLang::Intt(_) => true,
                CryptoLang::Symbol(sym) => sym.as_str().contains("$ntt$"),
                _ => false,
            }
        }
        "rw_effect_sample_swap" => {
            let (Some(x_id), Some(d_id), Some(y_id), Some(e_id)) = (
                get_var_id(active_env, "?x"),
                get_var_id(active_env, "?d"),
                get_var_id(active_env, "?y"),
                get_var_id(active_env, "?e"),
            ) else {
                return false;
            };
            let (Some(sx), Some(sy)) = (get_bare_sym(expr, x_id), get_bare_sym(expr, y_id)) else {
                return false;
            };
            sx != sy
                && !subtree_free_vars(expr, e_id).contains(&sx)
                && !subtree_free_vars(expr, d_id).contains(&sy)
        }
        "rw_gexp_blind" => {
            let Some(r_id) = get_var_id(active_env, "?r") else { return false };
            let Some(g_id) = get_var_id(active_env, "?g") else { return false };
            let Some(x_id) = get_var_id(active_env, "?x") else { return false };
            let Some(d_id) = get_var_id(active_env, "?d") else { return false };
            let Some(r_sym) = get_bare_sym(expr, r_id) else { return false };
            if subtree_free_vars(expr, g_id).contains(&r_sym) {
                return false;
            }
            let fv = subtree_free_vars(expr, x_id);
            let counts = subtree_var_counts(expr, x_id);
            if fv.contains(&r_sym) || counts.get(&r_sym).copied().unwrap_or(0) != 0 {
                return false;
            }
            let Some(DomainType::ZMod(q)) = infer_dist_domain(expr, d_id) else {
                return false;
            };
            if !matches!(infer_subtree_domain(expr, x_id), Some(DomainType::ZMod(qm)) if qm == q) {
                return false;
            }
            match q {
                DomainSize::Symbolic(_) => true,
                DomainSize::Concrete(c) => {
                    get_bare_sym(expr, g_id)
                        .and_then(|s| parse_group_order_tag(s.as_str()))
                        == Some(c)
                }
            }
        }
        "rw_dead_sample_elim" | "rw_dead_sample_elim_zq" => {
            let Some(k_id) = get_var_id(active_env, "?k") else { return false };
            let Some(body_id) = get_var_id(active_env, "?body") else { return false };
            let Some(d_id) = get_var_id(active_env, "?d") else { return false };
            let Some(k_sym) = get_bare_sym(expr, k_id) else { return false };
            if subtree_free_vars(expr, body_id).contains(&k_sym) {
                return false;
            }
            match (rule_id, infer_dist_domain(expr, d_id)) {
                ("rw_dead_sample_elim", Some(DomainType::BitVec(w))) => w.is_positive_or_symbolic(),
                ("rw_dead_sample_elim_zq", Some(DomainType::ZMod(q))) => q.is_positive_or_symbolic(),
                _ => false,
            }
        }
        "rw_sample_unused_elim" => {
            let Some(k_id) = get_var_id(active_env, "?k") else { return false };
            let Some(d_id) = get_var_id(active_env, "?d") else { return false };
            let Some(body_id) = get_var_id(active_env, "?body") else { return false };
            let Some(k_sym) = get_bare_sym(expr, k_id) else { return false };
            if subtree_free_vars(expr, body_id).contains(&k_sym) {
                return false;
            }
            let pure_ok = if let Some(f) = facts {
                f.is_pure_subtree(expr, d_id)
            } else {
                RelationalFactStore::new().is_pure_subtree(expr, d_id)
            };
            pure_ok
                && get_bare_sym(expr, d_id)
                    .is_some_and(|s| s.as_str().starts_with("$dist$nonempty$"))
        }
        "rw_sample_commute" => {
            let (Some(a_id), Some(b_id), Some(da_id), Some(db_id)) = (
                get_var_id(env, "?a"),
                get_var_id(env, "?b"),
                get_var_id(env, "?da"),
                get_var_id(env, "?db"),
            ) else {
                return false;
            };
            let (Some(sa), Some(sb)) = (get_bare_sym(before, a_id), get_bare_sym(before, b_id)) else {
                return false;
            };
            sa != sb
                && !subtree_free_vars(before, db_id).contains(&sa)
                && !subtree_free_vars(before, da_id).contains(&sb)
        }
        "rw_ro_domain_split" => {
            let (Some(t1_id), Some(t2_id)) = (get_var_id(env, "?t1"), get_var_id(env, "?t2")) else {
                return false;
            };
            let (Some(s1), Some(s2)) = (get_bare_sym(before, t1_id), get_bare_sym(before, t2_id)) else {
                return false;
            };
            s1 != s2
        }
        "rw_aead_enc_dec_roundtrip" => {
            let pure_check = |id: Id| {
                if let Some(f) = facts {
                    f.is_pure_subtree(expr, id)
                } else {
                    RelationalFactStore::new().is_pure_subtree(expr, id)
                }
            };
            ["?k", "?n", "?ad"]
                .iter()
                .all(|v| get_var_id(active_env, v).is_some_and(pure_check))
        }
        "rw_aead_aad_mismatch_reject" => {
            let pure_check = |id: Id| {
                if let Some(f) = facts {
                    f.is_pure_subtree(expr, id)
                } else {
                    RelationalFactStore::new().is_pure_subtree(expr, id)
                }
            };
            if !["?k", "?n", "?m"]
                .iter()
                .all(|v| get_var_id(active_env, v).is_some_and(pure_check))
            {
                return false;
            }
            let (Some(ad1_id), Some(ad2_id)) =
                (get_var_id(active_env, "?ad1"), get_var_id(active_env, "?ad2"))
            else {
                return false;
            };
            let const_val = |id: Id| match expr[id] {
                CryptoLang::Zero => Some(0i64),
                CryptoLang::One => Some(1i64),
                CryptoLang::Const(c) => Some(c),
                _ => None,
            };
            if let (Some(c1), Some(c2)) = (const_val(ad1_id), const_val(ad2_id)) {
                return c1 != c2;
            }
            if let (Some(s1), Some(s2)) =
                (get_bare_sym(expr, ad1_id), get_bare_sym(expr, ad2_id))
            {
                return is_const_tag_symbol(s1.as_str())
                    && is_const_tag_symbol(s2.as_str())
                    && s1 != s2;
            }
            false
        }
        other => check_sort_and_relational_side_condition(other, expr, env, before, active_env, facts),
    }
}
