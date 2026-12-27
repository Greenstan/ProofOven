use crate::lang::{CryptoAnalysis, CryptoLang, Sort};
use crate::types::{RewriteRuleMeta, RewriteStratum};
use egg::{Applier, Condition, ConditionalApplier, EGraph, Pattern, Rewrite, Subst, Symbol, Var};
use std::str::FromStr;

fn var(name: &str) -> Var {
    Var::from_str(name).expect("valid egg pattern variable")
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

/// Canonical manifest of all 120 registered, Lean-sound rewrite rules across all 4 strata.
/// Every `id` matches `theorem <id>_sound` in `lean/ProofOven/Metatheory/RewriteSoundness.lean` 1-to-1.
pub fn rule_manifest() -> Vec<RewriteRuleMeta> {
    use RewriteStratum::*;
    vec![
        // ── Stratum 1: Algebraic / Bitwise / Group / Pairing / TDP / NTT / Homomorphic (91 rules) ─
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

        // ── Stratum 2: Guarded Distributional / IT Masking (10 rules) ─────────────
        meta(
            "rw_otp_mask_elim",
            Distributional,
            "(sample ?k U (xor ?k ?m))",
            "(sample ?k U ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1",
        ),
        meta(
            "rw_add_mask_elim",
            Distributional,
            "(sample ?k Zq (add ?k ?m))",
            "(sample ?k Zq ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1",
        ),
        meta(
            "rw_gexp_blind",
            Distributional,
            "(sample ?r Zq (gexp ?g (add ?r ?x)))",
            "(sample ?r Zq (gexp ?g ?r))",
            "is_sym(?r) && !free_in(?r, ?x) && !free_in(?r, ?g) && count(?r, body) == 1",
        ),
        meta(
            "rw_dead_sample_elim",
            Distributional,
            "(sample ?k U ?body)",
            "?body",
            "is_sym(?k) && !free_in(?k, ?body)",
        ),
        meta(
            "rw_dead_sample_elim_zq",
            Distributional,
            "(sample ?k Zq ?body)",
            "?body",
            "is_sym(?k) && !free_in(?k, ?body)",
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
            "(sample ?k U (xor ?m ?k))",
            "(sample ?k U ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1",
        ),
        meta(
            "rw_add_mask_left_elim",
            Distributional,
            "(sample ?k Zq (add ?m ?k))",
            "(sample ?k Zq ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1",
        ),
        meta(
            "rw_mul_mask_left_elim",
            Distributional,
            "(sample ?k ZqStar (mul ?m ?k))",
            "(sample ?k ZqStar ?k)",
            "is_sym(?k) && !free_in(?k, ?m) && count(?k, body) == 1",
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
            "is_sym(?ad1) && is_sym(?ad2) && ?ad1 != ?ad2",
        ),
        meta(
            "rw_kem_implicit_reject_uniform",
            PackageHop,
            "(sample ?s U (kem_implicit_reject ?s ?ct))",
            "(sample ?s U ?s)",
            "is_sym(?s) && !free_in(?s, ?ct) && count(?s, body) == 1",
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
    var_sorts: Vec<(Var, Sort)>,
}

impl SortGuard {
    fn uniform(sort: Sort, vars: &[&str]) -> Self {
        Self {
            root_sort: sort,
            var_sorts: vars.iter().map(|v| (var(v), sort)).collect(),
        }
    }

    fn mixed(root_sort: Sort, vars: &[(&str, Sort)]) -> Self {
        Self {
            root_sort,
            var_sorts: vars.iter().map(|(v, s)| (var(v), *s)).collect(),
        }
    }
}

impl Condition<CryptoLang, CryptoAnalysis> for SortGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, subst: &Subst) -> bool {
        let eff_sort = |id: egg::Id, expected: Sort| {
            let d = &egraph[id].data;
            if d.constant.is_some()
                && !d.const_conflict
                && d.sort == Sort::Conflict
                && matches!(expected, Sort::BitVec | Sort::ZMod)
            {
                Sort::Unknown
            } else {
                d.sort
            }
        };
        if !eff_sort(eclass, self.root_sort).is_compatible(self.root_sort) {
            return false;
        }
        for (v, expected) in &self.var_sorts {
            if !eff_sort(subst[*v], *expected).is_compatible(*expected) {
                return false;
            }
        }
        true
    }
}

/// Guard for `rw_otp_mask_elim` and `rw_add_mask_elim`:
/// `?k` must be a bare symbol, must not occur free in `?m`, and its free multiplicity
/// in `(op ?k ?m)` must be strictly `1` (blocking Two-Time Pad and `(xor k k)`).
#[derive(Debug, Clone)]
struct MaskElimGuard {
    key: Var,
    msg: Var,
}

impl Condition<CryptoLang, CryptoAnalysis> for MaskElimGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let key_id = subst[self.key];
        let msg_id = subst[self.msg];
        let Some(key_sym) = egraph[key_id].data.symbol else {
            return false;
        };
        // Reject self-dependence (`k` free in `m`) and key reuse (count in `m` > 0).
        if egraph[msg_id].data.free_vars.contains(&key_sym) {
            return false;
        }
        let msg_count = egraph[msg_id].data.var_counts.get(&key_sym).copied().unwrap_or(0);
        // Combined body `(op k m)` has multiplicity `1 + msg_count == 1`.
        msg_count == 0
    }
}

/// Guard for `rw_gexp_blind`:
/// `?r` must be a bare symbol, not free in `?g` or `?x`, and multiplicity == 1 in body.
#[derive(Debug, Clone)]
struct GExpBlindGuard {
    rand: Var,
    base: Var,
    exp_other: Var,
}

impl Condition<CryptoLang, CryptoAnalysis> for GExpBlindGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let Some(r_sym) = egraph[subst[self.rand]].data.symbol else {
            return false;
        };
        let base_d = &egraph[subst[self.base]].data;
        let other_d = &egraph[subst[self.exp_other]].data;
        if base_d.free_vars.contains(&r_sym) || other_d.free_vars.contains(&r_sym) {
            return false;
        }
        let extra = base_d.var_counts.get(&r_sym).copied().unwrap_or(0)
            + other_d.var_counts.get(&r_sym).copied().unwrap_or(0);
        extra == 0
    }
}

/// Guard for `rw_dead_sample_elim` / `rw_dead_sample_elim_zq`:
/// `?k` must be a bare symbol and must not appear free in `?body`.
#[derive(Debug, Clone)]
struct DeadSampleGuard {
    key: Var,
    body: Var,
}

impl Condition<CryptoLang, CryptoAnalysis> for DeadSampleGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let Some(k_sym) = egraph[subst[self.key]].data.symbol else {
            return false;
        };
        !egraph[subst[self.body]].data.free_vars.contains(&k_sym)
    }
}

/// Guard for `rw_sample_unused_elim`:
/// `?k` must be a bare symbol, `?d` must be a non-uniform general distribution (so `U`/`Zq`
/// continue to fire `rw_dead_sample_elim` / `rw_dead_sample_elim_zq`), and `?k` must not
/// appear free in `?body`.
#[derive(Debug, Clone)]
struct UnusedSampleGuard {
    key: Var,
    dist: Var,
    body: Var,
}

impl Condition<CryptoLang, CryptoAnalysis> for UnusedSampleGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let Some(k_sym) = egraph[subst[self.key]].data.symbol else {
            return false;
        };
        if egraph[subst[self.dist]].data.is_uniform {
            return false;
        }
        !egraph[subst[self.body]].data.free_vars.contains(&k_sym)
    }
}

/// Guard for `rw_bv_rotl_rotr_inv`: root and `?x` must be BitVec-compatible, and `?k` must be
/// Unknown / ZMod / BitVec (not Group / Dist / Pkg / Conflict).
#[derive(Debug, Clone)]
struct RotGuard {
    val: Var,
    shift: Var,
}

impl Condition<CryptoLang, CryptoAnalysis> for RotGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, eclass: egg::Id, subst: &Subst) -> bool {
        if !egraph[eclass].data.sort.is_compatible(Sort::BitVec) {
            return false;
        }
        if !egraph[subst[self.val]].data.sort.is_compatible(Sort::BitVec) {
            return false;
        }
        matches!(
            egraph[subst[self.shift]].data.sort,
            Sort::Unknown | Sort::ZMod | Sort::BitVec
        )
    }
}

/// Guard for `rw_sample_commute`:
/// `?a` and `?b` must be distinct bare symbols, `?a` not free in `?db`, `?b` not free in `?da`.
#[derive(Debug, Clone)]
struct SampleCommuteGuard {
    a: Var,
    da: Var,
    b: Var,
    db: Var,
}

impl Condition<CryptoLang, CryptoAnalysis> for SampleCommuteGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let Some(sa) = egraph[subst[self.a]].data.symbol else {
            return false;
        };
        let Some(sb) = egraph[subst[self.b]].data.symbol else {
            return false;
        };
        if sa == sb || subst[self.a] == subst[self.b] {
            return false;
        }
        if egraph[subst[self.db]].data.free_vars.contains(&sa) {
            return false;
        }
        if egraph[subst[self.da]].data.free_vars.contains(&sb) {
            return false;
        }
        true
    }
}

/// Guard for `rw_ro_domain_split`:
/// `?t1` and `?t2` must be distinct domain tag symbols (rejects colliding tags `t == t`).
#[derive(Debug, Clone)]
struct DistinctTagsGuard {
    t1: Var,
    t2: Var,
}

impl Condition<CryptoLang, CryptoAnalysis> for DistinctTagsGuard {
    fn check(&self, egraph: &mut EGraph<CryptoLang, CryptoAnalysis>, _eclass: egg::Id, subst: &Subst) -> bool {
        let Some(s1) = egraph[subst[self.t1]].data.symbol else {
            return false;
        };
        let Some(s2) = egraph[subst[self.t2]].data.symbol else {
            return false;
        };
        s1 != s2 && subst[self.t1] != subst[self.t2]
    }
}

fn pat(s: &str) -> Pattern<CryptoLang> {
    s.parse().expect("valid CryptoLang pattern")
}

fn mk_rw(name: &str, lhs: &str, rhs: &str) -> Rewrite<CryptoLang, CryptoAnalysis> {
    Rewrite::new(name, pat(lhs), pat(rhs)).expect("valid rewrite rule")
}

fn mk_cond_rw<C>(
    name: &str,
    lhs: &str,
    rhs: &str,
    cond: C,
) -> Rewrite<CryptoLang, CryptoAnalysis>
where
    C: Condition<CryptoLang, CryptoAnalysis> + Send + Sync + 'static,
{
    let applier = ConditionalApplier {
        condition: cond,
        applier: pat(rhs),
    };
    Rewrite::new(name, pat(lhs), applier).expect("valid conditional rewrite rule")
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
                SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod), ("?b", Sort::ZMod)]),
            ),
            mk_cond_rw(
                &format!("rw_gexp_add{REV_SUFFIX}"),
                "(gexp ?g (add ?a ?b))",
                "(gmul (gexp ?g ?a) (gexp ?g ?b))",
                SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod), ("?b", Sort::ZMod)]),
            ),
            mk_cond_rw(
                "rw_gexp_mul",
                "(gexp (gexp ?g ?a) ?b)",
                "(gexp ?g (mul ?a ?b))",
                SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod), ("?b", Sort::ZMod)]),
            ),
            mk_cond_rw(
                &format!("rw_gexp_mul{REV_SUFFIX}"),
                "(gexp ?g (mul ?a ?b))",
                "(gexp (gexp ?g ?a) ?b)",
                SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod), ("?b", Sort::ZMod)]),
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
                SortGuard::mixed(Sort::Group, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?a", Sort::ZMod)]),
            ),
            mk_cond_rw(
                &format!("rw_pairing_bilin_left{REV_SUFFIX}"),
                "(gexp (pairing ?g1 ?g2) ?a)",
                "(pairing (gexp ?g1 ?a) ?g2)",
                SortGuard::mixed(Sort::Group, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?a", Sort::ZMod)]),
            ),
            mk_cond_rw(
                "rw_pairing_bilin_right",
                "(pairing ?g1 (gexp ?g2 ?b))",
                "(gexp (pairing ?g1 ?g2) ?b)",
                SortGuard::mixed(Sort::Group, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?b", Sort::ZMod)]),
            ),
            mk_cond_rw(
                &format!("rw_pairing_bilin_right{REV_SUFFIX}"),
                "(gexp (pairing ?g1 ?g2) ?b)",
                "(pairing ?g1 (gexp ?g2 ?b))",
                SortGuard::mixed(Sort::Group, &[("?g1", Sort::Group), ("?g2", Sort::Group), ("?b", Sort::ZMod)]),
            ),

            // Phase 4A: TDP, NTT & Homomorphic Algebra (+7)
            mk_rw("rw_tdp_eval_invert", "(tdp_inv ?td (tdp_eval ?pk ?x))", "?x"),
            mk_rw("rw_tdp_invert_eval", "(tdp_eval ?pk (tdp_inv ?td ?y))", "?y"),
            mk_cond_rw("rw_ntt_intt_inv", "(intt (ntt ?x))", "?x", SortGuard::uniform(Sort::ZMod, &["?x"])),
            mk_cond_rw("rw_intt_ntt_inv", "(ntt (intt ?x))", "?x", SortGuard::uniform(Sort::ZMod, &["?x"])),
            mk_cond_rw(
                "rw_paillier_add_hom",
                "(paillier_dec ?sk (gmul ?c1 ?c2))",
                "(add (paillier_dec ?sk ?c1) (paillier_dec ?sk ?c2))",
                SortGuard::mixed(Sort::ZMod, &[("?c1", Sort::Group), ("?c2", Sort::Group)]),
            ),
            mk_cond_rw(
                &format!("rw_paillier_add_hom{REV_SUFFIX}"),
                "(add (paillier_dec ?sk ?c1) (paillier_dec ?sk ?c2))",
                "(paillier_dec ?sk (gmul ?c1 ?c2))",
                SortGuard::mixed(Sort::ZMod, &[("?c1", Sort::Group), ("?c2", Sort::Group)]),
            ),
            mk_cond_rw(
                "rw_gm_xor_hom",
                "(gm_dec ?sk (gmul ?c1 ?c2))",
                "(xor (gm_dec ?sk ?c1) (gm_dec ?sk ?c2))",
                SortGuard::mixed(Sort::BitVec, &[("?c1", Sort::Group), ("?c2", Sort::Group)]),
            ),
            mk_cond_rw(
                &format!("rw_gm_xor_hom{REV_SUFFIX}"),
                "(xor (gm_dec ?sk ?c1) (gm_dec ?sk ?c2))",
                "(gm_dec ?sk (gmul ?c1 ?c2))",
                SortGuard::mixed(Sort::BitVec, &[("?c1", Sort::Group), ("?c2", Sort::Group)]),
            ),
            mk_cond_rw(
                "rw_elgamal_mul_hom",
                "(elgamal_dec ?sk (gmul ?c1 ?c2))",
                "(gmul (elgamal_dec ?sk ?c1) (elgamal_dec ?sk ?c2))",
                SortGuard::mixed(Sort::Group, &[("?c1", Sort::Group), ("?c2", Sort::Group)]),
            ),
            mk_cond_rw(
                &format!("rw_elgamal_mul_hom{REV_SUFFIX}"),
                "(gmul (elgamal_dec ?sk ?c1) (elgamal_dec ?sk ?c2))",
                "(elgamal_dec ?sk (gmul ?c1 ?c2))",
                SortGuard::mixed(Sort::Group, &[("?c1", Sort::Group), ("?c2", Sort::Group)]),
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
                SortGuard::mixed(Sort::Group, &[("?g", Sort::Group), ("?a", Sort::ZMod)]),
            ),
            mk_cond_rw("rw_pairing_inv_left", "(pairing (ginv ?g1) ?g2)", "(ginv (pairing ?g1 ?g2))", SortGuard::uniform(Sort::Group, &["?g1", "?g2"])),
            mk_cond_rw("rw_pairing_inv_right", "(pairing ?g1 (ginv ?g2))", "(ginv (pairing ?g1 ?g2))", SortGuard::uniform(Sort::Group, &["?g1", "?g2"])),
            mk_cond_rw("rw_pairing_id_left", "(pairing gid ?g2)", "gid", SortGuard::uniform(Sort::Group, &["?g2"])),
            mk_cond_rw("rw_pairing_id_right", "(pairing ?g1 gid)", "gid", SortGuard::uniform(Sort::Group, &["?g1"])),
            mk_cond_rw("rw_pairing_mul_left", "(pairing (gmul ?g1 ?g2) ?h)", "(gmul (pairing ?g1 ?h) (pairing ?g2 ?h))", SortGuard::uniform(Sort::Group, &["?g1", "?g2", "?h"])),

            // Phase 4B: Commitments / NTT / LWE / Rerandomization / Goldreich-Levin (+10)
            mk_cond_rw(
                "rw_commit_pedersen_hom",
                "(gmul (pedersen_commit ?m1 ?r1) (pedersen_commit ?m2 ?r2))",
                "(pedersen_commit (add ?m1 ?m2) (add ?r1 ?r2))",
                SortGuard::mixed(Sort::Group, &[("?m1", Sort::ZMod), ("?r1", Sort::ZMod), ("?m2", Sort::ZMod), ("?r2", Sort::ZMod)]),
            ),
            mk_cond_rw("rw_commit_pedersen_zero", "(pedersen_commit 0 0)", "gid", SortGuard::uniform(Sort::Group, &[])),
            mk_cond_rw("rw_ntt_add_hom", "(ntt (add ?a ?b))", "(add (ntt ?a) (ntt ?b))", SortGuard::uniform(Sort::ZMod, &["?a", "?b"])),
            mk_cond_rw("rw_ntt_zero", "(ntt 0)", "0", SortGuard::uniform(Sort::ZMod, &[])),
            mk_cond_rw("rw_intt_zero", "(intt 0)", "0", SortGuard::uniform(Sort::ZMod, &[])),
            mk_cond_rw("rw_lwe_sample_add_zero", "(add (lwe_sample ?a ?s ?e) 0)", "(lwe_sample ?a ?s ?e)", SortGuard::uniform(Sort::ZMod, &["?a", "?s", "?e"])),
            mk_cond_rw(
                "rw_paillier_rerand_dec",
                "(paillier_dec ?sk (paillier_rerand ?pk ?c ?r))",
                "(paillier_dec ?sk ?c)",
                SortGuard::mixed(Sort::ZMod, &[("?c", Sort::Group)]),
            ),
            mk_cond_rw(
                "rw_elgamal_rerand_dec",
                "(elgamal_dec ?sk (elgamal_rerand ?pk ?c ?r))",
                "(elgamal_dec ?sk ?c)",
                SortGuard::mixed(Sort::Group, &[("?c", Sort::Group)]),
            ),
            mk_cond_rw(
                "rw_gm_rerand_dec",
                "(gm_dec ?sk (gm_rerand ?pk ?c ?r))",
                "(gm_dec ?sk ?c)",
                SortGuard::mixed(Sort::BitVec, &[("?c", Sort::Group)]),
            ),
            mk_cond_rw("rw_gl_bit_zero", "(gl_bit ?x 0)", "0", SortGuard::uniform(Sort::BitVec, &["?x"])),
        ],
        Distributional => vec![
            mk_cond_rw(
                "rw_otp_mask_elim",
                "(sample ?k U (xor ?k ?m))",
                "(sample ?k U ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                },
            ),
            mk_cond_rw(
                "rw_add_mask_elim",
                "(sample ?k Zq (add ?k ?m))",
                "(sample ?k Zq ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                },
            ),
            mk_cond_rw(
                "rw_gexp_blind",
                "(sample ?r Zq (gexp ?g (add ?r ?x)))",
                "(sample ?r Zq (gexp ?g ?r))",
                GExpBlindGuard {
                    rand: var("?r"),
                    base: var("?g"),
                    exp_other: var("?x"),
                },
            ),
            mk_cond_rw(
                "rw_dead_sample_elim",
                "(sample ?k U ?body)",
                "?body",
                DeadSampleGuard {
                    key: var("?k"),
                    body: var("?body"),
                },
            ),
            mk_cond_rw(
                "rw_dead_sample_elim_zq",
                "(sample ?k Zq ?body)",
                "?body",
                DeadSampleGuard {
                    key: var("?k"),
                    body: var("?body"),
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
                "(sample ?k U (xor ?m ?k))",
                "(sample ?k U ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                },
            ),
            mk_cond_rw(
                "rw_add_mask_left_elim",
                "(sample ?k Zq (add ?m ?k))",
                "(sample ?k Zq ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                },
            ),
            mk_cond_rw(
                "rw_mul_mask_left_elim",
                "(sample ?k ZqStar (mul ?m ?k))",
                "(sample ?k ZqStar ?k)",
                MaskElimGuard {
                    key: var("?k"),
                    msg: var("?m"),
                },
            ),
        ],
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
                DistinctTagsGuard {
                    t1: var("?t1"),
                    t2: var("?t2"),
                },
            ),
        ],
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
            mk_rw(
                "rw_aead_enc_dec_roundtrip",
                "(aead_dec ?k ?n ?ad (aead_enc ?k ?n ?ad ?m))",
                "?m",
            ),
            mk_rw(
                "rw_kem_encaps_decaps_roundtrip",
                "(kem_decaps ?sk (kem_encaps ?pk ?r))",
                "(kem_ss ?pk ?r)",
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
                DistinctTagsGuard {
                    t1: var("?ad1"),
                    t2: var("?ad2"),
                },
            ),
            mk_cond_rw(
                "rw_kem_implicit_reject_uniform",
                "(sample ?s U (kem_implicit_reject ?s ?ct))",
                "(sample ?s U ?s)",
                MaskElimGuard {
                    key: var("?s"),
                    msg: var("?ct"),
                },
            ),
            mk_rw(
                "rw_fo_derand_enc_equiv",
                "(fo_enc ?pk ?m (ro ?tag ?m))",
                "(fo_derand_enc ?pk ?tag ?m)",
            ),
            mk_rw(
                "rw_prf_prg_stretch_equiv",
                "(prf_stretch ?k ?x)",
                "(prg_stretch ?k ?x)",
            ),
            mk_cond_rw(
                "rw_hybrid_step_id",
                "(hybrid ?p ?p)",
                "?p",
                SortGuard::uniform(Sort::Pkg, &["?p"]),
            ),
        ],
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
    rules
}

// Keep unused import check clean if Applier isn't directly referenced elsewhere.
#[allow(dead_code)]
fn _check_applier_bound<A: Applier<CryptoLang, CryptoAnalysis>>() {}
