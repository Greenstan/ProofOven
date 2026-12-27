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

/// Canonical manifest of all 33 registered, Lean-sound rewrite rules across all 4 strata.
/// Every `id` matches `theorem <id>_sound` in `lean/ProofOven/Metatheory/RewriteSoundness.lean` 1-to-1.
pub fn rule_manifest() -> Vec<RewriteRuleMeta> {
    use RewriteStratum::*;
    vec![
        // ── Stratum 1: Algebraic / Bitwise / Group (20 rules) ─────────────────────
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

        // ── Stratum 2: Guarded Distributional / IT Masking (6 rules) ──────────────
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

        // ── Stratum 3: Guarded Oracle / ROM (3 rules) ─────────────────────────────
        meta("rw_ro_lazy_eager", OracleRom, "(eager_ro ?tag ?x)", "(lazy_ro ?tag ?x)", "none"),
        meta("rw_ro_presample", OracleRom, "(lazy_ro ?tag ?x)", "(presample ?tag ?x)", "none"),
        meta(
            "rw_ro_domain_split",
            OracleRom,
            "(indep_ro ?t1 ?t2)",
            "(indep_ro ?t2 ?t1)",
            "is_sym(?t1) && is_sym(?t2) && ?t1 != ?t2",
        ),

        // ── Stratum 4: SSP Package Composition (4 rules) ──────────────────────────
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
        if !egraph[eclass].data.sort.is_compatible(self.root_sort) {
            return false;
        }
        for (v, expected) in &self.var_sorts {
            if !egraph[subst[*v]].data.sort.is_compatible(*expected) {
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
