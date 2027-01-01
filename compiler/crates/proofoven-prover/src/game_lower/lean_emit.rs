use proofoven_syntax::{Spanned, Stmt};
use std::collections::BTreeMap;

use super::binder_canon::GameEquivResult;
use super::canon_ir::CanonExpr;
use super::deep_crypto::DeepCryptoExpr;
use super::dist_enc::{canon_expr_dist_arg_env, canon_signed_int_lit, dist_enc_str};
use super::equiv::check_adjacent_games_equiv;
use super::lift_impure::{canonicalize_game_decl, canonicalize_game_stmts};
use super::sexp::normalize_sample_dist;
use super::to_crypto_loop::canon_int_lit;
use super::to_crypto_stmts::lower_canon_stmts_to_crypto_expr;

pub(super) fn normalize_canon_dist_env(dist: &CanonExpr, var_types: &BTreeMap<String, String>) -> String {
    match dist {
        CanonExpr::Var(s) if s == "Z_q" || s == "ZMod" => "$zq$q".to_string(),
        CanonExpr::Var(s) => normalize_sample_dist(s),
        CanonExpr::Call { callee, args } => {
            let low = callee.to_ascii_lowercase();
            if low == "uniform" {
                if let Some(a0) = args.first() {
                    if let CanonExpr::Call {
                        callee: rc,
                        args: rargs,
                    } = a0
                    {
                        if (rc == "$range" || rc == "$range_inc") && rargs.len() == 2 {
                            let rtag = if rc == "$range_inc" {
                                "range_inc"
                            } else {
                                "range"
                            };
                            // AUD-PRV-7: Preserve range bounds and reject empty ranges (`uniform(5..2)`).
                            if let (Some(lo), Some(hi)) = (
                                canon_signed_int_lit(&rargs[0]),
                                canon_signed_int_lit(&rargs[1]),
                            ) {
                                let empty = if rtag == "range_inc" {
                                    lo > hi
                                } else {
                                    lo >= hi
                                };
                                if empty {
                                    return format!("$dist$empty$uniform${rtag}${lo}${hi}");
                                }
                            }
                            return format!(
                                "$dist$uniform${rtag}${}${}",
                                canon_expr_dist_arg_env(&rargs[0], var_types),
                                canon_expr_dist_arg_env(&rargs[1], var_types)
                            );
                        }
                    }
                    return normalize_canon_dist_env(a0, var_types);
                }
                return "BitVec".to_string();
            }
            if matches!(low.as_str(), "bits" | "bitvec" | "bits_dom") {
                if let Some(n) = args.first().and_then(canon_int_lit) {
                    format!("$bits${n}")
                } else if let Some(CanonExpr::Var(sym)) = args.first() {
                    let mapped = var_types.get(sym).map(String::as_str).unwrap_or(sym.as_str());
                    format!("$bits$sym${mapped}")
                } else if let Some(a0) = args.first() {
                    format!("$bits$expr${}", canon_expr_dist_arg_env(a0, var_types))
                } else {
                    "BitVec".to_string()
                }
            } else if matches!(low.as_str(), "z" | "zmod" | "zq" | "z_q" | "zq_dom") {
                if let Some(q) = args.first().and_then(canon_int_lit) {
                    format!("$zq${q}")
                } else if let Some(CanonExpr::Var(sym)) = args.first() {
                    let mapped = var_types.get(sym).map(String::as_str).unwrap_or(sym.as_str());
                    format!("$zq$sym${mapped}")
                } else if let Some(a0) = args.first() {
                    format!("$zq$expr${}", canon_expr_dist_arg_env(a0, var_types))
                } else {
                    "ZMod".to_string()
                }
            } else if matches!(low.as_str(), "zqstar" | "zq_star" | "zqstar_dom") {
                if let Some(q) = args.first().and_then(canon_int_lit) {
                    format!("$zqstar${q}")
                } else if let Some(CanonExpr::Var(sym)) = args.first() {
                    let mapped = var_types.get(sym).map(String::as_str).unwrap_or(sym.as_str());
                    format!("$zqstar$sym${mapped}")
                } else if let Some(a0) = args.first() {
                    format!("$zqstar$expr${}", canon_expr_dist_arg_env(a0, var_types))
                } else {
                    "ZqStar".to_string()
                }
            } else if !args.is_empty() {
                // AUD-PRV-7 + Kimi:RT-1-32: Preserve callee name, arity, and injective encoded args.
                let rendered: Vec<String> = args
                    .iter()
                    .map(|a| canon_expr_dist_arg_env(a, var_types))
                    .collect();
                format!(
                    "$dist$c${}${}${}",
                    dist_enc_str(callee),
                    args.len(),
                    rendered.join("$")
                )
            } else {
                callee.clone()
            }
        }
        other => format!("$dist${}", canon_expr_dist_arg_env(other, var_types)),
    }
}

/// Lower a `.oven` `game` statement slice directly to `DeepCryptoExpr` after canonicalization.
pub fn lower_game_to_crypto_expr(stmts: &[Spanned<Stmt>]) -> DeepCryptoExpr {
    let canon = canonicalize_game_stmts(stmts);
    lower_canon_stmts_to_crypto_expr(&canon)
}

/// Lower a `.oven` `game` declaration directly into a Lean 4 `StatePkg` + `CryptoExpr` + `PRHL`
/// obligation snippet compatible with `ProofOven.Kernel.StatePkg`, `PRHL`, and `CryptoExpr`.
pub fn lower_game_to_lean_state_pkg(name: &str, stmts: &[Spanned<Stmt>]) -> String {
    let game = canonicalize_game_decl(name, stmts);
    let slug = sanitize_lean_id(name);
    let expr_lean = game.crypto_expr.to_lean();
    format!(
        "def expr_{slug} : CryptoExpr :=\n  {expr_lean}\n\n\
         def pkg_{slug} : StatePkg EmptyIface DecisionIface where\n  \
           State   := CryptoExpr\n  \
           init    := expr_{slug}\n  \
           handler := fun _ _ => .get (fun s => .ret (s == expr_{slug}))\n\n\
         def dist_{slug} : FinSPMF CryptoExpr := FinSPMF.pure expr_{slug}\n\n\
         theorem prhl_refl_{slug} : Coupling Eq dist_{slug} dist_{slug} :=\n  \
           prhl_refl dist_{slug}\n"
    )
}

/// Emit a Lean 4 `PRHL` / `CryptoExpr` equivalence obligation between two lowered `.oven` games.
pub fn lower_adjacent_games_to_lean_prhl(
    lhs_name: &str,
    lhs_stmts: &[Spanned<Stmt>],
    rhs_name: &str,
    rhs_stmts: &[Spanned<Stmt>],
) -> String {
    let lhs_slug = sanitize_lean_id(lhs_name);
    let rhs_slug = sanitize_lean_id(rhs_name);
    let mut out = String::new();
    out.push_str(&lower_game_to_lean_state_pkg(lhs_name, lhs_stmts));
    out.push('\n');
    out.push_str(&lower_game_to_lean_state_pkg(rhs_name, rhs_stmts));
    let eq_res = check_adjacent_games_equiv(lhs_stmts, rhs_stmts);
    if matches!(eq_res, GameEquivResult::CanonIdentical { .. }) {
        out.push_str(&format!(
            "\ntheorem canon_eq_{lhs_slug}_{rhs_slug} : expr_{lhs_slug} = expr_{rhs_slug} := rfl\n\
             theorem prhl_eq_{lhs_slug}_{rhs_slug} : Coupling Eq dist_{lhs_slug} dist_{rhs_slug} :=\n  \
               by rw [dist_{lhs_slug}, dist_{rhs_slug}, canon_eq_{lhs_slug}_{rhs_slug}]; exact prhl_refl _\n"
        ));
    }
    out
}

fn sanitize_lean_id(raw: &str) -> String {
    let mut out: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert_str(0, "g_");
    }
    out.to_ascii_lowercase()
}

