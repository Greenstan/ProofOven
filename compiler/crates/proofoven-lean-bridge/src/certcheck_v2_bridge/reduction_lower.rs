//! Honest non-fabricating V2 assumption & oracle-reduction lowering helpers (`PRF-17`).

use super::lower::{
    canon_expr_to_crypto, lower_ast_stmts, lower_domain, lower_pattern_var, AstReduction,
};
use crate::emit::sanitize_ident;
use proofoven_certcheck::{CryptoConst, CryptoExpr, GameIr, GameStmt, NonNegRat, RatBound};
use proofoven_ir::TheoremItem;
use proofoven_prover::game_lower::lower_syntax_expr;
use proofoven_prover::HopVerification;
use proofoven_syntax::{Expr, Spanned, Stmt};

pub(super) fn extract_assumption_name(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let strat = hop.strategy.trim();
    if let Some(rest) = strat.split_once(':').map(|(_, r)| r.trim()) {
        if !rest.is_empty() {
            return rest.to_string();
        }
    }
    if let Some(rest) = strat
        .split_once('(')
        .and_then(|(_, r)| r.strip_suffix(')'))
        .map(str::trim)
    {
        if !rest.is_empty() {
            return rest.to_string();
        }
    }
    if let Some(i) = item {
        for a in &i.assuming {
            let trimmed = a.trim();
            if !trimmed.is_empty()
                && (hop.loss_expr.contains(trimmed)
                    || hop.detail.contains(trimmed)
                    || hop.strategy.contains(trimmed))
            {
                return trimmed.to_string();
            }
        }
    }
    if let Some(i) = item {
        if let Some(first) = i.assuming.first() {
            if !first.trim().is_empty() {
                return first.trim().to_string();
            }
        }
    }
    let loss = hop.loss_expr.trim();
    if !loss.is_empty() && loss != "0" {
        return loss.to_string();
    }
    "Assump".to_string()
}

pub(super) fn infer_advantage_factor(loss: &RatBound, assumption_name: &str) -> NonNegRat {
    let adv_paren = format!("Adv({assumption_name})");
    let adv_under = format!("Adv_{assumption_name}");
    if let Some(c) = loss
        .terms
        .get(assumption_name)
        .or_else(|| loss.terms.get(&adv_paren))
        .or_else(|| loss.terms.get(&adv_under))
    {
        if c.is_positive() {
            return c.clone();
        }
    }
    NonNegRat::one()
}

pub(super) fn extract_reduction_name_from_detail(detail: &str) -> Option<String> {
    // Matches `verified reduction '<RedName>' to ...` emitted by prover.rs.
    let marker = "verified reduction '";
    let start = detail.find(marker)? + marker.len();
    let rest = &detail[start..];
    let end = rest.find('\'')?;
    let name = rest[..end].trim();
    if name.is_empty() {
        None
    } else {
        Some(name.to_string())
    }
}

/// Lower a functional-oracle `TopDecl::Reduction` (e.g. `reduction Red_PRF_CPA(f) for PRF:`)
/// into a concrete `GameIr` with `GameStmt::OracleCall` at every call `f(args...)`.
pub(super) fn lower_oracle_reduction_ctx(
    red_name: &str,
    red: &AstReduction<'_>,
    oracle_name: &str,
) -> Option<GameIr> {
    let oracle_param = red.params.first()?.name.as_str();
    let mut out = Vec::new();
    let mut saw_oracle_call = false;
    for sp in red.body {
        match &sp.node {
            Stmt::Assign { pattern, value, .. } => {
                let var = lower_pattern_var(pattern);
                if let Expr::Call { callee, args, .. } = &value.node {
                    if matches!(&callee.node, Expr::Ident(c) if c == oracle_param) {
                        saw_oracle_call = true;
                        let call_args = args
                            .iter()
                            .map(|a| canon_expr_to_crypto(&lower_syntax_expr(&a.value.node)))
                            .collect();
                        out.push(GameStmt::OracleCall {
                            dst: var,
                            oracle_name: oracle_name.to_string(),
                            args: call_args,
                        });
                        continue;
                    }
                }
                let expr = canon_expr_to_crypto(&lower_syntax_expr(&value.node));
                out.push(GameStmt::Assign { var, expr });
            }
            Stmt::Sample { pattern, dist, .. } => {
                let var = lower_pattern_var(pattern);
                let domain = lower_domain(&dist.node);
                out.push(GameStmt::Sample { var, domain });
            }
            Stmt::Return(Some(e)) => {
                let expr = canon_expr_to_crypto(&lower_syntax_expr(&e.node));
                out.push(GameStmt::Return { expr });
            }
            Stmt::Return(None) => {
                out.push(GameStmt::Return {
                    expr: CryptoExpr::Const(CryptoConst::Zero),
                });
            }
            _ => return None,
        }
    }
    if !saw_oracle_call {
        return None;
    }
    Some(GameIr {
        name: red_name.to_string(),
        params: Vec::new(),
        private_state: Vec::new(),
        stmts: out,
    })
}

pub(super) fn lower_assumption_pair_from_stmts(
    assump_name: &str,
    real_stmts: &[Spanned<Stmt>],
    ideal_stmts: &[Spanned<Stmt>],
) -> (GameIr, GameIr) {
    let mk = |suffix: &str, stmts: &[Spanned<Stmt>]| {
        let lowered = lower_ast_stmts(stmts);
        let mut priv_state = Vec::new();
        for st in &lowered {
            if let GameStmt::Sample { var, .. } = st {
                // Keep key/secret samples private when not directly returned.
                let directly_returned = matches!(
                    lowered.last(),
                    Some(GameStmt::Return { expr: CryptoExpr::Var(rv) }) if rv == var
                );
                if !directly_returned {
                    priv_state.push(var.clone());
                }
            }
        }
        // Collapse trailing `Assign { var: y, expr }; Return { expr: Var(y) }` into `Return { expr }`
        // when `y` is the final output so `splice_callee_call` binds the caller's `dst` directly.
        let mut compact = lowered;
        if compact.len() >= 2 {
            let last_ret_var = match compact.last() {
                Some(GameStmt::Return {
                    expr: CryptoExpr::Var(v),
                }) => Some(v.clone()),
                _ => None,
            };
            if let Some(rv) = last_ret_var {
                if let GameStmt::Assign { var, expr } = &compact[compact.len() - 2] {
                    if var == &rv {
                        let ret_e = expr.clone();
                        compact.pop();
                        compact.pop();
                        compact.push(GameStmt::Return { expr: ret_e });
                    }
                }
            }
        }
        let params = if compact.iter().any(|s| match s {
            GameStmt::Return { expr } | GameStmt::Assign { expr, .. } => {
                format!("{expr:?}").contains("\"x\"")
            }
            _ => false,
        }) {
            vec!["x".to_string()]
        } else {
            Vec::new()
        };
        GameIr {
            name: format!("{}_{suffix}", sanitize_ident(assump_name)),
            params,
            private_state: priv_state,
            stmts: compact,
        }
    };
    (mk("real", real_stmts), mk("ideal", ideal_stmts))
}
