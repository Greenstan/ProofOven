use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Expr, LambdaBody, Span};

use crate::infoflow::is_secret_name;

use super::context::ProofContext;
use super::helpers_ast::collect_pattern_idents;

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_expr_secret_escape(
        &self,
        expr: &Expr,
        span: Span,
        case_name: &str,
        corrupted_parties: &BTreeSet<String>,
        target_func: Option<&str>,
        local_bound: &mut BTreeSet<String>,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        let honest_secrets = self.secrets.honest_secrets_for(corrupted_parties);
        let honest_parties = self.secrets.honest_parties_for(corrupted_parties);
        let mut findings: Vec<(String, &'static str)> = Vec::new();
        self.scan_expr_for_secret_escapes(
            expr,
            corrupted_parties,
            &honest_secrets,
            &honest_parties,
            target_func,
            local_bound,
            &mut findings,
        );
        for (sym, reason) in findings {
            *has_failure = true;
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_SECRET_ESCAPE",
                    OvenVerdict::Burnt,
                    span,
                    format!("secret escape in '{case_name}': '{sym}' {reason}"),
                )
                .with_cause(BurnCause::SecretEscape)
                .with_repair("Restrict simulators and reductions to ideal leakage, public transcript messages, and corrupted-party state."),
            );
        }
    }

    pub(super) fn scan_expr_for_secret_escapes(
        &self,
        expr: &Expr,
        corrupted_parties: &BTreeSet<String>,
        honest_secrets: &BTreeSet<String>,
        honest_parties: &BTreeSet<String>,
        target_func: Option<&str>,
        local_bound: &BTreeSet<String>,
        out: &mut Vec<(String, &'static str)>,
    ) {
        match expr {
            Expr::Ident(name) => {
                if local_bound.contains(name)
                    || self.secrets.public_transcript_vars.contains(name)
                    || self.known_decls.contains(name)
                    || self.secrets.is_corrupted_owned(name, corrupted_parties)
                {
                    return;
                }
                if honest_secrets.contains(name) {
                    out.push((name.clone(), "references honest party private state/coin"));
                } else if is_secret_name(name) {
                    out.push((name.clone(), "references unguarded secret variable"));
                }
            }
            Expr::Field { base, field } => {
                if let Expr::Ident(b) = &base.node {
                    if b.eq_ignore_ascii_case("honest") || honest_parties.contains(b) {
                        out.push((
                            format!("{b}.{field}"),
                            "directly accesses honest party private field",
                        ));
                        return;
                    }
                }
                self.scan_expr_for_secret_escapes(
                    &base.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            // DS:EXT-GW5-120: Allow `|v|` only when the functionality explicitly leaks `|v|`;
            // otherwise recurse into `Card` / `Prob` / `Unary` / `InlineSample`.
            Expr::Card(inner) => {
                if let Expr::Ident(v) = &inner.node {
                    if self.secrets.is_card_leaked_for(target_func, v) {
                        return;
                    }
                }
                self.scan_expr_for_secret_escapes(
                    &inner.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Unary { expr: inner, .. }
            | Expr::InlineSample(inner)
            | Expr::Prob(inner) => {
                self.scan_expr_for_secret_escapes(
                    &inner.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr_for_secret_escapes(
                    &lhs.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &rhs.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Call { callee, using, args } => {
                self.scan_expr_for_secret_escapes(
                    &callee.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                // DS:EXT-GW5-103: Scan `using` clause expressions for secret escapes.
                for (_, uexpr) in using {
                    self.scan_expr_for_secret_escapes(
                        &uexpr.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
                for a in args {
                    self.scan_expr_for_secret_escapes(
                        &a.value.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::Index { base, index } => {
                self.scan_expr_for_secret_escapes(
                    &base.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &index.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Slice {
                base, start, end, ..
            } => {
                self.scan_expr_for_secret_escapes(
                    &base.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                if let Some(s) = start {
                    self.scan_expr_for_secret_escapes(
                        &s.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
                if let Some(e) = end {
                    self.scan_expr_for_secret_escapes(
                        &e.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::Range { start, end, .. } => {
                self.scan_expr_for_secret_escapes(
                    &start.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &end.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
                for it in items {
                    self.scan_expr_for_secret_escapes(
                        &it.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.scan_expr_for_secret_escapes(
                        &k.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                    self.scan_expr_for_secret_escapes(
                        &v.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            }
            | Expr::SetComp {
                elem,
                var,
                iter,
                filter,
            } => {
                self.scan_expr_for_secret_escapes(
                    &iter.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                let mut inner_bound = local_bound.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                inner_bound.extend(bound);
                self.scan_expr_for_secret_escapes(
                    &elem.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    &inner_bound,
                    out,
                );
                if let Some(f) = filter {
                    self.scan_expr_for_secret_escapes(
                        &f.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &inner_bound,
                        out,
                    );
                }
            }
            Expr::Lambda { params, body } => {
                let mut inner_bound = local_bound.clone();
                for p in params {
                    inner_bound.insert(p.name.clone());
                }
                match body {
                    LambdaBody::Expr(e) => self.scan_expr_for_secret_escapes(
                        &e.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        &inner_bound,
                        out,
                    ),
                    LambdaBody::Block(stmts) => {
                        // DS:EXT-GW5-96: Exhaustively scan every statement in block-bodied lambdas.
                        self.scan_stmts_for_secret_escapes(
                            stmts,
                            corrupted_parties,
                            honest_secrets,
                            honest_parties,
                            target_func,
                            &mut inner_bound,
                            out,
                        );
                    }
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.scan_expr_for_secret_escapes(
                    &cond.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &then_expr.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &else_expr.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Realizes { proto, func } => {
                self.scan_expr_for_secret_escapes(
                    &proto.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &func.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.scan_expr_for_secret_escapes(
                    &construction.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                self.scan_expr_for_secret_escapes(
                    &ideal.node,
                    corrupted_parties,
                    honest_secrets,
                    honest_parties,
                    target_func,
                    local_bound,
                    out,
                );
                if let Some(sim) = simulator {
                    self.scan_expr_for_secret_escapes(
                        &sim.node,
                        corrupted_parties,
                        honest_secrets,
                        honest_parties,
                        target_func,
                        local_bound,
                        out,
                    );
                }
            }
            Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_) => {}
        }
    }

}
