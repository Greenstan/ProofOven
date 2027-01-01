use proofoven_syntax::{Expr, Span, Spanned};
use super::expr_predicates::{expr_short_name, primary_secret_var};
use super::lattice::{InfoFlowFinding, Label, pick_span};
use super::state::{InfoFlowAnalyzer, PcState, ScopeEnv};

impl InfoFlowAnalyzer {
    fn push_finding(&mut self, finding: InfoFlowFinding) {
        let key = (
            finding.code.clone(),
            finding.protocol.clone(),
            finding.variable.clone(),
            finding.sink.clone(),
            finding.span.start,
            finding.span.end,
        );
        if self.seen_findings.insert(key) {
            self.findings.push(finding);
        }
    }

    pub(super) fn check_sink_spanned(
        &mut self,
        proto: &str,
        sink: &str,
        expr: &Spanned<Expr>,
        fallback_span: Span,
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) {
        let span = pick_span(expr.span, fallback_span);
        let prev_span = self.current_span;
        self.current_span = span;
        match &expr.node {
            Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
                for e in elems {
                    self.check_sink_spanned(proto, sink, e, span, env, pc);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.check_sink_spanned(proto, sink, k, span, env, pc);
                    self.check_sink_spanned(proto, sink, v, span, env, pc);
                }
            }
            _ => {
                if !self.emit_effects {
                    self.current_span = prev_span;
                    return;
                }
                let val = self.eval_expr_val(&expr.node, env, pc);
                if val.label() == Label::Declassified {
                    let scope = self.module_stack.clone();
                    for id in self.collect_declassified_idents(&expr.node, env, &scope) {
                        self.declassified_vars.insert(id);
                    }
                    self.current_span = prev_span;
                    return;
                }
                if val.label() == Label::Secret {
                    let direct_var = primary_secret_var(&expr.node, env);
                    let origin = val.secret_origin().map(str::to_string);
                    let var = direct_var
                        .clone()
                        .or_else(|| origin.clone())
                        .unwrap_or_else(|| expr_short_name(&expr.node));
                    self.findings_push_leak(proto, sink, var, origin, span);
                }
            }
        }
        self.current_span = prev_span;
    }

    pub(super) fn findings_push_leak(
        &mut self,
        proto: &str,
        sink: &str,
        var: String,
        origin: Option<String>,
        span: Span,
    ) {
        self.secret_vars.insert(var.clone());
        let message = match &origin {
            Some(orig) if orig != &var => format!(
                "secret-tainted variable `{var}` (influenced by `{orig}`) flows into `{sink}` in protocol `{proto}` without cryptographic hiding or explicit `declassify(...)`"
            ),
            _ => format!(
                "secret variable `{var}` flows directly into `{sink}` in protocol `{proto}` without cryptographic hiding or explicit `declassify(...)`"
            ),
        };
        self.push_finding(InfoFlowFinding {
            code: "E_INFOFLOW_SECRET_LEAK".to_string(),
            protocol: proto.to_string(),
            variable: var.clone(),
            sink: sink.to_string(),
            message,
            repair_hint: format!(
                "Hide `{var}` via encryption, commitment, hash, group exponentiation (e.g. `g^{var}`), one-time pad masking, or wrap in `declassify({var})` if intentional."
            ),
            span,
        });
    }
}
