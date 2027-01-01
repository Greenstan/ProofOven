use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;
use crate::type_canon::FnSig;
use crate::types::TypedIr;

use super::inverse_sig::{StaticFnInfo, canon_type_is_finite_tab_domain, derive_inverse_fn_sig, inverse_sig_span_key, static_field_base_path, static_resolve_sbox_sig, static_scheme_method_inverse_sig};

pub(super) struct StaticInverseAnalyzer<'a> {
    pub(super) ir: &'a TypedIr,
    pub(super) derive_ctx: crate::invert::DeriveContext,
    pub(super) fn_infos: BTreeMap<String, StaticFnInfo>,
    pub(super) sbox_sigs: BTreeMap<String, FnSig>,
    pub(super) inverse_pairs: BTreeMap<String, String>,
    pub(super) diags: &'a mut Vec<DiagnosticEnvelope>,
    pub(super) span_sigs: BTreeMap<String, FnSig>,
    pub(super) prefix: Vec<String>,
    pub(super) current_scheme: Option<String>,
    pub(super) locals: BTreeSet<String>,
    pub(super) last_offending_span: Option<Span>,
}

impl<'a> StaticInverseAnalyzer<'a> {
    fn display_for(&self, name: &str) -> String {
        if self.prefix.is_empty() {
            name.to_string()
        } else {
            format!("{}.{name}", self.prefix.join("."))
        }
    }

    fn find_scheme(&self, path: &str) -> Option<&'a crate::schemes::SchemeInfo> {
        if let Some(s) = self
            .ir
            .schemes
            .iter()
            .find(|s| s.qualified_name == path)
        {
            return Some(s);
        }
        let suffix = format!(".{path}");
        let mut matches = self
            .ir
            .schemes
            .iter()
            .filter(|s| s.qualified_name.ends_with(&suffix));
        let first = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        Some(first)
    }

    fn resolve_free_fn(
        &mut self,
        display: &str,
        wrt_override: Option<&str>,
    ) -> Result<FnSig, (&'static str, String)> {
        let Some(info) = self.fn_infos.get(display) else {
            return Err((
                "E_INVERSE_NOT_FOUND",
                format!("unknown inverse target `{display}`"),
            ));
        };
        if let Some(partner) = self.inverse_pairs.get(display) {
            if let Some(pi) = self.fn_infos.get(partner) {
                return Ok(pi.sig.clone());
            }
            return Err((
                "E_INVERSE_NOT_FOUND",
                format!("registered inverse `{partner}` for `{display}` was not found"),
            ));
        }
        if info.one_way {
            return Err((
                "E_NOT_INVERTIBLE",
                format!("function `{display}` is marked @one_way and cannot be inverted"),
            ));
        }
        if info.sig.params.is_empty() {
            return Err((
                "E_NOT_INVERTIBLE",
                format!("zero-argument function `{display}` has no wrt parameter to invert"),
            ));
        }
        let wrt_idx = match wrt_override {
            Some(name) => match info.sig.params.iter().position(|(p, _, _)| p == name) {
                Some(i) => i,
                None => {
                    return Err((
                        "E_NOT_INVERTIBLE",
                        format!("function `{display}` has no parameter named `{name}`"),
                    ))
                }
            },
            None => 0,
        };
        // For a known free function, resolve the inverse signature statically
        // (swap the wrt parameter type with the return type). Tier B tables are
        // checked lazily at runtime; for non-finite domains validate Tier C
        // derivation eagerly so unsupported statements report E_NOT_INVERTIBLE
        // with the offending statement span.
        let (wrt_name, wrt_ty, _) = &info.sig.params[wrt_idx];
        if !canon_type_is_finite_tab_domain(wrt_ty) {
            if let Some(decl) = self.derive_ctx.functions.get(display).cloned() {
                if let Err(err) = crate::invert::derive_inverse(&decl, wrt_name, &self.derive_ctx) {
                    if err.span.line > 0 {
                        self.last_offending_span = Some(err.span);
                    }
                    let loc = if err.span.line > 0 {
                        format!(" (offending statement at line {}, col {})", err.span.line, err.span.col)
                    } else {
                        String::new()
                    };
                    let hint = err
                        .hint
                        .as_ref()
                        .map(|h| format!(" Hint: {h}"))
                        .unwrap_or_default();
                    return Err((
                        "E_NOT_INVERTIBLE",
                        format!("function `{display}` cannot be inverted by Tier C derivation: {}{hint}{loc}", err.reason),
                    ));
                }
            }
        }
        Ok(derive_inverse_fn_sig(&info.sig, wrt_idx, None))
    }

    fn resolve_target(
        &mut self,
        target: &Expr,
        wrt_override: Option<&str>,
    ) -> Option<Result<FnSig, (&'static str, String)>> {
        match target {
            Expr::Ident(name) => {
                if let Some(sname) = &self.current_scheme {
                    if let Some(info) = self.find_scheme(sname) {
                        if let Some(m) = info.methods.iter().find(|m| &m.name == name) {
                            return Some(static_scheme_method_inverse_sig(
                                info,
                                m,
                                wrt_override,
                            ));
                        }
                    }
                }
                let candidate = self.display_for(name);
                if self.sbox_sigs.contains_key(&candidate) {
                    return Some(static_resolve_sbox_sig(&self.sbox_sigs, &candidate));
                }
                if self.sbox_sigs.contains_key(name) {
                    return Some(static_resolve_sbox_sig(&self.sbox_sigs, name));
                }
                if self.fn_infos.contains_key(&candidate) {
                    return Some(self.resolve_free_fn(&candidate, wrt_override));
                }
                if self.fn_infos.contains_key(name) {
                    return Some(self.resolve_free_fn(name, wrt_override));
                }
                if self.locals.contains(name) {
                    return None;
                }
                // Not a statically known function: defer to runtime unless it
                // looks like a direct unbound identifier target.
                Some(Err((
                    "E_INVERSE_NOT_FOUND",
                    format!("unknown function `{name}` in inverse expression `{name}^-1`"),
                )))
            }
            Expr::Field { base, field } => {
                let base_path = static_field_base_path(&base.node)?;
                if let Some(info) = self.find_scheme(&base_path) {
                    let Some(m) = info.methods.iter().find(|m| &m.name == field) else {
                        return Some(Err((
                            "E_INVERSE_NOT_FOUND",
                            format!(
                                "scheme `{}` has no method `{field}` to invert",
                                info.qualified_name
                            ),
                        )));
                    };
                    return Some(static_scheme_method_inverse_sig(info, m, wrt_override));
                }
                let sbox_path = format!("{base_path}.{field}");
                if self.sbox_sigs.contains_key(&sbox_path) {
                    return Some(static_resolve_sbox_sig(&self.sbox_sigs, &sbox_path));
                }
                // Imported/module-valued bases are resolved dynamically at runtime.
                None
            }
            _ => None,
        }
    }

    pub(super) fn check_inverse_at(
        &mut self,
        report_span: Span,
        target: &Expr,
        wrt_override: Option<&str>,
    ) {
        self.last_offending_span = None;
        match self.resolve_target(target, wrt_override) {
            Some(Ok(sig)) => {
                self.span_sigs
                    .insert(inverse_sig_span_key(report_span), sig);
            }
            Some(Err((code, msg))) => {
                let span = self.last_offending_span.take().unwrap_or(report_span);
                self.diags.push(
                    DiagnosticEnvelope::error(code, OvenVerdict::Raw, span, msg)
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Use an invertible scheme/codec method, register `@inverse(f)`, tabulate over a small finite parameter domain, or call the explicit inverse directly.",
                        ),
                );
            }
            None => {}
        }
    }

    pub(super) fn maybe_check_inv_call(
        &mut self,
        call_span: Span,
        callee: &Expr,
        args: &[CallArg],
    ) {
        if callee_base_name(callee) != Some("inv") {
            return;
        }
        let Some(first) = args.first() else {
            return;
        };
        let target_expr = &first.value.node;
        let is_known_target = match target_expr {
            Expr::Ident(name) => {
                self.fn_infos.contains_key(name)
                    || self.fn_infos.contains_key(&self.display_for(name))
                    || self.sbox_sigs.contains_key(name)
                    || self.sbox_sigs.contains_key(&self.display_for(name))
                    || self.current_scheme.as_ref().is_some_and(|s| {
                        self.find_scheme(s)
                            .is_some_and(|info| info.methods.iter().any(|m| &m.name == name))
                    })
            }
            Expr::Field { base, field } => static_field_base_path(&base.node)
                .and_then(|p| self.find_scheme(&p).map(|info| (info, field)))
                .is_some(),
            _ => false,
        };
        if !is_known_target {
            return;
        }
        let wrt_override = args
            .iter()
            .find(|a| a.name.as_deref() == Some("wrt"))
            .and_then(|a| match &a.value.node {
                Expr::Str(s) => Some(s.as_str()),
                _ => None,
            })
            .or_else(|| {
                args.get(1).and_then(|a| {
                    if a.name.is_none() {
                        match &a.value.node {
                            Expr::Str(s) => Some(s.as_str()),
                            _ => None,
                        }
                    } else {
                        None
                    }
                })
            });
        self.check_inverse_at(call_span, target_expr, wrt_override);
    }
}
