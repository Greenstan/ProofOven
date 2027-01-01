//! Scoped numeric environment construction, module scope chains, and
//! arithmetic expression evaluation against a `NumericEnv`.

use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Expr, Spanned, TopDecl};

use crate::bound_algebra::format_expr_compact;
use crate::estimator::eval_numeric_str;
use crate::keyspace::{eval_expr_numeric, NumericEnv};

pub(super) fn split_top_level_eq(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            '=' if depth == 0 => {
                let prev = s[..idx].chars().next_back();
                let next = s[idx + 1..].chars().next();
                if matches!(prev, Some('=' | '!' | '<' | '>')) || matches!(next, Some('=')) {
                    continue;
                }
                return Some((s[..idx].trim(), s[idx + 1..].trim()));
            }
            _ => {}
        }
    }
    None
}

pub(super) fn eval_finite_numeric(raw: &str, env: &NumericEnv) -> Option<f64> {
    eval_numeric_str_with_env(raw, env).filter(|v| v.is_finite())
}

/// Evaluate a numeric constant/assumption-argument expression using a scoped
/// `NumericEnv`. Supports literals (decimal, float, hex, binary), identifier
/// lookups in `env`, unary `+`/`-`, parentheses, and binary `+ - * / % ^`.
/// Rejects `NaN`, `inf`, unknown identifiers, and trailing garbage.
pub(crate) fn eval_numeric_str_with_env(raw: &str, env: &NumericEnv) -> Option<f64> {
    let t = raw.trim();
    if t.is_empty() {
        return None;
    }
    if let Ok(v) = t.parse::<f64>() {
        return v.is_finite().then_some(v);
    }
    if let Some(v) = eval_numeric_str(t)
        && v.is_finite()
    {
        return Some(v);
    }
    if let Some(&v) = env.get(t) {
        return v.is_finite().then_some(v);
    }
    let mut parser = EnvNumParser {
        input: t,
        pos: 0,
        env,
    };
    let val = parser.parse_add()?;
    parser.skip_ws();
    if parser.pos != parser.input.len() || !val.is_finite() {
        return None;
    }
    Some(val)
}

struct EnvNumParser<'a> {
    input: &'a str,
    pos: usize,
    env: &'a NumericEnv,
}

impl<'a> EnvNumParser<'a> {
    fn skip_ws(&mut self) {
        let bytes = self.input.as_bytes();
        while self.pos < bytes.len() && bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.input.as_bytes().get(self.pos).copied()
    }

    fn parse_add(&mut self) -> Option<f64> {
        let mut lhs = self.parse_mul()?;
        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'+') => {
                    self.pos += 1;
                    lhs += self.parse_mul()?;
                }
                Some(b'-') => {
                    self.pos += 1;
                    lhs -= self.parse_mul()?;
                }
                _ => return Some(lhs),
            }
            if !lhs.is_finite() {
                return None;
            }
        }
    }

    fn parse_mul(&mut self) -> Option<f64> {
        let mut lhs = self.parse_unary()?;
        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'*') => {
                    self.pos += 1;
                    lhs *= self.parse_unary()?;
                }
                Some(b'/') => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    if rhs.abs() <= 1e-12 {
                        return None;
                    }
                    lhs /= rhs;
                }
                Some(b'%') => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    if rhs.abs() <= 1e-12 {
                        return None;
                    }
                    lhs %= rhs;
                }
                _ => return Some(lhs),
            }
            if !lhs.is_finite() {
                return None;
            }
        }
    }

    fn parse_unary(&mut self) -> Option<f64> {
        self.skip_ws();
        match self.peek() {
            Some(b'-') => {
                self.pos += 1;
                Some(-self.parse_unary()?)
            }
            Some(b'+') => {
                self.pos += 1;
                self.parse_unary()
            }
            _ => self.parse_pow(),
        }
    }

    fn parse_pow(&mut self) -> Option<f64> {
        let base = self.parse_primary()?;
        self.skip_ws();
        if self.peek() == Some(b'^') {
            self.pos += 1;
            let exp = self.parse_unary()?;
            let res = base.powf(exp);
            return res.is_finite().then_some(res);
        }
        Some(base)
    }

    fn parse_primary(&mut self) -> Option<f64> {
        self.skip_ws();
        let b = self.peek()?;
        if b == b'(' {
            self.pos += 1;
            let v = self.parse_add()?;
            self.skip_ws();
            if self.peek() != Some(b')') {
                return None;
            }
            self.pos += 1;
            return Some(v);
        }
        if b.is_ascii_digit() {
            let start = self.pos;
            let bytes = self.input.as_bytes();
            if b == b'0'
                && matches!(bytes.get(self.pos + 1), Some(b'x' | b'X' | b'b' | b'B'))
            {
                let is_hex = matches!(bytes[self.pos + 1], b'x' | b'X');
                self.pos += 2;
                let dstart = self.pos;
                while self.pos < bytes.len()
                    && (bytes[self.pos] == b'_'
                        || if is_hex {
                            bytes[self.pos].is_ascii_hexdigit()
                        } else {
                            matches!(bytes[self.pos], b'0' | b'1')
                        })
                {
                    self.pos += 1;
                }
                if self.pos == dstart {
                    return None;
                }
                let cleaned = self.input[dstart..self.pos].replace('_', "");
                let radix = if is_hex { 16 } else { 2 };
                return u128::from_str_radix(&cleaned, radix).ok().map(|v| v as f64);
            }
            while self.pos < bytes.len()
                && (bytes[self.pos].is_ascii_digit() || bytes[self.pos] == b'_' || bytes[self.pos] == b'.')
            {
                self.pos += 1;
            }
            let cleaned = self.input[start..self.pos].replace('_', "");
            return cleaned.parse::<f64>().ok().filter(|v| v.is_finite());
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = self.pos;
            let bytes = self.input.as_bytes();
            while self.pos < bytes.len()
                && (bytes[self.pos].is_ascii_alphanumeric()
                    || bytes[self.pos] == b'_'
                    || bytes[self.pos] == b'.')
            {
                self.pos += 1;
            }
            let ident = &self.input[start..self.pos];
            return self.env.get(ident).copied().filter(|v| v.is_finite());
        }
        None
    }
}

pub(super) fn join_qual(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_string()
    } else {
        format!("{prefix}.{name}")
    }
}

#[derive(Default)]
struct ScopeNumericDecls<'a> {
    defaults: Vec<(&'a str, &'a Expr)>,
    consts: Vec<(&'a str, &'a Expr)>,
}

pub(super) fn module_scope_chain(scope_mod: &str) -> Vec<String> {
    let mut chain = vec![String::new()];
    let trimmed = scope_mod.trim().trim_matches('.');
    if trimmed.is_empty() {
        return chain;
    }
    let mut cur = String::new();
    for seg in trimmed.split('.').filter(|s| !s.is_empty()) {
        if !cur.is_empty() {
            cur.push('.');
        }
        cur.push_str(seg);
        chain.push(cur.clone());
    }
    chain
}

fn collect_scoped_numeric_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    scope: &str,
    by_scope: &mut BTreeMap<String, ScopeNumericDecls<'a>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, params, body, .. } => {
                let qual = join_qual(scope, name);
                let mod_entry = by_scope.entry(qual.clone()).or_default();
                for p in params {
                    if let Some(def) = &p.default {
                        mod_entry.defaults.push((p.name.as_str(), &def.node));
                    }
                }
                collect_scoped_numeric_decls(body, &qual, by_scope);
            }
            TopDecl::Algebra { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                let entry = by_scope.entry(scope.to_string()).or_default();
                for p in params {
                    if let Some(def) = &p.default {
                        entry.defaults.push((p.name.as_str(), &def.node));
                    }
                }
                collect_scoped_numeric_decls(body, scope, by_scope);
            }
            TopDecl::SecParam { name, default } => {
                if let Some(def) = default {
                    by_scope
                        .entry(scope.to_string())
                        .or_default()
                        .defaults
                        .push((name.as_str(), &def.node));
                }
            }
            TopDecl::Const { name, value, .. } => {
                by_scope
                    .entry(scope.to_string())
                    .or_default()
                    .consts
                    .push((name.as_str(), &value.node));
            }
            _ => {}
        }
    }
}

fn eval_numeric_decl_expr(expr: &Expr, env: &NumericEnv) -> Option<f64> {
    eval_expr_numeric(expr, env)
        .or_else(|| eval_numeric_str_with_env(&format_expr_compact(expr), env))
        .filter(|v| v.is_finite())
}

pub(super) fn build_scoped_numeric_env_inner(
    items: &[Spanned<TopDecl>],
    scope_mod: &str,
) -> (NumericEnv, BTreeSet<String>) {
    let mut by_scope: BTreeMap<String, ScopeNumericDecls<'_>> = BTreeMap::new();
    collect_scoped_numeric_decls(items, "", &mut by_scope);

    let mut env = NumericEnv::new();
    let mut unresolved = BTreeSet::new();
    // DS:EXT-GW5-50: evaluate scopes from outermost (root) to innermost (`scope_mod`)
    // so inner `const N = 16` ALWAYS shadows outer `const N = 3072` regardless of
    // declaration order in the file.
    for scope in module_scope_chain(scope_mod) {
        let Some(decls) = by_scope.get(&scope) else {
            continue;
        };
        let mut own_env = NumericEnv::new();
        for _ in 0..8 {
            let mut changed = false;
            let mut lookup_env = env.clone();
            lookup_env.extend(own_env.clone());
            for &(name, expr) in &decls.defaults {
                if let Some(v) = eval_numeric_decl_expr(expr, &lookup_env) {
                    if own_env.get(name) != Some(&v) {
                        own_env.insert(name.to_string(), v);
                        lookup_env.insert(name.to_string(), v);
                        changed = true;
                    }
                }
            }
            for &(name, expr) in &decls.consts {
                if let Some(v) = eval_numeric_decl_expr(expr, &lookup_env) {
                    if own_env.get(name) != Some(&v) {
                        own_env.insert(name.to_string(), v);
                        lookup_env.insert(name.to_string(), v);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // Track unresolved consts declared in this scope; resolved inner bindings clear them.
        for &(name, _) in &decls.consts {
            if own_env.contains_key(name) {
                unresolved.remove(name);
            } else {
                unresolved.insert(name.to_string());
                if !scope.is_empty() {
                    unresolved.insert(format!("{scope}.{name}"));
                }
                env.remove(name);
            }
        }
        env.extend(own_env);
    }
    (env, unresolved)
}

/// Build a lexically scoped `NumericEnv` for `scope_mod` by resolving root
/// declarations outward-to-inward along the module chain so inner `const`
/// definitions always shadow outer ones regardless of source declaration order.
pub(crate) fn build_scoped_numeric_env(items: &[Spanned<TopDecl>], scope_mod: &str) -> NumericEnv {
    build_scoped_numeric_env_inner(items, scope_mod).0
}
