use proofoven_ir::scheme_roles::{PrimitiveRole, classify_stdlib_owner};
use proofoven_syntax::Expr;
use super::scheme_helpers::{callee_path, is_canonical_crypto_namespace, is_hiding_path_name, is_known_std_curve_name, is_pk_crypto_namespace, is_scheme_hiding_path};
use super::state::{InfoFlowAnalyzer, ScopeEnv};

impl InfoFlowAnalyzer {
    pub(super) fn is_declared_algebra(&self, name: &str) -> bool {
        if self.declared_algebras.contains(name) {
            return true;
        }
        for depth in (0..=self.module_stack.len()).rev() {
            let candidate = if depth == 0 {
                name.to_string()
            } else {
                format!("{}.{name}", self.module_stack[..depth].join("."))
            };
            if self.declared_algebras.contains(&candidate) {
                return true;
            }
        }
        false
    }

    fn is_group_owner_expr(&self, expr: &Expr, env: &ScopeEnv) -> bool {
        let scope = &self.module_stack;
        match expr {
            Expr::Ident(name) => {
                if env.group_owners.contains(name) {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                if self.resolve_const_def(name, scope).is_some() {
                    return false;
                }
                let canon = self.canonicalize_path(name, env, scope);
                if self.is_declared_algebra(name) || self.is_declared_algebra(&canon) {
                    return true;
                }
                is_known_std_curve_name(&canon)
            }
            Expr::Field { .. } => {
                let raw = callee_path(expr);
                if raw.is_empty() {
                    return false;
                }
                let root = raw.split('.').next().unwrap_or(&raw);
                if env.locally_bound.contains(root) && !env.group_owners.contains(root) {
                    return false;
                }
                if self.resolve_const_def(&raw, scope).is_some()
                    || self.resolve_const_def(root, scope).is_some()
                {
                    return false;
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                if self.is_declared_algebra(&raw) || self.is_declared_algebra(&canon) {
                    return true;
                }
                let canon_root = canon.split('.').next().unwrap_or(&canon);
                if canon_root == "std" && !env.locally_bound.contains("std") {
                    return true;
                }
                is_known_std_curve_name(&canon)
            }
            _ => false,
        }
    }

    pub(super) fn is_verified_pow_generator(&self, expr: &Expr, env: &ScopeEnv) -> bool {
        let scope = &self.module_stack;
        match expr {
            Expr::Ident(name) => {
                if env.group_generators.contains(name)
                    || env.get(name).is_some_and(|v| v.is_verified_generator)
                {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                if self.resolve_const_def(name, scope).is_some()
                    || self.lookup_import_alias(name, scope).is_some()
                {
                    return false;
                }
                let empty = ScopeEnv::default();
                if self.is_shadowed_by_user_def(expr, &empty, scope) {
                    return false;
                }
                name == "g" || (name == "G" && self.is_declared_algebra(name))
            }
            Expr::Field { base, field } => {
                matches!(field.as_str(), "g" | "G" | "gen")
                    && self.is_group_owner_expr(&base.node, env)
            }
            _ => false,
        }
    }

    pub(super) fn is_verified_mul_generator(&self, expr: &Expr, env: &ScopeEnv) -> bool {
        let scope = &self.module_stack;
        match expr {
            Expr::Ident(name) => {
                if env.group_generators.contains(name)
                    || env.get(name).is_some_and(|v| v.is_verified_generator)
                {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                if self.resolve_const_def(name, scope).is_some()
                    || self.lookup_import_alias(name, scope).is_some()
                {
                    return false;
                }
                let empty = ScopeEnv::default();
                if self.is_shadowed_by_user_def(expr, &empty, scope) {
                    return false;
                }
                // Preserve implicit curve generator `G` (e.g. `pk = G * sk`) when
                // unshadowed by locals, constants, imports, or user defs.
                name == "G"
            }
            Expr::Field { base, field } => {
                matches!(field.as_str(), "g" | "G") && self.is_group_owner_expr(&base.node, env)
            }
            _ => false,
        }
    }

    pub(super) fn is_trusted_crypto_init(&self, expr: &Expr, env: &ScopeEnv, scope: &[String]) -> (bool, bool) {
        match expr {
            Expr::Ident(name) => {
                if env.trusted_crypto_owners.contains(name) {
                    return (true, env.pk_crypto_owners.contains(name));
                }
                if env.locally_bound.contains(name) {
                    return (false, false);
                }
                if self.is_shadowed_by_user_def(expr, env, scope) {
                    return (false, false);
                }
                let canon = self.canonicalize_path(name, env, scope);
                let trusted =
                    self.is_imported_std_name(name, scope) || is_canonical_crypto_namespace(&canon);
                let pk = is_pk_crypto_namespace(&canon);
                (trusted, pk)
            }
            Expr::Field { .. } => {
                let raw = callee_path(expr);
                if raw.is_empty() {
                    return (false, false);
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                let trusted = self.is_trusted_qualified_owner(&canon, env, scope);
                let pk = is_pk_crypto_namespace(&canon);
                (trusted, pk)
            }
            Expr::Call { callee, .. } => {
                if self.is_shadowed_by_user_def(&callee.node, env, scope) {
                    return (false, false);
                }
                let raw = callee_path(&callee.node);
                if raw.is_empty() {
                    return (false, false);
                }
                let root = raw.split('.').next().unwrap_or(&raw);
                if env.locally_bound.contains(root) && !env.trusted_crypto_owners.contains(root) {
                    return (false, false);
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                let (owner, tail) = match canon.rsplit_once('.') {
                    Some((o, t)) => (Some(o), t),
                    None => (None, canon.as_str()),
                };
                match owner {
                    Some(o) => (
                        self.is_trusted_qualified_owner(o, env, scope),
                        is_pk_crypto_namespace(o) || is_pk_crypto_namespace(&canon),
                    ),
                    None => {
                        let trusted = !env.locally_bound.contains(tail)
                            && (self.is_imported_std_name(tail, scope)
                                || is_canonical_crypto_namespace(tail));
                        (trusted, is_pk_crypto_namespace(tail))
                    }
                }
            }
            _ => (false, false),
        }
    }

    pub(super) fn is_trusted_qualified_owner(&self, owner: &str, env: &ScopeEnv, scope: &[String]) -> bool {
        let canon = self.canonicalize_path(owner, env, scope);
        let root = canon.split('.').next().unwrap_or(&canon);
        if env.locally_bound.contains(root) {
            return env.trusted_crypto_owners.contains(root);
        }
        if root == "std" {
            return true;
        }
        if let Some(raw_root) = owner.split('.').next() {
            if env.locally_bound.contains(raw_root) && !env.trusted_crypto_owners.contains(raw_root)
            {
                return false;
            }
        }
        if self.is_user_defined_type_or_scheme(&canon, scope) {
            return false;
        }
        self.is_imported_std_name(&canon, scope)
            || is_canonical_crypto_namespace(&canon)
            || classify_stdlib_owner(&canon) != PrimitiveRole::Unknown
    }

    pub(super) fn is_effective_declassify_callee(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        // Builtin `declassify` is strictly unshadowed, case-sensitive bare `Ident("declassify")`.
        let Expr::Ident(name) = callee else {
            return false;
        };
        if name != "declassify" {
            return false;
        }
        if env.locally_bound.contains(name) || env.closures.contains_key(name) {
            return false;
        }
        if self.lookup_import_alias(name, scope).is_some() {
            return false;
        }
        if self.resolve_const_def(name, scope).is_some() {
            return false;
        }
        if self.is_shadowed_by_user_def(callee, env, scope) {
            return false;
        }
        true
    }

    pub(super) fn is_effective_declassify_call(&self, expr: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        matches!(expr, Expr::Call { callee, .. } if self.is_effective_declassify_callee(&callee.node, env, scope))
    }

    pub(super) fn collect_declassified_idents(
        &self,
        expr: &Expr,
        env: &ScopeEnv,
        scope: &[String],
    ) -> Vec<String> {
        let mut out = Vec::new();
        if let Expr::Call { callee, args, .. } = expr {
            if self.is_effective_declassify_callee(&callee.node, env, scope) {
                for a in args {
                    if let Expr::Ident(id) = &a.value.node {
                        out.push(id.clone());
                    }
                }
            }
        }
        out
    }

    pub(super) fn is_effective_hiding_callee(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        let raw = callee_path(callee);
        if raw.is_empty() {
            return false;
        }
        let raw_root = raw.split('.').next().unwrap_or(&raw);
        if env.locally_bound.contains(raw_root) && !env.trusted_crypto_owners.contains(raw_root) {
            return false;
        }
        if let Expr::Ident(name) = callee {
            if env.closures.contains_key(name) || env.locally_bound.contains(name) {
                return false;
            }
        }
        if self.is_shadowed_by_user_def(callee, env, scope) {
            return false;
        }
        let canon = self.canonicalize_path(&raw, env, scope);
        if is_scheme_hiding_path(&canon, &self.schemes, scope) {
            return true;
        }
        if let Some((owner, tail)) = canon.rsplit_once('.') {
            if !self.is_trusted_qualified_owner(owner, env, scope) {
                return false;
            }
            let is_pk_owner =
                is_pk_crypto_namespace(owner) || env.pk_crypto_owners.contains(raw_root);
            let tail_lc = tail.to_ascii_lowercase();
            if is_pk_owner
                && matches!(
                    tail_lc.as_str(),
                    "encrypt"
                        | "encrypt_batch"
                        | "enc"
                        | "partial_dec_with_proof"
                        | "combine_dlog_small"
                        | "rerand_mul"
                        | "hom_add"
                )
            {
                return true;
            }
        }
        is_hiding_path_name(&canon, &self.schemes)
    }

    pub(super) fn is_effective_xor_bytes_callee(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        let raw = callee_path(callee);
        if raw.is_empty() {
            return false;
        }
        let raw_root = raw.split('.').next().unwrap_or(&raw);
        if env.locally_bound.contains(raw_root) && !env.trusted_crypto_owners.contains(raw_root) {
            return false;
        }
        if self.is_shadowed_by_user_def(callee, env, scope) {
            return false;
        }
        let canon = self.canonicalize_path(&raw, env, scope);
        if let Some((owner, _)) = canon.rsplit_once('.') {
            if !self.is_trusted_qualified_owner(owner, env, scope) {
                return false;
            }
        }
        canon.rsplit('.').next().unwrap_or(&canon) == "xor_bytes"
    }

    pub(super) fn resolve_user_fn(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> Option<String> {
        let raw = callee_path(callee);
        if raw.is_empty() {
            return None;
        }
        let raw_root = raw.split('.').next().unwrap_or(&raw);
        if env.locally_bound.contains(raw_root) {
            return None;
        }
        // 1. Canonicalize import aliases first so `import Evil as MyEnc` always
        //    takes precedence over an unaliased scheme/fn named `MyEnc` (even when
        //    the aliased target is missing/unseen, never fall through to `raw`).
        let canon = self.canonicalize_path(&raw, env, scope);
        if canon != raw {
            return self.resolve_user_fn_by_path(&canon, scope);
        }
        // 2. Try raw path in enclosing module scopes.
        self.resolve_user_fn_by_path(&raw, scope)
    }

    fn resolve_user_fn_by_path(&self, path: &str, scope: &[String]) -> Option<String> {
        for depth in (0..=scope.len()).rev() {
            let candidate = if depth == 0 {
                path.to_string()
            } else {
                format!("{}.{path}", scope[..depth].join("."))
            };
            if self.user_fns.contains_key(&candidate) {
                return Some(candidate);
            }
        }
        if self.user_fns.contains_key(path) {
            return Some(path.to_string());
        }
        None
    }

    pub(super) fn is_shadowed_by_user_def(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        if self.resolve_user_fn(callee, env, scope).is_some() {
            return true;
        }
        let raw = callee_path(callee);
        if raw.is_empty() {
            return false;
        }
        let canon = self.canonicalize_path(&raw, env, scope);
        for path in [raw.as_str(), canon.as_str()] {
            if self.user_fns.contains_key(path) {
                return true;
            }
            let target = path.rsplit_once('.').map_or(path, |(owner, _)| owner);
            for depth in (0..=scope.len()).rev() {
                let candidate = if depth == 0 {
                    target.to_string()
                } else {
                    format!("{}.{target}", scope[..depth].join("."))
                };
                if self.user_fns.contains_key(&candidate)
                    || self.user_schemes.contains(&candidate)
                {
                    return true;
                }
            }
            if self.user_scheme_short_names.contains(target) {
                return true;
            }
            if let Some(first) = path.split('.').next() {
                if first != target {
                    for depth in (0..=scope.len()).rev() {
                        let candidate = if depth == 0 {
                            first.to_string()
                        } else {
                            format!("{}.{first}", scope[..depth].join("."))
                        };
                        if self.user_schemes.contains(&candidate) {
                            return true;
                        }
                    }
                    if self.user_scheme_short_names.contains(first) {
                        return true;
                    }
                }
            }
        }
        false
    }

}
