use proofoven_syntax::{Expr, TypeArg, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};
use super::lattice::{FlowVal, Label};
use super::scheme_helpers::{callee_path, is_canonical_crypto_namespace};
use super::state::{InfoFlowAnalyzer, MAX_ALIAS_HOPS, ScopeEnv};

impl InfoFlowAnalyzer {
    // -----------------------------------------------------------------------
    // Scoped Import Alias, Constant, Type Alias & Struct Resolution
    // -----------------------------------------------------------------------

    pub(super) fn lookup_import_alias(&self, name: &str, scope: &[String]) -> Option<&Vec<String>> {
        for depth in (0..=scope.len()).rev() {
            if let Some(map) = self.scoped_import_aliases.get(&scope[..depth]) {
                if let Some(target) = map.get(name) {
                    return Some(target);
                }
            }
        }
        None
    }

    pub(super) fn is_imported_std_name(&self, name: &str, scope: &[String]) -> bool {
        for depth in (0..=scope.len()).rev() {
            if let Some(set) = self.scoped_imported_std_names.get(&scope[..depth]) {
                if set.contains(name) {
                    return true;
                }
            }
        }
        false
    }

    /// Canonicalizes a dotted path through scoped `import ... as ...` aliases.
    /// Does NOT expand aliases when the root identifier is locally shadowed.
    pub(super) fn canonicalize_path(&self, path: &str, env: &ScopeEnv, scope: &[String]) -> String {
        if path.is_empty() {
            return String::new();
        }
        let mut cur = path.to_string();
        let mut visited = BTreeSet::new();
        for _ in 0..MAX_ALIAS_HOPS {
            let (root, rest): (String, Option<String>) = match cur.split_once('.') {
                Some((r, t)) => (r.to_string(), Some(t.to_string())),
                None => (cur.clone(), None),
            };
            if env.locally_bound.contains(root.as_str()) {
                break;
            }
            if !visited.insert(root.clone()) {
                break;
            }
            let Some(alias_target) = self.lookup_import_alias(root.as_str(), scope) else {
                break;
            };
            let expanded = alias_target.join(".");
            cur = match rest {
                Some(t) => format!("{expanded}.{t}"),
                None => expanded,
            };
        }
        cur
    }

    fn canonicalize_path_no_env(&self, path: &str, scope: &[String]) -> String {
        let empty = ScopeEnv::default();
        self.canonicalize_path(path, &empty, scope)
    }

    fn resolve_scoped_entry<'a, T>(
        map: &'a BTreeMap<String, T>,
        name: &str,
        scope: &[String],
    ) -> Option<(&'a String, &'a T)> {
        if name.is_empty() {
            return None;
        }
        for depth in (0..=scope.len()).rev() {
            let candidate = if depth == 0 {
                name.to_string()
            } else {
                format!("{}.{name}", scope[..depth].join("."))
            };
            if let Some((k, v)) = map.get_key_value(&candidate) {
                return Some((k, v));
            }
        }
        let suffix = format!(".{name}");
        let mut matches = map.iter().filter(|(k, _)| k.ends_with(&suffix));
        let first = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        Some(first)
    }

    pub(super) fn resolve_const_def(
        &self,
        name: &str,
        scope: &[String],
    ) -> Option<(String, Option<TypeExpr>, Expr, Vec<String>)> {
        let canon = self.canonicalize_path_no_env(name, scope);
        let (k, (ty, expr, cscope)) = Self::resolve_scoped_entry(&self.const_defs, name, scope)
            .or_else(|| Self::resolve_scoped_entry(&self.const_defs, &canon, scope))?;
        Some((k.clone(), ty.clone(), expr.clone(), cscope.clone()))
    }

    fn resolve_type_alias(&self, path: &str, scope: &[String]) -> Option<(String, TypeExpr, Vec<String>)> {
        let canon = self.canonicalize_path_no_env(path, scope);
        let (k, (ty, tscope)) = Self::resolve_scoped_entry(&self.type_aliases, path, scope)
            .or_else(|| Self::resolve_scoped_entry(&self.type_aliases, &canon, scope))?;
        Some((k.clone(), ty.clone(), tscope.clone()))
    }

    pub(super) fn resolve_struct_def(
        &self,
        callee: &Expr,
        env: &ScopeEnv,
        scope: &[String],
    ) -> Option<(String, Vec<(String, TypeExpr)>, Vec<String>)> {
        let path = callee_path(callee);
        if path.is_empty() {
            return None;
        }
        let root = path.split('.').next().unwrap_or(&path);
        if env.locally_bound.contains(root) {
            return None;
        }
        let canon = self.canonicalize_path(&path, env, scope);
        let (k, (fields, sscope)) = Self::resolve_scoped_entry(&self.struct_defs, &path, scope)
            .or_else(|| Self::resolve_scoped_entry(&self.struct_defs, &canon, scope))?;
        Some((k.clone(), fields.clone(), sscope.clone()))
    }

    pub(super) fn is_secret_type_resolved(
        &self,
        ty: &TypeExpr,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match ty {
            TypeExpr::Named { path, args } => {
                let full = path.join(".");
                let head = path.last().map(String::as_str).unwrap_or("");
                if head == "Secret" || head.starts_with("Secret<") {
                    return true;
                }
                if args
                    .iter()
                    .any(|a| self.type_arg_is_secret_resolved(a, scope, visited))
                {
                    return true;
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(format!("alias:{akey}")) {
                        return self.is_secret_type_resolved(&target, &ascope, visited);
                    }
                    return false;
                }
                if let Some((skey, fields, sscope)) =
                    Self::resolve_scoped_entry(&self.struct_defs, &full, scope)
                        .map(|(k, (f, s))| (k.clone(), f.clone(), s.clone()))
                {
                    if visited.insert(format!("struct:{skey}")) {
                        return fields
                            .iter()
                            .any(|(_, fty)| self.is_secret_type_resolved(fty, &sscope, visited));
                    }
                    return false;
                }
                false
            }
            TypeExpr::Array { elem, .. } => self.is_secret_type_resolved(elem, scope, visited),
            TypeExpr::Tuple(xs) => xs
                .iter()
                .any(|t| self.is_secret_type_resolved(t, scope, visited)),
            TypeExpr::Share { .. } => true,
            _ => false,
        }
    }

    fn type_arg_is_secret_resolved(
        &self,
        arg: &TypeArg,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match arg {
            TypeArg::Type(t) => self.is_secret_type_resolved(t, scope, visited),
            TypeArg::Named { value, .. } => self.type_arg_is_secret_resolved(value, scope, visited),
            TypeArg::Expr(_) | TypeArg::Star => false,
        }
    }

    pub(super) fn flow_val_for_type(
        &self,
        ty: &TypeExpr,
        origin: &str,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> FlowVal {
        match ty {
            TypeExpr::Named { path, args } => {
                let full = path.join(".");
                let head = path.last().map(String::as_str).unwrap_or("");
                if head == "Secret" || head.starts_with("Secret<") {
                    return FlowVal::secret(Some(origin.to_string()));
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(format!("alias:{akey}")) {
                        return self.flow_val_for_type(&target, origin, &ascope, visited);
                    }
                    return FlowVal::public();
                }
                if let Some((skey, fields, sscope)) =
                    Self::resolve_scoped_entry(&self.struct_defs, &full, scope)
                        .map(|(k, (f, s))| (k.clone(), f.clone(), s.clone()))
                {
                    if visited.insert(format!("struct:{skey}")) {
                        let mut field_map = BTreeMap::new();
                        for (fname, fty) in &fields {
                            let mut fv = self.flow_val_for_type(
                                fty,
                                &format!("{origin}.{fname}"),
                                &sscope,
                                visited,
                            );
                            let mut fvis = BTreeSet::new();
                            if fv.label() != Label::Secret
                                && self.is_secret_type_resolved(fty, &sscope, &mut fvis)
                            {
                                fv = FlowVal::secret(Some(format!("{origin}.{fname}")));
                            }
                            field_map.insert(fname.clone(), fv);
                        }
                        visited.remove(&format!("struct:{skey}"));
                        return FlowVal::record(field_map);
                    }
                    return FlowVal::public();
                }
                let mut v = BTreeSet::new();
                if args
                    .iter()
                    .any(|a| self.type_arg_is_secret_resolved(a, scope, &mut v))
                {
                    FlowVal::secret(Some(origin.to_string()))
                } else {
                    FlowVal::public()
                }
            }
            TypeExpr::Tuple(xs) => FlowVal::tuple(
                xs.iter()
                    .enumerate()
                    .map(|(i, t)| self.flow_val_for_type(t, &format!("{origin}.{i}"), scope, visited))
                    .collect(),
            ),
            TypeExpr::Array { elem, .. } => {
                if self.is_secret_type_resolved(elem, scope, visited) {
                    FlowVal::secret(Some(origin.to_string()))
                } else {
                    FlowVal::public()
                }
            }
            TypeExpr::Share { .. } => FlowVal::secret(Some(origin.to_string())),
            _ => FlowVal::public(),
        }
    }

    pub(super) fn is_group_type_resolved(
        &self,
        ty: &TypeExpr,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match ty {
            TypeExpr::Named { path, .. } => {
                let head = path.last().map(String::as_str).unwrap_or("");
                let full = path.join(".");
                if matches!(
                    head,
                    "Group"
                        | "PrimeOrderGroup"
                        | "CyclicGroup"
                        | "ECGroup"
                        | "Curve"
                        | "EllipticCurve"
                ) || self.is_declared_algebra(&full)
                    || self.is_declared_algebra(head)
                {
                    return true;
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(akey) {
                        return self.is_group_type_resolved(&target, &ascope, visited);
                    }
                }
                false
            }
            _ => false,
        }
    }

    pub(super) fn is_generator_type_resolved(
        &self,
        ty: &TypeExpr,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match ty {
            TypeExpr::Named { path, .. } => {
                let head = path.last().map(String::as_str).unwrap_or("");
                let full = path.join(".");
                if matches!(head, "Generator" | "GroupGenerator") {
                    return true;
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(akey) {
                        return self.is_generator_type_resolved(&target, &ascope, visited);
                    }
                }
                false
            }
            _ => false,
        }
    }

    pub(super) fn is_user_defined_type_or_scheme(&self, canon: &str, scope: &[String]) -> bool {
        let root = canon.split('.').next().unwrap_or(canon);
        let head = canon.rsplit('.').next().unwrap_or(canon);
        if root == "std" {
            return false;
        }
        for depth in (0..=scope.len()).rev() {
            let candidate = if depth == 0 {
                canon.to_string()
            } else {
                format!("{}.{canon}", scope[..depth].join("."))
            };
            if self.user_schemes.contains(&candidate)
                || self.struct_defs.contains_key(&candidate)
            {
                return true;
            }
            if root != canon {
                let root_cand = if depth == 0 {
                    root.to_string()
                } else {
                    format!("{}.{root}", scope[..depth].join("."))
                };
                if self.user_schemes.contains(&root_cand) {
                    return true;
                }
            }
        }
        self.user_scheme_short_names.contains(root)
            || self.user_scheme_short_names.contains(head)
            || self.struct_defs.contains_key(canon)
            || self.struct_defs.contains_key(head)
    }

    pub(super) fn is_trusted_crypto_type_resolved(
        &self,
        ty: &TypeExpr,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match ty {
            TypeExpr::Named { path, .. } => {
                let full = path.join(".");
                let canon = self.canonicalize_path_no_env(&full, scope);
                let root = canon.split('.').next().unwrap_or(&canon);
                let head = canon.rsplit('.').next().unwrap_or(&canon);
                if root != "std" && self.is_user_defined_type_or_scheme(&canon, scope) {
                    return false;
                }
                if root == "std"
                    || is_canonical_crypto_namespace(&canon)
                    || is_canonical_crypto_namespace(head)
                {
                    return true;
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(akey) {
                        return self.is_trusted_crypto_type_resolved(&target, &ascope, visited);
                    }
                }
                false
            }
            _ => false,
        }
    }
}
