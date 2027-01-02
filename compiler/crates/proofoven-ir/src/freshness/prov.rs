use super::checker::FreshnessChecker;
use super::consts::const_literal_key;
use super::types::{
    mark_may_alias, merge_binding_list, Binding, ContainerKey, NonceEnv, SampleId,
};
use crate::lower::format_expr;
use proofoven_syntax::{Expr, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

/// Value provenance carried through expressions, pipe-lambdas, helper alias calls,
/// list concatenations, and tuple/struct constructors.
#[derive(Debug, Clone, Default)]
pub(super) struct ExprProvenance {
    pub(super) bindings: Vec<Binding>,
    pub(super) ct_bindings: Option<BTreeSet<SampleId>>,
    pub(super) containers: BTreeMap<Vec<ContainerKey>, Vec<Binding>>,
    pub(super) container_cts: BTreeMap<Vec<ContainerKey>, BTreeSet<SampleId>>,
    pub(super) list_len: Option<usize>,
}

impl ExprProvenance {
    pub(super) fn from_bindings(bindings: Vec<Binding>) -> Self {
        Self {
            bindings,
            ..Self::default()
        }
    }

    pub(super) fn as_may_alias(mut self) -> Self {
        self.bindings = mark_may_alias(self.bindings);
        for bs in self.containers.values_mut() {
            for b in bs {
                b.may_alias = true;
            }
        }
        self
    }

    pub(super) fn is_empty(&self) -> bool {
        self.bindings.is_empty()
            && self.ct_bindings.is_none()
            && self.containers.is_empty()
            && self.container_cts.is_empty()
            && self.list_len.is_none()
    }

    pub(super) fn from_env_ident(name: &str, env: &NonceEnv) -> Self {
        Self {
            bindings: env.bindings.get(name).cloned().unwrap_or_default(),
            ct_bindings: env.ct_bindings.get(name).cloned(),
            containers: env.containers.get(name).cloned().unwrap_or_default(),
            container_cts: env.container_cts.get(name).cloned().unwrap_or_default(),
            list_len: env.container_lens.get(name).copied(),
        }
    }

    pub(super) fn project_prefix(&self, prefix: &[ContainerKey]) -> Self {
        let mut out = Self::default();
        if let Some(exact) = self.containers.get(prefix) {
            out.bindings = exact.clone();
        } else {
            let mut matched = 0usize;
            let mut used_unknown = prefix.contains(&ContainerKey::Unknown);
            for (stored, bs) in &self.containers {
                if stored.len() == prefix.len() && paths_compatible(stored, prefix) {
                    used_unknown |= stored.contains(&ContainerKey::Unknown);
                    matched += 1;
                    merge_binding_list(&mut out.bindings, bs);
                }
            }
            if matched > 1 || used_unknown {
                out.bindings = mark_may_alias(out.bindings);
            }
        }
        if let Some(exact_ct) = self.container_cts.get(prefix) {
            out.ct_bindings = Some(exact_ct.clone());
        }
        for (stored, bs) in &self.containers {
            if stored.len() > prefix.len() && paths_compatible(&stored[..prefix.len()], prefix) {
                let tail = stored[prefix.len()..].to_vec();
                let mut val = bs.clone();
                if stored[..prefix.len()].contains(&ContainerKey::Unknown)
                    || prefix.contains(&ContainerKey::Unknown)
                {
                    val = mark_may_alias(val);
                }
                merge_binding_list(out.containers.entry(tail).or_default(), &val);
            }
        }
        for (stored, ct) in &self.container_cts {
            if stored.len() > prefix.len() && paths_compatible(&stored[..prefix.len()], prefix) {
                let tail = stored[prefix.len()..].to_vec();
                out.container_cts
                    .entry(tail)
                    .or_default()
                    .extend(ct.iter().copied());
            }
        }
        out
    }

    pub(super) fn insert_child(&mut self, key: ContainerKey, child: &ExprProvenance) {
        let path = vec![key];
        if !child.bindings.is_empty() {
            merge_binding_list(self.containers.entry(path.clone()).or_default(), &child.bindings);
        }
        if let Some(ct) = &child.ct_bindings {
            self.container_cts
                .entry(path.clone())
                .or_default()
                .extend(ct.iter().copied());
        }
        for (sub, bs) in &child.containers {
            let mut full = path.clone();
            full.extend(sub.iter().cloned());
            merge_binding_list(self.containers.entry(full).or_default(), bs);
        }
        for (sub, ct) in &child.container_cts {
            let mut full = path.clone();
            full.extend(sub.iter().cloned());
            self.container_cts
                .entry(full)
                .or_default()
                .extend(ct.iter().copied());
        }
    }

    pub(super) fn merge_from(&mut self, other: &ExprProvenance) {
        if self.bindings != other.bindings || self.bindings.is_empty() != other.bindings.is_empty()
        {
            let mut next = self.bindings.clone();
            merge_binding_list(&mut next, &other.bindings);
            for b in &mut next {
                let exact_in_self = self
                    .bindings
                    .iter()
                    .any(|s| s.sample == b.sample && s.range == b.range && !s.may_alias);
                let exact_in_other = other
                    .bindings
                    .iter()
                    .any(|o| o.sample == b.sample && o.range == b.range && !o.may_alias);
                b.may_alias = !(exact_in_self && exact_in_other);
            }
            self.bindings = next;
        }
        self.ct_bindings = match (&self.ct_bindings, &other.ct_bindings) {
            (Some(a), Some(b)) => {
                let inter: BTreeSet<SampleId> = a.intersection(b).copied().collect();
                (!inter.is_empty()).then_some(inter)
            }
            _ => None,
        };
        let mut all_paths: BTreeSet<Vec<ContainerKey>> = self.containers.keys().cloned().collect();
        all_paths.extend(other.containers.keys().cloned());
        for path in all_paths {
            let mut merged = Vec::new();
            let sb = self.containers.get(&path);
            let ob = other.containers.get(&path);
            if let Some(s) = sb {
                merge_binding_list(&mut merged, s);
            }
            if let Some(o) = ob {
                merge_binding_list(&mut merged, o);
            }
            for b in &mut merged {
                let exact_s = sb.is_some_and(|v| {
                    v.iter()
                        .any(|x| x.sample == b.sample && x.range == b.range && !x.may_alias)
                });
                let exact_o = ob.is_some_and(|v| {
                    v.iter()
                        .any(|x| x.sample == b.sample && x.range == b.range && !x.may_alias)
                });
                b.may_alias = !(exact_s && exact_o);
            }
            if !merged.is_empty() {
                self.containers.insert(path, merged);
            }
        }
        let mut next_cts = BTreeMap::new();
        for (path, sa) in &self.container_cts {
            if let Some(oa) = other.container_cts.get(path) {
                let inter: BTreeSet<SampleId> = sa.intersection(oa).copied().collect();
                if !inter.is_empty() {
                    next_cts.insert(path.clone(), inter);
                }
            }
        }
        self.container_cts = next_cts;
        if self.list_len != other.list_len {
            self.list_len = None;
        }
    }

    pub(super) fn concat_lists(left: &ExprProvenance, right: &ExprProvenance) -> Option<Self> {
        let is_list_like = left.list_len.is_some()
            || right.list_len.is_some()
            || !left.containers.is_empty()
            || !right.containers.is_empty();
        if !is_list_like {
            return None;
        }
        let mut out = Self::default();
        out.containers = left.containers.clone();
        out.container_cts = left.container_cts.clone();
        let shift = left.list_len;
        for (path, bs) in &right.containers {
            let shifted = shift_path(path, shift);
            let mut val = bs.clone();
            if shift.is_none() {
                val = mark_may_alias(val);
            }
            merge_binding_list(out.containers.entry(shifted).or_default(), &val);
        }
        for (path, ct) in &right.container_cts {
            let shifted = shift_path(path, shift);
            out.container_cts
                .entry(shifted)
                .or_default()
                .extend(ct.iter().copied());
        }
        out.list_len = match (left.list_len, right.list_len) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
        Some(out)
    }

    pub(super) fn apply_to_var(&self, name: &str, env: &mut NonceEnv) {
        if !self.bindings.is_empty() {
            env.bindings.insert(name.to_string(), self.bindings.clone());
        }
        if let Some(ct) = &self.ct_bindings {
            env.ct_bindings.insert(name.to_string(), ct.clone());
        }
        if !self.containers.is_empty() {
            env.containers
                .insert(name.to_string(), self.containers.clone());
        }
        if !self.container_cts.is_empty() {
            env.container_cts
                .insert(name.to_string(), self.container_cts.clone());
        }
        if let Some(len) = self.list_len {
            env.container_lens.insert(name.to_string(), len);
        }
    }
}

pub(super) fn paths_compatible(a: &[ContainerKey], b: &[ContainerKey]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| *x == *y || *x == ContainerKey::Unknown || *y == ContainerKey::Unknown)
}

fn shift_path(path: &[ContainerKey], shift: Option<usize>) -> Vec<ContainerKey> {
    let mut out = path.to_vec();
    if let Some(first) = out.first_mut() {
        *first = match (&*first, shift) {
            (ContainerKey::Index(i), Some(off)) if *i >= 0 => {
                ContainerKey::Index(i.saturating_add(off as i64))
            }
            _ => ContainerKey::Unknown,
        };
    }
    out
}

impl<'a> FreshnessChecker<'a> {
    pub(super) fn write_container_path(
        &self,
        root: &str,
        path: &[ContainerKey],
        prov: &ExprProvenance,
        env: &mut NonceEnv,
    ) {
        let pvec = path.to_vec();
        if !prov.bindings.is_empty() {
            env.containers
                .entry(root.to_string())
                .or_default()
                .insert(pvec.clone(), prov.bindings.clone());
        } else if let Some(m) = env.containers.get_mut(root) {
            m.retain(|k, _| !paths_compatible(k, &pvec) && !k.starts_with(&pvec));
        }
        if let Some(ct) = &prov.ct_bindings {
            env.container_cts
                .entry(root.to_string())
                .or_default()
                .insert(pvec.clone(), ct.clone());
        } else if let Some(m) = env.container_cts.get_mut(root) {
            m.retain(|k, _| !paths_compatible(k, &pvec) && !k.starts_with(&pvec));
        }
        for (sub, bs) in &prov.containers {
            let mut full = pvec.clone();
            full.extend(sub.iter().cloned());
            env.containers
                .entry(root.to_string())
                .or_default()
                .insert(full, bs.clone());
        }
        for (sub, ct) in &prov.container_cts {
            let mut full = pvec.clone();
            full.extend(sub.iter().cloned());
            env.container_cts
                .entry(root.to_string())
                .or_default()
                .insert(full, ct.clone());
        }
    }

    pub(super) fn canonical_expr_repr(&self, expr: &Expr, env: &NonceEnv) -> String {
        if let Some(k) = const_literal_key(expr) {
            return k;
        }
        match expr {
            Expr::Ident(name) => {
                if let Some(over) = env.repr_overrides.get(name) {
                    return over.clone();
                }
                match env.var_versions.get(name).copied().unwrap_or(0) {
                    0 => name.clone(),
                    v => format!("{name}@{v}"),
                }
            }
            Expr::Unary { op, expr: inner } => {
                let sym = match op {
                    UnaryOp::Neg => "-",
                    UnaryOp::Not => "not ",
                    UnaryOp::BitNot => "~",
                    UnaryOp::Inv => "inv ",
                };
                format!("{sym}({})", self.canonical_expr_repr(&inner.node, env))
            }
            Expr::Binary { op, lhs, rhs } => format!(
                "({} {op:?} {})",
                self.canonical_expr_repr(&lhs.node, env),
                self.canonical_expr_repr(&rhs.node, env)
            ),
            Expr::Index { base, index } => format!(
                "{}[{}]",
                self.canonical_expr_repr(&base.node, env),
                self.canonical_expr_repr(&index.node, env)
            ),
            Expr::Field { base, field } => {
                format!("{}.{field}", self.canonical_expr_repr(&base.node, env))
            }
            Expr::Call { callee, args, .. } => format!(
                "{}({})",
                self.canonical_expr_repr(&callee.node, env),
                args.iter()
                    .map(|a| self.canonical_expr_repr(&a.value.node, env))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            _ => format_expr(expr),
        }
    }
}
