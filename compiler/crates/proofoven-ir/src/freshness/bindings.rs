use super::checker::FreshnessChecker;
use super::consts::eval_const_int;
use super::prov::{paths_compatible, ExprProvenance};
use super::sinks::resolve_primitive_callee;
use super::types::{
    mark_may_alias, merge_binding_list, Binding, ContainerKey, NonceEnv, SampleId, SliceRange,
};
use crate::lower::collect_pattern_idents;
use proofoven_syntax::{BinOp, CallArg, Expr, Pattern, PlaceStep, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn const_container_key(expr: &Expr, consts: &BTreeMap<String, i64>) -> ContainerKey {
    if let Some(i) = eval_const_int(expr, consts) {
        return ContainerKey::Index(i);
    }
    if let Expr::Str(s) = expr {
        return ContainerKey::Str(s.clone());
    }
    ContainerKey::Unknown
}

pub(super) fn field_container_key(field: &str) -> ContainerKey {
    if !field.is_empty() && field.bytes().all(|b| b.is_ascii_digit()) {
        if let Ok(i) = field.parse::<i64>() {
            return ContainerKey::Index(i);
        }
    }
    ContainerKey::Str(field.to_string())
}

pub(super) fn expr_container_path(
    expr: &Expr,
    consts: &BTreeMap<String, i64>,
) -> Option<(String, Vec<ContainerKey>)> {
    match expr {
        Expr::Ident(name) => Some((name.clone(), Vec::new())),
        Expr::Index { base, index } => {
            let (root, mut path) = expr_container_path(&base.node, consts)?;
            path.push(const_container_key(&index.node, consts));
            Some((root, path))
        }
        Expr::Field { base, field } => {
            let (root, mut path) = expr_container_path(&base.node, consts)?;
            path.push(field_container_key(field));
            Some((root, path))
        }
        _ => None,
    }
}

fn container_lookup(
    entries: &BTreeMap<Vec<ContainerKey>, Vec<Binding>>,
    path: &[ContainerKey],
) -> Vec<Binding> {
    let mut out = Vec::new();
    let mut matched = 0usize;
    let mut used_unknown = path.contains(&ContainerKey::Unknown);
    for (stored_path, bs) in entries {
        if paths_compatible(stored_path, path) {
            used_unknown |= stored_path.contains(&ContainerKey::Unknown);
            matched += 1;
            merge_binding_list(&mut out, bs);
        }
    }
    if matched > 1 || used_unknown {
        out = mark_may_alias(out);
    }
    out
}

impl<'a> FreshnessChecker<'a> {
    pub(super) fn is_struct_ctor_call(
        &self,
        callee: &Expr,
        args: &[CallArg],
        scope: &[String],
    ) -> Option<Option<&Vec<String>>> {
        if resolve_primitive_callee(callee).is_some() {
            return None;
        }
        if self.flow.resolve_callee(callee, scope).is_some() {
            return None;
        }
        let name = match callee {
            Expr::Ident(s) => s.as_str(),
            Expr::Field { field, .. } => field.as_str(),
            _ => return None,
        };
        if let Some(fields) = self.struct_fields.get(name) {
            return Some(Some(fields));
        }
        if args.iter().any(|a| a.name.is_some()) {
            return Some(None);
        }
        None
    }

    pub(super) fn struct_arg_key(
        &self,
        fields: Option<&Vec<String>>,
        idx: usize,
        arg: &CallArg,
    ) -> ContainerKey {
        if let Some(name) = &arg.name {
            return ContainerKey::Str(name.clone());
        }
        if let Some(fname) = fields.and_then(|fs| fs.get(idx)) {
            return ContainerKey::Str(fname.clone());
        }
        ContainerKey::Index(idx as i64)
    }

    pub(super) fn bindings_of_expr(&self, expr: &Expr, env: &NonceEnv) -> Vec<Binding> {
        match expr {
            Expr::Ident(name) => env.bindings.get(name).cloned().unwrap_or_default(),
            Expr::Unary {
                op: UnaryOp::Neg | UnaryOp::BitNot,
                expr: inner,
            } => mark_may_alias(self.bindings_of_expr(&inner.node, env)),
            Expr::Binary { op, lhs, rhs } => match op {
                BinOp::BitAnd => {
                    if eval_const_int(&lhs.node, &env.consts) == Some(0)
                        || eval_const_int(&rhs.node, &env.consts) == Some(0)
                    {
                        return Vec::new();
                    }
                    let mut out = self.bindings_of_expr(&lhs.node, env);
                    merge_binding_list(&mut out, &self.bindings_of_expr(&rhs.node, env));
                    mark_may_alias(out)
                }
                BinOp::BitOr => {
                    let mut out = self.bindings_of_expr(&lhs.node, env);
                    merge_binding_list(&mut out, &self.bindings_of_expr(&rhs.node, env));
                    mark_may_alias(out)
                }
                BinOp::Shl | BinOp::Shr | BinOp::RotL | BinOp::RotR => {
                    mark_may_alias(self.bindings_of_expr(&lhs.node, env))
                }
                BinOp::Add | BinOp::Sub => {
                    let lbs = self.bindings_of_expr(&lhs.node, env);
                    let rbs = self.bindings_of_expr(&rhs.node, env);
                    if !lbs.is_empty() && eval_const_int(&rhs.node, &env.consts).is_some() {
                        mark_may_alias(lbs)
                    } else if !rbs.is_empty() && eval_const_int(&lhs.node, &env.consts).is_some() {
                        mark_may_alias(rbs)
                    } else {
                        Vec::new()
                    }
                }
                BinOp::Mul => {
                    let lc = eval_const_int(&lhs.node, &env.consts);
                    let rc = eval_const_int(&rhs.node, &env.consts);
                    if lc == Some(0) || rc == Some(0) {
                        Vec::new()
                    } else if rc.is_some() {
                        mark_may_alias(self.bindings_of_expr(&lhs.node, env))
                    } else if lc.is_some() {
                        mark_may_alias(self.bindings_of_expr(&rhs.node, env))
                    } else {
                        Vec::new()
                    }
                }
                BinOp::Div | BinOp::Pow => {
                    if eval_const_int(&rhs.node, &env.consts) == Some(0) {
                        Vec::new()
                    } else {
                        mark_may_alias(self.bindings_of_expr(&lhs.node, env))
                    }
                }
                BinOp::Mod => {
                    if matches!(eval_const_int(&rhs.node, &env.consts), Some(0 | 1)) {
                        Vec::new()
                    } else {
                        mark_may_alias(self.bindings_of_expr(&lhs.node, env))
                    }
                }
                _ => Vec::new(),
            },
            Expr::Slice {
                base,
                start,
                end,
                inclusive,
            } => self.slice_bindings(&base.node, start.as_deref(), end.as_deref(), *inclusive, env),
            Expr::Field { base, field } => {
                let key = field_container_key(field);
                match &base.node {
                    Expr::Tuple(xs) | Expr::List(xs) => match key {
                        ContainerKey::Index(i) if i >= 0 => xs
                            .get(i as usize)
                            .map(|e| self.bindings_of_expr(&e.node, env))
                            .unwrap_or_default(),
                        _ => Vec::new(),
                    },
                    Expr::Call { callee, args, .. } => {
                        if let Some(fields) = self.is_struct_ctor_call(&callee.node, args, &[]) {
                            for (i, a) in args.iter().enumerate() {
                                if self.struct_arg_key(fields, i, a) == key {
                                    return self.bindings_of_expr(&a.value.node, env);
                                }
                            }
                        }
                        Vec::new()
                    }
                    _ => {
                        if let Some((root, path)) = expr_container_path(expr, &env.consts) {
                            if let Some(entries) = env.containers.get(&root) {
                                return container_lookup(entries, &path);
                            }
                        }
                        Vec::new()
                    }
                }
            }
            Expr::Index { base, index } => {
                let key = const_container_key(&index.node, &env.consts);
                match &base.node {
                    Expr::List(xs) | Expr::Tuple(xs) => match key {
                        ContainerKey::Index(i) if i >= 0 => xs
                            .get(i as usize)
                            .map(|e| self.bindings_of_expr(&e.node, env))
                            .unwrap_or_default(),
                        _ => {
                            let mut out = Vec::new();
                            for x in xs {
                                merge_binding_list(&mut out, &self.bindings_of_expr(&x.node, env));
                            }
                            mark_may_alias(out)
                        }
                    },
                    Expr::Map(entries) => {
                        let mut out = Vec::new();
                        let mut matched = 0usize;
                        let mut used_unknown = key == ContainerKey::Unknown;
                        for (k, v) in entries {
                            let ek = const_container_key(&k.node, &env.consts);
                            if key == ContainerKey::Unknown
                                || ek == ContainerKey::Unknown
                                || ek == key
                            {
                                used_unknown |= ek == ContainerKey::Unknown;
                                matched += 1;
                                merge_binding_list(&mut out, &self.bindings_of_expr(&v.node, env));
                            }
                        }
                        if matched > 1 || used_unknown {
                            out = mark_may_alias(out);
                        }
                        out
                    }
                    _ => {
                        if let Some((root, path)) = expr_container_path(expr, &env.consts) {
                            if let Some(entries) = env.containers.get(&root) {
                                return container_lookup(entries, &path);
                            }
                        }
                        Vec::new()
                    }
                }
            }
            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                let mut a = ExprProvenance::from_bindings(self.bindings_of_expr(&then_expr.node, env));
                let b = ExprProvenance::from_bindings(self.bindings_of_expr(&else_expr.node, env));
                a.merge_from(&b);
                a.bindings
            }
            _ => Vec::new(),
        }
    }

    fn slice_bindings(
        &self,
        base: &Expr,
        start: Option<&proofoven_syntax::Spanned<Expr>>,
        end: Option<&proofoven_syntax::Spanned<Expr>>,
        inclusive: bool,
        env: &NonceEnv,
    ) -> Vec<Binding> {
        let base_bs = self.bindings_of_expr(base, env);
        let mut out = Vec::new();
        for base_b in base_bs {
            let a = match start {
                None => 0u64,
                Some(s) => match eval_const_int(&s.node, &env.consts) {
                    Some(v) if v >= 0 => v as u64,
                    _ => {
                        merge_binding_list(
                            &mut out,
                            &[Binding {
                                sample: base_b.sample,
                                range: SliceRange::unknown(),
                                may_alias: true,
                            }],
                        );
                        continue;
                    }
                },
            };
            let b = match end {
                None => None,
                Some(e) => match eval_const_int(&e.node, &env.consts) {
                    Some(v) if v >= 0 => {
                        let raw = v as u64;
                        Some(if inclusive { raw.saturating_add(1) } else { raw })
                    }
                    _ => {
                        merge_binding_list(
                            &mut out,
                            &[Binding {
                                sample: base_b.sample,
                                range: SliceRange::unknown(),
                                may_alias: true,
                            }],
                        );
                        continue;
                    }
                },
            };
            let range = match (base_b.range.start, base_b.range.end) {
                (Some(bs), Some(be)) => SliceRange {
                    start: Some(bs.saturating_add(a)),
                    end: Some(b.map_or(be, |bb| bs.saturating_add(bb).min(be))),
                },
                (Some(bs), None) => SliceRange {
                    start: Some(bs.saturating_add(a)),
                    end: b.map(|bb| bs.saturating_add(bb)),
                },
                _ => SliceRange::unknown(),
            };
            merge_binding_list(
                &mut out,
                &[Binding {
                    sample: base_b.sample,
                    range,
                    may_alias: base_b.may_alias,
                }],
            );
        }
        out
    }

    pub(super) fn ct_bindings_of_expr(
        &self,
        expr: &Expr,
        env: &NonceEnv,
    ) -> Option<BTreeSet<SampleId>> {
        match expr {
            Expr::Ident(name) => env.ct_bindings.get(name).cloned(),
            Expr::Slice { base, .. } => self.ct_bindings_of_expr(&base.node, env),
            Expr::Field { base, .. } => {
                if let Some((root, path)) = expr_container_path(expr, &env.consts) {
                    if let Some(m) = env.container_cts.get(&root) {
                        return m.get(&path).cloned();
                    }
                }
                self.ct_bindings_of_expr(&base.node, env)
            }
            Expr::Index { .. } => {
                let (root, path) = expr_container_path(expr, &env.consts)?;
                env.container_cts.get(&root)?.get(&path).cloned()
            }
            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                let a = self.ct_bindings_of_expr(&then_expr.node, env)?;
                let b = self.ct_bindings_of_expr(&else_expr.node, env)?;
                let inter: BTreeSet<SampleId> = a.intersection(&b).copied().collect();
                (!inter.is_empty()).then_some(inter)
            }
            _ => None,
        }
    }

    pub(super) fn simple_expr_prov(&self, expr: &Expr, env: &NonceEnv) -> ExprProvenance {
        match expr {
            Expr::Ident(name) => ExprProvenance::from_env_ident(name, env),
            Expr::Index { .. } | Expr::Field { .. } => {
                if let Some((root, path)) = expr_container_path(expr, &env.consts) {
                    let mut p = ExprProvenance::from_env_ident(&root, env).project_prefix(&path);
                    if p.bindings.is_empty() {
                        p.bindings = self.bindings_of_expr(expr, env);
                    }
                    if p.ct_bindings.is_none() {
                        p.ct_bindings = self.ct_bindings_of_expr(expr, env);
                    }
                    return p;
                }
                ExprProvenance {
                    bindings: self.bindings_of_expr(expr, env),
                    ct_bindings: self.ct_bindings_of_expr(expr, env),
                    ..ExprProvenance::default()
                }
            }
            _ => ExprProvenance {
                bindings: self.bindings_of_expr(expr, env),
                ct_bindings: self.ct_bindings_of_expr(expr, env),
                ..ExprProvenance::default()
            },
        }
    }

    pub(super) fn bind_pattern_from_prov(
        &self,
        pattern: &Pattern,
        prov: &ExprProvenance,
        env: &mut NonceEnv,
    ) {
        match pattern {
            Pattern::Ident(name) if name != "_" => {
                prov.apply_to_var(name, env);
            }
            Pattern::Tuple(ps) => {
                let has_indexed = ps
                    .iter()
                    .enumerate()
                    .any(|(i, _)| !prov.project_prefix(&[ContainerKey::Index(i as i64)]).is_empty());
                if has_indexed {
                    for (i, p) in ps.iter().enumerate() {
                        let sub = prov.project_prefix(&[ContainerKey::Index(i as i64)]);
                        self.bind_pattern_from_prov(p, &sub, env);
                    }
                } else {
                    self.clear_pattern_bindings(pattern, env);
                }
            }
            Pattern::Constructor { args, .. } if !args.is_empty() => {
                self.clear_pattern_bindings(pattern, env);
            }
            Pattern::Index { base, index } => {
                let key = const_container_key(&index.node, &env.consts);
                self.write_container_path(base, &[key], prov, env);
            }
            Pattern::Field { base, field } => {
                let key = field_container_key(field);
                self.write_container_path(base, &[key], prov, env);
            }
            Pattern::Place { root, steps } => {
                let path: Vec<ContainerKey> = steps
                    .iter()
                    .map(|st| match st {
                        PlaceStep::Index(e) => const_container_key(&e.node, &env.consts),
                        PlaceStep::Field(f) => field_container_key(f),
                    })
                    .collect();
                if path.is_empty() {
                    self.clear_pattern_bindings(pattern, env);
                } else {
                    self.write_container_path(root, &path, prov, env);
                }
            }
            _ => {}
        }
    }

    fn clear_pattern_bindings(&self, pattern: &Pattern, env: &mut NonceEnv) {
        let mut names = Vec::new();
        collect_pattern_idents(pattern, &mut names);
        for n in names {
            env.bindings.remove(&n);
            env.ct_bindings.remove(&n);
            env.containers.remove(&n);
            env.container_cts.remove(&n);
            env.container_lens.remove(&n);
        }
    }
}
