use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{Spanned, TopDecl};
use super::scheme_helpers::parse_scheme_kind_and_aead;
use super::state::{InfoFlowAnalyzer, UserFnDef};

impl InfoFlowAnalyzer {
    pub(super) fn index_top_decls(&mut self, decls: &[Spanned<TopDecl>], prefix: &[String]) {
        for item in decls {
            match &item.node {
                TopDecl::Import(items) => {
                    let scope_key = prefix.to_vec();
                    for imp in items {
                        if imp.path.is_empty() {
                            continue;
                        }
                        let is_std = imp.path.first().map(String::as_str) == Some("std");
                        if imp.group.is_empty() {
                            let local = imp
                                .alias
                                .clone()
                                .or_else(|| imp.path.last().cloned())
                                .unwrap_or_default();
                            if !local.is_empty() {
                                self.scoped_import_aliases
                                    .entry(scope_key.clone())
                                    .or_default()
                                    .insert(local.clone(), imp.path.clone());
                                if is_std {
                                    self.scoped_imported_std_names
                                        .entry(scope_key.clone())
                                        .or_default()
                                        .insert(local);
                                }
                            }
                        } else {
                            for g in &imp.group {
                                let mut full = imp.path.clone();
                                full.push(g.clone());
                                self.scoped_import_aliases
                                    .entry(scope_key.clone())
                                    .or_default()
                                    .insert(g.clone(), full);
                                if is_std {
                                    self.scoped_imported_std_names
                                        .entry(scope_key.clone())
                                        .or_default()
                                        .insert(g.clone());
                                }
                            }
                        }
                    }
                }
                TopDecl::Const { name, ty, value } => {
                    let mut full = prefix.to_vec();
                    full.push(name.clone());
                    let qname = full.join(".");
                    self.const_defs
                        .insert(qname, (ty.clone(), value.node.clone(), prefix.to_vec()));
                }
                TopDecl::TypeAlias { name, target, .. } => {
                    if let Some(ty) = target {
                        let mut full = prefix.to_vec();
                        full.push(name.clone());
                        let qname = full.join(".");
                        self.type_aliases.insert(qname, (ty.clone(), prefix.to_vec()));
                    }
                }
                TopDecl::Struct { name, fields, .. } => {
                    let mut full = prefix.to_vec();
                    full.push(name.clone());
                    let qname = full.join(".");
                    self.struct_defs
                        .insert(qname, (fields.clone(), prefix.to_vec()));
                }
                TopDecl::Module { name, body, .. } => {
                    let mut next = prefix.to_vec();
                    next.push(name.clone());
                    self.index_top_decls(body, &next);
                }
                TopDecl::Algebra { name, body, .. } => {
                    let mut next = prefix.to_vec();
                    next.push(name.clone());
                    self.declared_algebras.insert(next.join("."));
                    self.declared_algebras.insert(name.clone());
                    self.index_top_decls(body, &next);
                }
                TopDecl::Scheme {
                    name, kinds, body, ..
                } => {
                    let mut next = prefix.to_vec();
                    next.push(name.clone());
                    let qname = next.join(".");
                    self.user_schemes.insert(qname.clone());
                    self.user_scheme_short_names.insert(name.clone());
                    if !self.schemes.contains_key(&qname) {
                        if let Some((kind, is_aead)) =
                            kinds.iter().find_map(|k| parse_scheme_kind_and_aead(k))
                        {
                            self.schemes.insert(
                                qname.clone(),
                                SchemeInfo {
                                    name: name.clone(),
                                    qualified_name: qname,
                                    span: item.span,
                                    inferred_kind: None,
                                    declared_kinds: vec![kind],
                                    legacy_bounds: Vec::new(),
                                    is_aead,
                                    strict_contract: false,
                                    effective_kind: Some(kind),
                                    applicable_notions: Vec::new(),
                                    methods: Vec::new(),
                                    roles: None,
                                    probabilistic_encrypt: false,
                                    one_way: false,
                                    allow_missing_inverse: false,
                                    no_auto_test: false,
                                    auto_test_trials: None,
                                    correctness_delta: None,
                                    contract_diags: Vec::new(),
                                    body_warnings: Vec::new(),
                                },
                            );
                        }
                    }
                    self.index_top_decls(body, &next);
                }
                TopDecl::SchemeAlias { name, .. } => {
                    let mut full = prefix.to_vec();
                    full.push(name.clone());
                    self.user_schemes.insert(full.join("."));
                    self.user_scheme_short_names.insert(name.clone());
                }
                TopDecl::Impl { path, body, .. } => {
                    let mut next = prefix.to_vec();
                    next.extend(path.iter().cloned());
                    self.index_top_decls(body, &next);
                }
                TopDecl::Fn {
                    name, params, body, ..
                } => {
                    let mut full = prefix.to_vec();
                    full.push(name.clone());
                    let qname = full.join(".");
                    self.user_fns.insert(
                        qname,
                        UserFnDef {
                            params: params.clone(),
                            body: body.clone(),
                            module_scope: prefix.to_vec(),
                        },
                    );
                }
                _ => {}
            }
        }
    }
}
