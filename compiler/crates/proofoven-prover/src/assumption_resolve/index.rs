//! In-scope user declaration index (`Entity`, `SchemeEntity`, `UserIndex`)
//! and keyspace / hash-output / MAC-tag queries.

use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Param, Spanned, Stmt, TopDecl, TypeExpr};

use crate::estimator::normalize_ident_key;
use crate::keyspace::{
    eval_secret_key_type_bits_with_aliases, eval_type_bits_with_aliases,
    keygen_return_entropy_bits_with_aliases, method_return_width_bits_with_aliases,
    scheme_method_keyspace_bits_with_aliases, FnDefs, NumericEnv, TypeAliasEnv,
};

use super::collect::collect_top;
use super::numeric_env::module_scope_chain;

#[derive(Debug, Clone, Default)]
pub(super) struct Entity {
    pub(super) direct_refs: BTreeSet<String>,
    pub(super) ret_type: Option<TypeExpr>,
    key_param_types: Vec<TypeExpr>,
    fn_def: Option<(Vec<Param>, Vec<Spanned<Stmt>>)>,
}

impl Entity {
    pub(super) fn key_bits(&self, env: &NumericEnv, aliases: &TypeAliasEnv, fn_defs: &FnDefs) -> Option<f64> {
        let mut candidates = Vec::new();
        for t in &self.key_param_types {
            if let Some(bits) = eval_type_bits_with_aliases(t, env, aliases) {
                candidates.push(bits);
            }
        }
        if let Some((params, body)) = &self.fn_def {
            if let Some(bits) =
                scheme_method_keyspace_bits_with_aliases(params, body, env, aliases, fn_defs)
            {
                candidates.push(bits);
            }
        }
        candidates
            .into_iter()
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min)
    }
}

#[derive(Debug, Clone, Default)]
pub(super) struct SchemeEntity {
    pub(super) direct_refs: BTreeSet<String>,
    pub(super) scheme_kinds: Vec<String>,
    pub(super) key_ret_types: Vec<TypeExpr>,
    pub(super) key_param_types: Vec<TypeExpr>,
    pub(super) keygen_methods: Vec<(Vec<Param>, Vec<Spanned<Stmt>>)>,
    pub(super) methods: Vec<(Vec<Param>, Vec<Spanned<Stmt>>)>,
    pub(super) hash_out_types: Vec<TypeExpr>,
    pub(super) tag_out_types: Vec<TypeExpr>,
    pub(super) tag_methods: Vec<(Vec<Param>, Vec<Spanned<Stmt>>)>,
    pub(super) verify_tag_param_types: Vec<TypeExpr>,
}

impl SchemeEntity {
    pub(super) fn key_bits(&self, env: &NumericEnv, aliases: &TypeAliasEnv, fn_defs: &FnDefs) -> Option<f64> {
        let primary_kind = self.scheme_kinds.first().map(String::as_str);
        let mut candidates = Vec::new();
        for t in &self.key_ret_types {
            if let Some(bits) = eval_secret_key_type_bits_with_aliases(t, primary_kind, env, aliases)
            {
                candidates.push(bits);
            }
        }
        for t in &self.key_param_types {
            if let Some(bits) = eval_type_bits_with_aliases(t, env, aliases) {
                candidates.push(bits);
            }
        }
        // Kimi:RT-7-4: evaluate every keygen/gen method body's return expression entropy.
        for (params, body) in &self.keygen_methods {
            if let Some(bits) = keygen_return_entropy_bits_with_aliases(
                params,
                body,
                primary_kind,
                env,
                aliases,
                fn_defs,
            ) {
                candidates.push(bits);
            }
        }
        for (params, body) in &self.methods {
            if let Some(bits) =
                scheme_method_keyspace_bits_with_aliases(params, body, env, aliases, fn_defs)
            {
                candidates.push(bits);
            }
        }
        candidates
            .into_iter()
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min)
    }

    pub(super) fn hash_out_bits(&self, env: &NumericEnv, aliases: &TypeAliasEnv) -> Option<f64> {
        self.hash_out_types
            .iter()
            .filter_map(|t| eval_type_bits_with_aliases(t, env, aliases))
            .filter(|b| b.is_finite() && *b > 0.0)
            .reduce(f64::min)
    }

    /// Extract concrete MAC/AEAD tag bit width (`Opus:RT-7-1`, `DS:EXT-GW5-107`).
    /// Prefers `mac`/`tag` return types and return expression widths; falls back to
    /// `verify` tag parameter types when `mac`/`tag` return type is generic.
    pub(super) fn mac_tag_bits(
        &self,
        env: &NumericEnv,
        aliases: &TypeAliasEnv,
        fn_defs: &FnDefs,
    ) -> Option<f64> {
        let mut type_candidates: Vec<f64> = self
            .tag_out_types
            .iter()
            .filter_map(|t| eval_type_bits_with_aliases(t, env, aliases))
            .filter(|b| b.is_finite() && *b >= 0.0)
            .collect();
        let body_min = self
            .tag_methods
            .iter()
            .filter_map(|(params, body)| {
                method_return_width_bits_with_aliases(params, body, env, aliases, fn_defs)
            })
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min);
        if let Some(bm) = body_min {
            type_candidates.push(bm);
        }
        if !type_candidates.is_empty() {
            return type_candidates.into_iter().reduce(f64::min);
        }
        self.verify_tag_param_types
            .iter()
            .filter_map(|t| eval_type_bits_with_aliases(t, env, aliases))
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min)
    }
}

#[derive(Debug, Clone, Default)]
pub(super) struct UserIndex {
    pub(super) entities: BTreeMap<String, Entity>,
    pub(super) schemes: BTreeMap<String, SchemeEntity>,
    pub(super) declared: BTreeSet<String>,
    pub(super) assumption_decls: BTreeSet<String>,
    pub(super) algebras: BTreeSet<String>,
    pub(super) algebra_is_mult_group: BTreeSet<String>,
    pub(super) algebra_zp_star_bits: BTreeMap<String, f64>,
    pub(super) algebra_is_sym_pairing: BTreeSet<String>,
    pub(super) games: BTreeMap<String, Vec<Spanned<Stmt>>>,
    pub(super) fn_defs: FnDefs,
    pub(super) type_aliases: TypeAliasEnv,
    unresolved_consts: BTreeSet<String>,
}

impl UserIndex {
    pub(super) fn build(
        items: &[Spanned<TopDecl>],
        env: &NumericEnv,
        scope_mod: &str,
        unresolved_consts: BTreeSet<String>,
    ) -> Self {
        let mut idx = Self {
            unresolved_consts,
            ..Self::default()
        };
        let mut scoped_aliases: BTreeMap<String, Vec<(String, TypeExpr)>> = BTreeMap::new();
        collect_top(items, "", env, &mut idx, &mut scoped_aliases);
        // Apply type aliases from outermost scope to innermost scope so inner
        // `type Key = Bits(16)` always shadows outer `type Key = Bits(128)`.
        for scope in module_scope_chain(scope_mod) {
            if let Some(entries) = scoped_aliases.get(&scope) {
                for (name, target) in entries {
                    idx.type_aliases.insert(name.clone(), target.clone());
                }
            }
        }
        idx
    }

    pub(super) fn is_unresolved_const(&self, name: &str) -> bool {
        if self.unresolved_consts.contains(name) {
            return true;
        }
        let key = normalize_ident_key(name);
        self.unresolved_consts
            .iter()
            .any(|c| normalize_ident_key(c) == key)
    }

    pub(super) fn is_algebra_mult_group(&self, name: &str) -> bool {
        if self.algebra_is_mult_group.contains(name) {
            return true;
        }
        let key = normalize_ident_key(name);
        self.algebra_is_mult_group
            .iter()
            .any(|a| normalize_ident_key(a) == key)
    }

    pub(super) fn is_algebra_sym_pairing(&self, name: &str) -> bool {
        if self.algebra_is_sym_pairing.contains(name) {
            return true;
        }
        let key = normalize_ident_key(name);
        self.algebra_is_sym_pairing
            .iter()
            .any(|a| normalize_ident_key(a) == key)
    }

    pub(super) fn lookup_algebra_zp_star_bits(&self, name: &str) -> Option<f64> {
        if let Some(&b) = self.algebra_zp_star_bits.get(name) {
            return Some(b);
        }
        let key = normalize_ident_key(name);
        self.algebra_zp_star_bits
            .iter()
            .find(|(k, _)| normalize_ident_key(k) == key)
            .map(|(_, &v)| v)
    }

    pub(super) fn lookup_entity(&self, name: &str) -> Option<&Entity> {
        if let Some(e) = self.entities.get(name) {
            return Some(e);
        }
        let key = normalize_ident_key(name);
        self.entities
            .iter()
            .find(|(k, _)| normalize_ident_key(k) == key)
            .map(|(_, v)| v)
    }

    pub(super) fn lookup_entity_key(&self, name: &str) -> Option<String> {
        if self.entities.contains_key(name) {
            return Some(name.to_string());
        }
        let key = normalize_ident_key(name);
        self.entities
            .keys()
            .find(|k| normalize_ident_key(k) == key)
            .cloned()
    }

    pub(super) fn lookup_scheme(&self, name: &str) -> Option<&SchemeEntity> {
        if let Some(s) = self.schemes.get(name) {
            return Some(s);
        }
        let key = normalize_ident_key(name);
        self.schemes
            .iter()
            .find(|(k, _)| normalize_ident_key(k) == key)
            .map(|(_, v)| v)
    }

    pub(super) fn is_declared(&self, name: &str) -> bool {
        if self.declared.contains(name) || self.algebras.contains(name) {
            return true;
        }
        let key = normalize_ident_key(name);
        self.declared
            .iter()
            .chain(self.algebras.iter())
            .any(|d| normalize_ident_key(d) == key)
    }
}

pub(super) fn add_declared_name(idx: &mut UserIndex, prefix: &str, name: &str) {
    if name.is_empty() {
        return;
    }
    idx.declared.insert(name.to_string());
    if !prefix.is_empty() {
        idx.declared.insert(format!("{prefix}.{name}"));
        idx.declared.insert(name.to_string());
    }
}

pub(super) fn add_entity_full(
    idx: &mut UserIndex,
    prefix: &str,
    name: &str,
    refs: BTreeSet<String>,
    ret_type: Option<TypeExpr>,
    key_param_types: Vec<TypeExpr>,
    fn_def: Option<(Vec<Param>, Vec<Spanned<Stmt>>)>,
) {
    let entity = Entity {
        direct_refs: refs,
        ret_type,
        key_param_types,
        fn_def: fn_def.clone(),
    };
    if let Some(fd) = fn_def {
        idx.fn_defs.insert(name.to_string(), fd.clone());
        if !prefix.is_empty() {
            idx.fn_defs.insert(format!("{prefix}.{name}"), fd.clone());
            if let Some((_, tail)) = prefix.rsplit_once('.') {
                idx.fn_defs.insert(format!("{tail}.{name}"), fd);
            }
        }
    }
    idx.entities.insert(name.to_string(), entity.clone());
    if !prefix.is_empty() {
        idx.entities.insert(format!("{prefix}.{name}"), entity.clone());
        if let Some((_, tail)) = prefix.rsplit_once('.') {
            idx.entities.insert(format!("{tail}.{name}"), entity);
        }
    }
}
