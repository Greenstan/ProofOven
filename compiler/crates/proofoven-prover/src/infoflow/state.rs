use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{Expr, LambdaBody, Param, Span, Spanned, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};
use super::lattice::{FlowVal, InfoFlowFinding, Label, LabelKey, merge_env};

pub(super) const MAX_SUMMARY_CALL_DEPTH: usize = 8;
pub(super) const MAX_LOOP_FIXPOINT_ITERS: usize = 64;
pub(super) const MAX_ALIAS_HOPS: usize = 8;

#[derive(Debug, Clone)]
pub(super) struct UserFnDef {
    pub(super) params: Vec<Param>,
    pub(super) body: Vec<Spanned<Stmt>>,
    pub(super) module_scope: Vec<String>,
}

#[derive(Clone, Copy)]
pub(super) struct PcState<'a> {
    pub(super) label: Label,
    pub(super) origin: Option<&'a str>,
}

impl<'a> PcState<'a> {
    pub(super) const PUBLIC: Self = Self {
        label: Label::Public,
        origin: None,
    };

    pub(super) fn is_secret(self) -> bool {
        self.label == Label::Secret
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct OwnedPc {
    pub(super) label: Label,
    pub(super) origin: Option<String>,
}

impl OwnedPc {
    pub(super) fn from_pc(pc: PcState<'_>) -> Self {
        Self {
            label: pc.label,
            origin: pc.origin.map(str::to_string),
        }
    }

    pub(super) fn as_ref(&self) -> PcState<'_> {
        PcState {
            label: self.label,
            origin: self.origin.as_deref(),
        }
    }

    pub(super) fn is_secret(&self) -> bool {
        self.label == Label::Secret
    }
}

#[derive(Debug, Clone)]
pub(super) struct ClosureDef {
    pub(super) params: Vec<Param>,
    pub(super) body: LambdaBody,
    pub(super) captured_env: ScopeEnv,
    pub(super) module_scope: Vec<String>,
    pub(super) fixpoint_epoch: usize,
}

pub(super) struct BlockOutcome {
    pub(super) terminated: bool,
    pub(super) term_pc: Option<OwnedPc>,
    pub(super) abort_pc: Option<OwnedPc>,
}

impl BlockOutcome {
    pub(super) fn normal() -> Self {
        Self {
            terminated: false,
            term_pc: None,
            abort_pc: None,
        }
    }
}

#[derive(Default)]
pub(super) struct InfoFlowAnalyzer {
    pub(super) secret_vars: BTreeSet<String>,
    pub(super) declassified_vars: BTreeSet<String>,
    pub(super) findings: Vec<InfoFlowFinding>,
    pub(super) seen_findings: BTreeSet<(String, String, String, String, usize, usize)>,
    pub(super) schemes: BTreeMap<String, SchemeInfo>,
    pub(super) declared_algebras: BTreeSet<String>,
    /// Scoped import aliases (`module_scope -> local_alias -> full_path`).
    pub(super) scoped_import_aliases: BTreeMap<Vec<String>, BTreeMap<String, Vec<String>>>,
    /// Scoped `std.*` imported leaf names (`module_scope -> names`).
    pub(super) scoped_imported_std_names: BTreeMap<Vec<String>, BTreeSet<String>>,
    /// Top-level & module `const` definitions (`qualified_name -> (ty, expr, scope)`).
    pub(super) const_defs: BTreeMap<String, (Option<TypeExpr>, Expr, Vec<String>)>,
    /// Type alias definitions (`qualified_name -> (target, scope)`).
    pub(super) type_aliases: BTreeMap<String, (TypeExpr, Vec<String>)>,
    /// Struct definitions (`qualified_name -> (fields, scope)`).
    pub(super) struct_defs: BTreeMap<String, (Vec<(String, TypeExpr)>, Vec<String>)>,
    pub(super) user_fns: BTreeMap<String, UserFnDef>,
    pub(super) fn_has_effects: BTreeSet<String>,
    pub(super) fn_may_sink: BTreeSet<String>,
    pub(super) fn_may_abort: BTreeSet<String>,
    pub(super) user_schemes: BTreeSet<String>,
    pub(super) user_scheme_short_names: BTreeSet<String>,
    pub(super) closure_defs: Vec<ClosureDef>,
    pub(super) module_stack: Vec<String>,
    pub(super) call_stack: Vec<String>,
    pub(super) closure_call_stack: Vec<usize>,
    pub(super) const_eval_stack: BTreeSet<String>,
    pub(super) summary_cache: BTreeMap<(String, Vec<LabelKey>), FlowVal>,
    pub(super) stmt_consumed_masks: BTreeSet<String>,
    pub(super) expr_read_masks: BTreeSet<String>,
    pub(super) active_protocol: Option<String>,
    pub(super) emit_effects: bool,
    pub(super) hit_cycle_or_limit: bool,
    pub(super) return_acc: Option<FlowVal>,
    pub(super) call_term_pc: Option<OwnedPc>,
    pub(super) current_span: Span,
    pub(super) has_non_fn_entry_decl: bool,
    pub(super) in_loop_fixpoint: usize,
    pub(super) fixpoint_epoch_counter: usize,
    pub(super) current_fixpoint_epoch: usize,
    pub(super) next_mask_uid: usize,
    pub(super) published_public_coins: BTreeSet<(String, String)>,
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(super) struct ScopeEnv {
    pub(super) labels: BTreeMap<String, FlowVal>,
    /// Fresh mask identifiers already consumed or revealed in this execution path.
    pub(super) spent_masks: BTreeSet<String>,
    /// Variables statically known to hold zero (disqualifies vacuous OTP / additive masking).
    pub(super) known_zero: BTreeSet<String>,
    /// Variables locally bound or passed as parameters (blocks bare-name builtin/generator fallback).
    pub(super) locally_bound: BTreeSet<String>,
    /// Group-typed parameters (e.g. `G: PrimeOrderGroup`) that have not been reassigned.
    pub(super) group_owners: BTreeSet<String>,
    /// Generator-typed parameters that have not been reassigned.
    pub(super) group_generators: BTreeSet<String>,
    /// Local/param scheme instances originating from `std.*` or canonical crypto namespaces.
    pub(super) trusted_crypto_owners: BTreeSet<String>,
    /// Local/param public-key crypto instances (e.g. `ElGamal`, `PKE`).
    pub(super) pk_crypto_owners: BTreeSet<String>,
    /// Lexical closure definitions bound to local variables or parameters.
    pub(super) closures: BTreeMap<String, usize>,
}

impl ScopeEnv {
    pub(super) fn set_overwrite(&mut self, name: impl Into<String>, val: FlowVal) {
        let name = name.into();
        self.known_zero.remove(&name);
        self.group_owners.remove(&name);
        self.group_generators.remove(&name);
        self.trusted_crypto_owners.remove(&name);
        self.pk_crypto_owners.remove(&name);
        self.closures.remove(&name);
        self.locally_bound.insert(name.clone());
        if val.is_known_zero {
            self.known_zero.insert(name.clone());
        }
        if val.is_verified_generator {
            self.group_generators.insert(name.clone());
        }
        if let Some(&cid) = val.closures.iter().next() {
            if val.closures.len() == 1 && val.fn_refs.is_empty() {
                self.closures.insert(name.clone(), cid);
            }
        }
        self.labels.insert(name, val);
    }

    pub(super) fn get(&self, name: &str) -> Option<&FlowVal> {
        self.labels.get(name)
    }

    pub(super) fn get_label(&self, name: &str) -> Option<Label> {
        self.labels.get(name).map(FlowVal::label)
    }

    pub(super) fn is_mask_active(&self, id: &str, stmt_consumed: &BTreeSet<String>) -> bool {
        !self.spent_masks.contains(id) && !stmt_consumed.contains(id)
    }
}

impl InfoFlowAnalyzer {
    pub(super) fn alloc_mask_id(&mut self, var: &str, span: Span) -> String {
        if self.in_loop_fixpoint > 0 {
            format!("loop{}#{}@{}#{}", self.current_fixpoint_epoch, var, span.start, span.end)
        } else {
            let uid = self.next_mask_uid;
            self.next_mask_uid += 1;
            format!("m#{uid}:{var}")
        }
    }

    pub(super) fn mark_param_metadata(&self, p: &Param, scope: &[String], env: &mut ScopeEnv) {
        if let Some(ty) = &p.ty {
            let mut v1 = BTreeSet::new();
            if self.is_group_type_resolved(ty, scope, &mut v1) {
                env.group_owners.insert(p.name.clone());
            }
            let mut v2 = BTreeSet::new();
            if self.is_generator_type_resolved(ty, scope, &mut v2) {
                env.group_generators.insert(p.name.clone());
                if let Some(existing) = env.labels.get_mut(&p.name) {
                    existing.is_verified_generator = true;
                }
            }
            let mut v3 = BTreeSet::new();
            if self.is_trusted_crypto_type_resolved(ty, scope, &mut v3) {
                env.trusted_crypto_owners.insert(p.name.clone());
            }
        }
    }

    pub(super) fn commit_consumed_masks(&mut self, env: &mut ScopeEnv) {
        for mask in std::mem::take(&mut self.stmt_consumed_masks) {
            env.spent_masks.insert(mask);
        }
    }


    pub(super) fn intern_closure(&mut self, def: ClosureDef) -> usize {
        if def.fixpoint_epoch > 0 {
            if let Some((idx, existing)) = self.closure_defs.iter_mut().enumerate().find(|(_, e)| {
                e.fixpoint_epoch == def.fixpoint_epoch
                    && e.module_scope == def.module_scope
                    && e.params == def.params
                    && e.body == def.body
            }) {
                merge_env(&mut existing.captured_env, &def.captured_env);
                return idx;
            }
        } else if let Some(idx) = self.closure_defs.iter().position(|e| {
            e.fixpoint_epoch == 0
                && e.module_scope == def.module_scope
                && e.params == def.params
                && e.body == def.body
                && e.captured_env == def.captured_env
        }) {
            return idx;
        }
        let id = self.closure_defs.len();
        self.closure_defs.push(def);
        id
    }
}
