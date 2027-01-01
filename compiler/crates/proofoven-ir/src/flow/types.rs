use super::call_eval::{expr_path, resolve_callable};
use super::fixpoint::solve_fixpoint;
use super::stdlib_cache::{
    collect_decl_defs, embedded_stdlib_asts, embedded_stdlib_summaries, same_callable, CallableDef,
};
use proofoven_syntax::{Expr, SourceFile};
use std::collections::{BTreeMap, BTreeSet};

/// Extensible freshness-policy lattice per parameter (Spec 18 Phase 3 hook).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ParamPolicy {
    Reusable,
    UniqueNonce,
    OneTimeMask,
}

/// Flow facts for one callable parameter.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParamFlow {
    /// May the parameter's value flow into the callable's returned/output value?
    pub flows_to_output: bool,
    /// Is the parameter consumed as one side of a mask (`xor`/`xor_bytes`/additive mask)?
    pub used_in_mask: bool,
    /// Is the parameter consumed in a resolved nonce/IV slot (or a callee nonce parameter)?
    pub used_as_nonce: bool,
    /// Explicit `@roles(pad=...)` / `@roles(key=...)` / `@roles(nonce=...)` override.
    pub policy_override: Option<ParamPolicy>,
    /// Human-readable sink chain, e.g. `xor_bytes at line 8` or `MyPad.encrypt -> xor_bytes`.
    pub mask_sink: Option<String>,
    pub nonce_sink: Option<String>,
}

impl ParamFlow {
    /// Conservative policy projection used by freshness checks (Spec 18, Phase 3).
    pub fn policy(&self) -> ParamPolicy {
        if let Some(over) = self.policy_override {
            return over;
        }
        if self.used_in_mask {
            ParamPolicy::OneTimeMask
        } else if self.used_as_nonce {
            ParamPolicy::UniqueNonce
        } else {
            ParamPolicy::Reusable
        }
    }
}

/// Role of a callable for the decrypt exemption.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum CallableRole {
    #[default]
    Function,
    Encrypt,
    Decrypt,
}

/// Per-callable value-flow summary.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FunctionFlowSummary {
    pub qualified: String,
    pub params: Vec<String>,
    /// Aligned with `params`.
    pub param_flows: Vec<ParamFlow>,
    /// Does newly sampled randomness (or a resolved randomized primitive call) flow
    /// into the returned/output value?
    pub output_is_random: bool,
    /// Encrypt/decrypt/plain role for interprocedural freshness.
    pub role: CallableRole,
    /// Parameter index carrying the plaintext/ciphertext data input, when identifiable.
    pub data_param: Option<usize>,
}

impl FunctionFlowSummary {
    pub fn param(&self, name: &str) -> Option<&ParamFlow> {
        let idx = self.params.iter().position(|p| p == name)?;
        self.param_flows.get(idx)
    }
}

/// Result of analyzing a compilation unit plus the embedded self-hosted stdlib.
#[derive(Debug, Clone, Default)]
pub struct ProgramFlowAnalysis {
    summaries: BTreeMap<String, FunctionFlowSummary>,
    suffix_index: BTreeMap<String, Option<String>>,
}

pub(super) fn build_suffix_index<'a>(
    keys: impl IntoIterator<Item = &'a str>,
) -> BTreeMap<String, Option<String>> {
    let mut index: BTreeMap<String, Option<String>> = BTreeMap::new();
    for key in keys {
        for (idx, b) in key.bytes().enumerate() {
            if b == b'.' && idx + 1 < key.len() {
                let suffix = &key[idx + 1..];
                match index.get_mut(suffix) {
                    Some(slot) => {
                        if slot.as_deref() != Some(key) {
                            *slot = None;
                        }
                    }
                    None => {
                        index.insert(suffix.to_string(), Some(key.to_string()));
                    }
                }
            }
        }
    }
    index
}

impl ProgramFlowAnalysis {
    pub fn new(ast: &SourceFile) -> Self {
        let base = embedded_stdlib_summaries();
        let mut user_defs_by_name: BTreeMap<String, CallableDef<'_>> = BTreeMap::new();
        collect_decl_defs(&ast.items, &[], &mut user_defs_by_name);
        let user_defs: Vec<CallableDef<'_>> = user_defs_by_name.into_values().collect();
        let summaries = if user_defs.is_empty() {
            base.clone()
        } else if user_defs.iter().any(|d| base.contains_key(&d.qualified)) {
            let mut by_name: BTreeMap<String, CallableDef<'_>> = BTreeMap::new();
            for embedded in embedded_stdlib_asts() {
                collect_decl_defs(&embedded.items, &[], &mut by_name);
            }
            // Redefinitions that are identical to the embedded callable (same scope, params,
            // roles and body, spans included) change nothing, e.g. when a stdlib module is
            // itself being checked: reuse the cached fixed point instead of re-solving the
            // whole stdlib graph for every file.
            let only_identical = user_defs
                .iter()
                .filter(|d| base.contains_key(&d.qualified))
                .all(|d| by_name.get(&d.qualified).is_some_and(|e| same_callable(e, d)));
            if only_identical {
                let fresh: Vec<CallableDef<'_>> = user_defs
                    .into_iter()
                    .filter(|d| !base.contains_key(&d.qualified))
                    .collect();
                if fresh.is_empty() {
                    base.clone()
                } else {
                    solve_fixpoint(&fresh, base)
                }
            } else {
                // Genuine user shadowing of an embedded stdlib callable: recompute the
                // combined graph.
                for def in user_defs {
                    by_name.insert(def.qualified.clone(), def);
                }
                let all: Vec<CallableDef<'_>> = by_name.into_values().collect();
                solve_fixpoint(&all, &BTreeMap::new())
            }
        } else {
            solve_fixpoint(&user_defs, base)
        };
        let suffix_index = build_suffix_index(summaries.keys().map(String::as_str));
        Self {
            summaries,
            suffix_index,
        }
    }

    /// Resolve a callee expression to its flow summary (user fn / scheme method / self-hosted).
    pub fn resolve_callee(
        &self,
        callee: &Expr,
        scope: &[String],
    ) -> Option<(&str, &FunctionFlowSummary)> {
        let path = expr_path(callee)?;
        let name = resolve_callable(&path, scope, &self.summaries, &self.suffix_index)?;
        let summary = self.summaries.get(&name)?;
        // Safely map the key lifetime back to the map entry.
        let key = self
            .summaries
            .get_key_value(&name)
            .map(|(k, _)| k.as_str())?;
        Some((key, summary))
    }

    pub fn summary_for(&self, qualified: &str) -> Option<&FunctionFlowSummary> {
        self.summaries.get(qualified)
    }

    pub fn summaries(&self) -> &BTreeMap<String, FunctionFlowSummary> {
        &self.summaries
    }

    /// Resolve a method summary by its qualified scheme name + method name.
    pub fn method_summary(
        &self,
        scheme_qualified: &str,
        method: &str,
    ) -> Option<&FunctionFlowSummary> {
        self.summaries
            .get(&format!("{scheme_qualified}.{method}"))
            .or_else(|| {
                let suffix = format!(".{scheme_qualified}.{method}");
                let mut matches = self.summaries.iter().filter(|(k, _)| k.ends_with(&suffix));
                let (_, first) = matches.next()?;
                if matches.next().is_some() {
                    return None;
                }
                Some(first)
            })
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct FlowVal {
    pub(super) random: bool,
    pub(super) params: BTreeSet<usize>,
    /// Parameters syntactically/arithmetically reaching this value as a mask operand
    /// (cleared across opaque cryptographic primitive calls).
    pub(super) mask_params: BTreeSet<usize>,
}

impl FlowVal {
    pub(super) fn union(&self, other: &FlowVal) -> FlowVal {
        FlowVal {
            random: self.random || other.random,
            params: self
                .params
                .union(&other.params)
                .copied()
                .collect::<BTreeSet<_>>(),
            mask_params: self
                .mask_params
                .union(&other.mask_params)
                .copied()
                .collect::<BTreeSet<_>>(),
        }
    }
    pub(super) fn union_assign(&mut self, other: &FlowVal) {
        self.random |= other.random;
        self.params.extend(other.params.iter().copied());
        self.mask_params.extend(other.mask_params.iter().copied());
    }
    pub(super) fn from_param(idx: usize) -> Self {
        let mut params = BTreeSet::new();
        params.insert(idx);
        let mut mask_params = BTreeSet::new();
        mask_params.insert(idx);
        FlowVal {
            random: false,
            params,
            mask_params,
        }
    }
}
