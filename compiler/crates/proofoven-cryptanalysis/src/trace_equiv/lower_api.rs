use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::schemes::SchemeKind;
use proofoven_ir::TypedIr;
use proofoven_syntax::{Expr, ProtoStmt, Spanned, Stmt, TopDecl};
use serde::{Deserialize, Serialize};

use crate::symbolic_msr::{lower_ir_to_msr_models, LoweredProtocolModel, Term};

use super::biterm::BiTerm;
use super::lower_proto::lower_oven_proto_stmts;
use super::lower_zip::zip_bi_actions;
use super::model::{BiAction, BiProcess, BiThread, EquivBudget, EquivVerdict};
use super::verify::verify_trace_equivalence;

/// Unified CCSA bridge model extracted from a single `.oven` `TypedIr`, feeding BOTH
/// symbolic trace-equivalence (`BiProcess`) AND MSR/computational models without divergence.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CcsaProtocolModel {
    pub protocol_name: String,
    pub biprocess: BiProcess,
    pub msr_models: Vec<LoweredProtocolModel>,
    pub diff_sites: usize,
    #[serde(default)]
    pub lowering_incomplete: Vec<String>,
}

/// Lower every `TopDecl::Protocol` in a parsed/checked `.oven` `TypedIr` into a
/// `CcsaProtocolModel` (supporting `diff(left, right)` expressions directly inside `.oven`
/// protocol bodies!).
pub fn lower_oven_to_biprocess(ir: &TypedIr) -> Result<Vec<CcsaProtocolModel>, String> {
    let mut decls = Vec::new();
    let mut all_fns = BTreeMap::new();
    let mut all_consts = BTreeMap::new();
    collect_oven_protocols_and_defs(
        &ir.ast.items,
        &[],
        &mut all_fns,
        &mut all_consts,
        &mut decls,
    );
    if decls.is_empty() {
        return Err("no `protocol` declarations found in `.oven` IR".to_string());
    }

    let all_schemes = collect_scheme_kinds(ir);
    let all_msr = lower_ir_to_msr_models(ir);
    let mut out = Vec::with_capacity(decls.len());

    for (scope, decl) in decls {
        if let TopDecl::Protocol { name, body, .. } = &decl.node {
            let (bp, diff_sites, lowering_incomplete) = lower_single_oven_protocol_to_biprocess(
                name,
                body,
                &scope,
                &all_fns,
                &all_consts,
                &all_schemes,
            );
            let msr_models: Vec<LoweredProtocolModel> = all_msr
                .iter()
                .filter(|m| m.protocol_name == *name)
                .cloned()
                .collect();
            out.push(CcsaProtocolModel {
                protocol_name: name.clone(),
                biprocess: bp,
                msr_models,
                diff_sites,
                lowering_incomplete,
            });
        }
    }

    Ok(out)
}

/// Lower a pair of `.oven` `TopDecl::Protocol` declarations (`left_name` vs `right_name`, e.g.,
/// real-world vs ideal-world) from the same `.oven` file into a single `CcsaProtocolModel`.
pub fn lower_oven_pair_to_biprocess(
    ir: &TypedIr,
    left_name: &str,
    right_name: &str,
) -> Result<CcsaProtocolModel, String> {
    let mut decls = Vec::new();
    let mut all_fns = BTreeMap::new();
    let mut all_consts = BTreeMap::new();
    collect_oven_protocols_and_defs(
        &ir.ast.items,
        &[],
        &mut all_fns,
        &mut all_consts,
        &mut decls,
    );

    let (left_scope, left_body) = decls
        .iter()
        .find_map(|(s, d)| match &d.node {
            TopDecl::Protocol { name, body, .. } if name == left_name => Some((s.clone(), body)),
            _ => None,
        })
        .ok_or_else(|| format!("left protocol `{left_name}` not found in `.oven` IR"))?;

    let (right_scope, right_body) = decls
        .iter()
        .find_map(|(s, d)| match &d.node {
            TopDecl::Protocol { name, body, .. } if name == right_name => Some((s.clone(), body)),
            _ => None,
        })
        .ok_or_else(|| format!("right protocol `{right_name}` not found in `.oven` IR"))?;

    let all_schemes = collect_scheme_kinds(ir);
    let (left_bp, _, left_incomplete) = lower_single_oven_protocol_to_biprocess(
        left_name,
        left_body,
        &left_scope,
        &all_fns,
        &all_consts,
        &all_schemes,
    );
    let (right_bp, _, right_incomplete) = lower_single_oven_protocol_to_biprocess(
        right_name,
        right_body,
        &right_scope,
        &all_fns,
        &all_consts,
        &all_schemes,
    );
    let mut lowering_incomplete = left_incomplete;
    lowering_incomplete.extend(right_incomplete);

    let combined_name = format!("diff[{left_name}, {right_name}]");
    let mut public_names: BTreeSet<String> = BTreeSet::new();
    public_names.extend(left_bp.public_names.iter().cloned());
    public_names.extend(right_bp.public_names.iter().cloned());

    // Zip initial frames (taking left side of left_bp and right side of right_bp).
    let mut init_frame = Vec::new();
    let max_init = left_bp.initial_frame.len().max(right_bp.initial_frame.len());
    for i in 0..max_init {
        let lt = left_bp
            .initial_frame
            .get(i)
            .map(|b| b.left.clone())
            .unwrap_or_else(|| Term::pub_const("unit"));
        let rt = right_bp
            .initial_frame
            .get(i)
            .map(|b| b.right.clone())
            .unwrap_or_else(|| Term::pub_const("unit"));
        init_frame.push(BiTerm::diff(lt, rt));
    }

    // Align threads by party id (or index fallback) and zip actions into a bi-thread.
    let mut threads = Vec::new();
    let mut diff_sites = 0usize;
    let thread_count = left_bp.threads.len().max(right_bp.threads.len());
    for i in 0..thread_count {
        let lt = left_bp.threads.get(i);
        let rt = right_bp.threads.get(i);
        let tid = lt
            .map(|t| t.id.clone())
            .or_else(|| rt.map(|t| t.id.clone()))
            .unwrap_or_else(|| format!("Role_{i}"));
        let l_acts = lt.map(|t| t.actions.as_slice()).unwrap_or(&[]);
        let r_acts = rt.map(|t| t.actions.as_slice()).unwrap_or(&[]);
        let max_a = l_acts.len().max(r_acts.len());
        let mut zipped = Vec::with_capacity(max_a);
        for j in 0..max_a {
            match (l_acts.get(j), r_acts.get(j)) {
                (Some(la), Some(ra)) => match zip_bi_actions(la, ra, &mut diff_sites) {
                    Ok(za) => zipped.push(za),
                    Err(reason) => {
                        lowering_incomplete.push(format!("thread `{tid}` step {j}: {reason}"));
                    }
                },
                (Some(_), None) => {
                    diff_sites += 1;
                    lowering_incomplete.push(format!(
                        "thread `{tid}` step {j}: left protocol has extra action absent on right"
                    ));
                }
                (None, Some(_)) => {
                    diff_sites += 1;
                    lowering_incomplete.push(format!(
                        "thread `{tid}` step {j}: right protocol has extra action absent on left"
                    ));
                }
                (None, None) => {}
            }
        }
        threads.push(BiThread::new(tid, zipped));
    }

    let all_msr: Vec<LoweredProtocolModel> = lower_ir_to_msr_models(ir)
        .into_iter()
        .filter(|m| m.protocol_name == left_name || m.protocol_name == right_name)
        .collect();

    Ok(CcsaProtocolModel {
        protocol_name: combined_name.clone(),
        biprocess: BiProcess {
            name: combined_name,
            public_names: public_names.into_iter().collect(),
            initial_frame: init_frame,
            threads,
            enable_pairings: left_bp.enable_pairings || right_bp.enable_pairings,
        },
        msr_models: all_msr,
        diff_sites,
        lowering_incomplete,
    })
}

/// Convenience helper: lower every `.oven` protocol in `ir` and run trace-equivalence.
pub fn verify_oven_trace_equiv(
    ir: &TypedIr,
    budget: &EquivBudget,
) -> Result<Vec<(String, EquivVerdict)>, String> {
    let models = lower_oven_to_biprocess(ir)?;
    Ok(models
        .into_iter()
        .map(|m| {
            let v = if !m.lowering_incomplete.is_empty() {
                EquivVerdict::Inconclusive {
                    reason: format!(
                        "incomplete `.oven` lowering: {}",
                        m.lowering_incomplete.join("; ")
                    ),
                    nodes_explored: 0,
                }
            } else {
                verify_trace_equivalence(&m.biprocess, budget)
            };
            (m.protocol_name, v)
        })
        .collect())
}

/// Convenience helper: lower paired `(left_name, right_name)` `.oven` protocols and run
/// observational / trace equivalence.
pub fn verify_oven_pair_trace_equiv(
    ir: &TypedIr,
    left_name: &str,
    right_name: &str,
    budget: &EquivBudget,
) -> Result<EquivVerdict, String> {
    let model = lower_oven_pair_to_biprocess(ir, left_name, right_name)?;
    if !model.lowering_incomplete.is_empty() {
        return Ok(EquivVerdict::Inconclusive {
            reason: format!(
                "incomplete paired `.oven` lowering: {}",
                model.lowering_incomplete.join("; ")
            ),
            nodes_explored: 0,
        });
    }
    Ok(verify_trace_equivalence(&model.biprocess, budget))
}

#[derive(Clone)]
pub(super) struct UserFnDef {
    pub(super) name: String,
    pub(super) scope: Vec<String>,
    pub(super) params: Vec<String>,
    pub(super) body: Vec<Spanned<Stmt>>,
}

fn qualify_scope_name(scope: &[String], name: &str) -> String {
    if scope.is_empty() {
        name.to_string()
    } else {
        format!("{}.{name}", scope.join("."))
    }
}

fn collect_oven_protocols_and_defs<'a>(
    items: &'a [Spanned<TopDecl>],
    scope: &[String],
    all_fns: &mut BTreeMap<String, UserFnDef>,
    all_consts: &mut BTreeMap<String, Expr>,
    out_protos: &mut Vec<(Vec<String>, &'a Spanned<TopDecl>)>,
) {
    for item in items {
        match &item.node {
            TopDecl::Protocol { .. } => out_protos.push((scope.to_vec(), item)),
            TopDecl::Fn {
                name, params, body, ..
            } => {
                let qname = qualify_scope_name(scope, name);
                all_fns.insert(
                    qname.clone(),
                    UserFnDef {
                        name: qname,
                        scope: scope.to_vec(),
                        params: params.iter().map(|p| p.name.clone()).collect(),
                        body: body.clone(),
                    },
                );
            }
            TopDecl::Const { name, value, .. } => {
                let qname = qualify_scope_name(scope, name);
                all_consts.insert(qname, value.node.clone());
            }
            TopDecl::Module { name, body, .. } => {
                let mut child_scope = scope.to_vec();
                child_scope.push(name.clone());
                collect_oven_protocols_and_defs(body, &child_scope, all_fns, all_consts, out_protos);
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_oven_protocols_and_defs(body, scope, all_fns, all_consts, out_protos);
            }
            _ => {}
        }
    }
}

#[derive(Default)]
pub(super) struct OvenLowerCtx {
    pub(super) scope: Vec<String>,
    pub(super) user_fns: BTreeMap<String, UserFnDef>,
    pub(super) const_defs: BTreeMap<String, Expr>,
    pub(super) schemes: BTreeMap<String, SchemeKind>,
    pub(super) const_stack: Vec<String>,
    pub(super) inline_stack: Vec<String>,
    pub(super) inline_expansions_used: usize,
    pub(super) loop_bindings: BTreeMap<String, BiTerm>,
    pub(super) parties_order: Vec<String>,
    pub(super) party_actions: BTreeMap<String, Vec<BiAction>>,
    pub(super) party_bound: BTreeMap<String, BTreeSet<String>>,
    pub(super) pending_in: BTreeMap<String, Vec<(String, Vec<String>)>>,
    pub(super) public_names: BTreeSet<String>,
    pub(super) enable_pairings: bool,
    pub(super) diff_sites: usize,
    pub(super) lowering_incomplete: Vec<String>,
}

pub(super) const MAX_FOR_UNROLL: usize = 32;
pub(super) const MAX_USER_FN_EXPANSIONS: usize = 256;
pub(super) const MAX_BOOL_SPLIT_DEPTH: usize = 8;

impl OvenLowerCtx {
    pub(super) fn ensure_party(&mut self, party: &str) {
        if !self.party_actions.contains_key(party) {
            self.parties_order.push(party.to_string());
            self.party_actions.insert(party.to_string(), Vec::new());
            self.party_bound.insert(party.to_string(), BTreeSet::new());
            self.public_names.insert(format!("ident:{party}"));
        }
    }

    pub(super) fn lookup_scoped_fn(&self, name: &str) -> Option<UserFnDef> {
        for depth in (0..=self.scope.len()).rev() {
            let key = qualify_scope_name(&self.scope[..depth], name);
            if let Some(def) = self.user_fns.get(&key) {
                return Some(def.clone());
            }
        }
        None
    }

    pub(super) fn lookup_scoped_const(&self, name: &str) -> Option<(String, Expr)> {
        for depth in (0..=self.scope.len()).rev() {
            let key = qualify_scope_name(&self.scope[..depth], name);
            if let Some(expr) = self.const_defs.get(&key) {
                return Some((key, expr.clone()));
            }
        }
        None
    }
}

fn collect_scheme_kinds(ir: &TypedIr) -> BTreeMap<String, SchemeKind> {
    let mut name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for s in &ir.schemes {
        *name_counts.entry(s.name.as_str()).or_insert(0) += 1;
    }
    let mut out = BTreeMap::new();
    for s in &ir.schemes {
        if let Some(kind) = s.effective_kind {
            out.insert(s.qualified_name.clone(), kind);
            if name_counts.get(s.name.as_str()).copied() == Some(1) {
                out.insert(s.name.clone(), kind);
            }
        }
    }
    out
}

fn lower_single_oven_protocol_to_biprocess(
    name: &str,
    body: &[Spanned<ProtoStmt>],
    scope: &[String],
    all_fns: &BTreeMap<String, UserFnDef>,
    all_consts: &BTreeMap<String, Expr>,
    all_schemes: &BTreeMap<String, SchemeKind>,
) -> (BiProcess, usize, Vec<String>) {
    let mut ctx = OvenLowerCtx {
        scope: scope.to_vec(),
        user_fns: all_fns.clone(),
        const_defs: all_consts.clone(),
        schemes: all_schemes.clone(),
        ..OvenLowerCtx::default()
    };
    lower_oven_proto_stmts(body, &mut ctx);

    let threads = ctx
        .parties_order
        .into_iter()
        .map(|p| {
            let acts = ctx.party_actions.remove(&p).unwrap_or_default();
            BiThread::new(p, acts)
        })
        .collect();

    let bp = BiProcess {
        name: name.to_string(),
        public_names: ctx.public_names.into_iter().collect(),
        initial_frame: Vec::new(),
        threads,
        enable_pairings: ctx.enable_pairings,
    };
    (bp, ctx.diff_sites, ctx.lowering_incomplete)
}
