use std::collections::BTreeMap;

use proofoven_ir::schemes::SchemeKind;
use proofoven_ir::TypedIr;
use proofoven_syntax::TopDecl;
use serde::{Deserialize, Serialize};

use super::horn::HornClause;
use super::lower_proto::{collect_protocol_decls, lower_single_protocol};
use super::msr_engine::verify_msr_protocol;
use super::msr_types::{MsrBudget, MsrInitialState, MsrRule, MsrVerdict, TraceProperty};

/// Lowered symbolic MSR + Horn model extracted automatically from a `.oven` `protocol`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoweredProtocolModel {
    pub protocol_name: String,
    pub parties: Vec<String>,
    pub threat_model: Option<String>,
    pub has_on_heal: bool,
    pub has_verify: bool,
    pub initial_state: MsrInitialState,
    pub rules: Vec<MsrRule>,
    pub properties: Vec<TraceProperty>,
    pub horn_clauses: Vec<HornClause>,
    #[serde(default)]
    pub lowering_incomplete: bool,
    #[serde(default)]
    pub lowering_incomplete_reasons: Vec<String>,
}

fn default_msr_engine_id() -> String {
    "native-symbolic-msr".to_string()
}

fn default_msr_trust_level() -> String {
    "EXPERIMENTAL".to_string()
}

/// Symbolic verification report for a single `.oven` protocol declaration.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymbolicProtocolReport {
    pub protocol_name: String,
    pub rule_count: usize,
    pub property_results: Vec<(String, MsrVerdict)>,
    pub overall_verdict: MsrVerdict,
    #[serde(default = "default_msr_engine_id")]
    pub engine_id: String,
    #[serde(default = "default_msr_trust_level")]
    pub trust_level: String,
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

/// Lower every `protocol` declaration in a `TypedIr` into an executable MSR + Horn model.
pub fn lower_ir_to_msr_models(ir: &TypedIr) -> Vec<LoweredProtocolModel> {
    let proto_irs: BTreeMap<String, proofoven_ir::ProtocolIr> = ir
        .protocols()
        .into_iter()
        .map(|p| (p.name.clone(), p))
        .collect();
    let schemes = collect_scheme_kinds(ir);

    let mut decls = Vec::new();
    collect_protocol_decls(&ir.ast.items, &mut decls);

    let mut models = Vec::new();
    for decl in decls {
        if let TopDecl::Protocol {
            name,
            threat,
            body,
            ..
        } = &decl.node
        {
            let pir = proto_irs.get(name);
            models.push(lower_single_protocol(
                name,
                threat.as_deref(),
                body,
                pir,
                &schemes,
            ));
        }
    }
    models
}

/// Automatically lower and symbolically verify every `protocol` in a `TypedIr`.
pub fn analyze_ir_symbolic(ir: &TypedIr, budget: &MsrBudget) -> Vec<SymbolicProtocolReport> {
    let models = lower_ir_to_msr_models(ir);
    models
        .into_iter()
        .map(|model| {
            if model.lowering_incomplete {
                let reason = if model.lowering_incomplete_reasons.is_empty() {
                    "symbolic MSR lowering was incomplete".to_string()
                } else {
                    format!(
                        "lowering incomplete: {}",
                        model.lowering_incomplete_reasons.join("; ")
                    )
                };
                let verdict = MsrVerdict::BudgetExhausted {
                    states_explored: 0,
                    reason,
                };
                let property_results = if model.properties.is_empty() {
                    vec![("ModelCompleteness".to_string(), verdict.clone())]
                } else {
                    model
                        .properties
                        .iter()
                        .map(|p| (p.label(), verdict.clone()))
                        .collect()
                };
                return SymbolicProtocolReport {
                    protocol_name: model.protocol_name,
                    rule_count: model.rules.len(),
                    property_results,
                    overall_verdict: verdict,
                    engine_id: default_msr_engine_id(),
                    trust_level: default_msr_trust_level(),
                };
            }

            // Single-pass combined verification over all properties at once:
            // if Verified, every property holds simultaneously in a single state-space traversal!
            let combined = verify_msr_protocol(
                &model.initial_state,
                &model.rules,
                &model.properties,
                budget,
            );
            let property_results = match &combined {
                MsrVerdict::Verified { .. } => model
                    .properties
                    .iter()
                    .map(|p| (p.label(), combined.clone()))
                    .collect(),
                _ if model.properties.len() <= 1 => model
                    .properties
                    .iter()
                    .map(|p| (p.label(), combined.clone()))
                    .collect(),
                MsrVerdict::AttackFound {
                    property_violated, ..
                } => model
                    .properties
                    .iter()
                    .map(|p| {
                        let lbl = p.label();
                        if &lbl == property_violated {
                            (lbl, combined.clone())
                        } else {
                            let v = verify_msr_protocol(
                                &model.initial_state,
                                &model.rules,
                                std::slice::from_ref(p),
                                budget,
                            );
                            (lbl, v)
                        }
                    })
                    .collect(),
                MsrVerdict::BudgetExhausted { .. } => model
                    .properties
                    .iter()
                    .map(|p| (p.label(), combined.clone()))
                    .collect(),
            };

            SymbolicProtocolReport {
                protocol_name: model.protocol_name,
                rule_count: model.rules.len(),
                property_results,
                overall_verdict: combined,
                engine_id: default_msr_engine_id(),
                trust_level: default_msr_trust_level(),
            }
        })
        .collect()
}
