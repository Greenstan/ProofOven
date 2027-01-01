use proofoven_ir::TypedIr;
use proofoven_syntax::*;
use std::collections::BTreeSet;

use super::decl_tokens::collect_top_decl_tokens;
use super::declarative::{DeclarativeRule, OvenDeclarativeStrategy};
use super::registry::{AttackStrategy, PluginFinding};
use crate::zk_detectors::collect_top_decls;

impl AttackStrategy for OvenDeclarativeStrategy {
    fn id(&self) -> &str {
        &self.id
    }

    fn pillar(&self) -> &str {
        &self.pillar
    }

    fn description(&self) -> &str {
        &self.description
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        if !self.enabled {
            return Vec::new();
        }
        let mut findings = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };
        let decls = collect_top_decls(items);

        for rule in &self.rules {
            match rule {
                DeclarativeRule::RequireVerify => {
                    for proto in &ir.proto_items {
                        if !proto.has_verify {
                            findings.push(PluginFinding {
                                strategy_id: self.id.clone(),
                                pillar: self.pillar.clone(),
                                code: self.code.clone(),
                                severity: self.severity.clone(),
                                target: proto.name.clone(),
                                message: self.custom_message.clone().unwrap_or_else(|| {
                                    format!(
                                        "Plugin `{}`: protocol `{}` is missing a `verify` check.",
                                        self.id, proto.name
                                    )
                                }),
                                witness: Some(format!("proto `{}` has_verify=false", proto.name)),
                                repair_hint: self.repair_hint.clone().or_else(|| {
                                    Some("Add a dominating `verify ... else abort(...)` check.".to_string())
                                }),
                                reexecuted_verified: false,
                            });
                        }
                    }
                }
                DeclarativeRule::RequireReplayGuard => {
                    for proto in &ir.proto_items {
                        if !proto.has_replay_guard {
                            findings.push(PluginFinding {
                                strategy_id: self.id.clone(),
                                pillar: self.pillar.clone(),
                                code: self.code.clone(),
                                severity: self.severity.clone(),
                                target: proto.name.clone(),
                                message: self.custom_message.clone().unwrap_or_else(|| {
                                    format!(
                                        "Plugin `{}`: protocol `{}` is missing a replay guard.",
                                        self.id, proto.name
                                    )
                                }),
                                witness: Some(format!(
                                    "proto `{}` has_replay_guard=false",
                                    proto.name
                                )),
                                repair_hint: self.repair_hint.clone().or_else(|| {
                                    Some("Track monotonic round/session state and verify freshness.".to_string())
                                }),
                                reexecuted_verified: false,
                            });
                        }
                    }
                }
                DeclarativeRule::MinSecParam { min: min_bits, strict } => {
                    for decl in &decls {
                        if let TopDecl::SecParam {
                            name,
                            default: Some(def),
                        } = &decl.node
                        {
                            if let Expr::Int(val) = def.node {
                                let violated = if *strict {
                                    val <= *min_bits
                                } else {
                                    val < *min_bits
                                };
                                if violated {
                                    let cmp_op = if *strict { "<=" } else { "<" };
                                    let req_desc = if *strict {
                                        format!("strictly above {min_bits} bits")
                                    } else {
                                        format!("at least {min_bits} bits")
                                    };
                                    findings.push(PluginFinding {
                                        strategy_id: self.id.clone(),
                                        pillar: self.pillar.clone(),
                                        code: self.code.clone(),
                                        severity: self.severity.clone(),
                                        target: name.clone(),
                                        message: self.custom_message.clone().unwrap_or_else(|| {
                                            format!(
                                                "Plugin `{}`: secparam `{name}` = {val} must be {req_desc}.",
                                                self.id
                                            )
                                        }),
                                        witness: Some(format!(
                                            "secparam {name} = {val} {cmp_op} {min_bits}"
                                        )),
                                        repair_hint: self.repair_hint.clone().or_else(|| {
                                            let target_bits = if *strict {
                                                min_bits.saturating_add(1)
                                            } else {
                                                *min_bits
                                            };
                                            Some(format!(
                                                "Increase `{name}` to at least {target_bits} bits."
                                            ))
                                        }),
                                        reexecuted_verified: false,
                                    });
                                }
                            }
                        }
                    }
                }
                DeclarativeRule::ForbidAdmit => {
                    for thm in &ir.theorem_items {
                        if thm.admit_count > 0 {
                            findings.push(PluginFinding {
                                strategy_id: self.id.clone(),
                                pillar: self.pillar.clone(),
                                code: self.code.clone(),
                                severity: self.severity.clone(),
                                target: thm.name.clone(),
                                message: self.custom_message.clone().unwrap_or_else(|| {
                                    format!(
                                        "Plugin `{}`: theorem `{}` contains {} unadmitted/admit placeholder(s).",
                                        self.id, thm.name, thm.admit_count
                                    )
                                }),
                                witness: Some(format!("admit_count={}", thm.admit_count)),
                                repair_hint: self.repair_hint.clone().or_else(|| {
                                    Some("Replace `admit` with a completed proof hop or reduction.".to_string())
                                }),
                                reexecuted_verified: false,
                            });
                        }
                    }
                }
                DeclarativeRule::ForbidPatterns(patterns) => {
                    let mut matched_targets: BTreeSet<(String, String)> = BTreeSet::new();
                    for decl in &decls {
                        // Never match inside Detector / AttackModel plugin definitions themselves!
                        if matches!(
                            decl.node,
                            TopDecl::Detector { .. } | TopDecl::AttackModel { .. }
                        ) {
                            continue;
                        }
                        if let Some((target_name, serialized)) = decl_name_and_text(&decl.node) {
                            let lower_text = serialized.to_ascii_lowercase();
                            for pat in patterns {
                                if !pat.is_empty()
                                    && lower_text.contains(&pat.to_ascii_lowercase())
                                    && matched_targets.insert((target_name.clone(), pat.clone()))
                                {
                                    findings.push(PluginFinding {
                                        strategy_id: self.id.clone(),
                                        pillar: self.pillar.clone(),
                                        code: self.code.clone(),
                                        severity: self.severity.clone(),
                                        target: target_name.clone(),
                                        message: self.custom_message.clone().unwrap_or_else(|| {
                                            format!(
                                                "Plugin `{}`: disallowed primitive/mode/pattern `{pat}` detected in `{target_name}`.",
                                                self.id
                                            )
                                        }),
                                        witness: Some(format!("matched pattern `{pat}` in `{target_name}`")),
                                        repair_hint: self.repair_hint.clone().or_else(|| {
                                            Some(format!("Replace `{pat}` with an approved IND-CPA/AEAD or collision-resistant primitive."))
                                        }),
                                        reexecuted_verified: false,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }

        if let Some(ref tf) = self.target_filter {
            findings.retain(|f| f.target.eq_ignore_ascii_case(tf));
        }

        findings
    }
}

fn decl_name_and_text(decl: &TopDecl) -> Option<(String, String)> {
    let name = match decl {
        TopDecl::Protocol { name, .. }
        | TopDecl::Fn { name, .. }
        | TopDecl::Scheme { name, .. }
        | TopDecl::SchemeAlias { name, .. }
        | TopDecl::ZkTx { name, .. }
        | TopDecl::Stub { name, .. }
        | TopDecl::SBox { name, .. }
        | TopDecl::Functionality { name, .. }
        | TopDecl::Game { name, .. }
        | TopDecl::Reduction { name, .. }
        | TopDecl::Simulator { name, .. }
        | TopDecl::Oracle { name, .. }
        | TopDecl::Assumption { name, .. }
        | TopDecl::Scenario { name, .. }
        | TopDecl::Test { name, .. }
        | TopDecl::Property { name, .. }
        | TopDecl::Theorem { name, .. }
        | TopDecl::Lemma { name, .. }
        | TopDecl::Const { name, .. } => name.clone(),
        TopDecl::Bench { name, .. } => name.clone().unwrap_or_else(|| "<bench>".to_string()),
        TopDecl::Impl { path, .. } => {
            if path.is_empty() {
                "<impl>".to_string()
            } else {
                path.join(".")
            }
        }
        TopDecl::Refine { target, .. } => target.clone(),
        _ => return None,
    };
    let mut tokens = Vec::new();
    collect_top_decl_tokens(decl, &mut tokens);
    Some((name, tokens.join(" ")))
}

