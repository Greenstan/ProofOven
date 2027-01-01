use proofoven_ir::TypedIr;
use proofoven_syntax::*;

use super::registry::{AttackStrategy, PluginFinding};
use crate::AttackOptions;
use crate::proto_falsify;
use crate::symmetric_trails::{analyze_sbox, certify_aes_4round_active_sboxes};
use crate::zk_detectors::{
    ConcurrentRosDetector, UnderConstrainedCircuitDetector, collect_top_decls,
};

// ---------------------------------------------------------------------------
// Built-in AttackStrategy implementations
// ---------------------------------------------------------------------------

pub(super) struct UnderConstrainedZkStrategy;

impl AttackStrategy for UnderConstrainedZkStrategy {
    fn id(&self) -> &str {
        "under_constrained_zk"
    }

    fn pillar(&self) -> &str {
        "zk"
    }

    fn description(&self) -> &str {
        "Picus-style under-constrained ZK circuit detector (unconstrained witnesses, DOF, range checks, unbound public inputs)"
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        UnderConstrainedCircuitDetector::new()
            .analyze(source, ir)
            .into_iter()
            .map(|f| {
                let verified = f.severity.eq_ignore_ascii_case("error")
                    && f.counterexample.is_some();
                PluginFinding {
                    strategy_id: self.id().to_string(),
                    pillar: self.pillar().to_string(),
                    code: f.code,
                    severity: f.severity,
                    target: f.target,
                    message: f.message,
                    witness: f.counterexample,
                    repair_hint: Some(f.repair_hint),
                    reexecuted_verified: verified,
                }
            })
            .collect()
    }
}

pub(super) struct ConcurrentRosStrategy;

impl AttackStrategy for ConcurrentRosStrategy {
    fn id(&self) -> &str {
        "concurrent_ros"
    }

    fn pillar(&self) -> &str {
        "protocol"
    }

    fn description(&self) -> &str {
        "Concurrent ROS attack detector for interactive 3-move linear Schnorr-like protocols"
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        ConcurrentRosDetector::new()
            .analyze(source, ir)
            .into_iter()
            .map(|f| PluginFinding {
                strategy_id: self.id().to_string(),
                pillar: self.pillar().to_string(),
                code: f.code,
                severity: f.severity,
                target: f.target,
                message: f.message,
                witness: Some(f.concurrency_evidence),
                repair_hint: Some(f.repair_hint),
                reexecuted_verified: false,
            })
            .collect()
    }
}

pub(super) struct WideTrailAesStrategy;

impl AttackStrategy for WideTrailAesStrategy {
    fn id(&self) -> &str {
        "wide_trail_aes"
    }

    fn pillar(&self) -> &str {
        "symmetric"
    }

    fn description(&self) -> &str {
        "Wide Trail Strategy S-box DDT/LAT/BCT analyzer and AES 4-round active S-box lower-bound certifier"
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        let mut findings = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };

        for decl in collect_top_decls(items) {
            if let TopDecl::SBox {
                name,
                table: Some(entries),
                ..
            } = &decl.node
            {
                let mut table = Vec::with_capacity(entries.len());
                let mut valid = true;
                for e in entries {
                    if let Expr::Int(v) = e.node {
                        if (0..=255).contains(&v) {
                            table.push(v as u8);
                        } else {
                            valid = false;
                            break;
                        }
                    } else {
                        valid = false;
                        break;
                    }
                }
                if valid && table.len().is_power_of_two() && table.len() >= 4 {
                    let rep = analyze_sbox(name, &table);
                    if !rep.is_bijective || rep.max_ddt > 8 || (rep.bits >= 4 && rep.algebraic_degree_est < 2) {
                        let cert = certify_aes_4round_active_sboxes();
                        findings.push(PluginFinding {
                            strategy_id: self.id().to_string(),
                            pillar: self.pillar().to_string(),
                            code: "W_SYM_WEAK_SBOX".to_string(),
                            severity: "warning".to_string(),
                            target: name.clone(),
                            message: format!(
                                "S-box `{name}` ({}-bit) has weak cryptographic properties: \
                                 bijective={}, max_ddt={}, max_lat={}, deg={}.",
                                rep.bits,
                                rep.is_bijective,
                                rep.max_ddt,
                                rep.max_lat,
                                rep.algebraic_degree_est
                            ),
                            witness: Some(format!(
                                "Reference AES Wide-Trail benchmark: {} active S-boxes over {} rounds (branch_number={})",
                                cert.min_active_sboxes, cert.rounds, cert.branch_number
                            )),
                            repair_hint: Some(
                                "Use a bijective S-box with low differential uniformity (e.g., AES max_ddt=4, PRESENT/SKINNY max_ddt=4) and algebraic degree >= 2."
                                    .to_string(),
                            ),
                            reexecuted_verified: false,
                        });
                    }
                }
            }
        }

        findings
    }
}

pub(super) struct ProtocolFalsifierStrategy;

impl AttackStrategy for ProtocolFalsifierStrategy {
    fn id(&self) -> &str {
        "protocol_falsifier"
    }

    fn pillar(&self) -> &str {
        "protocol"
    }

    fn description(&self) -> &str {
        "L1 protocol & ZKP falsifier (replay, missing zkpVfy, Frozen Heart Fiat-Shamir, nonce reuse)"
    }

    fn run(&self, source: &SourceFile, ir: &TypedIr) -> Vec<PluginFinding> {
        self.run_with_attack_options(source, ir, None)
    }

    fn run_with_attack_options(
        &self,
        _source: &SourceFile,
        ir: &TypedIr,
        attack_opts: Option<AttackOptions>,
    ) -> Vec<PluginFinding> {
        let res = proto_falsify::falsify_protocols_with_options(
            ir,
            attack_opts.unwrap_or_default(),
        );
        res.witnesses
            .into_iter()
            .filter(|w| {
                w.reexecuted_verified
                    || w.attack_id.starts_with("PROTO-")
                    || w.attack_id == "NONCE-REUSE"
            })
            .map(|w| {
                let severity = if w.reexecuted_verified {
                    "error"
                } else {
                    "warning"
                };
                let code = if w.reexecuted_verified {
                    w.diagnostic.code.clone()
                } else {
                    "W_HEURISTIC_FINDING".to_string()
                };
                PluginFinding {
                    strategy_id: self.id().to_string(),
                    pillar: self.pillar().to_string(),
                    code,
                    severity: severity.to_string(),
                    target: w.target_name,
                    message: format!("[{}] {}", w.attack_id, w.summary),
                    witness: if w.trace_steps.is_empty() {
                        w.recovered_secret
                    } else {
                        Some(w.trace_steps.join(" | "))
                    },
                    repair_hint: if w.repair_recipe.is_empty() {
                        None
                    } else {
                        Some(w.repair_recipe.join("; "))
                    },
                    reexecuted_verified: w.reexecuted_verified,
                }
            })
            .collect()
    }
}

