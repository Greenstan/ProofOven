//! Structured cryptographic game-hop evidence (`HopEvidence`) and hop validation
//! mirroring `ProofOven.Kernel.{HopProof,HCoeff,Indiff,Agm,Lrat}` 1-to-1.

use crate::cert::{CheckLimits, RejectReason, ALLOWED_LEAN_AXIOMS};
use crate::crypto_expr::{
    replay_crypto_expr_steps, CryptoExpr, CryptoExprStep, ReplayError,
};
use crate::lrat::{check_lrat_with_limits, CnfFormula, LratStep};
use crate::rat::{NonNegRat, RatBound, RatError};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Legacy raw-string rewrite step (unconditionally forbidden at L3!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CryptoStep {
    pub rule_id: String,
    pub direction: String,
    pub before_exp: String,
    pub after_exp: String,
}

/// Machine-checkable classification of statistical / information-theoretic methods.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "name", rename_all = "snake_case", deny_unknown_fields)]
pub enum StatMethod {
    TotalVariation,
    LeftoverHashLemma,
    SchwartzZippel,
    BirthdayBound,
    LagrangeInterp,
    Smearing,
    Custom(String),
}

impl StatMethod {
    pub fn is_valid(&self) -> bool {
        match self {
            StatMethod::Custom(name) => !name.trim().is_empty(),
            _ => true,
        }
    }
}

/// Variant of the QROM One-Way-to-Hiding (O2H) lemma.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum O2hVariant {
    StandardO2h,
    SemiClassicalO2h,
    DoubleSidedO2h,
    MeasureAndReprogram,
}

/// Identical-until-bad event hop evidence (`Pr[bad] <= pr_bad_bound <= hop.loss`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BadEventEvidence {
    pub bad_flag: String,
    pub identical_outside: bool,
    pub pr_bad_bound: RatBound,
}

/// Statistical / information-theoretic distance hop evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StatisticalEvidence {
    pub method: StatMethod,
    pub detail: String,
    pub distance_max: RatBound,
}

/// Zero-TCB endpoint game-equivalence trace for a verified reduction hop:
/// verifies `lhs == rhs` via `replay_crypto_expr_steps`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReductionEndpointTrace {
    pub lhs: CryptoExpr,
    pub rhs: CryptoExpr,
    pub steps: Vec<CryptoExprStep>,
}

impl ReductionEndpointTrace {
    /// Check whether this endpoint trace replays cleanly under `limits`.
    pub fn is_valid_with_limits(&self, limits: &CheckLimits) -> bool {
        self.steps.len() <= limits.max_hops
            && replay_crypto_expr_steps(
                &self.lhs,
                &self.rhs,
                &self.steps,
                limits.max_expr_depth,
                limits.max_expr_nodes,
            )
            .is_ok()
    }

    /// Check whether this endpoint trace replays cleanly under `CheckLimits::default()`.
    pub fn is_valid(&self) -> bool {
        self.is_valid_with_limits(&CheckLimits::default())
    }
}

/// Reduction to a declared computational hardness assumption.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReductionEvidence {
    pub assumption_name: String,
    pub adversary_name: String,
    pub advantage_factor: NonNegRat,
    pub reduction_loss_term: RatBound,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub real_endpoint_trace: Option<ReductionEndpointTrace>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ideal_endpoint_trace: Option<ReductionEndpointTrace>,
}

impl ReductionEvidence {
    /// Returns `true` iff BOTH `real_endpoint_trace` and `ideal_endpoint_trace` are present
    /// and replay cleanly under `CheckLimits::default()`.
    pub fn is_verified_reduction(&self) -> bool {
        self.is_verified_reduction_with_limits(&CheckLimits::default())
    }

    /// Returns `true` iff BOTH `real_endpoint_trace` and `ideal_endpoint_trace` are present
    /// and replay cleanly under `limits`.
    pub fn is_verified_reduction_with_limits(&self, limits: &CheckLimits) -> bool {
        match (&self.real_endpoint_trace, &self.ideal_endpoint_trace) {
            (Some(real_tr), Some(ideal_tr)) => {
                real_tr.is_valid_with_limits(limits) && ideal_tr.is_valid_with_limits(limits)
            }
            _ => false,
        }
    }
}

/// QROM One-Way-to-Hiding (O2H) hop evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QromO2hEvidence {
    pub variant: O2hVariant,
    pub query_count: u64,
    pub detail: String,
    pub extract_bound: RatBound,
}

/// Patarin H-Coefficient / Chi-Squared transcript ratio hop evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HCoeffEvidence {
    pub bad_flag: String,
    pub bad_prob_bound: RatBound,
    pub ratio_deficit_bound: RatBound,
}

/// Maurer-Renner-Holenstein (MRH04) indifferentiability hop evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndiffEvidence {
    pub construction: String,
    pub ideal_primitive: String,
    pub simulator: String,
    pub sim_isolated: bool,
    pub dist_bound: RatBound,
}

/// Algebraic Group Model (AGM) + Schwartz-Zippel hop evidence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AgmEvidence {
    pub group_name: String,
    pub assumption_name: String,
    pub poly_degree: u64,
    pub field_bits: u64,
    pub extract_bound: RatBound,
    #[serde(default)]
    pub quantum_threat: bool,
}

/// External Lean 4 witness with explicit `#print axioms` audit list.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanWitnessEvidence {
    pub theorem_name: String,
    #[serde(default)]
    pub axioms: Vec<String>,
}

/// Typed justification evidence for an individual game hop.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum HopEvidence {
    /// Zero-TCB deep-embedded `CryptoExpr` AST rewrite trace verified against the 153-rule table.
    /// When `reversed == true`, `steps` are replayed from `rhs` to `lhs` (proving `lhs === rhs` by symmetry).
    CryptoExprEquiv {
        lhs: CryptoExpr,
        rhs: CryptoExpr,
        steps: Vec<CryptoExprStep>,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        reversed: bool,
    },
    /// Legacy string-level rewrite trace — UNCONDITIONALLY REJECTED at L3.
    LegacyRewriteEquiv {
        lhs: String,
        rhs: String,
        steps: Vec<CryptoStep>,
    },
    /// Identical-until-bad event hop.
    BadEvent(BadEventEvidence),
    /// Statistical / information-theoretic distance hop.
    Statistical(StatisticalEvidence),
    /// Computational assumption reduction hop.
    Reduction(ReductionEvidence),
    /// QROM One-Way-to-Hiding (O2H) hop.
    QromO2h(QromO2hEvidence),
    /// Patarin H-Coefficient hop.
    HCoeff(HCoeffEvidence),
    /// Maurer-Renner-Holenstein indifferentiability hop.
    Indiff(IndiffEvidence),
    /// Algebraic Group Model (AGM) hop.
    Agm(AgmEvidence),
    /// External Lean 4 theorem witness with audited axiom cone.
    LeanWitness(LeanWitnessEvidence),
    /// Cryptanalytic LRAT UNSAT hop verified by `crate::lrat`.
    LratUnsat {
        cnf: CnfFormula,
        steps: Vec<LratStep>,
    },
    /// Hybrid argument lifting inner evidence over `count_expr` hybrids.
    HybridLift {
        count_expr: String,
        inner: Box<HopEvidence>,
    },
    /// Multi-case branch split (every branch must pass strict L3 checks).
    CaseSplit {
        branches: Vec<HopEvidence>,
    },
    /// Unproved gap — UNCONDITIONALLY REJECTED at L3.
    Admit {
        reason: String,
    },
}

/// A single game hop in a ProofOven security reduction chain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HopProof {
    pub from_game: String,
    pub to_game: String,
    pub loss: RatBound,
    pub evidence: HopEvidence,
}

fn is_unchopped_merkle_damgard(construction: &str) -> bool {
    let norm: String = construction
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    let is_md = norm == "md" || norm.contains("merkledamgard");
    let has_mitigation = norm.contains("chop")
        || norm.contains("prefixfree")
        || norm.contains("hmac")
        || norm.contains("nmac")
        || norm.contains("widepipe");
    is_md && !has_mitigation
}

fn norm_disjunct_base(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return String::new();
    }
    let lowered = trimmed.to_ascii_lowercase();
    let no_prefix = lowered.strip_prefix("std.assump.").unwrap_or(&lowered);
    let base = no_prefix
        .split_once('(')
        .map(|(b, _)| b.trim())
        .unwrap_or(no_prefix);
    base.chars().filter(|c| c.is_ascii_alphanumeric()).collect()
}

fn is_pq_safe_family_key(key: &str) -> bool {
    matches!(
        key,
        "mlwe"
            | "rlwe"
            | "lwe"
            | "msis"
            | "sis"
            | "ringsis"
            | "mlkem"
            | "mlkem512"
            | "mlkem768"
            | "mlkem1024"
            | "kyber"
            | "kyber512"
            | "kyber768"
            | "kyber1024"
            | "mldsa"
            | "mldsa44"
            | "mldsa65"
            | "mldsa87"
            | "dilithium"
            | "dilithium2"
            | "dilithium3"
            | "dilithium5"
            | "slhdsa"
            | "slhdsa128"
            | "slhdsa192"
            | "slhdsa256"
            | "sphincs"
            | "ntru"
            | "ntcf"
            | "latticetlp"
            | "pqtlp"
            | "lweltp"
            | "mlweltp"
            | "fndsa"
            | "falcon"
    )
}

fn split_top_level_pipe(s: &str) -> Option<Vec<&str>> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
            }
            '|' if depth == 0 => {
                parts.push(&s[start..idx]);
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    parts.push(&s[start..]);
    Some(parts)
}

fn is_pq_hybrid_disjunction(s: &str) -> bool {
    let Some(parts) = split_top_level_pipe(s) else {
        return false;
    };
    if parts.len() < 2 {
        return false;
    }
    let bases: Vec<String> = parts.into_iter().map(norm_disjunct_base).collect();
    if bases.iter().any(|b| b.is_empty()) {
        return false;
    }
    bases.iter().any(|b| is_pq_safe_family_key(b))
}

fn decl_guards_assumption_as_pq_hybrid(decl: &str, target: &str) -> bool {
    let t = norm_disjunct_base(target);
    let Some(parts) = split_top_level_pipe(decl) else {
        return false;
    };
    if parts.len() < 2 {
        return false;
    }
    let bases: Vec<String> = parts.into_iter().map(norm_disjunct_base).collect();
    if bases.iter().any(|b| b.is_empty()) {
        return false;
    }
    bases.iter().any(|b| b == &t) && bases.iter().any(|b| b != &t && is_pq_safe_family_key(b))
}

fn is_pq_hybrid_assumption(assumption: &str, declared: &BTreeSet<&str>) -> bool {
    is_pq_hybrid_disjunction(assumption)
        || declared
            .iter()
            .any(|a| decl_guards_assumption_as_pq_hybrid(a, assumption))
}

fn map_rat_limit_err(err: RatError) -> RejectReason {
    match err {
        RatError::ZeroDenominator => RejectReason::InvalidRational {
            detail: err.to_string(),
        },
        RatError::BitWidthExceeded {
            actual_bits,
            max_bits,
        } => RejectReason::ResourceLimitExceeded {
            resource: "max_rat_bits".to_string(),
            actual: actual_bits,
            limit: max_bits,
        },
    }
}

fn validate_reduction_endpoint_trace(
    hop_index: usize,
    endpoint: &str,
    trace: &ReductionEndpointTrace,
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    if trace.steps.len() > limits.max_hops {
        return Err(RejectReason::ResourceLimitExceeded {
            resource: "max_hops".to_string(),
            actual: trace.steps.len() as u64,
            limit: limits.max_hops as u64,
        });
    }
    replay_crypto_expr_steps(
        &trace.lhs,
        &trace.rhs,
        &trace.steps,
        limits.max_expr_depth,
        limits.max_expr_nodes,
    )
    .map_err(|err| match err {
        ReplayError::LimitExceeded(lim) => match lim {
            crate::crypto_expr::ExprLimitError::DepthExceeded { depth, max_depth } => {
                RejectReason::ResourceLimitExceeded {
                    resource: "max_expr_depth".to_string(),
                    actual: depth as u64,
                    limit: max_depth as u64,
                }
            }
            crate::crypto_expr::ExprLimitError::NodesExceeded { nodes, max_nodes } => {
                RejectReason::ResourceLimitExceeded {
                    resource: "max_expr_nodes".to_string(),
                    actual: nodes as u64,
                    limit: max_nodes as u64,
                }
            }
        },
        ReplayError::UnknownRule {
            step_index,
            rule_id,
        } => RejectReason::InvalidReductionEndpointTrace {
            hop_index,
            endpoint: endpoint.to_string(),
            detail: format!("step {step_index}: unknown rewrite rule `{rule_id}`"),
        },
        ReplayError::RuleApplicationFailed {
            step_index,
            rule_id,
        } => RejectReason::InvalidReductionEndpointTrace {
            hop_index,
            endpoint: endpoint.to_string(),
            detail: format!(
                "step {step_index}: rule `{rule_id}` failed to apply (wrong path, pattern mismatch, or variable capture)"
            ),
        },
        ReplayError::FinalExprMismatch => RejectReason::InvalidReductionEndpointTrace {
            hop_index,
            endpoint: endpoint.to_string(),
            detail: "replayed expression does not match rhs".to_string(),
        },
    })
}

/// Validate a single hop's `HopEvidence` against its declared `hop_loss`,
/// certificate `declared_assumptions`, and `CheckLimits`.
pub(crate) fn validate_hop_evidence(
    hop_index: usize,
    hop_loss: &RatBound,
    evidence: &HopEvidence,
    declared_assumptions: &BTreeSet<&str>,
    limits: &CheckLimits,
    nesting_depth: usize,
) -> Result<(), RejectReason> {
    if nesting_depth > limits.max_expr_depth {
        return Err(RejectReason::ResourceLimitExceeded {
            resource: "max_expr_depth".to_string(),
            actual: nesting_depth as u64,
            limit: limits.max_expr_depth as u64,
        });
    }

    match evidence {
        HopEvidence::CryptoExprEquiv {
            lhs,
            rhs,
            steps,
            reversed,
        } => {
            if steps.len() > limits.max_hops {
                return Err(RejectReason::ResourceLimitExceeded {
                    resource: "max_hops".to_string(),
                    actual: steps.len() as u64,
                    limit: limits.max_hops as u64,
                });
            }
            if !hop_loss.is_zero() {
                return Err(RejectReason::InvalidCryptoExprRewrite {
                    hop_index,
                    step_index: None,
                    detail: "CryptoExprEquiv hop must have zero loss".to_string(),
                });
            }
            let (start, target) = if *reversed { (rhs, lhs) } else { (lhs, rhs) };
            replay_crypto_expr_steps(
                start,
                target,
                steps,
                limits.max_expr_depth,
                limits.max_expr_nodes,
            )
            .map_err(|err| match err {
                ReplayError::LimitExceeded(lim) => match lim {
                    crate::crypto_expr::ExprLimitError::DepthExceeded { depth, max_depth } => {
                        RejectReason::ResourceLimitExceeded {
                            resource: "max_expr_depth".to_string(),
                            actual: depth as u64,
                            limit: max_depth as u64,
                        }
                    }
                    crate::crypto_expr::ExprLimitError::NodesExceeded { nodes, max_nodes } => {
                        RejectReason::ResourceLimitExceeded {
                            resource: "max_expr_nodes".to_string(),
                            actual: nodes as u64,
                            limit: max_nodes as u64,
                        }
                    }
                },
                ReplayError::UnknownRule {
                    step_index: _,
                    rule_id,
                } => RejectReason::UnknownRewriteRule { hop_index, rule_id },
                ReplayError::RuleApplicationFailed {
                    step_index,
                    rule_id,
                } => RejectReason::InvalidCryptoExprRewrite {
                    hop_index,
                    step_index: Some(step_index),
                    detail: format!(
                        "rule `{rule_id}` failed at step {step_index} (wrong path, pattern mismatch, or variable capture)"
                    ),
                },
                ReplayError::FinalExprMismatch => RejectReason::InvalidCryptoExprRewrite {
                    hop_index,
                    step_index: None,
                    detail: if *reversed {
                        "replayed reversed expression does not match lhs".to_string()
                    } else {
                        "replayed expression does not match rhs".to_string()
                    },
                },
            })
        }

        HopEvidence::LegacyRewriteEquiv { .. } => {
            Err(RejectReason::LegacyRewriteForbiddenAtL3 { hop_index })
        }

        HopEvidence::BadEvent(ev) => {
            if ev.bad_flag.trim().is_empty() {
                return Err(RejectReason::EmptyBadFlag { hop_index });
            }
            if !ev.identical_outside {
                return Err(RejectReason::BadEventNotIdenticalOutside { hop_index });
            }
            ev.pr_bad_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_limit_err)?;
            if !hop_loss.dominates(&ev.pr_bad_bound) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "BadEvent pr_bad_bound exceeds hop loss".to_string(),
                });
            }

            Err(RejectReason::InvalidReductionEvidence {
                hop_index,
                detail: "unsupported V1 `bad_event` evidence: identical_outside/pr_bad_bound are self-reported booleans/numbers with no checked game object (fail closed)".to_string(),
            })
        }

        HopEvidence::Statistical(ev) => {
            if !ev.method.is_valid() {
                return Err(RejectReason::InvalidStatisticalEvidence {
                    hop_index,
                    detail: "custom statistical method name must be non-empty".to_string(),
                });
            }
            if ev.detail.trim().is_empty() {
                return Err(RejectReason::InvalidStatisticalEvidence {
                    hop_index,
                    detail: "statistical evidence detail must be non-empty".to_string(),
                });
            }
            ev.distance_max
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_limit_err)?;
            if !hop_loss.dominates(&ev.distance_max) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "Statistical distance_max exceeds hop loss".to_string(),
                });
            }

            Err(RejectReason::InvalidStatisticalEvidence {
                hop_index,
                detail: "unsupported V1 `statistical` evidence: method/detail/distance_max are self-reported text/numbers with no checked game object (fail closed)".to_string(),
            })
        }

        HopEvidence::Reduction(ev) => {
            if ev.assumption_name.trim().is_empty()
                || !declared_assumptions.contains(ev.assumption_name.as_str())
            {
                return Err(RejectReason::UndeclaredAssumption {
                    hop_index,
                    assumption_name: ev.assumption_name.clone(),
                });
            }
            if ev.adversary_name.trim().is_empty() {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: "reduction adversary_name must be non-empty".to_string(),
                });
            }
            ev.advantage_factor
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_limit_err)?;
            if !ev.advantage_factor.is_positive() {
                return Err(RejectReason::ZeroAdvantageFactor { hop_index });
            }
            if ev.advantage_factor < crate::rat::NonNegRat::one() {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: format!(
                        "reduction advantage_factor {} must be >= 1",
                        ev.advantage_factor
                    ),
                });
            }
            ev.reduction_loss_term
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_limit_err)?;
            // G6 (`Opus RT-2-1a/b`, `DeepSeek RT-GW1-4`): 1-to-1 mirror of V2 `reduction_sym_terms_ok`
            // and Lean `ReductionEvidence.symTermsOk`.
            if ev.reduction_loss_term.is_zero() {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: "Reduction reduction_loss_term must be non-zero".to_string(),
                });
            }
            if let Some((zero_key, _)) = ev
                .reduction_loss_term
                .terms
                .iter()
                .find(|(_, coeff)| coeff.is_zero())
            {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: format!(
                        "Reduction symbolic term `{zero_key}` has zero coefficient (forbidden)"
                    ),
                });
            }
            if ev.reduction_loss_term.terms.is_empty() {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: format!(
                        "Reduction reduction_loss_term must carry an explicit symbolic advantage term for `{}`",
                        ev.assumption_name
                    ),
                });
            }
            {
                let adv_paren = format!("Adv({})", ev.assumption_name);
                let adv_under = format!("Adv_{}", ev.assumption_name);
                let matched_coeff = ev
                    .reduction_loss_term
                    .terms
                    .get(ev.assumption_name.as_str())
                    .or_else(|| ev.reduction_loss_term.terms.get(&adv_paren))
                    .or_else(|| ev.reduction_loss_term.terms.get(&adv_under));
                match matched_coeff {
                    Some(coeff) if *coeff >= ev.advantage_factor => {}
                    Some(coeff) => {
                        return Err(RejectReason::InvalidReductionEvidence {
                            hop_index,
                            detail: format!(
                                "Reduction symbolic coefficient {coeff} for `{}` is smaller than advantage_factor {}",
                                ev.assumption_name, ev.advantage_factor
                            ),
                        });
                    }
                    None => {
                        return Err(RejectReason::InvalidReductionEvidence {
                            hop_index,
                            detail: format!(
                                "Reduction symbolic terms do not include assumption `{}`",
                                ev.assumption_name
                            ),
                        });
                    }
                }
            }
            if !hop_loss.dominates(&ev.reduction_loss_term) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "Reduction loss term exceeds hop loss".to_string(),
                });
            }
            match (&ev.real_endpoint_trace, &ev.ideal_endpoint_trace) {
                (None, None) => Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: "opaque V1 reduction without verified endpoint traces is unsupported: provide both real_endpoint_trace and ideal_endpoint_trace (fail closed)".to_string(),
                }),
                (Some(real_tr), Some(ideal_tr)) => {
                    validate_reduction_endpoint_trace(hop_index, "real", real_tr, limits)?;
                    validate_reduction_endpoint_trace(hop_index, "ideal", ideal_tr, limits)?;
                    Ok(())
                }
                (Some(_), None) => Err(RejectReason::InvalidReductionEndpointTrace {
                    hop_index,
                    endpoint: "ideal".to_string(),
                    detail: "half-verified reduction rejected: real_endpoint_trace is present without ideal_endpoint_trace".to_string(),
                }),
                (None, Some(_)) => Err(RejectReason::InvalidReductionEndpointTrace {
                    hop_index,
                    endpoint: "real".to_string(),
                    detail: "half-verified reduction rejected: ideal_endpoint_trace is present without real_endpoint_trace".to_string(),
                }),
            }
        }

        HopEvidence::QromO2h(ev) => {
            if ev.query_count == 0 {
                return Err(RejectReason::InvalidQromO2h {
                    hop_index,
                    detail: "QROM O2H query_count must be > 0".to_string(),
                });
            }
            if ev.detail.trim().is_empty() {
                return Err(RejectReason::InvalidQromO2h {
                    hop_index,
                    detail: "QROM O2H detail must be non-empty".to_string(),
                });
            }
            ev.extract_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_limit_err)?;
            if !hop_loss.dominates(&ev.extract_bound) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "QROM O2H extract_bound exceeds hop loss".to_string(),
                });
            }

            Err(RejectReason::InvalidQromO2h {
                hop_index,
                detail: "unsupported V1 `qrom_o2h` evidence: detail/extract_bound are self-reported with no checked game object (fail closed)".to_string(),
            })
        }

        HopEvidence::HCoeff(ev) => {
            if ev.bad_flag.trim().is_empty() {
                return Err(RejectReason::InvalidHCoeff {
                    hop_index,
                    detail: "HCoeff bad_flag must be non-empty".to_string(),
                });
            }
            let total = ev
                .bad_prob_bound
                .checked_add(&ev.ratio_deficit_bound, limits.max_rat_bits)
                .map_err(map_rat_limit_err)?;
            if total.const_part >= NonNegRat::one() {
                return Err(RejectReason::VacuousHCoeffBound { hop_index });
            }
            if !hop_loss.dominates(&total) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "HCoeff bad_prob_bound + ratio_deficit_bound exceeds hop loss"
                        .to_string(),
                });
            }

            Err(RejectReason::InvalidHCoeff {
                hop_index,
                detail: "unsupported V1 `h_coeff` evidence: arithmetic bounds are self-reported with no checked game object (fail closed)".to_string(),
            })
        }

        HopEvidence::Indiff(ev) => {
            if ev.construction.trim().is_empty()
                || ev.ideal_primitive.trim().is_empty()
                || ev.simulator.trim().is_empty()
            {
                return Err(RejectReason::InvalidIndiff {
                    hop_index,
                    detail: "Indiff construction, ideal_primitive, and simulator must be non-empty"
                        .to_string(),
                });
            }
            if !ev.sim_isolated {
                return Err(RejectReason::IndiffSimulatorNotIsolated { hop_index });
            }
            if is_unchopped_merkle_damgard(&ev.construction) {
                return Err(RejectReason::IndiffUnchoppedMerkleDamgard {
                    hop_index,
                    construction: ev.construction.clone(),
                });
            }
            ev.dist_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_limit_err)?;
            if !hop_loss.dominates(&ev.dist_bound) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "Indiff dist_bound exceeds hop loss".to_string(),
                });
            }

            Err(RejectReason::InvalidIndiff {
                hop_index,
                detail: "unsupported V1 `indiff` evidence: sim_isolated/detail/bound are self-reported with no checked simulator game (fail closed)".to_string(),
            })
        }

        HopEvidence::Agm(ev) => {
            if ev.group_name.trim().is_empty() || ev.assumption_name.trim().is_empty() {
                return Err(RejectReason::InvalidAgm {
                    hop_index,
                    detail: "AGM group_name and assumption_name must be non-empty".to_string(),
                });
            }
            if ev.poly_degree == 0 {
                return Err(RejectReason::InvalidAgm {
                    hop_index,
                    detail: "AGM poly_degree must be > 0".to_string(),
                });
            }
            if ev.field_bits < 128 {
                return Err(RejectReason::InvalidAgm {
                    hop_index,
                    detail: format!("AGM field_bits {} must be >= 128", ev.field_bits),
                });
            }
            if ev.quantum_threat && !is_pq_hybrid_assumption(&ev.assumption_name, declared_assumptions)
            {
                return Err(RejectReason::AgmQuantumThreatWithoutPqHybrid { hop_index });
            }
            ev.extract_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_limit_err)?;
            if !hop_loss.dominates(&ev.extract_bound) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "AGM extract_bound exceeds hop loss".to_string(),
                });
            }

            Err(RejectReason::InvalidAgm {
                hop_index,
                detail: "unsupported V1 `agm` evidence: arithmetic bounds/tags are self-reported with no checked game object (fail closed)".to_string(),
            })
        }

        HopEvidence::LeanWitness(ev) => {
            if ev.theorem_name.trim().is_empty() {
                return Err(RejectReason::InvalidLeanWitness {
                    hop_index,
                    detail: "LeanWitness theorem_name must be non-empty".to_string(),
                });
            }
            for ax in &ev.axioms {
                if !ALLOWED_LEAN_AXIOMS.contains(&ax.as_str()) {
                    return Err(RejectReason::ForbiddenAxiom { axiom: ax.clone() });
                }
            }
            // PC-04/05 (S1): a bare theorem name plus self-reported axiom list is not a
            // checked object. V1 has no game IR or elaborated-statement binding, so fail
            // closed as unsupported until a statement-bound witness is carried.
            Err(RejectReason::InvalidLeanWitness {
                hop_index,
                detail: "unsupported V1 `lean_witness` evidence: self-reported theorem name is not checked against this hop's statement (fail closed)".to_string(),
            })
        }

        HopEvidence::LratUnsat { cnf, steps } => {
            check_lrat_with_limits(cnf, steps, limits.max_lrat_clauses).map_err(|err| {
                RejectReason::LratInvalid {
                    detail: err.to_string(),
                }
            })?;
            // DEEP-SLV-01: A standalone LRAT UNSAT refutation is not linked to this hop's
            // endpoint games (`from_game`/`to_game`); fail closed so `[[1],[-1]]` cannot
            // certify arbitrary game equivalences at loss 0.
            Err(RejectReason::LratInvalid {
                detail: "unsupported V1 `lrat_unsat` hop evidence: CNF formula is not linked to the hop's endpoint games (fail closed)".to_string(),
            })
        }

        HopEvidence::HybridLift { count_expr, inner } => {
            if count_expr.trim().is_empty() {
                return Err(RejectReason::InvalidHybridLift {
                    hop_index,
                    detail: "HybridLift count_expr must be non-empty".to_string(),
                });
            }
            validate_hop_evidence(
                hop_index,
                hop_loss,
                inner,
                declared_assumptions,
                limits,
                nesting_depth + 1,
            )?;
            Err(RejectReason::InvalidHybridLift {
                hop_index,
                detail: "unsupported V1 `hybrid_lift` evidence: count_expr is self-reported text with no checked hybrid template/games (fail closed)".to_string(),
            })
        }

        HopEvidence::CaseSplit { branches } => {
            if branches.is_empty() {
                return Err(RejectReason::InvalidCaseSplit {
                    hop_index,
                    detail: "CaseSplit must contain at least one branch".to_string(),
                });
            }
            for branch in branches {
                validate_hop_evidence(
                    hop_index,
                    hop_loss,
                    branch,
                    declared_assumptions,
                    limits,
                    nesting_depth + 1,
                )?;
            }
            Ok(())
        }

        HopEvidence::Admit { reason } => Err(RejectReason::AdmitForbiddenAtL3 {
            hop_index,
            reason: reason.clone(),
        }),
    }
}
