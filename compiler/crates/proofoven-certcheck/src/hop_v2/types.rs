use super::assumptions::StatRuleV2;
use super::pr_bad::PrBadProof;
use crate::game_ir::{GameIr, PrhlStep};
use crate::hop::O2hVariant;
use crate::lrat::{CnfFormula, LratStep};
use crate::rat::{NonNegRat, RatBound};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Phase 10 V2 game-hop evidence (EasyCrypt-grade structural verification over `GameIr`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum HopEvidenceV2 {
    ProgramEquiv {
        #[serde(default)]
        steps: Vec<PrhlStep>,
    },
    BadEventV2 {
        bad_flag: String,
        pr_bad_proof: PrBadProof,
        pr_bad_bound: RatBound,
    },
    ReductionV2 {
        assumption_name: String,
        reduction_ctx: GameIr,
        oracle_name: String,
        #[serde(default)]
        real_steps: Vec<PrhlStep>,
        #[serde(default)]
        ideal_steps: Vec<PrhlStep>,
        advantage_factor: NonNegRat,
        reduction_loss_term: RatBound,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        custom_assumption_games: Option<(GameIr, GameIr)>,
    },
    StatisticalV2 {
        rule: StatRuleV2,
        distance_bound: RatBound,
    },
    HybridLiftV2 {
        index_var: String,
        hybrid_count: u64,
        template: GameIr,
        #[serde(default)]
        start_steps: Vec<PrhlStep>,
        #[serde(default)]
        end_steps: Vec<PrhlStep>,
        step_loss: RatBound,
        step_evidence: Box<HopEvidenceV2>,
    },
    QromO2hV2 {
        variant: O2hVariant,
        reprogram_var: String,
        query_count: u64,
        guess_prob: NonNegRat,
        extract_bound: RatBound,
    },
    HCoeffV2 {
        bad_flag: String,
        bad_prob_proof: PrBadProof,
        bad_prob_bound: RatBound,
        good_ratio_deficit: RatBound,
    },
    IndiffV2 {
        construction: String,
        ideal_primitive: String,
        simulator_game: GameIr,
        #[serde(default)]
        private_vars: Vec<String>,
        query_budget: u64,
        capacity_bits: u64,
        dist_bound: RatBound,
    },
    AgmV2 {
        group_name: String,
        assumption_name: String,
        poly_degree: u64,
        field_bits: u64,
        #[serde(default)]
        linear_rep_vars: Vec<String>,
        extract_bound: RatBound,
        #[serde(default)]
        quantum_threat: bool,
    },
    TreeForkingV2 {
        #[serde(default)]
        arities: Vec<u64>,
        query_count: u64,
        challenge_bits: u64,
        extract_bound: RatBound,
    },
    LratUnsatV2 {
        cnf: CnfFormula,
        steps: Vec<LratStep>,
    },
    LeanWitnessV2 {
        theorem_name: String,
        #[serde(default)]
        live_verified: bool,
    },
}

/// A single V2 game hop referencing named `GameIr` endpoints in `ProofCertificateV2::games`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HopProofV2 {
    pub from_game: String,
    pub to_game: String,
    pub loss: RatBound,
    pub evidence: HopEvidenceV2,
}

pub(super) fn is_unchopped_merkle_damgard(construction: &str) -> bool {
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

pub(super) fn is_pq_hybrid_assumption(assumption: &str, declared: &BTreeSet<&str>) -> bool {
    is_pq_hybrid_disjunction(assumption)
        || declared
            .iter()
            .any(|a| decl_guards_assumption_as_pq_hybrid(a, assumption))
}
