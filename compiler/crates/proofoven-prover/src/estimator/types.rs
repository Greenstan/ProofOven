use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::assumptions::AssumptionMeta;
use proofoven_ir::OvenVerdict;
use proofoven_syntax::Span;

use crate::types::SecurityMetric;
use crate::verdict_status::EstimateStatus;

use super::lookup::normalize_ident_key;

/// Resolution of an assumption argument `X` in `Family(X)` against the stdlib
/// primitive registry, declared algebras/curves, and in-scope user declarations.
#[derive(Debug, Clone, Default)]
pub struct ResolvedAssumptionArg {
    /// Canonical assumption family identifier (e.g. `PRP`, `DDH`).
    pub family_id: String,
    /// Primary argument text as written (e.g. `AES128`).
    pub arg_name: Option<String>,
    /// Catalogued stdlib primitive id when the argument resolves exactly to one.
    pub primitive_id: Option<&'static str>,
    /// True when the argument names a user-defined `fn` or `scheme`.
    pub user_defined: bool,
    pub user_defined_name: Option<String>,
    /// Stdlib primitives transitively referenced by a user-defined argument.
    pub transitive_stdlib_deps: Vec<&'static str>,
    /// Key-space bit length derived from a scheme key type (if known).
    pub key_bits: Option<f64>,
    /// RSA modulus bit length for factoring/RSA assumptions (if known).
    pub modulus_bits: Option<f64>,
    /// Canonical curve/group identifier when the argument is a curve/group.
    pub known_curve: Option<String>,
    /// All canonical curve/group identifiers resolved from the assumption's arguments (`Kimi:RT-7-17`).
    pub known_curves: Vec<String>,
    /// False when the argument did not resolve to any catalogued/declared symbol.
    pub resolved: bool,
    pub is_group_or_curve: bool,
    pub is_generic_symbol: bool,
    /// Catalog metadata when this is a catalogued standard assumption.
    pub meta: Option<AssumptionMeta>,
    /// True for a locally declared `assumption` with no catalog metadata.
    pub user_declared_assumption: bool,
    /// Concrete hash output bit width for CR/CRHF output-cap enforcement (`AUD-CA-2`).
    pub hash_out_bits: Option<f64>,
    /// Named assumption arguments (`MLWE(q=3329, k=1, n=256, eta=2)`, `AUD-EST-11`).
    pub named_params: BTreeMap<String, String>,
    /// True when instantiated over a full multiplicative group `Z_p^*` (`B07`/`F07`).
    pub is_multiplicative_zp_star: bool,
    /// True when instantiated over a symmetric (Type-1) bilinear pairing (`DEEP-LAT-13`).
    pub is_symmetric_pairing: bool,
    /// Bit length of `p` when instantiated over `Z_p^*(p)` (`AUD-EST-02`).
    pub zp_star_bits: Option<f64>,
}

/// Parsed deployment profile and parameters extracted from a `refine` block
/// or surrounding `algebra` / `module` declarations.
#[derive(Debug, Clone, Default)]
pub struct RefineProfile {
    pub target_bits: Option<f64>,
    pub quantum_target: bool,
    pub metric: Option<SecurityMetric>,
    pub delta: Option<f64>,
    pub q: Option<f64>,
    pub q_h: Option<f64>,
    pub lambda: Option<f64>,
    pub decl_lambda: Option<f64>,
    pub lambda_explicit_in_refine: bool,
    pub ro_output_bits: Option<f64>,
    pub group_param: Option<String>,
    /// Scoped `PrimeOrderGroup(order_bits = ...)` parameters keyed by algebra name (`DS:EXT-GW5-88`).
    pub algebra_order_bits_by_name: BTreeMap<String, f64>,
    /// Scoped `PrimeOrderGroup(secparam = ...)` parameters keyed by algebra name (`DS:EXT-GW5-88`).
    pub algebra_secparam_by_name: BTreeMap<String, f64>,
    pub algebra_is_multiplicative_group: bool,
    pub algebra_is_symmetric_pairing: bool,
    pub algebra_zp_star_bits: Option<f64>,
    pub algebra_ambiguous_bare_ints: Vec<(String, f64, Span)>,
    pub rsa_bits: Option<f64>,
    pub sym_param: Option<String>,
    pub mlwe_params: Option<(u32, u32, u32, f64)>, // (n, k, q, eta)
    pub param_n: Option<u32>,
    pub param_k: Option<u32>,
    pub param_q: Option<u64>,
    pub param_q_log2: Option<f64>,
    pub param_m: Option<usize>,
    pub param_eta: Option<f64>,
    pub param_sigma: Option<f64>,
    pub param_secret_sigma: Option<f64>,
    pub param_beta_sis: Option<f64>,
    pub explicit_params: BTreeMap<String, String>,
    /// Keys explicitly declared inside `refine ... params:` (algebraic/lattice parameters,
    /// kept isolated from `profile:` query/secparam keys so `params: Q_H = 1` never shadows
    /// `profile: q_H = 2^40`).
    pub explicit_algebraic_params: BTreeMap<String, String>,
    /// Keys explicitly declared inside `refine ... profile:` (kept isolated from
    /// `refine ... params:` so lattice modulus `params: q = 3329` never shadows
    /// adversary query count `profile: q = 2^30`).
    pub explicit_profile_params: BTreeMap<String, String>,
    pub invalid_profile_params: Vec<(String, String)>,
    pub invalid_params: Vec<(String, String)>,
    pub estimators: BTreeMap<String, String>,
    pub declared_assumptions: BTreeSet<String>,
    /// Minimum sampled key/secret entropy bits introspected from declared
    /// `assumption` `Real`/`Ideal` games, keyed by normalized assumption base name (`G14`).
    pub assumption_game_key_caps: BTreeMap<String, f64>,
    /// Resolved argument descriptors keyed by canonical assumption name (`PRP(X)`).
    pub resolved_assumptions: BTreeMap<String, ResolvedAssumptionArg>,
    /// Effective symmetric/scheme key-space bit length `log2|K|` for the theorem.
    pub scheme_key_bits: Option<f64>,
    /// Concrete hash output bit width for CR/CRHF output-cap enforcement (`AUD-CA-2`).
    pub scheme_hash_out_bits: Option<f64>,
    /// Concrete MAC / authentication tag width in bits for `EUF_CMA` / `sUF_CMA` / `INT_CTXT` caps (`Opus:RT-7-1`).
    pub scheme_mac_tag_bits: Option<f64>,
    /// Scoped numeric constant environment (`build_scoped_numeric_env`) for `const` args (`Kimi:RT-7-8/9/11`).
    pub numeric_env: BTreeMap<String, f64>,
    /// True when the theorem has no `bound:` and no proof-hop loss to estimate.
    pub bound_missing: bool,
}

pub(super) fn key_norm(s: &str) -> String {
    normalize_ident_key(s)
}


/// Diagnostic raised while estimating a theorem (missing deployment parameters,
/// undefined bound symbols, invalid/raising estimator overrides, etc.).
#[derive(Debug, Clone)]
pub struct EstimatorIssue {
    pub code: &'static str,
    pub verdict: OvenVerdict,
    pub message: String,
    pub repair: String,
}

pub(super) fn push_issue_with_verdict(
    issues: &mut Vec<EstimatorIssue>,
    code: &'static str,
    verdict: OvenVerdict,
    message: String,
    repair: String,
) {
    if issues.iter().any(|i| i.code == code && i.message == message) {
        return;
    }
    issues.push(EstimatorIssue {
        code,
        verdict,
        message,
        repair,
    });
}

pub(super) fn push_issue(issues: &mut Vec<EstimatorIssue>, code: &'static str, message: String, repair: String) {
    push_issue_with_verdict(issues, code, OvenVerdict::Underbaked, message, repair);
}


/// Exact log-sum-exp union bound combining independent advantage terms `2^(-b_i)` (`AUD-EST-1`).
pub(super) fn union_bound_bits(terms: &[f64]) -> f64 {
    if terms.is_empty() {
        return f64::INFINITY;
    }
    let mut b_min = f64::INFINITY;
    for &b in terms {
        if !b.is_finite() || b <= 0.0 {
            return 0.0;
        }
        if b < b_min {
            b_min = b;
        }
    }
    let sum_exp: f64 = terms.iter().map(|&b| 2.0_f64.powf(-(b - b_min))).sum();
    (b_min - sum_exp.log2()).max(0.0)
}

/// Floor to 0.1 bits so security estimates never round upward (`AUD-EST-2`).
pub(super) fn floor1(v: f64) -> f64 {
    if !v.is_finite() {
        return v;
    }
    (v * 10.0 + 1e-9).floor() / 10.0
}


pub(super) fn round1(v: f64) -> f64 {
    if !v.is_finite() {
        return v;
    }
    (v * 10.0).round() / 10.0
}


pub(super) struct AssumptionEstimate {
    pub(super) classical_bits: f64,
    pub(super) quantum_bits: Option<f64>,
    pub(super) label: String,
    pub(super) status: EstimateStatus,
    pub(super) key_cap_derived: bool,
    pub(super) conditional_on: Vec<String>,
    #[allow(dead_code)]
    pub(super) keyspace_cappable: bool,
    pub(super) unverified: bool,
    pub(super) missing_generic_params: bool,
}

impl AssumptionEstimate {
    pub(super) fn new(
        classical_bits: f64,
        quantum_bits: Option<f64>,
        label: String,
        status: EstimateStatus,
        conditional_on: Vec<String>,
        keyspace_cappable: bool,
        unverified: bool,
    ) -> Self {
        Self {
            classical_bits,
            quantum_bits,
            label,
            status,
            key_cap_derived: false,
            conditional_on,
            keyspace_cappable,
            unverified,
            missing_generic_params: false,
        }
    }

    pub(super) fn missing_generic(conditional_on: Vec<String>) -> Self {
        Self {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "Unestablished(missing-param)".to_string(),
            status: EstimateStatus::unestablished("missing-param"),
            key_cap_derived: false,
            conditional_on,
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: true,
        }
    }
}

