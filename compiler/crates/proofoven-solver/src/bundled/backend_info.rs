use serde::{Deserialize, Serialize};

/// Summary of the active SAT/MILP solver backends compiled into `proofoven-solver`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolverBackendInfo {
    /// True if bundled `CaDiCaL` (MIT) was compiled in via feature `bundled-cadical`.
    pub has_cadical: bool,
    /// True if bundled `HiGHS` (MIT) was compiled in via feature `bundled-highs`.
    pub has_highs: bool,
    /// Human-readable active SAT backend name.
    pub sat_backend: String,
    /// Human-readable active MILP backend name.
    pub milp_backend: String,
    /// Independent proof checker always compiled in.
    pub lrat_verifier: String,
}

/// Returns `true` when the optional bundled `CaDiCaL` SAT solver is compiled in.
pub const fn has_bundled_cadical() -> bool {
    cfg!(feature = "bundled-cadical")
}

/// Returns `true` when the optional bundled `HiGHS` MILP solver is compiled in.
pub const fn has_bundled_highs() -> bool {
    cfg!(feature = "bundled-highs")
}

/// Describe the SAT and MILP solver backends currently available in this build.
pub fn solver_backend_summary() -> SolverBackendInfo {
    #[cfg(feature = "bundled-cadical")]
    let sat_backend = {
        use rustsat::solvers::Solve;
        let slv = rustsat_cadical::CaDiCaL::default();
        format!("CaDiCaL ({})", slv.signature())
    };
    #[cfg(not(feature = "bundled-cadical"))]
    let sat_backend = "proofoven-solver pure-Rust CDCL".to_string();

    #[cfg(feature = "bundled-highs")]
    let milp_backend = "HiGHS (bundled MILP/LP)".to_string();
    #[cfg(not(feature = "bundled-highs"))]
    let milp_backend = "proofoven-solver pure-Rust branch-and-bound MILP".to_string();

    SolverBackendInfo {
        has_cadical: has_bundled_cadical(),
        has_highs: has_bundled_highs(),
        sat_backend,
        milp_backend,
        lrat_verifier: "proofoven-solver independent RUP LRAT verifier".to_string(),
    }
}
