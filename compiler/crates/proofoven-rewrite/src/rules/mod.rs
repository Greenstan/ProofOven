mod algebra;
mod builders;
mod distributional;
mod guards_basic;
mod guards_relational;
mod manifest;
mod mba_agm;
mod oracle_rom;
mod package_hop;

pub use builders::{decode_egg_rule_name, REV_SUFFIX};
pub(crate) use builders::non_linear_meta_vars_ast;
pub use distributional::effect_sample_swap_rules;
pub(crate) use guards_basic::extract_canonical_key_pair_id;
pub use manifest::rule_manifest;

use crate::lang::{CryptoAnalysis, CryptoLang};
use crate::types::RewriteStratum;
use egg::Rewrite;

/// Construct the executable `egg::Rewrite` rules for a given stratum.
pub fn rules_for_stratum(stratum: RewriteStratum) -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    match stratum {
        RewriteStratum::Algebraic => {
            let mut rules = algebra::algebraic_base_rules();
            rules.extend(mba_agm::mba_agm_rules());
            rules
        }
        RewriteStratum::Distributional => distributional::distributional_rules(),
        RewriteStratum::OracleRom => oracle_rom::oracle_rom_rules(),
        RewriteStratum::PackageHop => package_hop::package_hop_rules(),
    }
}

/// Return all executable rewrite rules across all 4 strata in deterministic stratum order.
pub fn all_rules() -> Vec<Rewrite<CryptoLang, CryptoAnalysis>> {
    let mut rules = Vec::new();
    for stratum in [
        RewriteStratum::Algebraic,
        RewriteStratum::Distributional,
        RewriteStratum::OracleRom,
        RewriteStratum::PackageHop,
    ] {
        rules.extend(rules_for_stratum(stratum));
    }
    rules.extend(effect_sample_swap_rules());
    rules
}
