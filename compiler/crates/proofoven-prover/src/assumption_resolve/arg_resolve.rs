//! Resolution of individual assumption arguments against user declarations,
//! scoped numeric constants, algebras/curves, and the stdlib primitive catalog.

use proofoven_ir::assumptions::{
    is_multiplicative_zp_star_name, is_symmetric_pairing_name,
    parse_rsa_modulus_bits as catalog_parse_rsa_modulus_bits,
};
use proofoven_ir::primitives::PrimitiveKind;

use crate::estimator::{
    eval_numeric_str, is_generic_metavariable_name, lookup_curve_exact, lookup_stdlib_primitive,
    normalize_ident_key, parse_assumption_parts, symmetric_primitive_key_bits,
};
use crate::keyspace::{eval_type_bits_with_aliases, NumericEnv};

use super::callgraph::transitive_deps;
use super::collect::extract_zp_star_bits;
use super::index::UserIndex;
use super::numeric_env::eval_numeric_str_with_env;

fn hash_primitive_out_bits(p: &proofoven_ir::primitives::PrimitiveInfo) -> Option<f64> {
    if p.kind == PrimitiveKind::Hash && p.signature.tag_or_out_bits > 0 {
        Some(p.signature.tag_or_out_bits as f64)
    } else {
        None
    }
}

pub(super) struct ArgResolution {
    pub(super) resolved: bool,
    pub(super) primitive: Option<&'static proofoven_ir::primitives::PrimitiveInfo>,
    pub(super) curve: Option<String>,
    pub(super) modulus_bits: Option<f64>,
    pub(super) numeric_val: Option<f64>,
    pub(super) is_generic: bool,
    pub(super) is_group: bool,
    pub(super) is_multiplicative_zp_star: bool,
    pub(super) is_symmetric_pairing: bool,
    pub(super) zp_star_bits: Option<f64>,
    pub(super) hash_out_bits: Option<f64>,
    pub(super) user_defined_name: Option<String>,
    pub(super) deps: Vec<&'static str>,
    pub(super) key_bits: Option<f64>,
}

impl Default for ArgResolution {
    fn default() -> Self {
        Self {
            resolved: false,
            primitive: None,
            curve: None,
            modulus_bits: None,
            numeric_val: None,
            is_generic: false,
            is_group: false,
            is_multiplicative_zp_star: false,
            is_symmetric_pairing: false,
            zp_star_bits: None,
            hash_out_bits: None,
            user_defined_name: None,
            deps: Vec::new(),
            key_bits: None,
        }
    }
}

pub(super) fn resolve_one_arg(arg: &str, idx: &UserIndex, env: &NumericEnv) -> ArgResolution {
    let trimmed = arg.trim();
    if trimmed.is_empty() {
        return ArgResolution {
            resolved: true,
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    if let Some(v) = trimmed.parse::<f64>().ok().filter(|v| v.is_finite())
        .or_else(|| eval_numeric_str(trimmed).filter(|v| v.is_finite()))
    {
        return ArgResolution {
            resolved: true,
            numeric_val: Some(v),
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    if trimmed.starts_with("std.")
        && let Some(p) = lookup_stdlib_primitive(trimmed)
    {
        return ArgResolution {
            resolved: true,
            primitive: Some(p),
            key_bits: symmetric_primitive_key_bits(p),
            hash_out_bits: hash_primitive_out_bits(p),
            ..ArgResolution::default()
        };
    }
    // In-scope user declarations shadow bare stdlib names (AUD-EST-8).
    if let Some(scheme) = idx.lookup_scheme(trimmed) {
        return ArgResolution {
            resolved: true,
            user_defined_name: Some(trimmed.to_string()),
            deps: transitive_deps(&scheme.direct_refs, idx),
            key_bits: scheme.key_bits(env, &idx.type_aliases, &idx.fn_defs),
            hash_out_bits: scheme.hash_out_bits(env, &idx.type_aliases),
            ..ArgResolution::default()
        };
    }
    if let Some(entity) = idx.lookup_entity(trimmed) {
        return ArgResolution {
            resolved: true,
            user_defined_name: Some(trimmed.to_string()),
            deps: transitive_deps(&entity.direct_refs, idx),
            key_bits: entity.key_bits(env, &idx.type_aliases, &idx.fn_defs),
            hash_out_bits: entity
                .ret_type
                .as_ref()
                .and_then(|rt| eval_type_bits_with_aliases(rt, env, &idx.type_aliases))
                .filter(|b| b.is_finite() && *b > 0.0),
            ..ArgResolution::default()
        };
    }
    if idx.is_unresolved_const(trimmed) {
        return ArgResolution::default();
    }
    // Kimi:RT-7-8 / Kimi:RT-7-11: resolve scoped const identifiers and expressions
    // inside `DLOG`/`DDH`/`CDH`/`MLWE`/`LWE`/`RSA` arguments.
    if let Some(v) = eval_numeric_str_with_env(trimmed, env)
        && v.is_finite()
    {
        return ArgResolution {
            resolved: true,
            numeric_val: Some(v),
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    let (arg_base, arg_params) = parse_assumption_parts(trimmed);
    let is_mult_zp =
        is_multiplicative_zp_star_name(trimmed) || idx.is_algebra_mult_group(trimmed);
    let is_sym_pair = is_symmetric_pairing_name(trimmed) || idx.is_algebra_sym_pairing(trimmed);
    if is_mult_zp || is_sym_pair {
        let zp_star_bits = if is_mult_zp {
            extract_zp_star_bits(&arg_params, env)
                .or_else(|| idx.lookup_algebra_zp_star_bits(trimmed))
                .or_else(|| idx.lookup_algebra_zp_star_bits(&arg_base))
        } else {
            None
        };
        return ArgResolution {
            resolved: true,
            is_group: true,
            is_multiplicative_zp_star: is_mult_zp,
            is_symmetric_pairing: is_sym_pair,
            zp_star_bits,
            ..ArgResolution::default()
        };
    }
    if let Some(bits) = catalog_parse_rsa_modulus_bits(trimmed) {
        return ArgResolution {
            resolved: true,
            modulus_bits: Some(bits),
            is_group: true,
            ..ArgResolution::default()
        };
    }
    if let Some(c) = lookup_curve_exact(trimmed) {
        return ArgResolution {
            resolved: true,
            curve: Some(c.canonical.to_string()),
            is_group: true,
            ..ArgResolution::default()
        };
    }
    if let Some(p) = lookup_stdlib_primitive(trimmed) {
        return ArgResolution {
            resolved: true,
            primitive: Some(p),
            key_bits: symmetric_primitive_key_bits(p),
            hash_out_bits: hash_primitive_out_bits(p),
            ..ArgResolution::default()
        };
    }
    if idx.is_declared(trimmed) {
        return ArgResolution {
            resolved: true,
            is_generic: true,
            is_group: idx
                .algebras
                .iter()
                .any(|a| normalize_ident_key(a) == normalize_ident_key(trimmed)),
            ..ArgResolution::default()
        };
    }
    if is_generic_metavariable_name(trimmed) {
        return ArgResolution {
            resolved: true,
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    ArgResolution::default()
}
