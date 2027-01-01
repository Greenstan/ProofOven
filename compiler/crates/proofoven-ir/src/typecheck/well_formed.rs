use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::type_canon::{CanonType, ModSpec, TypeAliasTable, canonicalize_type};

use super::imports_and_scope::collect_scope_declared_names;
use super::prelude_builtins::PRELUDE_BUILTINS;

fn is_builtin_type_name(name: &str) -> bool {
    if matches!(
        name,
        "Int"
            | "int"
            | "Nat"
            | "nat"
            | "UInt"
            | "usize"
            | "Bool"
            | "bool"
            | "Str"
            | "String"
            | "str"
            | "Float"
            | "Real"
            | "f64"
            | "Prob"
            | "Byte"
            | "u8"
            | "Bytes"
            | "bytes"
            | "Unit"
            | "Void"
            | "None"
            | "Any"
            | "Unknown"
            | "Elem"
            | "Msg"
            | "Secret"
            | "Public"
            | "Bits"
            | "BitVec"
            | "Word"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "Z"
            | "F"
            | "GF"
            | "List"
            | "Vec"
            | "Array"
            | "Seq"
            | "Set"
            | "Map"
            | "Dict"
            | "Table"
            | "Qubit"
            | "QReg"
            | "Lattice"
            | "Matrix"
            | "Point"
            | "GroupElem"
            | "Circuit"
            | "Share"
            | "Fn"
            | "Scalar"
            | "G"
            | "G1"
            | "G2"
            | "GT"
            | "Field"
            | "Ring"
            | "Poly"
            | "Ciphertext"
            | "Plaintext"
            | "PublicKey"
            | "SecretKey"
            | "Signature"
            | "Commitment"
            | "Proof"
            | "Key"
            | "Nonce"
            | "Tag"
            | "Digest"
            | "Seed"
            | "Note"
            | "Transcript"
    ) {
        return true;
    }
    if let Some(rest) = name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_")) {
        if !rest.is_empty() {
            return true;
        }
    }
    crate::assumptions::lookup_curve_name(name).is_some()
}

fn is_builtin_algebra_name(name: &str) -> bool {
    matches!(
        name,
        "PrimeOrderGroup"
            | "PairingGroup"
            | "BilinearGroup"
            | "RSAGroup"
            | "ClassGroup"
            | "CyclotomicRing"
            | "FiniteField"
            | "GF"
            | "Z"
            | "F"
            | "Lattice"
            | "ModuleLWE"
            | "RingLWE"
            | "Group"
            | "Field"
            | "Ring"
    ) || crate::assumptions::lookup_curve_name(name).is_some()
}

fn check_algebra_bound_known(
    algebra_name: &str,
    full: &str,
    span: Span,
    scope: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let parts: Vec<&str> = full.split('.').collect();
    let last = parts.last().copied().unwrap_or("");
    let first = parts.first().copied().unwrap_or("");
    let known = is_builtin_algebra_name(full)
        || (parts.len() == 1 && (is_builtin_algebra_name(last) || scope.contains(last)))
        || (parts.len() == 2 && first == "Curve" && is_builtin_algebra_name(last))
        || (parts.len() > 1 && first != "Curve" && scope.contains(first))
        || scope.contains(full);
    if !known {
        diags.push(
            DiagnosticEnvelope::error(
                "E_NAME_UNDEFINED",
                OvenVerdict::Raw,
                span,
                format!("algebra '{algebra_name}' references unknown curve or algebra '{full}'"),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Use a catalogued curve/group (e.g. `Ristretto255`, `Curve.P256`, `BLS12-381`) or declare '{full}' in scope."
            )),
        );
    }
}

fn check_type_expr_known(
    ty: &TypeExpr,
    span: Span,
    owner_desc: &str,
    scope: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match ty {
        TypeExpr::Named { path, args } => {
            if let Some(first) = path.first() {
                let full = path.join(".");
                let last = path.last().map(String::as_str).unwrap_or("");
                let known = if path.len() == 1 {
                    is_builtin_type_name(last) || scope.contains(last)
                } else {
                    scope.contains(&full)
                        || scope.contains(first)
                        || is_builtin_type_name(&full)
                        || crate::assumptions::lookup_curve_name(&full).is_some()
                };
                if !known {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_NAME_UNDEFINED",
                            OvenVerdict::Raw,
                            span,
                            format!("{owner_desc} references unknown type '{full}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Declare or import type '{full}', or replace it with a built-in type."
                        )),
                    );
                }
            }
            for arg in args {
                match arg {
                    TypeArg::Type(t) => check_type_expr_known(t, span, owner_desc, scope, diags),
                    TypeArg::Named { value, .. } => {
                        if let TypeArg::Type(t) = value.as_ref() {
                            check_type_expr_known(t, span, owner_desc, scope, diags);
                        }
                    }
                    TypeArg::Expr(_) | TypeArg::Star => {}
                }
            }
        }
        TypeExpr::Array { elem, .. } => {
            check_type_expr_known(elem, span, owner_desc, scope, diags);
        }
        TypeExpr::Tuple(xs) => {
            for x in xs {
                check_type_expr_known(x, span, owner_desc, scope, diags);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                check_type_expr_known(p, span, owner_desc, scope, diags);
            }
            check_type_expr_known(ret, span, owner_desc, scope, diags);
        }
        TypeExpr::Circuit { input, output } => {
            check_type_expr_known(input, span, owner_desc, scope, diags);
            check_type_expr_known(output, span, owner_desc, scope, diags);
        }
        TypeExpr::Share { inner, .. } => {
            check_type_expr_known(inner, span, owner_desc, scope, diags);
        }
        TypeExpr::Bits(_) | TypeExpr::Word(_) => {}
    }
}

fn sbox_input_domain_len(ty: &CanonType) -> Option<usize> {
    match ty {
        CanonType::Byte => Some(256),
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w <= 16 => {
            Some(1usize << (*w as usize))
        }
        CanonType::ZMod(ModSpec::Const(m)) | CanonType::Field(ModSpec::Const(m))
            if *m > 0 && *m <= 65536 =>
        {
            Some(*m as usize)
        }
        _ => None,
    }
}

pub(super) fn check_decl_well_formedness(
    level: Level,
    items: &[Spanned<TopDecl>],
    all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut scope: BTreeSet<String> = PRELUDE_BUILTINS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    collect_scope_declared_names(items, &mut scope);
    let aliases = TypeAliasTable::from_decls(all_decls);
    check_decl_well_formedness_in_scope(level, items, &scope, &aliases, diags);
}

fn check_decl_well_formedness_in_scope(
    level: Level,
    items: &[Spanned<TopDecl>],
    scope: &BTreeSet<String>,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            TopDecl::SecParam {
                name,
                default: Some(expr),
            } => {
                let err_msg = match &expr.node {
                    Expr::Int(n) if *n <= 0 => Some(format!(
                        "secparam '{name}' must have a positive integer default value, found {n}"
                    )),
                    Expr::BigInt(raw) => {
                        let trimmed = raw.trim();
                        if trimmed.starts_with('-') || trimmed.bytes().all(|b| b == b'0') {
                            Some(format!(
                                "secparam '{name}' must have a positive integer default value, found {trimmed}"
                            ))
                        } else {
                            None
                        }
                    }
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        expr: inner,
                    } if matches!(inner.node, Expr::Int(_) | Expr::BigInt(_)) => Some(format!(
                        "secparam '{name}' must have a positive integer default value, found negative literal"
                    )),
                    Expr::Str(_)
                    | Expr::Bool(_)
                    | Expr::Float(_)
                    | Expr::List(_)
                    | Expr::Set(_)
                    | Expr::Map(_)
                    | Expr::Tuple(_)
                    | Expr::HexBytes(_)
                    | Expr::Bits { .. } => Some(format!(
                        "secparam '{name}' default value must be a positive integer"
                    )),
                    _ => None,
                };
                if let Some(msg) = err_msg {
                    diags.push(
                        DiagnosticEnvelope::error("E_TYPE_MISMATCH", OvenVerdict::Raw, expr.span, msg)
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Set `secparam {name}` to a positive integer such as `128`."
                            )),
                    );
                }
            }
            TopDecl::TypeAlias {
                name,
                params,
                target: Some(ty),
            } if level != Level::L0 => {
                let mut local_scope = scope.clone();
                for p in params {
                    local_scope.insert(p.name.clone());
                }
                check_type_expr_known(
                    ty,
                    item.span,
                    &format!("type alias '{name}'"),
                    &local_scope,
                    diags,
                );
            }
            TopDecl::Algebra {
                name,
                params,
                bounds,
                alias,
                body,
                ..
            } => {
                let mut child_scope = scope.clone();
                for p in params {
                    child_scope.insert(p.name.clone());
                }
                collect_scope_declared_names(body, &mut child_scope);
                if level != Level::L0 {
                    if let Some(TypeExpr::Named { path, .. }) = alias {
                        let full = path.join(".");
                        check_algebra_bound_known(name, &full, item.span, &child_scope, diags);
                    }
                    // Kimi:RT-4-19: validate colon bounds (`algebra G : UnknownCurveXYZ`)
                    // with the same check as `=` aliases instead of ignoring them.
                    for bound in bounds {
                        let head = bound.split(['(', '[']).next().unwrap_or(bound).trim();
                        if !head.is_empty() {
                            check_algebra_bound_known(name, head, item.span, &child_scope, diags);
                        }
                    }
                }
                check_decl_well_formedness_in_scope(level, body, &child_scope, aliases, diags);
            }
            TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                let mut child_scope = scope.clone();
                for p in params {
                    child_scope.insert(p.name.clone());
                }
                collect_scope_declared_names(body, &mut child_scope);
                check_decl_well_formedness_in_scope(level, body, &child_scope, aliases, diags);
            }
            TopDecl::SBox {
                name,
                param,
                table: Some(elems),
                ..
            } => {
                if let Some(ty_expr) = &param.ty {
                    let canon = canonicalize_type(ty_expr, aliases);
                    if let Some(expected_len) = sbox_input_domain_len(&canon) {
                        if elems.len() != expected_len {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    item.span,
                                    format!(
                                        "sbox '{name}' table has {} entries, but input domain `{canon}` requires {expected_len} entries",
                                        elems.len()
                                    ),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair(format!(
                                    "Provide all {expected_len} entries for domain `{canon}`, or narrow the parameter type."
                                )),
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
