use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;
use crate::type_canon::{CanonType, FnSig, ModSpec};

pub(super) fn check_binary_op(
    op: BinOp,
    span: Span,
    lhs: &CanonType,
    rhs: &CanonType,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> CanonType {
    match op {
        BinOp::Add => {
            if matches!(lhs, CanonType::Bool) || matches!(rhs, CanonType::Bool) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("operator `+` cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Convert boolean values explicitly or use logical operators (`and`, `or`)."),
                );
                return CanonType::Any;
            }
            if (matches!(lhs, CanonType::Str) && !matches!(rhs, CanonType::Str | CanonType::Any))
                || (matches!(rhs, CanonType::Str)
                    && !matches!(lhs, CanonType::Str | CanonType::Any))
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("cannot add `{lhs}` and `{rhs}` (convert non-string with `str(...)`)"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Wrap non-string operands in `str(...)` for string concatenation."),
                );
                return CanonType::Any;
            }
            if matches!(lhs, CanonType::Str) || matches!(rhs, CanonType::Str) {
                CanonType::Str
            } else if let CanonType::Array(e, _) = lhs {
                CanonType::Array(e.clone(), None)
            } else if let CanonType::Array(e, _) = rhs {
                CanonType::Array(e.clone(), None)
            } else if matches!(lhs, CanonType::Bytes) && matches!(rhs, CanonType::Bytes) {
                CanonType::Bytes
            } else if lhs.is_numeric() && rhs.is_numeric() {
                combine_numeric_types(lhs, rhs)
            } else {
                CanonType::Any
            }
        }
        BinOp::Sub | BinOp::Div | BinOp::Mod => {
            let sym = match op {
                BinOp::Sub => "-",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                _ => unreachable!(),
            };
            if matches!(lhs, CanonType::Bool | CanonType::Str)
                || matches!(rhs, CanonType::Bool | CanonType::Str)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("operator `{sym}` cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Use numeric operands with `{sym}`.")),
                );
                return CanonType::Any;
            }
            if op == BinOp::Sub && (matches!(lhs, CanonType::Set(_)) || matches!(rhs, CanonType::Set(_))) {
                return if matches!(lhs, CanonType::Set(_)) {
                    lhs.clone()
                } else {
                    rhs.clone()
                };
            }
            if lhs.is_numeric() && rhs.is_numeric() {
                combine_numeric_types(lhs, rhs)
            } else {
                CanonType::Any
            }
        }
        BinOp::Mul => {
            if matches!(lhs, CanonType::Bool) || matches!(rhs, CanonType::Bool) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("operator `*` cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use numeric operands with `*`."),
                );
                return CanonType::Any;
            }
            if matches!(lhs, CanonType::Str) && matches!(rhs, CanonType::Str) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        "operator `*` cannot multiply two `Str` values".to_string(),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
                return CanonType::Any;
            }
            match (lhs, rhs) {
                (CanonType::Array(e, _), r) if r.is_numeric() => CanonType::Array(e.clone(), None),
                (l, CanonType::Array(e, _)) if l.is_numeric() => CanonType::Array(e.clone(), None),
                (CanonType::Bytes, r) if r.is_numeric() => CanonType::Bytes,
                (l, CanonType::Bytes) if l.is_numeric() => CanonType::Bytes,
                (CanonType::Str, r) if r.is_numeric() => CanonType::Str,
                (l, CanonType::Str) if l.is_numeric() => CanonType::Str,
                (l, r) if l.is_concrete_numeric() && r.is_concrete_numeric() => {
                    combine_numeric_types(l, r)
                }
                _ => CanonType::Any,
            }
        }
        BinOp::Pow => {
            if matches!(lhs, CanonType::Bool | CanonType::Str)
                || matches!(rhs, CanonType::Bool | CanonType::Str)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("operator `^` cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
                return CanonType::Any;
            }
            if lhs.is_concrete_numeric() && rhs.is_concrete_numeric() {
                combine_numeric_types(lhs, rhs)
            } else {
                CanonType::Any
            }
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => CanonType::Bool,
        BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Iff => {
            let sym = match op {
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "implies",
                BinOp::Iff => "iff",
                _ => unreachable!(),
            };
            if lhs.is_concrete_non_bool() || rhs.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "logical operator `{sym}` requires `Bool` operands, got `{lhs}` and `{rhs}`"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Use boolean expressions with `{sym}`.")),
                );
            }
            CanonType::Bool
        }
        BinOp::Eq | BinOp::Ne | BinOp::In => CanonType::Bool,
        BinOp::Concat => {
            if lhs.is_bytes_like() || rhs.is_bytes_like() {
                CanonType::Bytes
            } else if matches!(lhs, CanonType::Str) && matches!(rhs, CanonType::Str) {
                CanonType::Str
            } else {
                CanonType::Any
            }
        }
        BinOp::Xor
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::Shl
        | BinOp::Shr
        | BinOp::RotL
        | BinOp::RotR
        | BinOp::ClMul => {
            if matches!(lhs, CanonType::Str) || matches!(rhs, CanonType::Str) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("bitwise operator cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
                return CanonType::Any;
            }
            if matches!(
                lhs,
                CanonType::Bits(_) | CanonType::Word(_) | CanonType::Byte | CanonType::Bytes
            ) {
                lhs.clone()
            } else if matches!(
                rhs,
                CanonType::Bits(_) | CanonType::Word(_) | CanonType::Byte | CanonType::Bytes
            ) {
                rhs.clone()
            } else if lhs.is_concrete_numeric() && rhs.is_concrete_numeric() {
                CanonType::Int
            } else {
                CanonType::Any
            }
        }
        BinOp::Union | BinOp::Inter => {
            if matches!(lhs, CanonType::Set(_)) {
                lhs.clone()
            } else if matches!(rhs, CanonType::Set(_)) {
                rhs.clone()
            } else {
                CanonType::Any
            }
        }
        BinOp::Indist
        | BinOp::IndistComp
        | BinOp::IndistStat
        | BinOp::IndistPerf
        | BinOp::IsNotion => CanonType::Bool,
        BinOp::Tensor | BinOp::After => CanonType::Any,
    }
}

fn combine_numeric_types(lhs: &CanonType, rhs: &CanonType) -> CanonType {
    match (lhs, rhs) {
        (CanonType::Float, _) | (_, CanonType::Float) => CanonType::Float,
        (CanonType::Any, other) | (other, CanonType::Any) => other.clone(),
        (CanonType::ZMod(m), _) | (_, CanonType::ZMod(m)) => CanonType::ZMod(m.clone()),
        (CanonType::Field(m), _) | (_, CanonType::Field(m)) => CanonType::Field(m.clone()),
        (CanonType::Bits(w), _) | (_, CanonType::Bits(w)) => CanonType::Bits(*w),
        (CanonType::Word(w), _) | (_, CanonType::Word(w)) => CanonType::Word(*w),
        (CanonType::Byte, CanonType::Byte) => CanonType::Byte,
        (CanonType::Nat, CanonType::Nat) => CanonType::Nat,
        _ => CanonType::Int,
    }
}

pub(super) fn check_call_arity(
    fname: &str,
    sig: &FnSig,
    args: &[CallArg],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut pos_count = 0usize;
    let mut named_args: BTreeSet<&str> = BTreeSet::new();

    for a in args {
        if let Some(n) = &a.name {
            if !sig.params.iter().any(|(p, _, _)| p == n) {
                let valid_params: Vec<&str> =
                    sig.params.iter().map(|(p, _, _)| p.as_str()).collect();
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        a.value.span,
                        format!(
                            "call to `{fname}` passes unknown named argument `{n}` (expected parameters: [{}])",
                            valid_params.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Use one of the declared parameter names for `{fname}`: [{}].",
                        valid_params.join(", ")
                    )),
                );
                return;
            }
            named_args.insert(n.as_str());
        } else {
            pos_count += 1;
        }
    }

    if pos_count > sig.max_arity() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_ARITY_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!(
                    "call to `{fname}` supplies {pos_count} positional argument(s), but `{fname}` accepts at most {}",
                    sig.max_arity()
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Pass at most {} argument(s) to `{fname}`.",
                sig.max_arity()
            )),
        );
        return;
    }

    let missing: Vec<&str> = sig
        .params
        .iter()
        .enumerate()
        .filter(|(idx, (pname, _, has_default))| {
            *idx >= pos_count && !named_args.contains(pname.as_str()) && !*has_default
        })
        .map(|(_, (pname, _, _))| pname.as_str())
        .collect();

    if !missing.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_ARITY_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!(
                    "call to `{fname}` is missing required argument(s) [{}] (expected at least {}, got {})",
                    missing.join(", "),
                    sig.min_arity(),
                    args.len()
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Supply the missing argument(s) [{}] when calling `{fname}`.",
                missing.join(", ")
            )),
        );
    }
}

pub(super) fn infer_builtin_call_ret(callee: &Expr) -> CanonType {
    match callee_base_name(callee) {
        Some("len" | "bit_len" | "bitlen" | "popcount") => CanonType::Nat,
        Some("int" | "gcd" | "lcm" | "totient" | "mod_inv" | "mod_pow" | "crt" | "abs" | "from_bytes_be" | "from_bytes_le") => {
            CanonType::Int
        }
        Some("float" | "tvd" | "entropy" | "shannon_entropy" | "min_entropy") => CanonType::Float,
        Some("str") => CanonType::Str,
        Some("is_prime" | "is_primitive_root" | "is_subset" | "is_superset") => CanonType::Bool,
        Some("Byte") => CanonType::Byte,
        Some("bytes" | "to_bytes_be" | "to_bytes_le" | "xor_bytes" | "pad_pkcs7" | "unpad_pkcs7" | "pad_10star" | "transcript_encode" | "SHA256" | "SHA3_256" | "HMAC_SHA256" | "BLAKE3") => {
            CanonType::Bytes
        }
        Some("Hex") => match callee {
            Expr::Field { field, .. } if field == "encode" => CanonType::Str,
            _ => CanonType::Bytes,
        },
        Some("Utf8") => match callee {
            Expr::Field { field, .. } if field == "decode" => CanonType::Str,
            _ => CanonType::Bytes,
        },
        Some("Alpha26") => match callee {
            Expr::Field { field, .. } if field == "decode" => CanonType::Str,
            _ => CanonType::Array(Box::new(CanonType::ZMod(ModSpec::Const(26))), None),
        },
        _ => CanonType::Any,
    }
}

// ---------------------------------------------------------------------------
// 20. Wave 3 Scheme & Module Static Checks, D1 `impl` Warning, and Non-Callable Calls
//     (W_IMPL_IGNORED, E_SCHEME_UNKNOWN_KIND, W_SCHEME_SHADOWS_STDLIB,
//      E_SCHEME_INSTANTIATION_UNSUPPORTED, E_MODULE_INSTANTIATION_UNSUPPORTED,
//      E_CALL_NON_CALLABLE)
// ---------------------------------------------------------------------------
