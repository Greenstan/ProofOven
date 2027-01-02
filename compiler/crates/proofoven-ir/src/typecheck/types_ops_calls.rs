use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;
use crate::type_canon::{CanonType, FnSig, ModSpec};

use super::types_expr::join_inferred_types;
use super::types_proto_stmt::check_value_against_expected;
use super::types_scope::{PassthroughVal, TypeMeta};

fn wrap_secret(is_secret: bool, ty: CanonType) -> CanonType {
    if is_secret && !matches!(ty, CanonType::Secret(_) | CanonType::Any) {
        CanonType::Secret(Box::new(ty))
    } else {
        ty
    }
}

fn check_algebraic_domain_mismatch(
    op_sym: &str,
    span: Span,
    l: &CanonType,
    r: &CanonType,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> bool {
    let mismatch = match (l, r) {
        (CanonType::ZMod(m1), CanonType::ZMod(m2)) if m1 != m2 => true,
        (CanonType::Field(m1), CanonType::Field(m2)) if m1 != m2 => true,
        (CanonType::ZMod(_), CanonType::Field(_))
        | (CanonType::Field(_), CanonType::ZMod(_)) => true,
        (CanonType::Float, CanonType::ZMod(_) | CanonType::Field(_))
        | (CanonType::ZMod(_) | CanonType::Field(_), CanonType::Float) => true,
        (CanonType::Bits(Some(w1)), CanonType::Bits(Some(w2))) if w1 != w2 => true,
        (CanonType::Word(Some(w1)), CanonType::Word(Some(w2))) if w1 != w2 => true,
        (CanonType::Point(Some(g1)), CanonType::Point(Some(g2))) if g1 != g2 => true,
        (CanonType::Named(a), CanonType::Named(b))
            if a != b && (a.contains(".Elem") || b.contains(".Elem") || a.contains(".Point") || b.contains(".Point")) =>
        {
            true
        }
        _ => false,
    };
    if mismatch {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!("operator `{op_sym}` cannot combine incompatible domain types `{l}` and `{r}`"),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair("Convert both operands to the same modulus, field, group, or bit width."),
        );
    }
    mismatch
}

pub(super) fn check_binary_op(
    op: BinOp,
    span: Span,
    lhs_raw: &CanonType,
    rhs_raw: &CanonType,
    meta: &TypeMeta,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> CanonType {
    let is_secret =
        matches!(lhs_raw, CanonType::Secret(_)) || matches!(rhs_raw, CanonType::Secret(_));
    let lhs = lhs_raw.strip_label();
    let rhs = rhs_raw.strip_label();
    let res = match op {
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
            if check_algebraic_domain_mismatch("+", span, lhs, rhs, diags) {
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
            if op == BinOp::Sub
                && (matches!(lhs, CanonType::Set(_)) || matches!(rhs, CanonType::Set(_)))
            {
                if matches!(lhs, CanonType::Set(_)) {
                    lhs.clone()
                } else {
                    rhs.clone()
                }
            } else if check_algebraic_domain_mismatch(sym, span, lhs, rhs, diags) {
                return CanonType::Any;
            } else if lhs.is_numeric() && rhs.is_numeric() {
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
            if check_algebraic_domain_mismatch("*", span, lhs, rhs, diags) {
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
        BinOp::Eq | BinOp::Ne => {
            if let (CanonType::Named(a), CanonType::Named(b)) = (lhs, rhs) {
                if a != b && meta.enums.contains_key(a) && meta.enums.contains_key(b) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!("cannot compare distinct enum types '{a}' and '{b}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Compare values of the same enum type."),
                    );
                }
            }
            CanonType::Bool
        }
        BinOp::In => CanonType::Bool,
        BinOp::Concat => match (lhs, rhs) {
            (CanonType::Bits(Some(w1)), CanonType::Bits(Some(w2))) => {
                CanonType::Bits(w1.checked_add(*w2))
            }
            (CanonType::Bits(Some(w)), CanonType::Byte)
            | (CanonType::Byte, CanonType::Bits(Some(w))) => {
                CanonType::Bits(w.checked_add(8))
            }
            (CanonType::Byte, CanonType::Byte) => CanonType::Bits(Some(16)),
            (
                CanonType::Bits(Some(w)),
                CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_),
            )
            | (
                CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_),
                CanonType::Bits(Some(w)),
            ) => CanonType::Bits(w.checked_add(8)),
            (
                CanonType::Bits(None),
                CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_),
            )
            | (
                CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_),
                CanonType::Bits(None),
            ) => CanonType::Bytes,
            _ if lhs.is_bytes_like() || rhs.is_bytes_like() => CanonType::Bytes,
            (CanonType::Str, CanonType::Str) => CanonType::Str,
            _ => CanonType::Any,
        },
        BinOp::Xor | BinOp::BitAnd | BinOp::BitOr | BinOp::ClMul => {
            if op == BinOp::Xor
                && (matches!(lhs, CanonType::Bool) || matches!(rhs, CanonType::Bool))
            {
                if lhs.is_concrete_non_bool() || rhs.is_concrete_non_bool() {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "logical operator `xor` requires `Bool` operands, got `{lhs}` and `{rhs}`"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Use boolean expressions with `xor`, or matching integer/bitvector operands."),
                    );
                    return CanonType::Any;
                }
                return wrap_secret(is_secret, CanonType::Bool);
            }
            if matches!(lhs, CanonType::Str | CanonType::Bool | CanonType::Float)
                || matches!(rhs, CanonType::Str | CanonType::Bool | CanonType::Float)
            {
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
            match (lhs, rhs) {
                (CanonType::Bits(Some(w1)), CanonType::Bits(Some(w2))) if w1 != w2 => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "bitwise operator width mismatch: `{lhs}` and `{rhs}` have different bit widths"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Match both bitvector widths before applying bitwise operators."),
                    );
                    return CanonType::Any;
                }
                (CanonType::Word(Some(w1)), CanonType::Word(Some(w2))) if w1 != w2 => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!("bitwise operator width mismatch: `{lhs}` and `{rhs}`"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                    return CanonType::Any;
                }
                (CanonType::Bits(Some(w)), CanonType::Byte)
                | (CanonType::Byte, CanonType::Bits(Some(w)))
                    if *w != 8 =>
                {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!("bitwise operator width mismatch: `{lhs}` and `{rhs}`"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                    return CanonType::Any;
                }
                _ => {}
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
        BinOp::Shl | BinOp::Shr | BinOp::RotL | BinOp::RotR => {
            if matches!(lhs, CanonType::Str | CanonType::Bool | CanonType::Float)
                || matches!(rhs, CanonType::Str | CanonType::Bool | CanonType::Float)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("shift/rotate operator cannot be applied to `{lhs}` and `{rhs}`"),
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
    };
    wrap_secret(is_secret, res)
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

pub(super) fn check_call_arity_and_types(
    fname: &str,
    sig: &FnSig,
    args: &[CallArg],
    arg_tys: &[CanonType],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut pos_count = 0usize;
    let mut bound: BTreeMap<usize, (&CallArg, &CanonType)> = BTreeMap::new();

    for (a_idx, a) in args.iter().enumerate() {
        let a_ty = arg_tys.get(a_idx).unwrap_or(&CanonType::Any);
        if let Some(n) = &a.name {
            let Some(p_idx) = sig.params.iter().position(|(p, _, _)| p == n) else {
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
            };
            // AUD-IR-58: reject duplicate / positional+named overlapping arguments.
            if bound.contains_key(&p_idx) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        a.value.span,
                        format!(
                            "call to `{fname}` passes duplicate argument for parameter `{n}`"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Pass parameter `{n}` only once to `{fname}`.")),
                );
                return;
            }
            bound.insert(p_idx, (a, a_ty));
        } else {
            if pos_count >= sig.max_arity() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "call to `{fname}` supplies {} positional argument(s), but `{fname}` accepts at most {}",
                            pos_count + 1,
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
            if bound.contains_key(&pos_count) {
                let pname = &sig.params[pos_count].0;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        a.value.span,
                        format!(
                            "call to `{fname}` passes parameter `{pname}` both positionally and by name"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Pass parameter `{pname}` only once to `{fname}`.")),
                );
                return;
            }
            bound.insert(pos_count, (a, a_ty));
            pos_count += 1;
        }
    }

    let missing: Vec<&str> = sig
        .params
        .iter()
        .enumerate()
        .filter(|(idx, (_, _, has_default))| !bound.contains_key(idx) && !*has_default)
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
        return;
    }

    // w6_04 / DEEP-SYN-03 / DS:EXT-GW5-200: check every call-site argument type.
    for (p_idx, (arg, actual_ty)) in bound {
        let (pname, expected_ty, _) = &sig.params[p_idx];
        check_value_against_expected(
            &arg.value.node,
            arg.value.span,
            actual_ty,
            expected_ty,
            &format!("argument '{pname}' in call to `{fname}`"),
            diags,
        );
    }
}

pub(super) fn check_fn_value_call(
    fname: &str,
    param_tys: &[CanonType],
    args: &[CallArg],
    arg_tys: &[CanonType],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if args.len() != param_tys.len() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_ARITY_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!(
                    "call to `{fname}` supplies {} argument(s), expected {}",
                    args.len(),
                    param_tys.len()
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError),
        );
        return;
    }
    for (idx, ((arg, actual_ty), expected_ty)) in
        args.iter().zip(arg_tys.iter()).zip(param_tys.iter()).enumerate()
    {
        check_value_against_expected(
            &arg.value.node,
            arg.value.span,
            actual_ty,
            expected_ty,
            &format!("argument #{} in call to `{fname}`", idx + 1),
            diags,
        );
    }
}

pub(super) fn check_struct_literal(
    struct_name: &str,
    fields: &[(String, CanonType)],
    args: &[CallArg],
    arg_tys: &[CanonType],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // AUD-SYN-1: accept either all-positional `Struct(a, b)` (exact arity + field types)
    // or all-named `Struct { f: v }` / `Struct(f = v)` (exact fields, no dup/unknown/missing).
    let any_named = args.iter().any(|a| a.name.is_some());
    if !any_named {
        if args.len() != fields.len() {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_ARITY_MISMATCH",
                    OvenVerdict::Raw,
                    span,
                    format!(
                        "struct constructor `{struct_name}` expects {} field(s), got {}",
                        fields.len(),
                        args.len()
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError),
            );
            return;
        }
        for (idx, (arg, (fname, expected_ty))) in args.iter().zip(fields.iter()).enumerate() {
            let actual_ty = arg_tys.get(idx).unwrap_or(&CanonType::Any);
            check_value_against_expected(
                &arg.value.node,
                arg.value.span,
                actual_ty,
                expected_ty,
                &format!("field '{fname}' of struct `{struct_name}`"),
                diags,
            );
        }
        return;
    }

    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for (idx, arg) in args.iter().enumerate() {
        let Some(fname) = arg.name.as_deref() else {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_MISMATCH",
                    OvenVerdict::Raw,
                    arg.value.span,
                    format!("struct literal `{struct_name}` cannot mix positional and named fields"),
                )
                .with_cause(BurnCause::SyntaxOrTypeError),
            );
            continue;
        };
        if !seen.insert(fname) {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_MISMATCH",
                    OvenVerdict::Raw,
                    arg.value.span,
                    format!("duplicate field '{fname}' in struct literal `{struct_name}`"),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair(format!("Keep only one '{fname}: ...' entry in `{struct_name} {{ ... }}`.")),
            );
            continue;
        }
        let Some((_, expected_ty)) = fields.iter().find(|(n, _)| n == fname) else {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_MISMATCH",
                    OvenVerdict::Raw,
                    arg.value.span,
                    format!("unknown field '{fname}' in struct literal `{struct_name}`"),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair(format!("Remove unknown field '{fname}' from `{struct_name} {{ ... }}`.")),
            );
            continue;
        };
        let actual_ty = arg_tys.get(idx).unwrap_or(&CanonType::Any);
        check_value_against_expected(
            &arg.value.node,
            arg.value.span,
            actual_ty,
            expected_ty,
            &format!("field '{fname}' of struct `{struct_name}`"),
            diags,
        );
    }
    let missing: Vec<&str> = fields
        .iter()
        .map(|(n, _)| n.as_str())
        .filter(|n| !seen.contains(n))
        .collect();
    if !missing.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!(
                    "struct literal `{struct_name}` is missing required field(s): [{}]",
                    missing.join(", ")
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Supply all declared fields of `{struct_name}`: [{}].",
                missing.join(", ")
            )),
        );
    }
}

pub(super) fn param_names_of_sig(sig: &FnSig) -> Vec<String> {
    sig.params.iter().map(|(n, _, _)| n.clone()).collect()
}

fn resolve_arg_param_idx(arg: &CallArg, pnames: &[String], pos_idx: &mut usize) -> Option<usize> {
    if let Some(name) = &arg.name {
        pnames.iter().position(|p| p == name)
    } else {
        let idx = *pos_idx;
        *pos_idx += 1;
        (idx < pnames.len()).then_some(idx)
    }
}

pub(super) fn instantiate_passthrough(pnames: &[String], direct: &[usize], tuple: &[Vec<usize>], args: &[CallArg], arg_vals: &[PassthroughVal]) -> PassthroughVal {
    if direct.is_empty() && tuple.iter().all(Vec::is_empty) { return PassthroughVal::default(); }
    let (mut out, mut pos_idx) = (PassthroughVal::default(), 0usize);
    for (a_idx, arg) in args.iter().enumerate() {
        let (Some(p_idx), Some(aval)) = (resolve_arg_param_idx(arg, pnames, &mut pos_idx), arg_vals.get(a_idx)) else { continue };
        if direct.contains(&p_idx) { out.merge_from(aval); }
        for (t_idx, slot) in tuple.iter().enumerate() {
            if slot.contains(&p_idx) && !aval.direct.is_empty() {
                if out.tuple.len() < tuple.len() { out.tuple.resize_with(tuple.len(), BTreeSet::new); }
                out.tuple[t_idx].extend(aval.direct.iter().copied());
            }
        }
    }
    out
}

pub(super) fn apply_passthrough_to_ret(base_ret: &CanonType, pnames: &[String], direct: &[usize], tuple: &[Vec<usize>], args: &[CallArg], arg_tys: &[CanonType]) -> CanonType {
    if direct.is_empty() && tuple.iter().all(Vec::is_empty) { return base_ret.clone(); }
    let join_indices = |indices: &[usize]| -> CanonType {
        let (mut pos_idx, mut joined): (usize, Option<CanonType>) = (0, None);
        for (a_idx, arg) in args.iter().enumerate() {
            if let Some(p_idx) = resolve_arg_param_idx(arg, pnames, &mut pos_idx) {
                if indices.contains(&p_idx) {
                    let a_ty = arg_tys.get(a_idx).cloned().unwrap_or(CanonType::Any);
                    joined = Some(match joined { None => a_ty, Some(prev) => join_inferred_types(prev, a_ty) });
                }
            }
        }
        joined.unwrap_or(CanonType::Any)
    };
    match base_ret {
        CanonType::Any if !direct.is_empty() => join_indices(direct),
        CanonType::Any => CanonType::Tuple(tuple.iter().map(|s| join_indices(s)).collect()),
        CanonType::Tuple(elems) if !tuple.is_empty() => CanonType::Tuple(
            elems.iter().enumerate().map(|(i, e)| {
                if matches!(e, CanonType::Any) {
                    tuple.get(i).filter(|s| !s.is_empty()).map(|s| join_indices(s)).unwrap_or_else(|| e.clone())
                } else { e.clone() }
            }).collect(),
        ),
        _ => base_ret.clone(),
    }
}

pub(super) fn resolve_call_ret_with_passthrough(sig: &FnSig, passthrough: Option<&[usize]>, tuple_pt: Option<&[Vec<usize>]>, args: &[CallArg], arg_tys: &[CanonType]) -> CanonType {
    if !matches!(sig.ret, CanonType::Any) { return sig.ret.clone(); }
    apply_passthrough_to_ret(&sig.ret, &param_names_of_sig(sig), passthrough.unwrap_or(&[]), tuple_pt.unwrap_or(&[]), args, arg_tys)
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
