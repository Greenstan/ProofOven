use std::collections::BTreeSet;

use proofoven_syntax::{Attr, Expr};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use super::rational::eval_positive_rational;
use super::registry::{
    AttrArgSchema, AttrSpec, ALLOWED_DEVICE_TARGETS, ALLOWED_LATEX_KEYS, ALLOWED_ROLE_KEYS,
};
use super::validate::{suggest_closest, validate_allow_args};

pub(super) fn validate_attr_args(
    spec: &AttrSpec,
    attr: &Attr,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> bool {
    match spec.arg_schema {
        AttrArgSchema::NoArgs => {
            if !attr.args.is_empty() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' takes no arguments, found {}",
                            spec.name,
                            attr.args.len()
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Write '@{}' without arguments.", spec.name)),
                );
                return false;
            }
            true
        }
        AttrArgSchema::AllowTags => validate_allow_args(&attr.args, attr.span, diags),
        AttrArgSchema::DeviceTarget => {
            if attr.args.len() != 1 || attr.args[0].name.is_some() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@device' expects exactly 1 positional target argument ({})",
                            ALLOWED_DEVICE_TARGETS.join(" | ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use one of: @device(cpu), @device(gpu), @device(auto), @device(simd)."),
                );
                return false;
            }
            let arg = &attr.args[0];
            let target_str = match &arg.value.node {
                Expr::Ident(s) | Expr::Str(s) => Some(s.as_str()),
                _ => None,
            };
            match target_str {
                Some(s)
                    if ALLOWED_DEVICE_TARGETS
                        .iter()
                        .any(|allowed| allowed.eq_ignore_ascii_case(s)) =>
                {
                    true
                }
                Some(bad) => {
                    let mut diag = DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        arg.value.span,
                        format!(
                            "invalid @device target '{bad}'; expected one of: {}",
                            ALLOWED_DEVICE_TARGETS.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError);
                    if let Some(sugg) =
                        suggest_closest(&bad.to_ascii_lowercase(), ALLOWED_DEVICE_TARGETS.iter().copied())
                    {
                        diag = diag.with_repair(format!("Did you mean '@device({sugg})'?"));
                    } else {
                        diag = diag.with_repair(format!(
                            "Use one of: {}.",
                            ALLOWED_DEVICE_TARGETS.join(", ")
                        ));
                    }
                    diags.push(diag);
                    false
                }
                None => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!(
                                "invalid @device argument; expected identifier or string in ({})",
                                ALLOWED_DEVICE_TARGETS.join(" | ")
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Use one of: @device(cpu), @device(gpu), @device(auto), @device(simd)."),
                    );
                    false
                }
            }
        }
        AttrArgSchema::LatexOptions => {
            let mut ok = true;
            let mut seen_keys = BTreeSet::new();
            for arg in &attr.args {
                let Some(key) = arg.name.as_deref() else {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!(
                                "@latex expects named arguments ({}), found positional argument",
                                ALLOWED_LATEX_KEYS.join(", ")
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Example: @latex(fig = \"fig:my-proto\", style = \"cryptocode\")."),
                    );
                    ok = false;
                    continue;
                };
                if !ALLOWED_LATEX_KEYS.contains(&key) {
                    let mut diag = DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        arg.value.span,
                        format!(
                            "unknown @latex option '{key}'; allowed options: {}",
                            ALLOWED_LATEX_KEYS.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError);
                    if let Some(sugg) = suggest_closest(key, ALLOWED_LATEX_KEYS.iter().copied()) {
                        diag = diag.with_repair(format!("Did you mean '{sugg} = ...'?"));
                    }
                    diags.push(diag);
                    ok = false;
                    continue;
                }
                if !seen_keys.insert(key.to_string()) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!("duplicate @latex option '{key}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                    ok = false;
                    continue;
                }
                let val_ok = matches!(&arg.value.node, Expr::Str(_) | Expr::Ident(_));
                if !val_ok {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!("@latex option '{key}' expects a string value"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!("Pass a string literal, e.g. @latex({key} = \"...\").")),
                    );
                    ok = false;
                }
            }
            ok
        }
        AttrArgSchema::OptionalPositiveInt => {
            if attr.args.is_empty() {
                return true;
            }
            if attr.args.len() != 1 || attr.args[0].name.is_some() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' expects 0 or 1 positive integer argument",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Example: @{}(256).", spec.name)),
                );
                return false;
            }
            match attr.args[0].value.node {
                Expr::Int(v) if v > 0 => true,
                _ => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            attr.args[0].value.span,
                            format!(
                                "attribute '@{}' argument must be a positive integer (> 0)",
                                spec.name
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!("Pass an integer > 0, e.g. @{}(1) or @{}(256).", spec.name, spec.name)),
                    );
                    false
                }
            }
        }
        AttrArgSchema::NonNegativeInt => {
            if attr.args.len() != 1 || attr.args[0].name.is_some() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' expects a single non-negative 64-bit integer argument",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Example: [{} = 0xC0FFEE].", spec.name)),
                );
                return false;
            }
            let valid = match &attr.args[0].value.node {
                Expr::Int(v) => *v >= 0 && u64::try_from(*v).is_ok(),
                Expr::BigInt(s) => {
                    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                        u64::from_str_radix(hex, 16).is_ok()
                    } else {
                        s.parse::<u64>().is_ok()
                    }
                }
                _ => false,
            };
            if !valid {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.args[0].value.span,
                        format!(
                            "attribute '@{}' argument must be a non-negative 64-bit integer",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Example: [{} = 0xC0FFEE].", spec.name)),
                );
                return false;
            }
            true
        }
        AttrArgSchema::SingleExpr => {
            if attr.args.len() != 1 || attr.args[0].name.is_some() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' expects exactly 1 positional expression argument",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
                return false;
            }
            true
        }
        AttrArgSchema::Roles => {
            if attr.args.is_empty() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        "@roles requires at least one named role binding (e.g. msg = \"pt\", ct = [\"c1\", \"c2\"])",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Specify one or more of: {}.",
                        ALLOWED_ROLE_KEYS.join(", ")
                    )),
                );
                return false;
            }
            let mut ok = true;
            let mut seen_keys = BTreeSet::new();
            for arg in &attr.args {
                let Some(key) = arg.name.as_deref() else {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            "@roles arguments must be named (e.g. msg = \"pt\", key = \"k\", ct = [\"c1\", \"c2\"])",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                    ok = false;
                    continue;
                };
                if !ALLOWED_ROLE_KEYS.contains(&key) {
                    let mut diag = DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        arg.value.span,
                        format!(
                            "unknown @roles key '{key}'; allowed roles: {}",
                            ALLOWED_ROLE_KEYS.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError);
                    if let Some(sugg) = suggest_closest(key, ALLOWED_ROLE_KEYS.iter().copied()) {
                        diag = diag.with_repair(format!("Did you mean '{sugg} = ...'?"));
                    }
                    diags.push(diag);
                    ok = false;
                    continue;
                }
                if !seen_keys.insert(key.to_string()) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!("duplicate @roles binding '{key}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                    ok = false;
                    continue;
                }
                let value_valid = match &arg.value.node {
                    Expr::Str(s) => !s.is_empty(),
                    Expr::List(elems) => {
                        !elems.is_empty()
                            && elems
                                .iter()
                                .all(|e| matches!(&e.node, Expr::Str(s) if !s.is_empty()))
                    }
                    _ => false,
                };
                if !value_valid {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!(
                                "@roles binding '{key}' must be a non-empty string or non-empty list of strings"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Example: @roles({key} = \"param\") or @roles({key} = [\"p1\", \"p2\"])."
                        )),
                    );
                    ok = false;
                }
            }
            ok
        }
        AttrArgSchema::CorrectnessDelta => {
            if attr.args.len() != 1 || attr.args[0].name.as_deref() != Some("delta") {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        "@correctness expects a single named argument `delta = <exact positive rational>`",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Example: @correctness(delta = 2^-128) or @correctness(delta = 1 / 1024)."),
                );
                return false;
            }
            let val = &attr.args[0].value;
            match eval_positive_rational(&val.node) {
                Ok(rat) if rat.is_strictly_less_than_one() => true,
                Ok(_) => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            val.span,
                            "invalid @correctness(delta = ...) value: failure probability delta must be strictly less than 1 (0 < delta < 1)",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Provide an exact probability strictly in (0, 1) such as `2^-128` or `1 / 1024`.",
                        ),
                    );
                    false
                }
                Err(reason) => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            val.span,
                            format!("invalid @correctness(delta = ...) value: {reason}"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Provide an exact rational in (0, 1) such as `2^-128` or `1 / 1024` (never a float).",
                        ),
                    );
                    false
                }
            }
        }
        AttrArgSchema::AutoTestTrials => {
            if attr.args.len() != 1 || attr.args[0].name.as_deref() != Some("trials") {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        "@auto_test expects a single named argument `trials = <Int > 0>`",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Example: @auto_test(trials = 1000)."),
                );
                return false;
            }
            let val = &attr.args[0].value;
            match val.node {
                Expr::Int(n) if n > 0 => true,
                _ => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            val.span,
                            "@auto_test(trials = ...) requires an integer strictly greater than 0",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Pass a positive integer, e.g. @auto_test(trials = 1000)."),
                    );
                    false
                }
            }
        }
        AttrArgSchema::SingleIdent => {
            if attr.args.len() != 1
                || attr.args[0].name.is_some()
                || !matches!(&attr.args[0].value.node, Expr::Ident(_))
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' expects exactly 1 positional function identifier argument",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Example: @{}(enc).", spec.name)),
                );
                return false;
            }
            true
        }
    }
}
