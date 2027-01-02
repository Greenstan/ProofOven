use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Attr, CallArg, Expr, Span, Spanned, TopDecl};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::types::TypedIr;

use super::registry::{
    is_valid_allow_tag, lookup_attr, AttrStatus, AttrTarget, ALLOWED_ALLOW_TAGS, ATTR_REGISTRY,
};
use super::unattached::validate_unattached_allow_attrs;
use super::validate_args::validate_attr_args;

// ---------------------------------------------------------------------------
// Public static validator entry point
// ---------------------------------------------------------------------------

/// Validate all attributes across declarations and file-level `@allow(...)` headers.
pub fn check_attributes(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut seen_spans: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut scheme_method_roles: BTreeMap<(usize, usize), &str> = BTreeMap::new();
    for scheme in &ir.schemes {
        for method in &scheme.methods {
            if !method.is_alias && method.alias_target.is_none() {
                if let Some(role) = method.role_key.as_deref() {
                    scheme_method_roles.insert((method.span.start, method.span.end), role);
                }
            }
        }
    }

    for decl in decls {
        for param in decl_params(&decl.node) {
            let mut seen_names: BTreeSet<&str> = BTreeSet::new();
            let mut seen_groups: BTreeSet<&'static str> = BTreeSet::new();
            for attr in &param.attrs {
                seen_spans.insert((attr.span.start, attr.span.end));
                validate_attr(attr, AttrTarget::PARAM, "param", diags);
                check_attr_conflicts(attr, &mut seen_names, &mut seen_groups, None, None, diags);
            }
        }
        let Some((attrs, target, target_label)) = decl_attrs_and_target(&decl.node) else {
            continue;
        };
        let (role_params, scheme_role): (Option<&[proofoven_syntax::Param]>, Option<&str>) =
            match &decl.node {
                TopDecl::Fn { params, .. } => (
                    Some(params.as_slice()),
                    scheme_method_roles
                        .get(&(decl.span.start, decl.span.end))
                        .copied(),
                ),
                TopDecl::Oracle { params, .. } => (Some(params.as_slice()), None),
                _ => (None, None),
            };
        let mut seen_names: BTreeSet<&str> = BTreeSet::new();
        let mut seen_groups: BTreeSet<&'static str> = BTreeSet::new();
        for attr in attrs {
            seen_spans.insert((attr.span.start, attr.span.end));
            validate_attr(attr, target, target_label, diags);
            check_attr_conflicts(
                attr,
                &mut seen_names,
                &mut seen_groups,
                role_params,
                scheme_role,
                diags,
            );
        }
    }

    // Validate leading `@allow(...)` / `[allow(...)]` attributes that precede AST nodes
    // without an `attrs` field (`level`, `import`, `const`, `field`, `secparam`, `type`).
    validate_unattached_allow_attrs(&ir.ast.source, &seen_spans, diags);
}

fn decl_params(decl: &TopDecl) -> Vec<&proofoven_syntax::Param> {
    match decl {
        TopDecl::Module { params, .. }
        | TopDecl::TypeAlias { params, .. }
        | TopDecl::Algebra { params, .. }
        | TopDecl::Scheme { params, .. }
        | TopDecl::Oracle { params, .. }
        | TopDecl::Assumption { params, .. }
        | TopDecl::Reduction { params, .. }
        | TopDecl::Functionality { params, .. }
        | TopDecl::Protocol { params, .. }
        | TopDecl::Game { params, .. }
        | TopDecl::Fn { params, .. }
        | TopDecl::Sketch { params, .. }
        | TopDecl::Lemma { params, .. }
        | TopDecl::Theorem { params, .. } => params.iter().collect(),
        TopDecl::SBox { param, .. } => vec![param],
        TopDecl::Stub { params, constraints, .. } => params
            .iter()
            .chain(constraints.laws.iter().flat_map(|l| l.params.iter()))
            .collect(),
        TopDecl::ZkTx { public_params, private_params, .. } => {
            public_params.iter().chain(private_params.iter()).collect()
        }
        _ => Vec::new(),
    }
}

fn decl_attrs_and_target(decl: &TopDecl) -> Option<(&[Attr], AttrTarget, &'static str)> {
    match decl {
        TopDecl::Level(_)
        | TopDecl::Import(_)
        | TopDecl::SecParam { .. }
        | TopDecl::Const { .. }
        | TopDecl::TypeAlias { .. }
        | TopDecl::Refine { .. }
        | TopDecl::Stmt(_) => None,
        TopDecl::Module { attrs, .. } => Some((attrs, AttrTarget::MODULE, "module")),
        TopDecl::Struct { attrs, .. } => Some((attrs, AttrTarget::STRUCT, "struct")),
        TopDecl::Enum { attrs, .. } => Some((attrs, AttrTarget::ENUM, "enum")),
        TopDecl::Algebra { attrs, .. } => Some((attrs, AttrTarget::ALGEBRA, "algebra")),
        TopDecl::SBox { attrs, .. } => Some((attrs, AttrTarget::SBOX, "sbox")),
        TopDecl::Scheme { attrs, .. } => Some((attrs, AttrTarget::SCHEME, "scheme")),
        TopDecl::SchemeAlias { attrs, .. } => Some((attrs, AttrTarget::FN, "scheme member")),
        TopDecl::Impl { attrs, .. } => Some((attrs, AttrTarget::IMPL, "impl")),
        TopDecl::Stub { attrs, .. } => Some((attrs, AttrTarget::STUB, "stub")),
        TopDecl::Oracle { attrs, .. } => Some((attrs, AttrTarget::ORACLE, "oracle")),
        TopDecl::Assumption { attrs, .. } => Some((attrs, AttrTarget::ASSUMPTION, "assumption")),
        TopDecl::Reduction { attrs, .. } => Some((attrs, AttrTarget::REDUCTION, "reduction")),
        TopDecl::Functionality { attrs, .. } => {
            Some((attrs, AttrTarget::FUNCTIONALITY, "functionality"))
        }
        TopDecl::Protocol { attrs, .. } => Some((attrs, AttrTarget::PROTOCOL, "protocol")),
        TopDecl::ZkTx { attrs, .. } => Some((attrs, AttrTarget::ZK_TX, "zk_tx")),
        TopDecl::Game { attrs, .. } => Some((attrs, AttrTarget::GAME, "game")),
        TopDecl::Simulator { attrs, .. } => Some((attrs, AttrTarget::SIMULATOR, "simulator")),
        TopDecl::Scenario { attrs, .. } => Some((attrs, AttrTarget::SCENARIO, "scenario")),
        TopDecl::Detector { attrs, .. } => Some((attrs, AttrTarget::DETECTOR, "detector")),
        TopDecl::AttackModel { attrs, .. } => {
            Some((attrs, AttrTarget::ATTACK_MODEL, "attack_model"))
        }
        TopDecl::Test { attrs, .. } => Some((attrs, AttrTarget::TEST, "test")),
        TopDecl::Property { attrs, .. } => Some((attrs, AttrTarget::PROPERTY, "property")),
        TopDecl::Bench { attrs, .. } => Some((attrs, AttrTarget::BENCH, "bench")),
        TopDecl::Fn { attrs, .. } => Some((attrs, AttrTarget::FN, "fn")),
        TopDecl::Sketch { attrs, .. } => Some((attrs, AttrTarget::SKETCH, "sketch")),
        TopDecl::Lemma { attrs, .. } => Some((attrs, AttrTarget::LEMMA, "lemma")),
        TopDecl::Theorem { attrs, .. } => Some((attrs, AttrTarget::THEOREM, "theorem")),
    }
}

fn attr_canonical_group(name: &str) -> Option<&'static str> {
    match name {
        "allow" => None,
        "constant_time" | "ct" => Some("constant_time"),
        "max_concurrency" | "concurrency" | "parallel_sessions" => Some("max_concurrency"),
        "concurrent" | "ros_exposed" => Some("concurrent"),
        "sequential" | "single_session" => Some("sequential"),
        "circuit" | "zk" | "zk_circuit" => Some("circuit"),
        "secret" => Some("secret"),
        "device" => Some("device"),
        "latex" => Some("latex"),
        "r1cs" => Some("r1cs"),
        "plonk" => Some("plonk"),
        "ddt" => Some("ddt"),
        "lat" => Some("lat"),
        "seed" => Some("seed"),
        "one_way" => Some("one_way"),
        "roles" => Some("roles"),
        "correctness" => Some("correctness"),
        "auto_test" => Some("auto_test"),
        "no_auto_test" => Some("no_auto_test"),
        "inverse" => Some("inverse"),
        _ => None,
    }
}

fn check_attr_conflicts<'a>(
    attr: &'a Attr,
    seen_names: &mut BTreeSet<&'a str>,
    seen_groups: &mut BTreeSet<&'static str>,
    fn_params: Option<&[proofoven_syntax::Param]>,
    scheme_role: Option<&str>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(group) = attr_canonical_group(&attr.name) else {
        return;
    };
    if !seen_names.insert(attr.name.as_str()) {
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_ARG",
                OvenVerdict::Raw,
                attr.span,
                format!("duplicate attribute '@{}' on the same declaration", attr.name),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!("Remove the duplicate '@{}'.", attr.name)),
        );
        return;
    }
    seen_groups.insert(group);
    const CONFLICTS: &[(&str, &str)] = &[
        ("auto_test", "no_auto_test"),
        ("concurrent", "sequential"),
        ("one_way", "inverse"),
    ];
    for &(a, b) in CONFLICTS {
        let other = if group == a {
            Some(b)
        } else if group == b {
            Some(a)
        } else {
            None
        };
        if let Some(conflict) = other {
            if seen_groups.contains(conflict) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "contradictory attributes '@{}' and '@{conflict}' cannot appear on the same declaration",
                            attr.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Remove either '@{}' or '@{conflict}'.",
                        attr.name
                    )),
                );
            }
        }
    }
    if attr.name == "roles" {
        if let Some(params) = fn_params {
            let param_names: BTreeSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
            for arg in &attr.args {
                let Some(key) = arg.name.as_deref() else {
                    continue;
                };
                // On free functions, output-role keys (`ct`, `tag`, `sig`, `pk`, `sk`, `ss`)
                // name return positions; inside `scheme` methods, validate keys that occupy
                // input parameter positions for the method's canonical role (`ir.schemes`).
                if !is_role_param_key(key, scheme_role) {
                    continue;
                }
                match &arg.value.node {
                    Expr::Str(p) if !p.is_empty() && !param_names.contains(p.as_str()) => {
                        emit_unknown_role_param(key, p, arg.value.span, diags);
                    }
                    Expr::List(elems) => {
                        for e in elems {
                            if let Expr::Str(p) = &e.node {
                                if !p.is_empty() && !param_names.contains(p.as_str()) {
                                    emit_unknown_role_param(key, p, e.span, diags);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn is_role_param_key(key: &str, scheme_role: Option<&str>) -> bool {
    if matches!(key, "msg" | "key" | "nonce" | "iv" | "aad" | "pad") {
        return true;
    }
    match scheme_role {
        Some("encrypt" | "encapsulate") => key == "pk",
        Some("decrypt") => matches!(key, "sk" | "ct" | "tag"),
        Some("decapsulate") => matches!(key, "sk" | "ct"),
        Some("sign") => key == "sk",
        Some("verify") => matches!(key, "pk" | "sig" | "tag" | "ct"),
        Some("open") => matches!(key, "ct" | "tag"),
        Some("decode") => key == "ct",
        _ => false,
    }
}

fn emit_unknown_role_param(
    role_key: &str,
    param_name: &str,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    diags.push(
        DiagnosticEnvelope::error(
            "E_ATTR_INVALID_ARG",
            OvenVerdict::Raw,
            span,
            format!(
                "@roles({role_key} = \"{param_name}\") references unknown parameter '{param_name}'"
            ),
        )
        .with_cause(BurnCause::SyntaxOrTypeError)
        .with_repair(format!(
            "Replace '{param_name}' with one of the function's declared parameter names."
        )),
    );
}

fn validate_attr(
    attr: &Attr,
    target: AttrTarget,
    target_label: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(spec) = lookup_attr(&attr.name) else {
        let mut diag = DiagnosticEnvelope::error(
            "E_UNKNOWN_ATTR",
            OvenVerdict::Raw,
            attr.span,
            format!("unknown attribute '@{}'", attr.name),
        )
        .with_cause(BurnCause::SyntaxOrTypeError);

        if let Some(suggestion) = suggest_closest(&attr.name, ATTR_REGISTRY.iter().map(|s| s.name))
        {
            diag = diag.with_repair(format!("Did you mean '@{suggestion}'?"));
        } else {
            let names: Vec<&str> = ATTR_REGISTRY.iter().map(|s| s.name).collect();
            diag = diag.with_repair(format!(
                "Remove '@{}' or use a registered attribute ({}).",
                attr.name,
                names.join(", ")
            ));
        }
        diags.push(diag);
        return;
    };

    if !spec.targets.contains(target) {
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_TARGET",
                OvenVerdict::Raw,
                attr.span,
                format!(
                    "attribute '@{}' is not valid on a `{}` declaration (allowed targets: {})",
                    spec.name,
                    target_label,
                    spec.targets.describe()
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Move '@{}' onto one of: {}.",
                spec.name,
                spec.targets.describe()
            )),
        );
        return;
    }

    // Validate argument schema BEFORE checking Reserved status so malformed reserved
    // attributes (e.g. `@auto_test(trials = 0)`, `@correctness(delta = 0.01)`) report
    // `E_ATTR_INVALID_ARG` rather than `E_UNIMPLEMENTED_ATTR`.
    if !validate_attr_args(spec, attr, diags) {
        return;
    }

    match spec.status {
        AttrStatus::Active => {}
        AttrStatus::Reserved { step } => {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_UNIMPLEMENTED_ATTR",
                    OvenVerdict::Underbaked,
                    attr.span,
                    format!(
                        "attribute '@{}' is recognized and reserved for {}, and is not yet active",
                        spec.name, step
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Remove '@{}' until {} lands.",
                    spec.name, step
                )),
            );
        }
        AttrStatus::Deprecated => {
            // No attributes currently carry `AttrStatus::Deprecated`; when one is
            // deprecated, register its warning code in `diag_registry.rs` first.
        }
    }
}

pub(super) fn validate_allow_args(
    args: &[CallArg],
    attr_span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> bool {
    if args.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_ARG",
                OvenVerdict::Raw,
                attr_span,
                "@allow(...) requires at least one allow tag",
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Use one of: {}.",
                ALLOWED_ALLOW_TAGS.join(", ")
            )),
        );
        return false;
    }
    let mut ok = true;
    for arg in args {
        if arg.name.is_some() {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_ATTR_INVALID_ARG",
                    OvenVerdict::Raw,
                    arg.value.span,
                    "@allow(...) takes positional tag names, not named arguments",
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair("Example: @allow(legacy_primitive)."),
            );
            ok = false;
            continue;
        }
        match &arg.value.node {
            Expr::Ident(tag) | Expr::Str(tag) => {
                if !is_valid_allow_tag(tag) {
                    emit_unknown_allow_tag(tag, arg.value.span, diags);
                    ok = false;
                }
            }
            _ => {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        arg.value.span,
                        "@allow(...) expects an identifier tag from the closed allow-tag set",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Valid tags: {}.",
                        ALLOWED_ALLOW_TAGS.join(", ")
                    )),
                );
                ok = false;
            }
        }
    }
    ok
}

pub(super) fn emit_unknown_allow_tag(tag: &str, span: Span, diags: &mut Vec<DiagnosticEnvelope>) {
    let mut diag = DiagnosticEnvelope::error(
        "E_ATTR_INVALID_ARG",
        OvenVerdict::Raw,
        span,
        format!("unknown @allow tag '{tag}'"),
    )
    .with_cause(BurnCause::SyntaxOrTypeError);
    if let Some(sugg) = suggest_closest(tag, ALLOWED_ALLOW_TAGS.iter().copied()) {
        diag = diag.with_repair(format!("Did you mean '@allow({sugg})'?"));
    } else {
        diag = diag.with_repair(format!(
            "Valid @allow tags: {}.",
            ALLOWED_ALLOW_TAGS.join(", ")
        ));
    }
    diags.push(diag);
}

// ---------------------------------------------------------------------------
// Did-you-mean suggestion helper (Levenshtein edit distance)
// ---------------------------------------------------------------------------

pub(super) fn suggest_closest<'a>(
    needle: &str,
    candidates: impl IntoIterator<Item = &'a str>,
) -> Option<&'a str> {
    let n_low = needle.to_ascii_lowercase();
    let max_dist = match n_low.len() {
        0..=2 => 1,
        3..=5 => 2,
        _ => 3,
    };
    let mut best: Option<(&'a str, usize)> = None;
    for cand in candidates {
        let dist = levenshtein(&n_low, &cand.to_ascii_lowercase());
        if dist <= max_dist && best.is_none_or(|(_, b_dist)| dist < b_dist) {
            best = Some((cand, dist));
        }
    }
    best.map(|(s, _)| s)
}

fn levenshtein(a: &str, b: &str) -> usize {
    let a_chars: Vec<char> = a.chars().collect();
    let b_chars: Vec<char> = b.chars().collect();
    let m = a_chars.len();
    let n = b_chars.len();
    if m == 0 {
        return n;
    }
    if n == 0 {
        return m;
    }
    let mut prev: Vec<usize> = (0..=n).collect();
    let mut curr = vec![0usize; n + 1];
    for i in 1..=m {
        curr[0] = i;
        for j in 1..=n {
            let cost = usize::from(a_chars[i - 1] != b_chars[j - 1]);
            curr[j] = (prev[j] + 1).min(curr[j - 1] + 1).min(prev[j - 1] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[n]
}
