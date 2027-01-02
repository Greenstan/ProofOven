use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::type_canon::{CanonType, ModSpec, TypeAliasTable, canonicalize_type, eval_const_i128};

use super::imports_and_scope::collect_scope_declared_names;
use super::names_walk::check_names_in_expr;
use super::prelude_builtins::PRELUDE_BUILTINS;

const MAX_STATIC_BITS: i128 = 1_048_576;
const MAX_STATIC_WORD_BITS: i128 = 65_536;

fn is_small_prime_u128(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    if n <= 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut d: u128 = 5;
    while d.saturating_mul(d) <= n {
        if n % d == 0 || n % (d + 2) == 0 {
            return false;
        }
        d += 6;
        if d > 100_000 {
            // Avoid slow trial division on huge cryptographic prime literals.
            return true;
        }
    }
    true
}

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
            | "Tuple"
            | "Option"
            | "Result"
            | "Group"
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
            | "SymEnc"
            | "AEAD"
            | "PKE"
            | "KEM"
            | "MAC"
            | "DigitalSignature"
            | "Sig"
            | "Hash"
            | "Codec"
            | "BlockCipher"
            | "PRF"
            | "PRP"
            | "StreamCipher"
            | "KDF"
            | "ZKP"
            | "adversary"
            | "Adversary"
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

fn collect_module_type_members(
    items: &[Spanned<TopDecl>],
    out: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for item in items {
        if let TopDecl::Module { name, body, .. }
        | TopDecl::Scheme { name, body, .. }
        | TopDecl::Algebra { name, body, .. } = &item.node
        {
            let mut members = BTreeSet::new();
            for sub in body {
                match &sub.node {
                    TopDecl::TypeAlias { name: n, .. }
                    | TopDecl::Struct { name: n, .. }
                    | TopDecl::Enum { name: n, .. }
                    | TopDecl::Algebra { name: n, .. }
                    | TopDecl::Module { name: n, .. }
                    | TopDecl::Scheme { name: n, .. } => {
                        members.insert(n.clone());
                    }
                    _ => {}
                }
            }
            if matches!(item.node, TopDecl::Algebra { .. }) {
                members.insert("Elem".to_string());
                members.insert("Scalar".to_string());
                members.insert("Point".to_string());
            }
            out.insert(name.clone(), members);
            collect_module_type_members(body, out);
        }
    }
}

fn check_type_params_valid(
    ty: &TypeExpr,
    span: Span,
    owner_desc: &str,
    scope: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match ty {
        TypeExpr::Bits(Some(e)) => {
            check_width_expr_valid(&e.node, e.span, "Bits", owner_desc, scope, diags);
        }
        TypeExpr::Word(e) => {
            check_width_expr_valid(&e.node, e.span, "Word", owner_desc, scope, diags);
        }
        TypeExpr::Named { path, args } => {
            let last = path.last().map(String::as_str).unwrap_or("");
            if path.len() == 1 && matches!(last, "Bits" | "BitVec" | "Word") {
                if let Some(TypeArg::Expr(e)) = args.first() {
                    check_width_expr_valid(&e.node, e.span, last, owner_desc, scope, diags);
                }
            } else if path.len() == 1 && last == "Z" {
                if let Some(TypeArg::Expr(e)) = args.first() {
                    if let Some(val) = eval_const_i128(&e.node) {
                        if val <= 1 {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    e.span,
                                    format!("{owner_desc} uses invalid modulus `Z({val})` (modulus must be >= 2)"),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair("Use an integer modulus >= 2 (e.g. `Z(17)`)."),
                            );
                        }
                    }
                }
            } else if path.len() == 1 && last == "F" {
                if let Some(TypeArg::Expr(e)) = args.first() {
                    if let Some(val) = eval_const_i128(&e.node) {
                        if val <= 1 || !is_small_prime_u128(val as u128) {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    e.span,
                                    format!("{owner_desc} uses invalid prime field `F({val})` (modulus must be a prime >= 2; use `GF(...)` for extension fields)"),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair("Use a prime modulus for `F(p)` or `GF(p^k)` for prime-power fields."),
                            );
                        }
                    }
                }
            }
            for arg in args {
                match arg {
                    TypeArg::Type(t) => check_type_params_valid(t, span, owner_desc, scope, diags),
                    TypeArg::Named { value, .. } => {
                        if let TypeArg::Type(t) = value.as_ref() {
                            check_type_params_valid(t, span, owner_desc, scope, diags);
                        }
                    }
                    TypeArg::Expr(_) | TypeArg::Star => {}
                }
            }
        }
        TypeExpr::Array { elem, len } => {
            check_type_params_valid(elem, span, owner_desc, scope, diags);
            if let Some(e) = len {
                if let Some(val) = eval_const_i128(&e.node) {
                    if val < 0 {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                e.span,
                                format!("{owner_desc} has negative array length `{val}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError),
                        );
                    }
                }
            }
        }
        TypeExpr::Tuple(xs) => {
            for x in xs {
                check_type_params_valid(x, span, owner_desc, scope, diags);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                check_type_params_valid(p, span, owner_desc, scope, diags);
            }
            check_type_params_valid(ret, span, owner_desc, scope, diags);
        }
        TypeExpr::Circuit { input, output } => {
            check_type_params_valid(input, span, owner_desc, scope, diags);
            check_type_params_valid(output, span, owner_desc, scope, diags);
        }
        TypeExpr::Share { inner, .. } => {
            check_type_params_valid(inner, span, owner_desc, scope, diags);
        }
        TypeExpr::Bits(None) => {}
    }
}

fn check_width_expr_valid(
    expr: &Expr,
    span: Span,
    kind: &str,
    owner_desc: &str,
    scope: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let max_width = if kind == "Word" {
        MAX_STATIC_WORD_BITS
    } else {
        MAX_STATIC_BITS
    };
    if let Some(val) = eval_const_i128(expr) {
        if val <= 0 || val > max_width {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_MISMATCH",
                    OvenVerdict::Raw,
                    span,
                    format!(
                        "{owner_desc} uses invalid width `{kind}({val})` (expected 1..={max_width})"
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair(format!("Use a width between 1 and {max_width}.")),
            );
        }
    } else {
        let empty_locals = BTreeSet::new();
        check_names_in_expr(expr, span, scope, &empty_locals, diags);
    }
}

fn check_type_expr_known(
    ty: &TypeExpr,
    span: Span,
    owner_desc: &str,
    scope: &BTreeSet<String>,
    module_types: &BTreeMap<String, BTreeSet<String>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match ty {
        TypeExpr::Named { path, args } => {
            if let Some(first) = path.first() {
                let full = path.join(".");
                let last = path.last().map(String::as_str).unwrap_or("");
                let known = if path.len() == 1 {
                    is_builtin_type_name(last) || scope.contains(last)
                } else if is_builtin_type_name(&full)
                    || crate::assumptions::lookup_curve_name(&full).is_some()
                {
                    true
                } else if crate::assumptions::lookup_curve_name(first).is_some()
                    && matches!(last, "Point" | "Scalar" | "Elem" | "G1" | "G2" | "GT")
                {
                    true
                } else if let Some(members) = module_types.get(first) {
                    // Kimi:RT-5-10: verify qualified member `M.T` actually exists in `M`.
                    let mut ok = true;
                    let mut cur = members;
                    for seg in &path[1..] {
                        if !cur.contains(seg) {
                            ok = false;
                            break;
                        }
                        if let Some(next_m) = module_types.get(seg) {
                            cur = next_m;
                        }
                    }
                    ok
                } else {
                    // Allow `<Param>.Elem` / `<Param>.Scalar` / `<Param>.Point` when `<Param>` is a
                    // declared algebra/group parameter in scope, NOT an arbitrary type alias.
                    scope.contains(&full)
                        || (path.len() == 2
                            && scope.contains(first)
                            && matches!(last, "Elem" | "Scalar" | "Point"))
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
                    TypeArg::Type(t) => {
                        check_type_expr_known(t, span, owner_desc, scope, module_types, diags);
                    }
                    TypeArg::Named { value, .. } => {
                        if let TypeArg::Type(t) = value.as_ref() {
                            check_type_expr_known(t, span, owner_desc, scope, module_types, diags);
                        }
                    }
                    TypeArg::Expr(_) | TypeArg::Star => {}
                }
            }
        }
        TypeExpr::Array { elem, .. } => {
            check_type_expr_known(elem, span, owner_desc, scope, module_types, diags);
        }
        TypeExpr::Tuple(xs) => {
            for x in xs {
                check_type_expr_known(x, span, owner_desc, scope, module_types, diags);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                check_type_expr_known(p, span, owner_desc, scope, module_types, diags);
            }
            check_type_expr_known(ret, span, owner_desc, scope, module_types, diags);
        }
        TypeExpr::Circuit { input, output } => {
            check_type_expr_known(input, span, owner_desc, scope, module_types, diags);
            check_type_expr_known(output, span, owner_desc, scope, module_types, diags);
        }
        TypeExpr::Share { inner, .. } => {
            check_type_expr_known(inner, span, owner_desc, scope, module_types, diags);
        }
        TypeExpr::Bits(_) | TypeExpr::Word(_) => {}
    }
}

fn collect_type_refs(ty: &TypeExpr, out: &mut Vec<String>) {
    match ty {
        TypeExpr::Named { path, args } => {
            if args.is_empty() && path.len() == 1 {
                out.push(path[0].clone());
            }
            for arg in args {
                if let TypeArg::Type(t) = arg {
                    collect_type_refs(t, out);
                }
            }
        }
        TypeExpr::Tuple(xs) => {
            for x in xs {
                collect_type_refs(x, out);
            }
        }
        TypeExpr::Share { inner, .. } => collect_type_refs(inner, out),
        // Indirect containers (`Array`, `Fn`, `Circuit`) do not make a struct uninhabited.
        TypeExpr::Array { .. }
        | TypeExpr::Fn { .. }
        | TypeExpr::Circuit { .. }
        | TypeExpr::Bits(_)
        | TypeExpr::Word(_) => {}
    }
}

fn collect_alias_refs(ty: &TypeExpr, out: &mut Vec<String>) {
    match ty {
        TypeExpr::Named { path, args } => {
            if args.is_empty() && path.len() == 1 {
                out.push(path[0].clone());
            }
            for arg in args {
                if let TypeArg::Type(t) = arg {
                    collect_alias_refs(t, out);
                }
            }
        }
        TypeExpr::Array { elem, .. } => collect_alias_refs(elem, out),
        TypeExpr::Tuple(xs) => {
            for x in xs {
                collect_alias_refs(x, out);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                collect_alias_refs(p, out);
            }
            collect_alias_refs(ret, out);
        }
        TypeExpr::Circuit { input, output } => {
            collect_alias_refs(input, out);
            collect_alias_refs(output, out);
        }
        TypeExpr::Share { inner, .. } => collect_alias_refs(inner, out),
        TypeExpr::Bits(_) | TypeExpr::Word(_) => {}
    }
}

fn detect_graph_cycles(
    nodes: &BTreeMap<String, (Span, Vec<String>)>,
    kind_label: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut state: BTreeMap<String, u8> = BTreeMap::new(); // 0=unvisited, 1=visiting, 2=done
    for name in nodes.keys() {
        if state.get(name).copied().unwrap_or(0) != 0 {
            continue;
        }
        let mut stack: Vec<(String, usize)> = vec![(name.clone(), 0)];
        state.insert(name.clone(), 1);
        while let Some((cur, idx)) = stack.last_mut() {
            let cur_name = cur.clone();
            let Some((cur_span, edges)) = nodes.get(&cur_name) else {
                state.insert(cur_name, 2);
                stack.pop();
                continue;
            };
            if *idx >= edges.len() {
                state.insert(cur_name, 2);
                stack.pop();
                continue;
            }
            let next = edges[*idx].clone();
            *idx += 1;
            if !nodes.contains_key(&next) {
                continue;
            }
            match state.get(&next).copied().unwrap_or(0) {
                0 => {
                    state.insert(next.clone(), 1);
                    stack.push((next, 0));
                }
                1 => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            *cur_span,
                            format!("{kind_label} '{cur_name}' contains a cycle referencing '{next}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Break the recursive cycle in {kind_label} '{cur_name}'."
                        )),
                    );
                }
                _ => {}
            }
        }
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
    _all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut scope: BTreeSet<String> = PRELUDE_BUILTINS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    collect_scope_declared_names(items, &mut scope);
    let mut module_types: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    collect_module_type_members(items, &mut module_types);
    let aliases = TypeAliasTable::new();
    check_decl_well_formedness_in_scope(level, items, &scope, &module_types, &aliases, diags);
}

fn check_decl_well_formedness_in_scope(
    level: Level,
    items: &[Spanned<TopDecl>],
    scope: &BTreeSet<String>,
    module_types: &BTreeMap<String, BTreeSet<String>>,
    outer_aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let aliases = outer_aliases.clone_with_items(items);

    // R2-CMP-14: detect cyclic type aliases and directly recursive uninhabited structs in this scope.
    let mut alias_graph: BTreeMap<String, (Span, Vec<String>)> = BTreeMap::new();
    let mut struct_graph: BTreeMap<String, (Span, Vec<String>)> = BTreeMap::new();
    for item in items {
        match &item.node {
            TopDecl::TypeAlias {
                name,
                target: Some(ty),
                ..
            } => {
                let mut refs = Vec::new();
                collect_alias_refs(ty, &mut refs);
                alias_graph.insert(name.clone(), (item.span, refs));
            }
            TopDecl::Struct { name, fields, .. } => {
                let mut refs = Vec::new();
                for (_, fty) in fields {
                    collect_type_refs(fty, &mut refs);
                }
                struct_graph.insert(name.clone(), (item.span, refs));
            }
            _ => {}
        }
    }
    detect_graph_cycles(&alias_graph, "cyclic type alias", diags);
    detect_graph_cycles(&struct_graph, "uninhabited directly-recursive struct", diags);

    for item in items {
        match &item.node {
            TopDecl::SecParam {
                name,
                default: Some(expr),
            } => {
                // Kimi:RT-4-18: constant-fold full expressions instead of checking literals only.
                let err_msg = match eval_const_i128(&expr.node) {
                    Some(v) if v <= 0 => Some(format!(
                        "secparam '{name}' must have a positive integer default value, found {v}"
                    )),
                    Some(_) => None,
                    None => Some(format!(
                        "secparam '{name}' default value must be a constant positive integer expression"
                    )),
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
            } => {
                let mut local_scope = scope.clone();
                for p in params {
                    local_scope.insert(p.name.clone());
                }
                let owner = format!("type alias '{name}'");
                check_type_params_valid(ty, item.span, &owner, &local_scope, diags);
                if level != Level::L0 {
                    check_type_expr_known(ty, item.span, &owner, &local_scope, module_types, diags);
                }
            }
            TopDecl::Struct { name, fields, .. } => {
                for (fname, fty) in fields {
                    let owner = format!("struct '{name}' field '{fname}'");
                    check_type_params_valid(fty, item.span, &owner, scope, diags);
                    if level != Level::L0 {
                        check_type_expr_known(fty, item.span, &owner, scope, module_types, diags);
                    }
                }
            }
            TopDecl::Enum { name, variants, .. } => {
                for (vname, payloads) in variants {
                    let owner = format!("enum '{name}' variant '{vname}'");
                    for pty in payloads {
                        check_type_params_valid(pty, item.span, &owner, scope, diags);
                        if level != Level::L0 {
                            check_type_expr_known(pty, item.span, &owner, scope, module_types, diags);
                        }
                    }
                }
            }
            TopDecl::Fn { name, params, ret, body, .. } => {
                let mut local_scope = scope.clone();
                for p in params {
                    if let Some(pty) = &p.ty {
                        let owner = format!("parameter '{}' of fn '{name}'", p.name);
                        check_type_params_valid(pty, item.span, &owner, &local_scope, diags);
                        if level != Level::L0 {
                            check_type_expr_known(pty, item.span, &owner, &local_scope, module_types, diags);
                        }
                    }
                    local_scope.insert(p.name.clone());
                }
                if let Some(rty) = ret {
                    let owner = format!("return type of fn '{name}'");
                    check_type_params_valid(rty, item.span, &owner, &local_scope, diags);
                    if level != Level::L0 {
                        check_type_expr_known(rty, item.span, &owner, &local_scope, module_types, diags);
                    }
                }
                check_stmt_types_well_formed(body, level, &local_scope, module_types, diags);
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
                check_decl_well_formedness_in_scope(
                    level,
                    body,
                    &child_scope,
                    module_types,
                    &aliases,
                    diags,
                );
            }
            TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                let mut child_scope = scope.clone();
                for p in params {
                    if let Some(pty) = &p.ty {
                        let owner = format!("parameter '{}'", p.name);
                        check_type_params_valid(pty, item.span, &owner, &child_scope, diags);
                        if level != Level::L0 {
                            check_type_expr_known(pty, item.span, &owner, &child_scope, module_types, diags);
                        }
                    }
                    child_scope.insert(p.name.clone());
                }
                collect_scope_declared_names(body, &mut child_scope);
                check_decl_well_formedness_in_scope(
                    level,
                    body,
                    &child_scope,
                    module_types,
                    &aliases,
                    diags,
                );
            }
            TopDecl::Const { name, ty: Some(ty), .. } => {
                let owner = format!("const '{name}'");
                check_type_params_valid(ty, item.span, &owner, scope, diags);
                if level != Level::L0 {
                    check_type_expr_known(ty, item.span, &owner, scope, module_types, diags);
                }
            }
            TopDecl::Stmt(st) => {
                check_single_stmt_types_well_formed(st, item.span, level, scope, module_types, diags);
            }
            TopDecl::SBox {
                name,
                param,
                table: Some(elems),
                ..
            } => {
                if let Some(ty_expr) = &param.ty {
                    let owner = format!("sbox '{name}' parameter");
                    check_type_params_valid(ty_expr, item.span, &owner, scope, diags);
                    let canon = canonicalize_type(ty_expr, &aliases);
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

fn check_stmt_types_well_formed(
    stmts: &[Spanned<Stmt>],
    level: Level,
    scope: &BTreeSet<String>,
    module_types: &BTreeMap<String, BTreeSet<String>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_single_stmt_types_well_formed(&s.node, s.span, level, scope, module_types, diags);
    }
}

fn check_single_stmt_types_well_formed(
    stmt: &Stmt,
    span: Span,
    level: Level,
    scope: &BTreeSet<String>,
    module_types: &BTreeMap<String, BTreeSet<String>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { ty: Some(ty), .. }
        | Stmt::Sample { ty: Some(ty), .. }
        | Stmt::Recv { ty: Some(ty), .. } => {
            check_type_params_valid(ty, span, "type annotation", scope, diags);
            if level != Level::L0 {
                check_type_expr_known(ty, span, "type annotation", scope, module_types, diags);
            }
        }
        Stmt::If { then_branch, else_branch, .. } => {
            check_stmt_types_well_formed(then_branch, level, scope, module_types, diags);
            if let Some(eb) = else_branch {
                check_stmt_types_well_formed(eb, level, scope, module_types, diags);
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            check_stmt_types_well_formed(body, level, scope, module_types, diags);
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                check_stmt_types_well_formed(body, level, scope, module_types, diags);
            }
        }
        _ => {}
    }
}
