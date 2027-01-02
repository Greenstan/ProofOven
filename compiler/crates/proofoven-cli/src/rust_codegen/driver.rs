use super::analysis::analyze_program;
use super::emit_core::Codegen;
use super::ident::sanitize_rust_comment_line;
use super::simplify::{simplify_expr, simplify_stmt, simplify_stmts};
use super::types::{PreparedFn, RustType};
use proofoven_syntax::{Expr, SourceFile, Spanned, Stmt, TopDecl, TypeExpr};

fn has_constant_time_attr(attrs: &[proofoven_syntax::Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "constant_time"
            || a.args.iter().any(|arg| {
                arg.name.as_deref() == Some("constant_time")
                    || matches!(&arg.value.node, Expr::Ident(id) if id == "constant_time")
            })
    })
}

/// Attempt to transpile a pure typed ProofOven AST into standalone safe Rust.
///
/// The emitted source begins with `#![forbid(unsafe_code)]`, has zero external
/// crate dependencies, and compiles cleanly via `rustc --edition=2021 -C opt-level=3`.
pub fn try_transpile_to_safe_rust(ast: &SourceFile, source_name: &str) -> Result<String, String> {
    let mut cg = Codegen::new();
    let mut prepared_fns: Vec<PreparedFn> = Vec::new();
    let mut simplified_consts: Vec<(String, Option<TypeExpr>, Spanned<Expr>)> = Vec::new();
    let mut simplified_main_stmts: Vec<Spanned<Stmt>> = Vec::new();

    // Pass 1: validate top-level declarations, simplify AST, and collect function signatures.
    for item in &ast.items {
        match &item.node {
            TopDecl::Level(_) => {}
            TopDecl::Import(imports) => {
                for imp in imports {
                    if Codegen::check_import(imp)? {
                        cg.has_hex_import = true;
                    }
                }
            }
            TopDecl::Const { name, ty, value } => {
                simplified_consts.push((name.clone(), ty.clone(), simplify_expr(value, 0)));
            }
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                body,
                ..
            } => {
                let is_ct = has_constant_time_attr(attrs);
                if is_ct {
                    return Err(format!(
                        "function `{name}` is annotated @constant_time; refusing unverified rustc lowering — falling back to constant-time-aware VM"
                    ));
                }
                let mut param_tys = Vec::with_capacity(params.len());
                for p in params {
                    let ty_expr = p
                        .ty
                        .as_ref()
                        .ok_or_else(|| format!("untyped parameter `{}` in fn `{name}`", p.name))?;
                    param_tys.push(Codegen::lower_type(ty_expr)?);
                }
                let ret_ty = match ret {
                    Some(t) => Codegen::lower_type(t)?,
                    None => RustType::Unit,
                };
                prepared_fns.push(PreparedFn {
                    name: name.clone(),
                    params: params.clone(),
                    declared_params: param_tys,
                    declared_ret: ret_ty,
                    body: simplify_stmts(body),
                    is_constant_time: is_ct,
                });
            }
            TopDecl::Stmt(stmt) => {
                simplified_main_stmts.push(simplify_stmt(&Spanned::new(stmt.clone(), item.span)));
            }
            other => {
                let kind = match other {
                    TopDecl::Protocol { .. } => "protocol",
                    TopDecl::Functionality { .. } => "functionality",
                    TopDecl::Oracle { .. } => "oracle",
                    TopDecl::Game { .. } => "game",
                    TopDecl::ZkTx { .. } => "zk_tx",
                    TopDecl::Theorem { .. } => "theorem",
                    TopDecl::Lemma { .. } => "lemma",
                    TopDecl::Scenario { .. } => "scenario",
                    TopDecl::Simulator { .. } => "simulator",
                    TopDecl::Algebra { .. } => "algebra",
                    TopDecl::Scheme { .. } => "scheme",
                    TopDecl::Impl { .. } => "impl",
                    TopDecl::Stub { .. } => "stub",
                    TopDecl::Assumption { .. } => "assumption",
                    _ => "non-native top-level declaration",
                };
                return Err(format!("unsupported construct `{kind}` for native Rust backend"));
            }
        }
    }

    let safe_source_name = sanitize_rust_comment_line(source_name);
    let user_main = prepared_fns.iter().find(|f| f.name == "main");
    let call_user_main = if let Some(um) = user_main {
        if !um.params.is_empty() || !simplified_main_stmts.is_empty() {
            return Err(
                "user-defined `fn main` with parameters or mixed top-level statements is unsupported for native Rust backend"
                    .to_string(),
            );
        }
        true
    } else {
        false
    };

    let mut out = String::new();
    out.push_str("#![forbid(unsafe_code)]\n");
    out.push_str(
        "#![allow(unused_variables, dead_code, unused_mut, unused_parens, non_snake_case, unreachable_code)]\n",
    );
    out.push_str(&format!(
        "// Generated by ProofOven Stage B safe native Rust transpiler from {safe_source_name}\n\n"
    ));

    if cg.has_hex_import {
        out.push_str(
            r#"#[inline(always)]
fn __po_hex(s: &str) -> Vec<u8> {
    let clean: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace() && *b != b'_').collect();
    if clean.len() % 2 != 0 {
        eprintln!("Hex() string must have even length");
        std::process::exit(1);
    }
    let val = |b: u8| -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => {
                eprintln!("invalid hex digit in Hex() literal");
                std::process::exit(1);
            }
        }
    };
    clean.chunks_exact(2).map(|c| (val(c[0]) << 4) | val(c[1])).collect()
}

"#,
        );
    }

    out.push_str(
        r#"#[inline(always)]
fn __po_add(a: i64, b: i64) -> i64 {
    match a.checked_add(b) {
        Some(v) => v,
        None => {
            eprintln!("integer overflow in addition");
            std::process::exit(1);
        }
    }
}

#[inline(always)]
fn __po_sub(a: i64, b: i64) -> i64 {
    match a.checked_sub(b) {
        Some(v) => v,
        None => {
            eprintln!("integer overflow in subtraction");
            std::process::exit(1);
        }
    }
}

#[inline(always)]
fn __po_mul(a: i64, b: i64) -> i64 {
    match a.checked_mul(b) {
        Some(v) => v,
        None => {
            eprintln!("integer overflow in multiplication");
            std::process::exit(1);
        }
    }
}

#[inline(always)]
fn __po_set_grow<T: Default>(v: &mut Vec<T>, idx: usize, val: T) {
    if idx >= v.len() {
        v.resize_with(idx + 1, T::default);
    }
    v[idx] = val;
}

#[inline(always)]
fn __po_shl(a: i64, s: i64) -> i64 {
    if s < 0 || s >= 64 {
        0
    } else {
        a.wrapping_shl(s as u32)
    }
}

#[inline(always)]
fn __po_shr(a: i64, s: i64) -> i64 {
    if s < 0 || s >= 64 {
        if a < 0 { -1 } else { 0 }
    } else {
        a.wrapping_shr(s as u32)
    }
}

#[inline(always)]
fn __po_rotl(a: i64, s: i64) -> i64 {
    (a as u64).rotate_left(s.rem_euclid(64) as u32) as i64
}

#[inline(always)]
fn __po_rotr(a: i64, s: i64) -> i64 {
    (a as u64).rotate_right(s.rem_euclid(64) as u32) as i64
}

"#,
    );

    // Pass 2: emit consts first so analysis and functions know constant values & array sizes.
    for (name, ty, val) in &simplified_consts {
        out.push_str(&cg.emit_const(name, ty.as_ref(), val)?);
    }
    if !cg.consts.is_empty() {
        out.push('\n');
    }

    // Pass 2.5: whole-program static analysis (read-only slices, pure 8-bit LUTs, fixed stack arrays).
    let analysis = analyze_program(
        &prepared_fns,
        &simplified_main_stmts,
        &cg.consts,
        &cg.const_ints,
        cg.has_hex_import,
    );
    cg.fn_sigs = analysis.fn_sigs;
    cg.local_types = analysis.local_types;
    cg.lut_fns = analysis.lut_fns;
    cg.recursive_fns = analysis.recursive_fns;
    cg.const_ints = analysis.const_ints;

    // Pass 3: emit functions.
    for func in &prepared_fns {
        out.push_str(&cg.emit_fn(func)?);
    }

    // Pass 4: emit top-level statements (or user main dispatch) into fn main().
    cg.cur_fn_key = "__main__".to_string();
    out.push_str("fn main() {\n");
    out.push_str("    for arg in std::env::args().skip(1) {\n");
    out.push_str("        if arg == \"-h\" || arg == \"--help\" {\n");
    out.push_str("            println!(\"Standalone ProofOven compiled binary (no --eval/--input harness)\");\n");
    out.push_str("            return;\n");
    out.push_str("        }\n");
    out.push_str("        if arg == \"--eval\" || arg.starts_with(\"--eval=\") || arg == \"--input\" || arg.starts_with(\"--input=\") || arg == \"--entry\" || arg.starts_with(\"--entry=\") || arg == \"--stdin\" || arg == \"--format\" || arg.starts_with(\"--format=\") {\n");
    out.push_str("            eprintln!(\"unsupported flag `{}`: standalone native-rust binary does not include an --eval/--input harness\", arg);\n");
    out.push_str("            std::process::exit(2);\n");
    out.push_str("        }\n");
    out.push_str("        eprintln!(\"unexpected argument `{}`\", arg);\n");
    out.push_str("        std::process::exit(2);\n");
    out.push_str("    }\n");
    if call_user_main {
        out.push_str("    let _ = po_user_main();\n");
    } else {
        cg.push_scope();
        for stmt in &simplified_main_stmts {
            out.push_str(&cg.emit_stmt(&stmt.node, None, 1)?);
        }
        cg.pop_scope();
    }
    out.push_str("}\n");

    Ok(out)
}
