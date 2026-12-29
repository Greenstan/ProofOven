//! Key-space derivation from scheme `keygen`/key parameter types and from
//! theorem-game key samples / keyed primitive calls.

use std::collections::BTreeMap;

use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt, TypeArg, TypeExpr};

use crate::bound_algebra::format_expr_compact;
use crate::estimator::eval_numeric_str;

pub(crate) type NumericEnv = BTreeMap<String, f64>;

pub(crate) fn eval_expr_numeric(expr: &Expr, env: &NumericEnv) -> Option<f64> {
    match expr {
        Expr::Int(n) => Some(*n as f64),
        Expr::BigInt(s) => s.trim().parse::<f64>().ok(),
        Expr::Float(x) => Some(*x),
        Expr::Ident(id) => env.get(id).copied(),
        Expr::Unary { expr, .. } => eval_expr_numeric(&expr.node, env).map(|v| -v),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_expr_numeric(&lhs.node, env)?;
            let r = eval_expr_numeric(&rhs.node, env)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Div if r.abs() > 1e-12 => Some(l / r),
                BinOp::Pow => Some(l.powf(r)),
                BinOp::Mod if r.abs() > 1e-12 => Some(l % r),
                BinOp::Shl => Some(l * (2.0_f64).powf(r)),
                BinOp::Shr => Some(l / (2.0_f64).powf(r)),
                _ => None,
            }
        }
        _ => eval_numeric_str(&format_expr_compact(expr)),
    }
}


pub(crate) fn type_arg_numeric(arg: &TypeArg, env: &NumericEnv) -> Option<f64> {
    match arg {
        TypeArg::Expr(e) => eval_expr_numeric(&e.node, env),
        TypeArg::Type(TypeExpr::Named { path, .. }) if path.len() == 1 => {
            let name = &path[0];
            name.parse::<f64>()
                .ok()
                .or_else(|| env.get(name).copied())
        }
        TypeArg::Named { value, .. } => type_arg_numeric(value, env),
        _ => None,
    }
}

pub(crate) fn eval_type_bits(ty: &TypeExpr, env: &NumericEnv) -> Option<f64> {
    match ty {
        TypeExpr::Bits(Some(e)) => eval_expr_numeric(&e.node, env),
        TypeExpr::Bits(None) => None,
        TypeExpr::Word(e) => eval_expr_numeric(&e.node, env),
        TypeExpr::Array { elem, len } => {
            let l = len.as_ref().and_then(|e| eval_expr_numeric(&e.node, env))?;
            let eb = eval_type_bits(elem, env)?;
            Some(l * eb)
        }
        TypeExpr::Tuple(ts) => {
            if ts.is_empty() {
                return Some(0.0);
            }
            let mut sum = 0.0;
            for t in ts {
                sum += eval_type_bits(t, env)?;
            }
            Some(sum)
        }
        TypeExpr::Named { path, args } => {
            let last_raw = path.last()?;
            let last = proofoven_ir::assumptions::normalize_ident_key(last_raw);
            match last.as_str() {
                "bool" => Some(1.0),
                "byte" | "u8" => Some(8.0),
                "u16" => Some(16.0),
                "u32" => Some(32.0),
                "u64" => Some(64.0),
                "word" => type_arg_numeric(args.first()?, env),
                "bits" | "bitvec" => type_arg_numeric(args.first()?, env),
                "bytes" => type_arg_numeric(args.first()?, env).map(|n| 8.0 * n),
                "z" => {
                    let q = type_arg_numeric(args.first()?, env)?;
                    if q > 1.0 {
                        Some(q.log2())
                    } else {
                        None
                    }
                }
                _ => {
                    if let Some(suffix) = last.strip_prefix("z") {
                        if !suffix.is_empty() {
                            if let Ok(q) = suffix.parse::<f64>() {
                                if q > 1.0 {
                                    return Some(q.log2());
                                }
                            }
                            if let Some(q) = env.get(suffix) {
                                if *q > 1.0 {
                                    return Some(q.log2());
                                }
                            }
                        }
                    }
                    None
                }
            }
        }
        TypeExpr::Fn { .. } | TypeExpr::Circuit { .. } | TypeExpr::Share { .. } => None,
    }
}

pub(crate) fn is_key_param_name(name: &str) -> bool {
    let norm = proofoven_ir::assumptions::normalize_ident_key(name);
    matches!(
        norm.as_str(),
        "key" | "k" | "sk" | "secret" | "secretkey" | "keybytes" | "keybits" | "seed"
    ) || norm.starts_with("key")
        || norm.ends_with("key")
        || norm.starts_with("sk")
}

fn callee_root_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            let mut s = callee_root_name(&base.node)?;
            s.push('.');
            s.push_str(field);
            Some(s)
        }
        _ => None,
    }
}

fn call_callee_last(expr: &Expr) -> Option<String> {
    let full = callee_root_name(expr)?;
    Some(full.rsplit('.').next().unwrap_or(&full).to_string())
}

/// Entropy bits of a sampling distribution expression such as `Bits(16)`,
/// `Byte`, `Bytes(16)`, `Z_26`, or `Z(2^64)`.
pub(crate) fn dist_bits(expr: &Expr, env: &NumericEnv) -> Option<f64> {
    match expr {
        Expr::Bits { width, .. } => width.map(|w| w as f64),
        Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::HexBytes(_) => Some(0.0),
        Expr::Ident(name) => {
            let norm = proofoven_ir::assumptions::normalize_ident_key(name);
            match norm.as_str() {
                "bool" => Some(1.0),
                "byte" | "u8" => Some(8.0),
                "u16" => Some(16.0),
                "u32" => Some(32.0),
                "u64" => Some(64.0),
                _ => norm
                    .strip_prefix('z')
                    .filter(|s| !s.is_empty())
                    .and_then(|s| {
                        s.parse::<f64>()
                            .ok()
                            .or_else(|| env.get(s).copied())
                    })
                    .filter(|q| *q > 1.0)
                    .map(|q| q.log2()),
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = call_callee_last(&callee.node)?;
            let norm = proofoven_ir::assumptions::normalize_ident_key(&name);
            let first = args
                .first()
                .and_then(|a| eval_expr_numeric(&a.value.node, env));
            match norm.as_str() {
                "bits" | "bitvec" | "word" => first,
                "bytes" => first.map(|n| 8.0 * n),
                "z" => first.filter(|q| *q > 1.0).map(|q| q.log2()),
                _ => None,
            }
        }
        _ => eval_expr_numeric(expr, env),
    }
}

fn merge_samples(stmts: &[Spanned<Stmt>], env: &NumericEnv, out: &mut BTreeMap<String, f64>) {
    for s in stmts {
        match &s.node {
            Stmt::Sample { pattern, dist } => {
                if let Some(bits) = dist_bits(&dist.node, env) {
                    match pattern {
                        Pattern::Ident(name) => {
                            out.insert(name.clone(), bits);
                        }
                        Pattern::Tuple(pats) => {
                            for p in pats {
                                if let Pattern::Ident(name) = p {
                                    out.insert(name.clone(), bits);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            Stmt::For { body, .. }
            | Stmt::While { body, .. }
            | Stmt::Loop { body } => merge_samples(body, env, out),
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                merge_samples(then_branch, env, out);
                if let Some(eb) = else_branch {
                    merge_samples(eb, env, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    merge_samples(body, env, out);
                }
            }
            _ => {}
        }
    }
}

fn expr_entropy_bits(
    expr: &Expr,
    samples: &BTreeMap<String, f64>,
    env: &NumericEnv,
    missing: &mut bool,
) -> Option<f64> {
    match expr {
        Expr::Ident(id) => match samples.get(id) {
            Some(bits) => Some(*bits),
            None => {
                if let Some(v) = env.get(id) {
                    // A known public scalar parameter is fixed (0 entropy).
                    let _ = v;
                    Some(0.0)
                } else {
                    None
                }
            }
        },
        Expr::Bits { .. }
        | Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::HexBytes(_) => Some(0.0),
        Expr::Binary {
            op: BinOp::Concat,
            lhs,
            rhs,
        } => {
            let l = expr_entropy_bits(&lhs.node, samples, env, missing)?;
            let r = expr_entropy_bits(&rhs.node, samples, env, missing)?;
            Some(l + r)
        }
        Expr::Binary { op: BinOp::Xor, lhs, rhs } => {
            let l = expr_entropy_bits(&lhs.node, samples, env, missing)?;
            let r = expr_entropy_bits(&rhs.node, samples, env, missing)?;
            Some(l.max(r))
        }
        Expr::Unary { expr, .. } => expr_entropy_bits(&expr.node, samples, env, missing),
        Expr::Index { base, .. } | Expr::Slice { base, .. } => {
            expr_entropy_bits(&base.node, samples, env, missing)
        }
        _ => {
            let _ = missing;
            None
        }
    }
}

fn visit_expr_keys(
    expr: &Expr,
    samples: &BTreeMap<String, f64>,
    env: &NumericEnv,
    out: &mut Vec<f64>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            let root = callee_root_name(&callee.node).unwrap_or_default();
            let root_short = root.split('.').next().unwrap_or(&root);
            let is_catalog_primitive =
                proofoven_ir::assumptions::lookup_stdlib_primitive_name(root_short).is_some();
            if is_catalog_primitive {
                for arg in args {
                    if arg.name.as_deref() == Some("key") {
                        let mut missing = false;
                        if let Some(bits) =
                            expr_entropy_bits(&arg.value.node, samples, env, &mut missing)
                        {
                            out.push(bits);
                        }
                    }
                    visit_expr_keys(&arg.value.node, samples, env, out);
                }
            } else {
                for arg in args {
                    visit_expr_keys(&arg.value.node, samples, env, out);
                }
            }
            for (_, e) in using {
                visit_expr_keys(&e.node, samples, env, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => visit_expr_keys(&expr.node, samples, env, out),
        Expr::Binary { lhs, rhs, .. } => {
            visit_expr_keys(&lhs.node, samples, env, out);
            visit_expr_keys(&rhs.node, samples, env, out);
        }
        Expr::Field { base, .. } => visit_expr_keys(&base.node, samples, env, out),
        Expr::Index { base, index } => {
            visit_expr_keys(&base.node, samples, env, out);
            visit_expr_keys(&index.node, samples, env, out);
        }
        Expr::Slice { base, start, end } => {
            visit_expr_keys(&base.node, samples, env, out);
            if let Some(s) = start {
                visit_expr_keys(&s.node, samples, env, out);
            }
            if let Some(e) = end {
                visit_expr_keys(&e.node, samples, env, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                visit_expr_keys(&x.node, samples, env, out);
            }
        }
        Expr::Map(xs) => {
            for (k, v) in xs {
                visit_expr_keys(&k.node, samples, env, out);
                visit_expr_keys(&v.node, samples, env, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            visit_expr_keys(&elem.node, samples, env, out);
            visit_expr_keys(&iter.node, samples, env, out);
            if let Some(f) = filter {
                visit_expr_keys(&f.node, samples, env, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            visit_expr_keys(&cond.node, samples, env, out);
            visit_expr_keys(&then_expr.node, samples, env, out);
            visit_expr_keys(&else_expr.node, samples, env, out);
        }
        _ => {}
    }
}

fn visit_stmt_keys(
    stmts: &[Spanned<Stmt>],
    samples: &BTreeMap<String, f64>,
    env: &NumericEnv,
    out: &mut Vec<f64>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => visit_expr_keys(&value.node, samples, env, out),
            Stmt::Sample { dist, .. } => visit_expr_keys(&dist.node, samples, env, out),
            Stmt::Recv { source, .. } => visit_expr_keys(&source.node, samples, env, out),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                visit_expr_keys(&cond.node, samples, env, out)
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    visit_expr_keys(&x.node, samples, env, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Send { msg: e, .. } | Stmt::Deliver { msg: e, .. } => {
                visit_expr_keys(&e.node, samples, env, out)
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    visit_expr_keys(&a.value.node, samples, env, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                visit_expr_keys(&e.node, samples, env, out)
            }
            Stmt::For { iter, body, .. } => {
                visit_expr_keys(&iter.node, samples, env, out);
                visit_stmt_keys(body, samples, env, out);
            }
            Stmt::While { cond, body, .. } => {
                visit_expr_keys(&cond.node, samples, env, out);
                visit_stmt_keys(body, samples, env, out);
            }
            Stmt::Loop { body } => visit_stmt_keys(body, samples, env, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                visit_expr_keys(&cond.node, samples, env, out);
                visit_stmt_keys(then_branch, samples, env, out);
                if let Some(eb) = else_branch {
                    visit_stmt_keys(eb, samples, env, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                visit_expr_keys(&scrutinee.node, samples, env, out);
                for (_, body) in arms {
                    visit_stmt_keys(body, samples, env, out);
                }
            }
            Stmt::Expr(e) => visit_expr_keys(&e.node, samples, env, out),
            _ => {}
        }
    }
}

/// Derive the minimum key entropy observed in a game body by tracing `key:`
/// arguments passed to catalogued keyed primitives back to sampled variables.
pub(crate) fn game_keyspace_bits(body: &[Spanned<Stmt>], env: &NumericEnv) -> Option<f64> {
    let mut samples = BTreeMap::new();
    merge_samples(body, env, &mut samples);
    let mut keys = Vec::new();
    visit_stmt_keys(body, &samples, env, &mut keys);
    let _ = samples;
    keys.into_iter().filter(|b| b.is_finite() && *b >= 0.0).reduce(f64::min)
}
