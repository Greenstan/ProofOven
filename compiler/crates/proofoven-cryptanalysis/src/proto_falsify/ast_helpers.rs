use crate::witness::{AccessModel, AttackGoal, AttackWitness};
use num_bigint::BigInt;
use proofoven_ir::{BurnCause, DiagnosticEnvelope};
use proofoven_syntax::{BinOp, Expr, LambdaBody, Pattern, Span, Stmt, UnaryOp};
use std::collections::BTreeSet;

// ---------------------------------------------------------------------------
// 1. Structural protocol detectors (replay, ZKP verification, Frozen Heart,
//    nonce reuse).  All findings here are *suspected* static findings emitted
//    as `W_HEURISTIC_FINDING` warnings; they never burn a verdict.
// ---------------------------------------------------------------------------

/// Build a suspected static-finding witness (`W_HEURISTIC_FINDING`).
///
/// Spec 16 D5 / AT-08: static detectors must never produce `🔥 BURNT`; only a
/// concretely re-executed witness may do that.  The witness keeps its detector
/// ID for JSON/UI consumers but carries a warning diagnostic.
#[allow(clippy::too_many_arguments)]
pub(super) fn make_heuristic_witness(
    attack_id: &str,
    attack_class: &str,
    target_name: &str,
    span: Span,
    summary: String,
    trace_steps: Vec<String>,
    goal: AttackGoal,
    access_model: AccessModel,
    repairs: Vec<String>,
) -> AttackWitness {
    let message = format!(
        "[{attack_id}] {summary} (suspected by static analysis; not re-executed)"
    );
    let mut diag = DiagnosticEnvelope::warning("W_HEURISTIC_FINDING", span, message)
        .with_cause(BurnCause::AttackWitness);
    diag.witness_artifact = Some(attack_id.to_string());
    for tip in &repairs {
        diag = diag.with_repair(tip.clone());
    }
    AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: attack_class.to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: false,
        trace_steps,
        recovered_secret: None,
        observed_advantage: None,
        claimed_bound: None,
        goal: Some(goal),
        access_model: Some(access_model),
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}


// ---------------------------------------------------------------------------
// Arithmetic & AST Helpers
// ---------------------------------------------------------------------------

pub(super) fn mod_inv_bigint(a: &BigInt, modulus: &BigInt) -> Option<BigInt> {
    use num_integer::Integer;
    use num_traits::{One, Zero};
    if *modulus <= BigInt::zero() {
        return None;
    }
    let a_norm = a.mod_floor(modulus);
    let eg = a_norm.extended_gcd(modulus);
    if !eg.gcd.is_one() {
        return None;
    }
    Some(eg.x.mod_floor(modulus))
}

pub(super) fn expr_calls_verify(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            let name = match &callee.node {
                Expr::Ident(s) => s.as_str(),
                Expr::Field { field, .. } => field.as_str(),
                _ => "",
            };
            if matches!(name, "verify" | "zkpVfy" | "zkp_vfy") {
                return true;
            }
            expr_calls_verify(&callee.node)
                || args.iter().any(|a| expr_calls_verify(&a.value.node))
        }
        Expr::Unary { expr, .. } => expr_calls_verify(&expr.node),
        Expr::Binary { lhs, rhs, .. } => {
            expr_calls_verify(&lhs.node) || expr_calls_verify(&rhs.node)
        }
        _ => false,
    }
}

pub(super) fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(xs) | Pattern::Constructor { args: xs, .. } => {
            for x in xs {
                collect_pattern_idents(x, out);
            }
        }
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

pub(super) fn collect_stmt_all_idents(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&value.node, out);
        }
        Stmt::Sample { pattern, dist, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&dist.node, out);
        }
        Stmt::Recv { pattern, source, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&source.node, out);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_idents(&cond.node, out);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => collect_expr_idents(&e.node, out),
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => collect_expr_idents(&msg.node, out),
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
        Stmt::Leak(args) => {
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Stmt::For { var, iter, body } => {
            let mut ps = Vec::new();
            collect_pattern_idents(var, &mut ps);
            out.extend(ps);
            collect_expr_idents(&iter.node, out);
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::While { cond, expected_iters, body } => {
            collect_expr_idents(&cond.node, out);
            if let Some(ei) = expected_iters {
                collect_expr_idents(&ei.node, out);
            }
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            collect_expr_idents(&cond.node, out);
            for s in then_branch {
                collect_stmt_all_idents(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_all_idents(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_stmt_all_idents(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { callee, using, args } => {
            collect_expr_idents(&callee.node, out);
            for (_, e) in using {
                collect_expr_idents(&e.node, out);
            }
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_expr_idents(&base.node, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, out);
            collect_expr_idents(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents(&k.node, out);
                collect_expr_idents(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, out);
            collect_expr_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, out);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => collect_expr_idents(&e.node, out),
        Expr::Lambda { body: LambdaBody::Block(ss), .. } => {
            for s in ss {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_idents(&cond.node, out);
            collect_expr_idents(&then_expr.node, out);
            collect_expr_idents(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, out);
            collect_expr_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents(&construction.node, out);
            collect_expr_idents(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

pub(crate) fn format_expr_compact(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::HexBytes(bs) => proofoven_syntax::fmt::format_hex_bytes(bs),
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr_compact(&expr.node)),
            UnaryOp::Neg => format!("-{}", format_expr_compact(&expr.node)),
            UnaryOp::BitNot => format!("~{}", format_expr_compact(&expr.node)),
            UnaryOp::Not => format!("not {}", format_expr_compact(&expr.node)),
        },
        Expr::Binary { op, lhs, rhs } => {
            let s = match op {
                BinOp::Pow => "^",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::ClMul => "clmul",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::RotL => "<<<",
                BinOp::RotR => ">>>",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Concat => "||",
                BinOp::Inter => "inter",
                BinOp::Union => "union",
                BinOp::BitAnd => "&",
                BinOp::Xor => "xor",
                BinOp::BitOr => "|",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::In => "in",
                BinOp::Indist => "~=",
                BinOp::IndistComp => "~=_c",
                BinOp::IndistStat => "~=_s",
                BinOp::IndistPerf => "===",
                BinOp::IsNotion => "is",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "==>",
                BinOp::Iff => "<==>",
                BinOp::Tensor => "tensor",
                BinOp::After => "after",
            };
            format!("{} {s} {}", format_expr_compact(&lhs.node), format_expr_compact(&rhs.node))
        }
        Expr::Call { callee, args, .. } => {
            let xs: Vec<String> = args
                .iter()
                .map(|a| format_expr_compact(&a.value.node))
                .collect();
            format!("{}({})", format_expr_compact(&callee.node), xs.join(", "))
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr_compact(&base.node)),
        Expr::Index { base, index } => {
            format!("{}[{}]", format_expr_compact(&base.node), format_expr_compact(&index.node))
        }
        Expr::Tuple(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("({})", s.join(", "))
        }
        Expr::List(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("[{}]", s.join(", "))
        }
        Expr::Set(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("{{{}}}", s.join(", "))
        }
        Expr::Card(e) => format!("|{}|", format_expr_compact(&e.node)),
        Expr::Prob(e) => format!("Pr[{}]", format_expr_compact(&e.node)),
        Expr::InlineSample(e) => format!("<-$ {}", format_expr_compact(&e.node)),
        Expr::ListComp { elem, iter, .. } => {
            format!("[{} | _ in {}]", format_expr_compact(&elem.node), format_expr_compact(&iter.node))
        }
        Expr::SetComp { elem, iter, .. } => {
            format!("{{{} | _ in {}}}", format_expr_compact(&elem.node), format_expr_compact(&iter.node))
        }
        Expr::Range { start, end, inclusive } => {
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}{sep}{}", format_expr_compact(&start.node), format_expr_compact(&end.node))
        }
        _ => "<expr>".to_string(),
    }
}

