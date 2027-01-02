use super::compact_expr::compact_expr;
use proofoven_syntax::ast::{
    BinOp, CallArg, Param, Pattern, PlaceStep, Stmt, TypeArg, TypeExpr, UnaryOp,
};

pub(super) fn compact_unary_op(op: UnaryOp) -> &'static str {
    match op {
        UnaryOp::Neg => "-",
        UnaryOp::BitNot => "~",
        UnaryOp::Not => "not ",
        UnaryOp::Inv => "^-1",
    }
}

pub(super) fn compact_bin_op(op: BinOp) -> &'static str {
    match op {
        BinOp::Pow => "**",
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
        BinOp::IndistComp => "~=c",
        BinOp::IndistStat => "~=s",
        BinOp::IndistPerf => "~=p",
        BinOp::IsNotion => "is",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::Implies => "=>",
        BinOp::Iff => "<=>",
        BinOp::Tensor => "tensor",
        BinOp::After => "after",
    }
}

fn compact_type_arg(arg: &TypeArg) -> String {
    match arg {
        TypeArg::Type(t) => compact_type_expr(t),
        TypeArg::Expr(e) => compact_expr(&e.node),
        TypeArg::Named { name, value } => format!("{name}={}", compact_type_arg(value)),
        TypeArg::Star => "*".to_string(),
    }
}

fn compact_type_expr(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            if args.is_empty() {
                path.join(".")
            } else {
                let a: Vec<String> = args.iter().map(compact_type_arg).collect();
                format!("{}[{}]", path.join("."), a.join(", "))
            }
        }
        TypeExpr::Bits(None) => "Bits".to_string(),
        TypeExpr::Bits(Some(e)) => format!("Bits({})", compact_expr(&e.node)),
        TypeExpr::Word(e) => format!("Word({})", compact_expr(&e.node)),
        TypeExpr::Array { elem, len: None } => format!("Array[{}]", compact_type_expr(elem)),
        TypeExpr::Array {
            elem,
            len: Some(len),
        } => format!(
            "Array[{}; {}]",
            compact_type_expr(elem),
            compact_expr(&len.node)
        ),
        TypeExpr::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(compact_type_expr).collect();
            format!("({})", parts.join(", "))
        }
        TypeExpr::Fn { params, ret } => {
            let ps: Vec<String> = params.iter().map(compact_type_expr).collect();
            format!("fn({}) -> {}", ps.join(", "), compact_type_expr(ret))
        }
        TypeExpr::Circuit { input, output } => format!(
            "Circuit({}, {})",
            compact_type_expr(input),
            compact_type_expr(output)
        ),
        TypeExpr::Share { inner, threshold } => format!(
            "Share({}, {})",
            compact_type_expr(inner),
            compact_expr(&threshold.node)
        ),
    }
}

pub(super) fn compact_param(p: &Param) -> String {
    let mut s = String::new();
    if p.is_secparam {
        s.push_str("secparam ");
    }
    if p.is_const {
        s.push_str("const ");
    }
    s.push_str(&p.name);
    if let Some(ref ty) = p.ty {
        s.push_str(": ");
        s.push_str(&compact_type_expr(ty));
    }
    if let Some(ref d) = p.default {
        s.push_str(" = ");
        s.push_str(&compact_expr(&d.node));
    }
    s
}

pub(super) fn compact_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(name) => name.clone(),
        Pattern::Wildcard => "_".to_string(),
        Pattern::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(compact_pattern).collect();
            format!("({})", parts.join(", "))
        }
        Pattern::Index { base, index } => format!("{base}[{}]", compact_expr(&index.node)),
        Pattern::Field { base, field } => format!("{base}.{field}"),
        Pattern::Place { root, steps } => {
            let mut out = root.clone();
            for step in steps {
                match step {
                    PlaceStep::Index(index) => {
                        out.push('[');
                        out.push_str(&compact_expr(&index.node));
                        out.push(']');
                    }
                    PlaceStep::Field(field) => {
                        out.push('.');
                        out.push_str(field);
                    }
                }
            }
            out
        }
        Pattern::Literal(e) => compact_expr(&e.node),
        Pattern::Constructor { name, args } => {
            if args.is_empty() {
                name.clone()
            } else {
                let parts: Vec<String> = args.iter().map(compact_pattern).collect();
                format!("{name}({})", parts.join(", "))
            }
        }
    }
}

pub(super) fn compact_call_arg(arg: &CallArg) -> String {
    match &arg.name {
        Some(n) => format!("{n}={}", compact_expr(&arg.value.node)),
        None => compact_expr(&arg.value.node),
    }
}

pub(super) fn compact_stmt(stmt: &Stmt) -> String {
    match stmt {
        Stmt::Assign { pattern, ty, value } => match ty {
            Some(t) => format!(
                "{}: {} = {}",
                compact_pattern(pattern),
                compact_type_expr(t),
                compact_expr(&value.node)
            ),
            None => format!(
                "{} = {}",
                compact_pattern(pattern),
                compact_expr(&value.node)
            ),
        },
        Stmt::Sample { pattern, ty, dist } => match ty {
            Some(t) => format!(
                "{}: {} <-$ {}",
                compact_pattern(pattern),
                compact_type_expr(t),
                compact_expr(&dist.node)
            ),
            None => format!(
                "{} <-$ {}",
                compact_pattern(pattern),
                compact_expr(&dist.node)
            ),
        },
        Stmt::Recv {
            pattern,
            ty,
            source,
            from_recv,
        } => {
            let op = if *from_recv { "<- recv" } else { "<-" };
            match ty {
                Some(t) => format!(
                    "{}: {} {op} {}",
                    compact_pattern(pattern),
                    compact_type_expr(t),
                    compact_expr(&source.node)
                ),
                None => format!(
                    "{} {op} {}",
                    compact_pattern(pattern),
                    compact_expr(&source.node)
                ),
            }
        }
        Stmt::Verify { cond, abort_msg } => match abort_msg {
            Some(m) => format!("verify {} else abort {m:?}", compact_expr(&cond.node)),
            None => format!("verify {}", compact_expr(&cond.node)),
        },
        Stmt::Assert { cond, msg } => match msg {
            Some(m) => format!("assert({}, {m:?})", compact_expr(&cond.node)),
            None => format!("assert({})", compact_expr(&cond.node)),
        },
        Stmt::Print(args) => {
            let ps: Vec<String> = args.iter().map(|a| compact_expr(&a.node)).collect();
            format!("print({})", ps.join(", "))
        }
        Stmt::Log(args) => {
            let ps: Vec<String> = args.iter().map(|a| compact_expr(&a.node)).collect();
            format!("log({})", ps.join(", "))
        }
        Stmt::Output(e) => format!("output {}", compact_expr(&e.node)),
        Stmt::Deliver { party, msg } => format!("deliver({party}, {})", compact_expr(&msg.node)),
        Stmt::Leak(args) => {
            let ps: Vec<String> = args.iter().map(compact_call_arg).collect();
            format!("leak({})", ps.join(", "))
        }
        Stmt::Send { msg, to } => format!("send {} to {to}", compact_expr(&msg.node)),
        Stmt::Yield(e) => format!("yield {}", compact_expr(&e.node)),
        Stmt::Return(None) => "return".to_string(),
        Stmt::Return(Some(e)) => format!("return {}", compact_expr(&e.node)),
        Stmt::Abort(None) => "abort".to_string(),
        Stmt::Abort(Some(m)) => format!("abort {m:?}"),
        Stmt::Break(None) => "break".to_string(),
        Stmt::Break(Some(e)) => format!("break {}", compact_expr(&e.node)),
        Stmt::Continue => "continue".to_string(),
        Stmt::For { var, iter, body } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "for {} in {}: {{{}}}",
                compact_pattern(var),
                compact_expr(&iter.node),
                bs.join("; ")
            )
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            match expected_iters {
                Some(n) => format!(
                    "while {} [iters={}]: {{{}}}",
                    compact_expr(&cond.node),
                    compact_expr(&n.node),
                    bs.join("; ")
                ),
                None => format!("while {}: {{{}}}", compact_expr(&cond.node), bs.join("; ")),
            }
        }
        Stmt::Loop { body } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!("loop: {{{}}}", bs.join("; "))
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let ts: Vec<String> = then_branch.iter().map(|s| compact_stmt(&s.node)).collect();
            match else_branch {
                Some(eb) => {
                    let es: Vec<String> = eb.iter().map(|s| compact_stmt(&s.node)).collect();
                    format!(
                        "if {}: {{{}}} else: {{{}}}",
                        compact_expr(&cond.node),
                        ts.join("; "),
                        es.join("; ")
                    )
                }
                None => format!("if {}: {{{}}}", compact_expr(&cond.node), ts.join("; ")),
            }
        }
        Stmt::Match { scrutinee, arms } => {
            let parts: Vec<String> = arms
                .iter()
                .map(|(p, b)| {
                    let bs: Vec<String> = b.iter().map(|s| compact_stmt(&s.node)).collect();
                    format!("{} => {{{}}}", compact_pattern(p), bs.join("; "))
                })
                .collect();
            format!(
                "match {}: {{{}}}",
                compact_expr(&scrutinee.node),
                parts.join(", ")
            )
        }
        Stmt::StepRound { round } => format!("step_round({})", compact_expr(&round.node)),
        Stmt::Time {
            expr,
            iters,
            device,
        } => format!(
            "time({}, iters={}, device={})",
            compact_expr(&expr.node),
            iters
                .as_ref()
                .map(|e| compact_expr(&e.node))
                .unwrap_or_else(|| "default".to_string()),
            device.as_deref().unwrap_or("default")
        ),
        Stmt::BigO { target, vary } => {
            let vs: Vec<String> = vary
                .iter()
                .map(|(k, v)| format!("{k}: {}", compact_expr(&v.node)))
                .collect();
            format!("big_o({}, vary=({}))", compact_expr(&target.node), vs.join(", "))
        }
        Stmt::Plot { args } => {
            let ps: Vec<String> = args.iter().map(compact_call_arg).collect();
            format!("plot({})", ps.join(", "))
        }
        Stmt::Expr(e) => compact_expr(&e.node),
    }
}
