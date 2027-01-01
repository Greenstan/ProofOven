use crate::common::{level_name, parse_and_lower_file, short_digest};
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use proofoven_ir::analyze_bigo;
use proofoven_prover::{estimate_ir, ProverConfig, SecurityMetric};
use proofoven_syntax::ast::{
    BinOp, CallArg, Expr, LambdaBody, Param, Pattern, Spanned, Stmt, TopDecl, TypeArg, TypeExpr,
    UnaryOp,
};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct DeclEntry {
    pub kind: String,
    pub name: String,
}

#[derive(Debug, Clone, Default)]
struct ProtoMeta {
    threat: Option<String>,
    assuming: BTreeSet<String>,
    requires: BTreeSet<String>,
    oracles: BTreeSet<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProtoDiff {
    pub name: String,
    pub status: String, // "changed" | "added" | "removed"
    pub threat_v1: Option<String>,
    pub threat_v2: Option<String>,
    pub assuming_added: Vec<String>,
    pub assuming_removed: Vec<String>,
    pub requires_added: Vec<String>,
    pub requires_removed: Vec<String>,
    pub oracles_added: Vec<String>,
    pub oracles_removed: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct BigOShift {
    pub target: String,
    pub field: String,
    pub v1: String,
    pub v2: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct SecurityDelta {
    pub metric: String,
    pub target: String,
    pub v1_bits: Option<f64>,
    pub v2_bits: Option<f64>,
    pub delta_bits: Option<f64>,
    pub v1_bottleneck: Option<String>,
    pub v2_bottleneck: Option<String>,
}

fn compact_unary_op(op: UnaryOp) -> &'static str {
    match op {
        UnaryOp::Neg => "-",
        UnaryOp::BitNot => "~",
        UnaryOp::Not => "not ",
        UnaryOp::Inv => "^-1",
    }
}

fn compact_bin_op(op: BinOp) -> &'static str {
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

fn compact_param(p: &Param) -> String {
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

fn compact_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(name) => name.clone(),
        Pattern::Wildcard => "_".to_string(),
        Pattern::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(compact_pattern).collect();
            format!("({})", parts.join(", "))
        }
        Pattern::Index { base, index } => format!("{base}[{}]", compact_expr(&index.node)),
        Pattern::Field { base, field } => format!("{base}.{field}"),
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

fn compact_call_arg(arg: &CallArg) -> String {
    match &arg.name {
        Some(n) => format!("{n}={}", compact_expr(&arg.value.node)),
        None => compact_expr(&arg.value.node),
    }
}

fn compact_stmt(stmt: &Stmt) -> String {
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
        Stmt::Sample { pattern, dist } => {
            format!("{} <-$ {}", compact_pattern(pattern), compact_expr(&dist.node))
        }
        Stmt::Recv {
            pattern,
            source,
            from_recv,
        } => format!(
            "{} {} {}",
            compact_pattern(pattern),
            if *from_recv { "<- recv" } else { "<-" },
            compact_expr(&source.node)
        ),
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

fn compact_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(i) => i.to_string(),
        Expr::BigInt(raw) => raw.clone(),
        Expr::Float(f) => {
            if *f == 0.0 {
                "0".to_string()
            } else {
                format!("{f}")
            }
        }
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("bits({w}, {raw:?})"),
            None => format!("bits({raw:?})"),
        },
        Expr::HexBytes(bytes) => {
            let mut s = String::with_capacity(5 + bytes.len() * 2);
            s.push_str("hex\"");
            for b in bytes {
                s.push_str(&format!("{b:02x}"));
            }
            s.push('"');
            s
        }
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr } => {
            if matches!(op, UnaryOp::Inv) {
                format!("({}){}", compact_expr(&expr.node), compact_unary_op(*op))
            } else {
                format!("({}{})", compact_unary_op(*op), compact_expr(&expr.node))
            }
        }
        Expr::Binary { op, lhs, rhs } => format!(
            "({} {} {})",
            compact_expr(&lhs.node),
            compact_bin_op(*op),
            compact_expr(&rhs.node)
        ),
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let arg_str: Vec<String> = args.iter().map(compact_call_arg).collect();
            if using.is_empty() {
                format!("{}({})", compact_expr(&callee.node), arg_str.join(", "))
            } else {
                let u: Vec<String> = using
                    .iter()
                    .map(|(k, v)| format!("{k}={}", compact_expr(&v.node)))
                    .collect();
                format!(
                    "{}[{}]({})",
                    compact_expr(&callee.node),
                    u.join(", "),
                    arg_str.join(", ")
                )
            }
        }
        Expr::Field { base, field } => format!("{}.{field}", compact_expr(&base.node)),
        Expr::Index { base, index } => {
            format!("{}[{}]", compact_expr(&base.node), compact_expr(&index.node))
        }
        Expr::Slice { base, start, end } => format!(
            "{}[{}:{}]",
            compact_expr(&base.node),
            start
                .as_ref()
                .map(|e| compact_expr(&e.node))
                .unwrap_or_default(),
            end.as_ref()
                .map(|e| compact_expr(&e.node))
                .unwrap_or_default()
        ),
        Expr::Range {
            start,
            end,
            inclusive,
        } => format!(
            "{}{}{}",
            compact_expr(&start.node),
            if *inclusive { "..=" } else { ".." },
            compact_expr(&end.node)
        ),
        Expr::Tuple(items) => {
            let parts: Vec<String> = items.iter().map(|e| compact_expr(&e.node)).collect();
            format!("({})", parts.join(", "))
        }
        Expr::List(items) => {
            let parts: Vec<String> = items.iter().map(|e| compact_expr(&e.node)).collect();
            format!("[{}]", parts.join(", "))
        }
        Expr::Set(items) => {
            let mut parts: Vec<String> = items.iter().map(|e| compact_expr(&e.node)).collect();
            parts.sort();
            format!("{{{}}}", parts.join(", "))
        }
        Expr::Map(entries) => {
            let mut parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("{}: {}", compact_expr(&k.node), compact_expr(&v.node)))
                .collect();
            parts.sort();
            format!("{{{}}}", parts.join(", "))
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => match filter {
            Some(f) => format!(
                "[{} for {} in {} if {}]",
                compact_expr(&elem.node),
                compact_pattern(var),
                compact_expr(&iter.node),
                compact_expr(&f.node)
            ),
            None => format!(
                "[{} for {} in {}]",
                compact_expr(&elem.node),
                compact_pattern(var),
                compact_expr(&iter.node)
            ),
        },
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => match filter {
            Some(f) => format!(
                "{{{} for {} in {} if {}}}",
                compact_expr(&elem.node),
                compact_pattern(var),
                compact_expr(&iter.node),
                compact_expr(&f.node)
            ),
            None => format!(
                "{{{} for {} in {}}}",
                compact_expr(&elem.node),
                compact_pattern(var),
                compact_expr(&iter.node)
            ),
        },
        Expr::Lambda { params, body } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let b = match body {
                LambdaBody::Expr(e) => compact_expr(&e.node),
                LambdaBody::Block(stmts) => {
                    let ss: Vec<String> = stmts.iter().map(|s| compact_stmt(&s.node)).collect();
                    format!("{{{}}}", ss.join("; "))
                }
            };
            format!("(|{}| {b})", ps.join(", "))
        }
        Expr::InlineSample(e) => format!("(<-$ {})", compact_expr(&e.node)),
        Expr::Card(e) => format!("|{}|", compact_expr(&e.node)),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => format!(
            "(if {} then {} else {})",
            compact_expr(&cond.node),
            compact_expr(&then_expr.node),
            compact_expr(&else_expr.node)
        ),
        Expr::Prob(e) => format!("Pr[{}]", compact_expr(&e.node)),
        Expr::Realizes { proto, func } => {
            format!(
                "{} realizes {}",
                compact_expr(&proto.node),
                compact_expr(&func.node)
            )
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                "indiff({}, {}, sim={})",
                compact_expr(&construction.node),
                compact_expr(&ideal.node),
                compact_expr(&sim.node)
            ),
            None => format!(
                "indiff({}, {})",
                compact_expr(&construction.node),
                compact_expr(&ideal.node)
            ),
        },
    }
}

fn collect_decls(
    items: &[Spanned<TopDecl>],
    decls: &mut BTreeSet<DeclEntry>,
    protos: &mut BTreeMap<String, ProtoMeta>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "fn".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Protocol {
                name,
                threat,
                assuming,
                requires,
                oracles,
                ..
            } => {
                decls.insert(DeclEntry {
                    kind: "protocol".to_string(),
                    name: name.clone(),
                });
                let meta = ProtoMeta {
                    threat: threat.clone(),
                    assuming: assuming.iter().map(|e| compact_expr(&e.node)).collect(),
                    requires: requires.iter().map(|e| compact_expr(&e.node)).collect(),
                    oracles: oracles.iter().map(|(oname, _)| oname.clone()).collect(),
                };
                protos.insert(name.clone(), meta);
            }
            TopDecl::Functionality { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "functionality".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Theorem { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "theorem".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Lemma { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "lemma".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Game { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "game".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Const { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "const".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::SBox { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "sbox".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_decls(body, decls, protos);
            }
            _ => {}
        }
    }
}

fn finite_opt(v: f64) -> Option<f64> {
    if v.is_finite() { Some(v) } else { None }
}

fn compute_security_deltas(
    ir1: &proofoven_ir::TypedIr,
    ir2: &proofoven_ir::TypedIr,
    metric: SecurityMetric,
    metric_name: &str,
) -> Vec<SecurityDelta> {
    let cfg = ProverConfig {
        target_bits: 128.0,
        target_bits_explicit: false,
        metric,
        quantum: false,
        strict_l3: false,
        cli_strict: false,
    };
    let est1: BTreeMap<String, _> = estimate_ir(ir1, &cfg)
        .into_iter()
        .map(|e| (e.target_name.clone(), e))
        .collect();
    let est2: BTreeMap<String, _> = estimate_ir(ir2, &cfg)
        .into_iter()
        .map(|e| (e.target_name.clone(), e))
        .collect();

    let mut targets = BTreeSet::new();
    targets.extend(est1.keys().cloned());
    targets.extend(est2.keys().cloned());

    let mut deltas = Vec::new();
    for target in targets {
        let e1 = est1.get(&target);
        let e2 = est2.get(&target);
        let b1 = e1.and_then(|e| finite_opt(e.overall_provable_bits));
        let b2 = e2.and_then(|e| finite_opt(e.overall_provable_bits));
        let delta = match (b1, b2) {
            (Some(x), Some(y)) => Some(y - x),
            _ => None,
        };
        deltas.push(SecurityDelta {
            metric: metric_name.to_string(),
            target,
            v1_bits: b1,
            v2_bits: b2,
            delta_bits: delta,
            v1_bottleneck: e1.map(|e| e.bottleneck.clone()),
            v2_bottleneck: e2.map(|e| e.bottleneck.clone()),
        });
    }
    deltas
}

pub fn cmd_diff(v1_path: &Path, v2_path: &Path, cfg: &RenderConfig) -> i32 {
    let loaded1 = match parse_and_lower_file(v1_path, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let loaded2 = match parse_and_lower_file(v2_path, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    let mut decls1 = BTreeSet::new();
    let mut protos1 = BTreeMap::new();
    collect_decls(&loaded1.ast.items, &mut decls1, &mut protos1);

    let mut decls2 = BTreeSet::new();
    let mut protos2 = BTreeMap::new();
    collect_decls(&loaded2.ast.items, &mut decls2, &mut protos2);

    let added: Vec<DeclEntry> = decls2.difference(&decls1).cloned().collect();
    let removed: Vec<DeclEntry> = decls1.difference(&decls2).cloned().collect();
    let retained: Vec<DeclEntry> = decls1.intersection(&decls2).cloned().collect();

    let level_v1 = level_name(loaded1.ir.level);
    let level_v2 = level_name(loaded2.ir.level);
    let level_changed = loaded1.ir.level != loaded2.ir.level;

    // Protocol semantic diffs
    let mut proto_names = BTreeSet::new();
    proto_names.extend(protos1.keys().cloned());
    proto_names.extend(protos2.keys().cloned());
    let mut protocol_diffs = Vec::new();
    for name in proto_names {
        match (protos1.get(&name), protos2.get(&name)) {
            (Some(p1), Some(p2)) => {
                let assuming_added: Vec<String> =
                    p2.assuming.difference(&p1.assuming).cloned().collect();
                let assuming_removed: Vec<String> =
                    p1.assuming.difference(&p2.assuming).cloned().collect();
                let requires_added: Vec<String> =
                    p2.requires.difference(&p1.requires).cloned().collect();
                let requires_removed: Vec<String> =
                    p1.requires.difference(&p2.requires).cloned().collect();
                let oracles_added: Vec<String> =
                    p2.oracles.difference(&p1.oracles).cloned().collect();
                let oracles_removed: Vec<String> =
                    p1.oracles.difference(&p2.oracles).cloned().collect();
                let threat_changed = p1.threat != p2.threat;
                if threat_changed
                    || !assuming_added.is_empty()
                    || !assuming_removed.is_empty()
                    || !requires_added.is_empty()
                    || !requires_removed.is_empty()
                    || !oracles_added.is_empty()
                    || !oracles_removed.is_empty()
                {
                    protocol_diffs.push(ProtoDiff {
                        name,
                        status: "changed".to_string(),
                        threat_v1: p1.threat.clone(),
                        threat_v2: p2.threat.clone(),
                        assuming_added,
                        assuming_removed,
                        requires_added,
                        requires_removed,
                        oracles_added,
                        oracles_removed,
                    });
                }
            }
            (None, Some(p2)) => {
                protocol_diffs.push(ProtoDiff {
                    name,
                    status: "added".to_string(),
                    threat_v1: None,
                    threat_v2: p2.threat.clone(),
                    assuming_added: p2.assuming.iter().cloned().collect(),
                    assuming_removed: Vec::new(),
                    requires_added: p2.requires.iter().cloned().collect(),
                    requires_removed: Vec::new(),
                    oracles_added: p2.oracles.iter().cloned().collect(),
                    oracles_removed: Vec::new(),
                });
            }
            (Some(p1), None) => {
                protocol_diffs.push(ProtoDiff {
                    name,
                    status: "removed".to_string(),
                    threat_v1: p1.threat.clone(),
                    threat_v2: None,
                    assuming_added: Vec::new(),
                    assuming_removed: p1.assuming.iter().cloned().collect(),
                    requires_added: Vec::new(),
                    requires_removed: p1.requires.iter().cloned().collect(),
                    oracles_added: Vec::new(),
                    oracles_removed: p1.oracles.iter().cloned().collect(),
                });
            }
            (None, None) => {}
        }
    }

    // Big-O shifts
    let bigo1: BTreeMap<String, _> = analyze_bigo(&loaded1.ir)
        .into_iter()
        .map(|b| (b.target.clone(), b))
        .collect();
    let bigo2: BTreeMap<String, _> = analyze_bigo(&loaded2.ir)
        .into_iter()
        .map(|b| (b.target.clone(), b))
        .collect();
    let mut bigo_targets = BTreeSet::new();
    bigo_targets.extend(bigo1.keys().cloned());
    bigo_targets.extend(bigo2.keys().cloned());

    let mut bigo_shifts = Vec::new();
    for target in bigo_targets {
        match (bigo1.get(&target), bigo2.get(&target)) {
            (Some(b1), Some(b2)) => {
                for (field, x, y) in [
                    ("time", &b1.time, &b2.time),
                    ("rounds", &b1.rounds, &b2.rounds),
                    ("queries", &b1.queries, &b2.queries),
                    ("space", &b1.space, &b2.space),
                ] {
                    if x != y {
                        bigo_shifts.push(BigOShift {
                            target: target.clone(),
                            field: field.to_string(),
                            v1: x.clone(),
                            v2: y.clone(),
                        });
                    }
                }
            }
            (None, Some(b2)) => {
                bigo_shifts.push(BigOShift {
                    target: target.clone(),
                    field: "time".to_string(),
                    v1: "(none)".to_string(),
                    v2: b2.time.clone(),
                });
            }
            (Some(b1), None) => {
                bigo_shifts.push(BigOShift {
                    target: target.clone(),
                    field: "time".to_string(),
                    v1: b1.time.clone(),
                    v2: "(removed)".to_string(),
                });
            }
            (None, None) => {}
        }
    }

    // Concrete bit-security deltas (br-fixed & mw-workfactor)
    let mut security_deltas =
        compute_security_deltas(&loaded1.ir, &loaded2.ir, SecurityMetric::BrFixed, "br-fixed");
    security_deltas.extend(compute_security_deltas(
        &loaded1.ir,
        &loaded2.ir,
        SecurityMetric::MwWorkfactor,
        "mw-workfactor",
    ));

    let has_changes = level_changed
        || !added.is_empty()
        || !removed.is_empty()
        || !protocol_diffs.is_empty()
        || !bigo_shifts.is_empty()
        || security_deltas
            .iter()
            .any(|d| d.delta_bits.is_some_and(|x| x.abs() > 1e-6));

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "v1": loaded1.path,
            "v2": loaded2.path,
            "v1_digest": loaded1.ir.blake3_digest,
            "v2_digest": loaded2.ir.blake3_digest,
            "has_changes": has_changes,
            "level": {
                "v1": level_v1,
                "v2": level_v2,
                "changed": level_changed,
            },
            "declarations": {
                "added": added,
                "removed": removed,
                "retained": retained,
            },
            "protocol_diffs": protocol_diffs,
            "bigo_shifts": bigo_shifts,
            "security_deltas": security_deltas,
        }));
        return 0;
    }

    let mut sections = vec![vec![
        format!(
            "{}  {}  (level: {}, digest: {})",
            cfg.dim("Baseline"),
            cfg.bold(&loaded1.path),
            level_v1,
            cfg.cyan(short_digest(&loaded1.ir.blake3_digest))
        ),
        format!(
            "{}   {}  (level: {}, digest: {})",
            cfg.dim("Updated"),
            cfg.bold(&loaded2.path),
            level_v2,
            cfg.cyan(short_digest(&loaded2.ir.blake3_digest))
        ),
        format!(
            "{}     {}",
            cfg.dim("Level"),
            if level_changed {
                cfg.amber(&format!("{level_v1} -> {level_v2}"))
            } else {
                format!("{level_v1} (unchanged)")
            }
        ),
    ]];

    // Declarations section
    let mut decl_sec = vec![cfg.bold(&format!(
        "Declarations (+{} added, -{} removed, {} retained)",
        added.len(),
        removed.len(),
        retained.len()
    ))];
    for d in &added {
        decl_sec.push(format!("  {} {} {}", cfg.emerald("+"), d.kind, cfg.bold(&d.name)));
    }
    for d in &removed {
        decl_sec.push(format!("  {} {} {}", cfg.crimson("-"), d.kind, cfg.bold(&d.name)));
    }
    if added.is_empty() && removed.is_empty() {
        decl_sec.push("  (no top-level declarations added or removed)".to_string());
    }
    sections.push(decl_sec);

    // Protocol semantic diffs
    if !protocol_diffs.is_empty() {
        let mut psec = vec![cfg.bold("Protocol Semantic Changes")];
        for pd in &protocol_diffs {
            psec.push(format!("  [{}] protocol `{}`", pd.status, cfg.cyan(&pd.name)));
            if pd.threat_v1 != pd.threat_v2 {
                psec.push(format!(
                    "    threat   : {} -> {}",
                    pd.threat_v1.as_deref().unwrap_or("(none)"),
                    pd.threat_v2.as_deref().unwrap_or("(none)")
                ));
            }
            if !pd.assuming_added.is_empty() || !pd.assuming_removed.is_empty() {
                psec.push(format!(
                    "    assuming : +[{}] -[{}]",
                    pd.assuming_added.join(", "),
                    pd.assuming_removed.join(", ")
                ));
            }
            if !pd.requires_added.is_empty() || !pd.requires_removed.is_empty() {
                psec.push(format!(
                    "    requires : +[{}] -[{}]",
                    pd.requires_added.join(", "),
                    pd.requires_removed.join(", ")
                ));
            }
            if !pd.oracles_added.is_empty() || !pd.oracles_removed.is_empty() {
                psec.push(format!(
                    "    oracles  : +[{}] -[{}]",
                    pd.oracles_added.join(", "),
                    pd.oracles_removed.join(", ")
                ));
            }
        }
        sections.push(psec);
    }

    // Big-O shifts
    if !bigo_shifts.is_empty() {
        let mut bsec = vec![cfg.bold("Big-O Complexity Shifts")];
        let mut tbl = make_table(&["Target", "Metric", "v1", "v2"], cfg);
        for s in &bigo_shifts {
            tbl.add_row(vec![
                Cell::new(&s.target),
                Cell::new(&s.field),
                Cell::new(&s.v1),
                Cell::new(&s.v2),
            ]);
        }
        bsec.extend(tbl.to_string().lines().map(|l| l.to_string()));
        sections.push(bsec);
    }

    // Security deltas
    if !security_deltas.is_empty() {
        let mut ssec = vec![cfg.bold("Concrete Bit-Security Deltas (br-fixed & mw-workfactor)")];
        let mut tbl = make_table(&["Metric", "Target", "v1 Bits", "v2 Bits", "Delta"], cfg);
        for d in &security_deltas {
            let v1_s = d
                .v1_bits
                .map(|v| format!("{v:.1} b"))
                .unwrap_or_else(|| "∞ / n/a".to_string());
            let v2_s = d
                .v2_bits
                .map(|v| format!("{v:.1} b"))
                .unwrap_or_else(|| "∞ / n/a".to_string());
            let delta_s = d
                .delta_bits
                .map(|v| format!("{v:+.1} b"))
                .unwrap_or_else(|| "n/a".to_string());
            let delta_cell = if cfg.use_color {
                match d.delta_bits {
                    Some(v) if v > 1e-6 => Cell::new(delta_s).fg(Color::Rgb {
                        r: 52,
                        g: 211,
                        b: 153,
                    }),
                    Some(v) if v < -1e-6 => Cell::new(delta_s).fg(Color::Rgb {
                        r: 239,
                        g: 68,
                        b: 68,
                    }),
                    _ => Cell::new(delta_s),
                }
            } else {
                Cell::new(delta_s)
            };
            tbl.add_row(vec![
                Cell::new(&d.metric),
                Cell::new(&d.target),
                Cell::new(v1_s),
                Cell::new(v2_s),
                delta_cell,
            ]);
        }
        ssec.extend(tbl.to_string().lines().map(|l| l.to_string()));
        sections.push(ssec);
    }

    let badge = if has_changes {
        cfg.amber("DIFF DETECTED")
    } else {
        cfg.emerald("IDENTICAL")
    };
    print!(
        "{}",
        render_card(
            "ProofOven Semantic Diff",
            &badge,
            &sections,
            cfg,
            Some(if has_changes {
                (245, 180, 65)
            } else {
                (52, 211, 153)
            })
        )
    );
    0
}
