use super::compact::{compact_call_arg, compact_param, compact_stmt};
use super::compact_expr::compact_expr;
use proofoven_syntax::ast::{
    AttackAction, AttackBlock, AttackHandler, Attr, CohortDecl, CostSpec, GamePatch, HopStep,
    HopStrategy, ImportItem, InputBind, InputBindKind, ProofItem, ProtoStmt, StubConstraints,
    StubIdealModel, TheoremHeaders, TopDecl, TypeArg, TypeExpr,
};
use proofoven_syntax::{Level, Spanned};

fn level_str(level: Level) -> &'static str {
    match level {
        Level::L0 => "L0",
        Level::L1 => "L1",
        Level::L2 => "L2",
        Level::L3 => "L3",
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

fn compact_attrs(attrs: &[Attr]) -> String {
    if attrs.is_empty() {
        return String::new();
    }
    let parts: Vec<String> = attrs
        .iter()
        .map(|a| {
            let args: Vec<String> = a.args.iter().map(compact_call_arg).collect();
            if args.is_empty() {
                format!("@{}", a.name)
            } else {
                format!("@{}({})", a.name, args.join(", "))
            }
        })
        .collect();
    format!("[{}] ", parts.join(" "))
}

pub(super) fn compact_import_item(imp: &ImportItem) -> String {
    let mut s = imp.path.join(".");
    if !imp.group.is_empty() {
        let mut g = imp.group.clone();
        g.sort();
        s.push_str(&format!(".{{{}}}", g.join(", ")));
    }
    if let Some(ref alias) = imp.alias {
        s.push_str(&format!(" as {alias}"));
    }
    s
}

fn compact_cohort(c: &CohortDecl) -> String {
    match &c.threshold {
        Some(t) => format!(
            "cohort {}({}, threshold={})",
            c.name,
            compact_expr(&c.size.node),
            compact_expr(&t.node)
        ),
        None => format!("cohort {}({})", c.name, compact_expr(&c.size.node)),
    }
}

fn compact_cost(cost: &CostSpec) -> String {
    let mut parts = Vec::new();
    if let Some(ref e) = cost.time {
        parts.push(format!("time={}", compact_expr(&e.node)));
    }
    if let Some(ref e) = cost.rounds {
        parts.push(format!("rounds={}", compact_expr(&e.node)));
    }
    if let Some(ref e) = cost.queries {
        parts.push(format!("queries={}", compact_expr(&e.node)));
    }
    if let Some(ref e) = cost.space {
        parts.push(format!("space={}", compact_expr(&e.node)));
    }
    if let Some(ref e) = cost.comm_bits {
        parts.push(format!("comm_bits={}", compact_expr(&e.node)));
    }
    format!("Cost{{{}}}", parts.join(", "))
}

fn compact_stub_ideal(ideal: &StubIdealModel) -> String {
    if ideal.args.is_empty() {
        ideal.name.clone()
    } else {
        format!("{}({})", ideal.name, ideal.args.join(", "))
    }
}

fn compact_stub_constraints(c: &StubConstraints) -> String {
    let mut props: Vec<&str> = c.properties.iter().map(|s| s.node.as_str()).collect();
    props.sort();
    let mut views: Vec<&str> = c.view.iter().map(|s| s.node.as_str()).collect();
    views.sort();
    let mut forbids: Vec<&str> = c.forbid.iter().map(|s| s.node.as_str()).collect();
    forbids.sort();
    let laws: Vec<String> = c
        .laws
        .iter()
        .map(|l| {
            let ps: Vec<String> = l.params.iter().map(compact_param).collect();
            format!("law {}({}): {}", l.name, ps.join(", "), compact_expr(&l.expr.node))
        })
        .collect();
    format!(
        "props=[{}] view=[{}] forbid=[{}] threat={} min_bits={:?} laws=[{}]",
        props.join(","),
        views.join(","),
        forbids.join(","),
        c.threat.as_ref().map(|t| t.node.as_str()).unwrap_or(""),
        c.min_bits.as_ref().map(|m| (m.classical, m.quantum)),
        laws.join("; ")
    )
}

fn compact_headers(h: &TheoremHeaders) -> String {
    let mut req: Vec<String> = h.requires.iter().map(|e| compact_expr(&e.node)).collect();
    req.sort();
    let mut ass: Vec<String> = h.assuming.iter().map(|e| compact_expr(&e.node)).collect();
    ass.sort();
    format!(
        "requires=[{}] assuming=[{}] threat={} claim={} bound={}",
        req.join(", "),
        ass.join(", "),
        h.threat.as_deref().unwrap_or(""),
        h.claim
            .as_ref()
            .map(|e| compact_expr(&e.node))
            .unwrap_or_default(),
        h.bound
            .as_ref()
            .map(|e| compact_expr(&e.node))
            .unwrap_or_default()
    )
}

fn compact_game_patch(p: &GamePatch) -> String {
    match p {
        GamePatch::Replace {
            target,
            replacement,
        } => format!(
            "replace {} => {}",
            compact_expr(&target.node),
            compact_expr(&replacement.node)
        ),
        GamePatch::OnHandler {
            trigger,
            args,
            guard,
            body,
        } => {
            let a: Vec<String> = args.iter().map(|e| compact_expr(&e.node)).collect();
            let b: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "on {trigger}({}) guard={}: {{{}}}",
                a.join(", "),
                guard
                    .as_ref()
                    .map(|g| compact_expr(&g.node))
                    .unwrap_or_default(),
                b.join("; ")
            )
        }
        GamePatch::Stmt(st) => compact_stmt(st),
    }
}

fn compact_strategy(s: &HopStrategy) -> String {
    let args: Vec<String> = s.args.iter().map(|e| compact_expr(&e.node)).collect();
    format!(
        "{}({})[{}] loss={}",
        s.kind,
        args.join(", "),
        s.detail,
        s.loss
            .as_ref()
            .map(|e| compact_expr(&e.node))
            .unwrap_or_default()
    )
}

fn compact_hop_step(h: &HopStep) -> String {
    format!(
        "~> {} by {} | loss={}",
        compact_expr(&h.target.node),
        compact_strategy(&h.strategy),
        h.loss
            .as_ref()
            .map(|e| compact_expr(&e.node))
            .unwrap_or_default()
    )
}

fn compact_proof_item(item: &ProofItem) -> String {
    match item {
        ProofItem::Case {
            kind,
            parties,
            using,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(|p| compact_proof_item(&p.node)).collect();
            format!(
                "case {kind}({}) using={}: {{{}}}",
                parties.join(", "),
                using
                    .as_ref()
                    .map(|u| compact_expr(&u.node))
                    .unwrap_or_default(),
                bs.join("; ")
            )
        }
        ProofItem::Game {
            name,
            base,
            patches,
            body,
        } => {
            let ps: Vec<String> = patches.iter().map(|p| compact_game_patch(&p.node)).collect();
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "game {name} base={} patches=[{}] {{{}}}",
                base.as_ref()
                    .map(|b| compact_expr(&b.node))
                    .unwrap_or_default(),
                ps.join("; "),
                bs.join("; ")
            )
        }
        ProofItem::HopChain { start, hops } => {
            let hs: Vec<String> = hops.iter().map(compact_hop_step).collect();
            format!("{} {}", compact_expr(&start.node), hs.join(" "))
        }
        ProofItem::ByStrategy(s) => format!("by {}", compact_strategy(s)),
        ProofItem::CheckBound { lhs, rhs } => {
            format!("check {} <= {}", compact_expr(&lhs.node), compact_expr(&rhs.node))
        }
        ProofItem::Stmt(st) => compact_stmt(st),
    }
}

fn compact_proto_stmt(ps: &ProtoStmt) -> String {
    match ps {
        ProtoStmt::State(binds) => {
            let bs: Vec<String> = binds
                .iter()
                .map(|(k, v)| format!("{k}={}", compact_expr(&v.node)))
                .collect();
            format!("state: {{{}}}", bs.join(", "))
        }
        ProtoStmt::ManualRound { round_num, body } => {
            let bs: Vec<String> = body.iter().map(|p| compact_proto_stmt(&p.node)).collect();
            format!("round {round_num}: {{{}}}", bs.join("; "))
        }
        ProtoStmt::LoopRound { var, range, body } => {
            let bs: Vec<String> = body.iter().map(|p| compact_proto_stmt(&p.node)).collect();
            format!(
                "round {var} in {}: {{{}}}",
                compact_expr(&range.node),
                bs.join("; ")
            )
        }
        ProtoStmt::Phase { name, body } => {
            let bs: Vec<String> = body.iter().map(|p| compact_proto_stmt(&p.node)).collect();
            format!("phase {name}: {{{}}}", bs.join("; "))
        }
        ProtoStmt::PartyBlock { party, body } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!("{party}: {{{}}}", bs.join("; "))
        }
        ProtoStmt::SendArrow { from, to, msg } => {
            format!("{from} -> {to}: {}", compact_expr(&msg.node))
        }
        ProtoStmt::OnHandler {
            trigger,
            args,
            guard,
            body,
        } => {
            let a: Vec<String> = args.iter().map(|e| compact_expr(&e.node)).collect();
            let b: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "on {trigger}({}) guard={}: {{{}}}",
                a.join(", "),
                guard
                    .as_ref()
                    .map(|g| compact_expr(&g.node))
                    .unwrap_or_default(),
                b.join("; ")
            )
        }
        ProtoStmt::Stmt(st) => compact_stmt(st),
    }
}

fn compact_input_bind(ib: &InputBind) -> String {
    let idx = ib
        .index
        .as_ref()
        .map(|e| format!("[{}]", compact_expr(&e.node)))
        .unwrap_or_default();
    let kind = match &ib.kind {
        InputBindKind::Exact(e) => compact_expr(&e.node),
        InputBindKind::Random { dist, constraint } => format!(
            "<-$ {} where {}",
            compact_expr(&dist.node),
            constraint
                .as_ref()
                .map(|c| compact_expr(&c.node))
                .unwrap_or_default()
        ),
        InputBindKind::Generator(e) => format!("gen {}", compact_expr(&e.node)),
        InputBindKind::Coins {
            label,
            round,
            value,
        } => format!(
            "coins {label}@{} = {}",
            round
                .as_ref()
                .map(|r| compact_expr(&r.node))
                .unwrap_or_default(),
            compact_expr(&value.node)
        ),
    };
    format!("{}{idx} = {kind}", ib.target.join("."))
}

fn compact_attack_action(a: &AttackAction) -> String {
    match a {
        AttackAction::Forward { value } => format!("forward {}", compact_expr(&value.node)),
        AttackAction::Drop { value } => format!("drop {}", compact_expr(&value.node)),
        AttackAction::Inject { value, args } => {
            let ps: Vec<String> = args.iter().map(compact_call_arg).collect();
            format!("inject {}({})", compact_expr(&value.node), ps.join(", "))
        }
        AttackAction::Stmt(st) => compact_stmt(&st.node),
    }
}

fn compact_attack_handler(h: &AttackHandler) -> String {
    let args: Vec<String> = h.args.iter().map(compact_call_arg).collect();
    let body: Vec<String> = h.body.iter().map(compact_attack_action).collect();
    format!(
        "on {}({}) as {}: {{{}}}",
        h.trigger,
        args.join(", "),
        h.capture.as_deref().unwrap_or(""),
        body.join("; ")
    )
}

fn compact_attack_block(ab: &AttackBlock) -> String {
    let body: Vec<String> = ab.body.iter().map(|s| compact_stmt(&s.node)).collect();
    let handlers: Vec<String> = ab.handlers.iter().map(compact_attack_handler).collect();
    format!("attack {}: {{{}; {}}}", ab.name, body.join("; "), handlers.join("; "))
}

pub(super) fn compact_top_decl(decl: &TopDecl) -> String {
    match decl {
        TopDecl::Level(lvl) => format!("level {}", level_str(*lvl)),
        TopDecl::Import(imps) => {
            let parts: Vec<String> = imps.iter().map(compact_import_item).collect();
            format!("import {}", parts.join(", "))
        }
        TopDecl::Module {
            attrs,
            name,
            params,
            body,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let bs: Vec<String> = body.iter().map(|d| compact_top_decl(&d.node)).collect();
            format!("{}module {name}({}): {{{}}}", compact_attrs(attrs), ps.join(", "), bs.join("; "))
        }
        TopDecl::SecParam { name, default } => format!(
            "secparam {name} = {}",
            default
                .as_ref()
                .map(|e| compact_expr(&e.node))
                .unwrap_or_default()
        ),
        TopDecl::Const { name, ty, value } => format!(
            "const {name}: {} = {}",
            ty.as_ref().map(compact_type_expr).unwrap_or_default(),
            compact_expr(&value.node)
        ),
        TopDecl::TypeAlias {
            name,
            params,
            target,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            format!(
                "type {name}({}) = {}",
                ps.join(", "),
                target.as_ref().map(compact_type_expr).unwrap_or_default()
            )
        }
        TopDecl::Struct {
            attrs,
            name,
            fields,
        } => {
            let fs: Vec<String> = fields
                .iter()
                .map(|(fnm, fty)| format!("{fnm}: {}", compact_type_expr(fty)))
                .collect();
            format!("{}struct {name}: {{{}}}", compact_attrs(attrs), fs.join(", "))
        }
        TopDecl::Enum {
            attrs,
            name,
            variants,
        } => {
            let vs: Vec<String> = variants
                .iter()
                .map(|(vnm, vtys)| {
                    if vtys.is_empty() {
                        vnm.clone()
                    } else {
                        let ts: Vec<String> = vtys.iter().map(compact_type_expr).collect();
                        format!("{vnm}({})", ts.join(", "))
                    }
                })
                .collect();
            format!("{}enum {name}: {{{}}}", compact_attrs(attrs), vs.join(", "))
        }
        TopDecl::Algebra {
            attrs,
            name,
            params,
            bounds,
            alias,
            body,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let bs: Vec<String> = body.iter().map(|d| compact_top_decl(&d.node)).collect();
            format!(
                "{}algebra {name}({}) : {} = {} {{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                bounds.join(" + "),
                alias.as_ref().map(compact_type_expr).unwrap_or_default(),
                bs.join("; ")
            )
        }
        TopDecl::SBox {
            attrs,
            name,
            param,
            ret,
            where_binds,
            table,
            body,
        } => {
            let wb: Vec<String> = where_binds
                .iter()
                .map(|(k, v)| format!("{k}={}", compact_expr(&v.node)))
                .collect();
            let tbl = table
                .as_ref()
                .map(|xs| {
                    xs.iter()
                        .map(|e| compact_expr(&e.node))
                        .collect::<Vec<_>>()
                        .join(",")
                })
                .unwrap_or_default();
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}sbox {name}({}) -> {} where [{}] table=[{}] {{{}}}",
                compact_attrs(attrs),
                compact_param(param),
                ret.as_ref().map(compact_type_expr).unwrap_or_default(),
                wb.join(", "),
                tbl,
                bs.join("; ")
            )
        }
        TopDecl::Scheme {
            attrs,
            name,
            params,
            kinds,
            bounds,
            body,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let bs: Vec<String> = body.iter().map(|d| compact_top_decl(&d.node)).collect();
            format!(
                "{}scheme {name}({}) is {} bounds=[{}]: {{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                kinds.join(" + "),
                bounds.join(" + "),
                bs.join("; ")
            )
        }
        TopDecl::SchemeAlias { attrs, name, value } => {
            format!("{}alias {name} = {}", compact_attrs(attrs), compact_expr(&value.node))
        }
        TopDecl::Impl {
            attrs,
            path,
            for_ty,
            where_clause,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(|d| compact_top_decl(&d.node)).collect();
            format!(
                "{}impl {} for {} where {}: {{{}}}",
                compact_attrs(attrs),
                path.join("."),
                for_ty.as_ref().map(compact_type_expr).unwrap_or_default(),
                where_clause
                    .as_ref()
                    .map(|e| compact_expr(&e.node))
                    .unwrap_or_default(),
                bs.join("; ")
            )
        }
        TopDecl::Stub {
            attrs,
            name,
            params,
            ty,
            as_ideal,
            constraints,
            body,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}stub {name}({}): {} as {} [{}] {{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                ty.as_ref().map(compact_type_expr).unwrap_or_default(),
                as_ideal
                    .as_ref()
                    .map(|m| compact_stub_ideal(&m.node))
                    .unwrap_or_default(),
                compact_stub_constraints(constraints),
                bs.join("; ")
            )
        }
        TopDecl::Oracle {
            attrs,
            name,
            params,
            ty,
            body,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}oracle {name}({}): {} {{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                ty.as_ref().map(compact_type_expr).unwrap_or_default(),
                bs.join("; ")
            )
        }
        TopDecl::Assumption {
            attrs,
            name,
            params,
            body,
            games,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            let gs: Vec<String> = games.iter().map(|g| compact_top_decl(&g.node)).collect();
            format!(
                "{}assumption {name}({}): {{{}}} games=[{}]",
                compact_attrs(attrs),
                ps.join(", "),
                bs.join("; "),
                gs.join("; ")
            )
        }
        TopDecl::Reduction {
            attrs,
            name,
            params,
            assumption,
            body,
            methods,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            let ms: Vec<String> = methods.iter().map(|m| compact_top_decl(&m.node)).collect();
            format!(
                "{}reduction {name}({}) for {}: {{{}}} methods=[{}]",
                compact_attrs(attrs),
                ps.join(", "),
                assumption
                    .as_ref()
                    .map(|e| compact_expr(&e.node))
                    .unwrap_or_default(),
                bs.join("; "),
                ms.join("; ")
            )
        }
        TopDecl::Functionality {
            attrs,
            name,
            params,
            parties,
            state,
            leakage,
            body,
            cohorts,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let st: Vec<String> = state
                .iter()
                .map(|(k, v)| format!("{k}={}", compact_expr(&v.node)))
                .collect();
            let lk: Vec<String> = leakage
                .iter()
                .map(|(k, t)| {
                    format!(
                        "{k}: {}",
                        t.as_ref().map(compact_type_expr).unwrap_or_default()
                    )
                })
                .collect();
            let bs: Vec<String> = body.iter().map(|p| compact_proto_stmt(&p.node)).collect();
            let cs: Vec<String> = cohorts.iter().map(|c| compact_cohort(&c.node)).collect();
            format!(
                "{}functionality {name}({}) parties=[{}] state=[{}] leak=[{}] cohorts=[{}] {{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                parties.join(","),
                st.join(","),
                lk.join(","),
                cs.join(";"),
                bs.join("; ")
            )
        }
        TopDecl::Protocol {
            attrs,
            name,
            params,
            parties,
            realizes,
            requires,
            assuming,
            threat,
            oracles,
            channels,
            body,
            cohorts,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let mut req: Vec<String> = requires.iter().map(|e| compact_expr(&e.node)).collect();
            req.sort();
            let mut ass: Vec<String> = assuming.iter().map(|e| compact_expr(&e.node)).collect();
            ass.sort();
            let mut orc: Vec<String> = oracles
                .iter()
                .map(|(k, v)| format!("{k}={}", compact_expr(&v.node)))
                .collect();
            orc.sort();
            let mut ch: Vec<&str> = channels.iter().map(|c| c.node.as_str()).collect();
            ch.sort();
            let bs: Vec<String> = body.iter().map(|p| compact_proto_stmt(&p.node)).collect();
            let cs: Vec<String> = cohorts.iter().map(|c| compact_cohort(&c.node)).collect();
            format!(
                "{}protocol {name}({}) parties=[{}] realizes={} req=[{}] ass=[{}] threat={} oracles=[{}] ch=[{}] cohorts=[{}] {{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                parties.join(","),
                realizes
                    .as_ref()
                    .map(|e| compact_expr(&e.node))
                    .unwrap_or_default(),
                req.join(","),
                ass.join(","),
                threat.as_deref().unwrap_or(""),
                orc.join(","),
                ch.join(","),
                cs.join(";"),
                bs.join("; ")
            )
        }
        TopDecl::ZkTx {
            attrs,
            name,
            public_params,
            private_params,
            state,
            requires,
        } => {
            let pubp: Vec<String> = public_params.iter().map(compact_param).collect();
            let privp: Vec<String> = private_params.iter().map(compact_param).collect();
            let st: Vec<String> = state
                .iter()
                .map(|(k, v)| format!("{k}={}", compact_expr(&v.node)))
                .collect();
            let req: Vec<String> = requires.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}zk_tx {name}(pub=[{}], priv=[{}]) state=[{}] req={{{}}}",
                compact_attrs(attrs),
                pubp.join(","),
                privp.join(","),
                st.join(","),
                req.join("; ")
            )
        }
        TopDecl::Game {
            attrs,
            name,
            params,
            base,
            patches,
            body,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let pts: Vec<String> = patches.iter().map(|p| compact_game_patch(&p.node)).collect();
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}game {name}({}) base={} patches=[{}] {{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                base.as_ref()
                    .map(|e| compact_expr(&e.node))
                    .unwrap_or_default(),
                pts.join("; "),
                bs.join("; ")
            )
        }
        TopDecl::Simulator {
            attrs,
            name,
            for_proto,
            realizing,
            synthesize,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}simulator {name} for {} realizing {} synth={synthesize} {{{}}}",
                compact_attrs(attrs),
                compact_expr(&for_proto.node),
                compact_expr(&realizing.node),
                bs.join("; ")
            )
        }
        TopDecl::Scenario {
            attrs,
            name,
            target,
            seed,
            inputs,
            parties,
            attacks,
            steps,
            expects,
        } => {
            let ins: Vec<String> = inputs.iter().map(|i| compact_input_bind(&i.node)).collect();
            let atks: Vec<String> = attacks
                .iter()
                .map(|a| compact_attack_block(&a.node))
                .collect();
            let sts: Vec<String> = steps.iter().map(|s| compact_stmt(&s.node)).collect();
            let exs: Vec<String> = expects.iter().map(|e| compact_expr(&e.node)).collect();
            format!(
                "{}scenario {name} target={} seed={} inputs=[{}] parties=[{}] attacks=[{}] steps={{{}}} expects=[{}]",
                compact_attrs(attrs),
                compact_expr(&target.node),
                seed.map(|s| s.to_string()).unwrap_or_default(),
                ins.join(";"),
                parties.join(","),
                atks.join(";"),
                sts.join(";"),
                exs.join(";")
            )
        }
        TopDecl::Detector {
            attrs,
            name,
            ir_layer,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!("{}detector {name}({ir_layer}): {{{}}}", compact_attrs(attrs), bs.join("; "))
        }
        TopDecl::AttackModel {
            attrs,
            name,
            ir_layer,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}attack_model {name}({ir_layer}): {{{}}}",
                compact_attrs(attrs),
                bs.join("; ")
            )
        }
        TopDecl::Test { attrs, name, body } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!("{}test {name:?}: {{{}}}", compact_attrs(attrs), bs.join("; "))
        }
        TopDecl::Property {
            attrs,
            name,
            trials,
            body,
        } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}property {name:?} trials={trials}: {{{}}}",
                compact_attrs(attrs),
                bs.join("; ")
            )
        }
        TopDecl::Bench { attrs, name, body } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}bench {}: {{{}}}",
                compact_attrs(attrs),
                name.as_deref().unwrap_or(""),
                bs.join("; ")
            )
        }
        TopDecl::Fn {
            attrs,
            name,
            params,
            ret,
            cost,
            decreases,
            body,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}fn {name}({}) -> {} {} dec={}: {{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                ret.as_ref().map(compact_type_expr).unwrap_or_default(),
                cost.as_ref().map(compact_cost).unwrap_or_default(),
                decreases
                    .as_ref()
                    .map(|e| compact_expr(&e.node))
                    .unwrap_or_default(),
                bs.join("; ")
            )
        }
        TopDecl::Sketch {
            attrs,
            name,
            params,
            ret,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            format!(
                "{}sketch {name}({}) -> {}",
                compact_attrs(attrs),
                ps.join(", "),
                ret.as_ref().map(compact_type_expr).unwrap_or_default()
            )
        }
        TopDecl::Lemma {
            attrs,
            name,
            params,
            headers,
            proof,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let pf: Vec<String> = proof.iter().map(|p| compact_proof_item(&p.node)).collect();
            format!(
                "{}lemma {name}({}) [{}] proof={{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                compact_headers(headers),
                pf.join("; ")
            )
        }
        TopDecl::Theorem {
            attrs,
            name,
            params,
            headers,
            proof,
            refine,
        } => {
            let ps: Vec<String> = params.iter().map(compact_param).collect();
            let pf: Vec<String> = proof.iter().map(|p| compact_proof_item(&p.node)).collect();
            let rf: Vec<String> = refine.iter().map(|s| compact_stmt(&s.node)).collect();
            format!(
                "{}theorem {name}({}) [{}] proof={{{}}} refine={{{}}}",
                compact_attrs(attrs),
                ps.join(", "),
                compact_headers(headers),
                pf.join("; "),
                rf.join("; ")
            )
        }
        TopDecl::Refine { target, body } => {
            let bs: Vec<String> = body.iter().map(|s| compact_stmt(&s.node)).collect();
            format!("refine {target}: {{{}}}", bs.join("; "))
        }
        TopDecl::Stmt(st) => compact_stmt(st),
    }
}

pub(super) fn count_admits_in_proof(proof: &[Spanned<ProofItem>]) -> usize {
    let mut n = 0usize;
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => n += count_admits_in_proof(body),
            ProofItem::HopChain { hops, .. } => {
                for h in hops {
                    if h.strategy.kind.eq_ignore_ascii_case("admit")
                        || h.strategy.detail.to_ascii_lowercase().contains("admit")
                    {
                        n += 1;
                    }
                }
            }
            ProofItem::ByStrategy(s) => {
                if s.kind.eq_ignore_ascii_case("admit")
                    || s.detail.to_ascii_lowercase().contains("admit")
                {
                    n += 1;
                }
            }
            _ => {}
        }
    }
    n
}
