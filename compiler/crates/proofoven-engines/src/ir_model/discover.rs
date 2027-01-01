use proofoven_ir::schemes::SchemeInfo;
use proofoven_ir::TypedIr;
use proofoven_syntax::{Expr, ProtoStmt, SourceFile, Spanned, Stmt, TopDecl};
use std::collections::BTreeMap;

use super::ast_scan::eval_concrete_range;
use super::lower::lower_protocol_decl;
use super::types::{ModelError, SymbolicProtocolModel};

fn collect_protocols_and_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    inherited_fns: &BTreeMap<String, &'a TopDecl>,
    out_protocols: &mut Vec<(&'a TopDecl, BTreeMap<String, &'a TopDecl>)>,
) {
    let mut local_fns = inherited_fns.clone();
    for item in items {
        if let TopDecl::Fn { name, .. } = &item.node {
            local_fns.insert(name.clone(), &item.node);
        }
    }
    for item in items {
        match &item.node {
            TopDecl::Protocol { .. } => {
                out_protocols.push((&item.node, local_fns.clone()));
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. }
            | TopDecl::Assumption { games: body, .. }
            | TopDecl::Reduction { methods: body, .. } => {
                collect_protocols_and_fns(body, &local_fns, out_protocols);
            }
            _ => {}
        }
    }
}

fn build_scheme_info_map(ir: &TypedIr) -> BTreeMap<String, SchemeInfo> {
    let mut bare_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for s in &ir.schemes {
        *bare_counts.entry(s.name.as_str()).or_insert(0) += 1;
    }
    let mut map = BTreeMap::new();
    for s in &ir.schemes {
        map.insert(s.qualified_name.clone(), s.clone());
        if bare_counts.get(s.name.as_str()).copied() == Some(1) {
            map.insert(s.name.clone(), s.clone());
        }
    }
    map
}

/// Lower the first `protocol` declaration from `(&SourceFile, &TypedIr)`
/// (including protocols nested inside `module`, `algebra`, `scheme`, `impl`,
/// `assumption`, or `reduction` blocks).
pub fn lower_to_symbolic_model(
    source: &SourceFile,
    ir: &TypedIr,
) -> Result<SymbolicProtocolModel, ModelError> {
    let scheme_infos = build_scheme_info_map(ir);
    let mut protocols = Vec::new();
    collect_protocols_and_fns(&source.items, &BTreeMap::new(), &mut protocols);
    if let Some((decl, user_fns)) = protocols.into_iter().next() {
        return lower_protocol_decl(decl, &user_fns, &scheme_infos);
    }
    Err(ModelError::NoProtocolFound)
}

/// Lower a named `protocol` declaration from `(&SourceFile, &TypedIr)`
/// (including protocols nested inside `module`, `algebra`, `scheme`, `impl`,
/// `assumption`, or `reduction` blocks).
pub fn lower_named_protocol(
    source: &SourceFile,
    ir: &TypedIr,
    name: &str,
) -> Result<SymbolicProtocolModel, ModelError> {
    let scheme_infos = build_scheme_info_map(ir);
    let mut protocols = Vec::new();
    collect_protocols_and_fns(&source.items, &BTreeMap::new(), &mut protocols);
    for (decl, user_fns) in protocols {
        if let TopDecl::Protocol { name: pname, .. } = decl {
            if pname == name {
                return lower_protocol_decl(decl, &user_fns, &scheme_infos);
            }
        }
    }
    Err(ModelError::ProtocolNotFound(name.to_string()))
}

#[derive(Debug, Clone)]
pub(super) struct FlatEvent {
    pub(super) kind: FlatEventKind,
}

#[derive(Debug, Clone)]
pub(super) enum FlatEventKind {
    PartyStmt { party: String, stmt: Stmt },
    SendArrow { from: String, to: String, msg: Expr },
}

pub(super) fn flatten_proto_stmts(
    body: &[Spanned<ProtoStmt>],
    out: &mut Vec<FlatEvent>,
    unsupported: &mut Vec<String>,
) {
    let mut current_party: Option<String> = None;
    for ps in body {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                flatten_proto_stmts(body, out, unsupported);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                if let Some(iters) = eval_concrete_range(&range.node) {
                    if iters > 8 {
                        unsupported.push(format!("LoopRound `{var}` bound {iters} exceeds limit 8"));
                    } else {
                        for _ in 0..iters {
                            flatten_proto_stmts(body, out, unsupported);
                        }
                    }
                } else {
                    unsupported.push(format!("unbounded LoopRound `{var}`"));
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                current_party = Some(party.clone());
                for st in body {
                    out.push(FlatEvent {
                        kind: FlatEventKind::PartyStmt {
                            party: party.clone(),
                            stmt: st.node.clone(),
                        },
                    });
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                out.push(FlatEvent {
                    kind: FlatEventKind::SendArrow {
                        from: from.clone(),
                        to: to.clone(),
                        msg: msg.node.clone(),
                    },
                });
            }
            ProtoStmt::OnHandler { trigger, .. } => {
                unsupported.push(format!("OnHandler `{trigger}`"));
            }
            ProtoStmt::State(_) => {
                unsupported.push("mutable protocol `state` block".to_string());
            }
            ProtoStmt::Stmt(st) => {
                if let Some(p) = &current_party {
                    out.push(FlatEvent {
                        kind: FlatEventKind::PartyStmt {
                            party: p.clone(),
                            stmt: st.clone(),
                        },
                    });
                } else {
                    unsupported.push("top-level protocol statement outside party block".to_string());
                }
            }
        }
    }
}
