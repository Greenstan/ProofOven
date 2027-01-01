use proofoven_syntax::*;

use super::tokens::{
    collect_attrs_tokens, collect_expr_tokens, collect_game_patches_tokens,
    collect_params_tokens, collect_proto_stmts_tokens, collect_stmt_tokens,
    collect_stmts_tokens, collect_type_tokens, push_token,
};

fn collect_proof_items_tokens(items: &[Spanned<ProofItem>], out: &mut Vec<String>) {
    for item in items {
        match &item.node {
            ProofItem::Case {
                parties,
                using,
                body,
                ..
            } => {
                for p in parties {
                    push_token(out, p);
                }
                if let Some(u) = using {
                    collect_expr_tokens(&u.node, out);
                }
                collect_proof_items_tokens(body, out);
            }
            ProofItem::Game {
                name,
                base,
                patches,
                body,
            } => {
                push_token(out, name);
                if let Some(b) = base {
                    collect_expr_tokens(&b.node, out);
                }
                collect_game_patches_tokens(patches, out);
                collect_stmts_tokens(body, out);
            }
            ProofItem::HopChain { start, hops } => {
                collect_expr_tokens(&start.node, out);
                for h in hops {
                    collect_expr_tokens(&h.target.node, out);
                    push_token(out, &h.strategy.kind);
                    push_token(out, &h.strategy.detail);
                    for a in &h.strategy.args {
                        collect_expr_tokens(&a.node, out);
                    }
                    if let Some(l) = &h.loss {
                        collect_expr_tokens(&l.node, out);
                    }
                    if let Some(l) = &h.strategy.loss {
                        collect_expr_tokens(&l.node, out);
                    }
                }
            }
            ProofItem::ByStrategy(s) => {
                push_token(out, &s.kind);
                push_token(out, &s.detail);
                for a in &s.args {
                    collect_expr_tokens(&a.node, out);
                }
                if let Some(l) = &s.loss {
                    collect_expr_tokens(&l.node, out);
                }
            }
            ProofItem::CheckBound { lhs, rhs } => {
                collect_expr_tokens(&lhs.node, out);
                collect_expr_tokens(&rhs.node, out);
            }
            ProofItem::Stmt(s) => collect_stmt_tokens(s, out),
        }
    }
}

fn collect_theorem_headers_tokens(headers: &TheoremHeaders, out: &mut Vec<String>) {
    for e in &headers.requires {
        collect_expr_tokens(&e.node, out);
    }
    for e in &headers.assuming {
        collect_expr_tokens(&e.node, out);
    }
    if let Some(t) = &headers.threat {
        push_token(out, t);
    }
    if let Some(c) = &headers.claim {
        collect_expr_tokens(&c.node, out);
    }
    if let Some(b) = &headers.bound {
        collect_expr_tokens(&b.node, out);
    }
}

pub(super) fn collect_top_decl_tokens(decl: &TopDecl, out: &mut Vec<String>) {
    match decl {
        TopDecl::Fn {
            attrs,
            name,
            params,
            ret,
            decreases,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(r) = ret {
                collect_type_tokens(r, out);
            }
            if let Some(d) = decreases {
                collect_expr_tokens(&d.node, out);
            }
            collect_stmts_tokens(body, out);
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
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            for p in parties {
                push_token(out, p);
            }
            if let Some(r) = realizes {
                collect_expr_tokens(&r.node, out);
            }
            for e in requires.iter().chain(assuming.iter()) {
                collect_expr_tokens(&e.node, out);
            }
            if let Some(t) = threat {
                push_token(out, t);
            }
            for (k, v) in oracles {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            for c in channels {
                push_token(out, &c.node);
            }
            collect_proto_stmts_tokens(body, out);
        }
        TopDecl::Functionality {
            attrs,
            name,
            params,
            parties,
            state,
            leakage,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            for p in parties {
                push_token(out, p);
            }
            for (k, v) in state {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            for (k, ty) in leakage {
                push_token(out, k);
                if let Some(t) = ty {
                    collect_type_tokens(t, out);
                }
            }
            collect_proto_stmts_tokens(body, out);
        }
        TopDecl::Scheme {
            attrs,
            name,
            params,
            kinds,
            bounds,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            for k in kinds.iter().chain(bounds.iter()) {
                push_token(out, k);
            }
            for item in body {
                collect_top_decl_tokens(&item.node, out);
            }
        }
        TopDecl::SchemeAlias { attrs, name, value } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_expr_tokens(&value.node, out);
        }
        TopDecl::Impl {
            attrs,
            path,
            for_ty,
            where_clause,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            for p in path {
                push_token(out, p);
            }
            if path.len() > 1 {
                push_token(out, &path.join("."));
            }
            if let Some(t) = for_ty {
                collect_type_tokens(t, out);
            }
            if let Some(w) = where_clause {
                collect_expr_tokens(&w.node, out);
            }
            for item in body {
                collect_top_decl_tokens(&item.node, out);
            }
        }
        TopDecl::ZkTx {
            attrs,
            name,
            public_params,
            private_params,
            state,
            requires,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(public_params, out);
            collect_params_tokens(private_params, out);
            for (k, v) in state {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            collect_stmts_tokens(requires, out);
        }
        TopDecl::Stub {
            attrs,
            name,
            params,
            ty,
            as_ideal,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            if let Some(id) = as_ideal {
                push_token(out, &id.node.name);
                for a in &id.node.args {
                    push_token(out, a);
                }
            }
            collect_stmts_tokens(body, out);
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
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(std::slice::from_ref(param), out);
            if let Some(r) = ret {
                collect_type_tokens(r, out);
            }
            for (k, v) in where_binds {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            if let Some(tbl) = table {
                for e in tbl {
                    collect_expr_tokens(&e.node, out);
                }
            }
            collect_stmts_tokens(body, out);
        }
        TopDecl::Game {
            attrs,
            name,
            params,
            base,
            patches,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(b) = base {
                collect_expr_tokens(&b.node, out);
            }
            collect_game_patches_tokens(patches, out);
            collect_stmts_tokens(body, out);
        }
        TopDecl::Reduction {
            attrs,
            name,
            params,
            assumption,
            body,
            methods,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(a) = assumption {
                collect_expr_tokens(&a.node, out);
            }
            collect_stmts_tokens(body, out);
            for m in methods {
                collect_top_decl_tokens(&m.node, out);
            }
        }
        TopDecl::Simulator {
            attrs,
            name,
            for_proto,
            realizing,
            body,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_expr_tokens(&for_proto.node, out);
            collect_expr_tokens(&realizing.node, out);
            collect_stmts_tokens(body, out);
        }
        TopDecl::Oracle {
            attrs,
            name,
            params,
            ty,
            body,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            collect_stmts_tokens(body, out);
        }
        TopDecl::Assumption {
            attrs,
            name,
            params,
            body,
            games,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            collect_stmts_tokens(body, out);
            for g in games {
                collect_top_decl_tokens(&g.node, out);
            }
        }
        TopDecl::Scenario {
            attrs,
            name,
            target,
            inputs,
            parties,
            attacks,
            steps,
            expects,
            ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_expr_tokens(&target.node, out);
            for p in parties {
                push_token(out, p);
            }
            for inp in inputs {
                for t in &inp.node.target {
                    push_token(out, t);
                }
                match &inp.node.kind {
                    InputBindKind::Exact(e) | InputBindKind::Generator(e) => {
                        collect_expr_tokens(&e.node, out);
                    }
                    InputBindKind::Random { dist, constraint } => {
                        collect_expr_tokens(&dist.node, out);
                        if let Some(c) = constraint {
                            collect_expr_tokens(&c.node, out);
                        }
                    }
                    InputBindKind::Coins {
                        label,
                        round,
                        value,
                    } => {
                        push_token(out, label);
                        if let Some(r) = round {
                            collect_expr_tokens(&r.node, out);
                        }
                        collect_expr_tokens(&value.node, out);
                    }
                }
            }
            for atk in attacks {
                push_token(out, &atk.node.name);
                collect_stmts_tokens(&atk.node.body, out);
            }
            collect_stmts_tokens(steps, out);
            for e in expects {
                collect_expr_tokens(&e.node, out);
            }
        }
        TopDecl::Test { attrs, name, body }
        | TopDecl::Property {
            attrs, name, body, ..
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_stmts_tokens(body, out);
        }
        TopDecl::Bench { attrs, name, body } => {
            collect_attrs_tokens(attrs, out);
            if let Some(n) = name {
                push_token(out, n);
            }
            collect_stmts_tokens(body, out);
        }
        TopDecl::Theorem {
            attrs,
            name,
            params,
            headers,
            proof,
            refine,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            collect_theorem_headers_tokens(headers, out);
            collect_proof_items_tokens(proof, out);
            collect_stmts_tokens(refine, out);
        }
        TopDecl::Lemma {
            attrs,
            name,
            params,
            headers,
            proof,
        } => {
            collect_attrs_tokens(attrs, out);
            push_token(out, name);
            collect_params_tokens(params, out);
            collect_theorem_headers_tokens(headers, out);
            collect_proof_items_tokens(proof, out);
        }
        TopDecl::Const { name, ty, value } => {
            push_token(out, name);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            collect_expr_tokens(&value.node, out);
        }
        TopDecl::Refine { target, body } => {
            push_token(out, target);
            collect_stmts_tokens(body, out);
        }
        TopDecl::Stmt(s) => collect_stmt_tokens(s, out),
        _ => {}
    }
}

