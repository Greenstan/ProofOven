use proofoven_syntax::{BinOp, Expr, ProofItem, Spanned, Stmt, TopDecl};

// ============================================================================
// Common AST Lookup Helpers
// ============================================================================

pub(super) fn find_theorem_decl<'a>(
    decls: &[&'a Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<(
    &'a str,
    &'a proofoven_syntax::TheoremHeaders,
    &'a [Spanned<ProofItem>],
    &'a [Spanned<Stmt>],
)> {
    decls.iter().find_map(|d| match &d.node {
        TopDecl::Theorem {
            name,
            headers,
            proof,
            refine,
            ..
        } if name == theorem_name => Some((name.as_str(), headers, proof.as_slice(), refine.as_slice())),
        _ => None,
    })
}

pub(super) fn find_theorem_scheme_notion(
    decls: &[&Spanned<TopDecl>],
    theorem_name: &str,
) -> Option<(String, String)> {
    let (_, headers, _, _) = find_theorem_decl(decls, theorem_name)?;
    let claim = headers.claim.as_ref()?;
    let Expr::Binary {
        op: BinOp::IsNotion,
        lhs,
        rhs,
    } = &claim.node
    else {
        return None;
    };
    let Expr::Ident(sname) = &lhs.node else {
        return None;
    };
    let Expr::Ident(nname) = &rhs.node else {
        return None;
    };
    Some((sname.clone(), nname.clone()))
}

pub(super) fn find_secparam_value(decls: &[&Spanned<TopDecl>], param_name: &str) -> Option<u32> {
    for d in decls {
        match &d.node {
            TopDecl::Module { params, .. } => {
                for p in params {
                    if p.name == param_name {
                        if let Some(def) = &p.default {
                            if let Expr::Int(n) = def.node {
                                if n > 0 && n <= 4096 {
                                    return Some(n as u32);
                                }
                            }
                        }
                    }
                }
            }
            TopDecl::SecParam { name, default } if name == param_name => {
                if let Some(def) = default {
                    if let Expr::Int(n) = def.node {
                        if n > 0 && n <= 4096 {
                            return Some(n as u32);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}
