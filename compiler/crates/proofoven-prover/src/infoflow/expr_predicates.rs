use proofoven_syntax::{BinOp, Expr, UnaryOp};
use super::lattice::{FlowKind, FlowVal, Label};
use super::scheme_helpers::{callee_path, is_secret_name};
use super::state::ScopeEnv;

pub(super) fn is_mul_generator_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => s == "G",
        Expr::Field { field, .. } => matches!(field.as_str(), "g" | "G"),
        _ => false,
    }
}

pub(super) fn is_narrowing_binop(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::RotL
            | BinOp::RotR
            | BinOp::Mod
            | BinOp::Div
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::In
            | BinOp::Iff
    )
}

fn is_full_domain_scalar_operand(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) | Expr::Int(_) | Expr::BigInt(_) | Expr::Bits { .. } => true,
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg | UnaryOp::Inv => is_full_domain_scalar_operand(&inner.node),
            UnaryOp::Not | UnaryOp::BitNot => false,
        },
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::ClMul => {
                is_full_domain_scalar_operand(&lhs.node)
                    && is_full_domain_scalar_operand(&rhs.node)
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_full_domain_scalar_exponent(expr: &Expr) -> bool {
    if is_trivial_scalar_exponent(expr) || is_zero_expr(expr) {
        return false;
    }
    match expr {
        Expr::Ident(_) => true,
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg | UnaryOp::Inv => is_full_domain_scalar_exponent(&inner.node),
            UnaryOp::Not | UnaryOp::BitNot => false,
        },
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::ClMul => {
                is_full_domain_scalar_operand(&lhs.node)
                    && is_full_domain_scalar_operand(&rhs.node)
            }
            _ => false,
        },
        Expr::Field { .. } | Expr::Call { .. } => false,
        _ => false,
    }
}

pub(super) fn is_full_domain_scalar_exponent_in_env(expr: &Expr, val: &FlowVal, env: &ScopeEnv) -> bool {
    if val.is_narrowed || val.is_known_zero || val.is_known_constant {
        return false;
    }
    if is_trivial_scalar_exponent(expr) || is_zero_expr(expr) {
        return false;
    }
    fn resolve_record_field<'a>(expr: &Expr, env: &'a ScopeEnv) -> Option<&'a FlowVal> {
        match expr {
            Expr::Ident(name) => env.get(name),
            Expr::Field { base, field } => match &resolve_record_field(&base.node, env)?.kind {
                FlowKind::Record(fields) => fields.get(field),
                _ => None,
            },
            _ => None,
        }
    }
    fn operand_ok(expr: &Expr, env: &ScopeEnv) -> bool {
        match expr {
            Expr::Ident(_) | Expr::Int(_) | Expr::BigInt(_) | Expr::Bits { .. } => true,
            Expr::Field { .. } => resolve_record_field(expr, env).is_some_and(|fv| {
                matches!(fv.kind, FlowKind::Scalar(..))
                    && !fv.is_narrowed
                    && !fv.is_known_zero
                    && !fv.is_known_constant
            }),
            Expr::Unary {
                op: UnaryOp::Neg | UnaryOp::Inv,
                expr: inner,
            } => operand_ok(&inner.node, env),
            Expr::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::ClMul,
                lhs,
                rhs,
            } => operand_ok(&lhs.node, env) && operand_ok(&rhs.node, env),
            _ => false,
        }
    }
    if is_full_domain_scalar_exponent(expr) {
        return true;
    }
    match expr {
        Expr::Field { .. } => resolve_record_field(expr, env).is_some_and(|fv| {
            matches!(fv.kind, FlowKind::Scalar(..))
                && !fv.is_narrowed
                && !fv.is_known_zero
                && !fv.is_known_constant
        }),
        Expr::Unary {
            op: UnaryOp::Neg | UnaryOp::Inv,
            expr: inner,
        } => is_full_domain_scalar_exponent_in_env(&inner.node, val, env),
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::ClMul,
            lhs,
            rhs,
        } => operand_ok(&lhs.node, env) && operand_ok(&rhs.node, env),
        _ => false,
    }
}

fn is_trivial_scalar_exponent(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0 | 1 | -1) => true,
        Expr::BigInt(s) => matches!(s.trim(), "0" | "1" | "-1" | "+1"),
        Expr::Bits { raw, .. } => {
            let t = raw.trim().trim_start_matches("0x").trim_start_matches("0b");
            let trimmed = t.trim_start_matches(|c| c == '0' || c == '_');
            trimmed.is_empty() || trimmed == "1"
        }
        Expr::HexBytes(bs) => {
            let nonzero: Vec<u8> = bs.iter().copied().skip_while(|&b| b == 0).collect();
            nonzero.is_empty() || nonzero == [1]
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_trivial_scalar_exponent(&inner.node),
        _ => false,
    }
}

pub(super) fn is_literal_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_)
    )
}

pub(super) fn is_pure_deterministic_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => true,
        Expr::Unary { expr: inner, .. } => is_pure_deterministic_expr(&inner.node),
        Expr::Binary { lhs, rhs, .. } => {
            is_pure_deterministic_expr(&lhs.node) && is_pure_deterministic_expr(&rhs.node)
        }
        Expr::Field { base, .. } => is_pure_deterministic_expr(&base.node),
        Expr::Index { base, index } => {
            is_pure_deterministic_expr(&base.node) && is_pure_deterministic_expr(&index.node)
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            is_pure_deterministic_expr(&base.node)
                && start
                    .as_ref()
                    .map_or(true, |s| is_pure_deterministic_expr(&s.node))
                && end
                    .as_ref()
                    .map_or(true, |e| is_pure_deterministic_expr(&e.node))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().all(|x| is_pure_deterministic_expr(&x.node))
        }
        _ => false,
    }
}

pub(super) fn is_zero_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0) => true,
        Expr::BigInt(s) => {
            let t = s.trim();
            !t.is_empty() && t.chars().all(|c| c == '0' || c == '_')
        }
        Expr::Float(f) => *f == 0.0,
        Expr::HexBytes(bs) => bs.iter().all(|&b| b == 0),
        Expr::Bits { raw, .. } => {
            let t = raw.trim().trim_start_matches("0x").trim_start_matches("0b");
            !t.is_empty() && t.chars().all(|c| c == '0' || c == '_')
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_zero_expr(&inner.node),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Xor => {
                (is_zero_expr(&lhs.node) && is_zero_expr(&rhs.node))
                    || (matches!(op, BinOp::Sub | BinOp::Xor)
                        && is_pure_deterministic_expr(&lhs.node)
                        && lhs.node == rhs.node)
            }
            BinOp::Mul => is_zero_expr(&lhs.node) || is_zero_expr(&rhs.node),
            _ => false,
        },
        _ => false,
    }
}

pub(super) fn is_zero_expr_in_env(expr: &Expr, env: &ScopeEnv) -> bool {
    match expr {
        Expr::Ident(name) => {
            env.known_zero.contains(name)
                || env.get(name).is_some_and(|v| v.is_known_zero)
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_zero_expr_in_env(&inner.node, env),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Xor => {
                (is_zero_expr_in_env(&lhs.node, env) && is_zero_expr_in_env(&rhs.node, env))
                    || (matches!(op, BinOp::Sub | BinOp::Xor)
                        && is_pure_deterministic_expr(&lhs.node)
                        && lhs.node == rhs.node)
            }
            BinOp::Mul => is_zero_expr_in_env(&lhs.node, env) || is_zero_expr_in_env(&rhs.node, env),
            _ => false,
        },
        _ => is_zero_expr(expr),
    }
}

pub(super) fn primary_secret_var(expr: &Expr, env: &ScopeEnv) -> Option<String> {
    match expr {
        Expr::Ident(name) => {
            if env.get_label(name) == Some(Label::Secret)
                || (env.get(name).is_none() && is_secret_name(name))
            {
                Some(name.clone())
            } else {
                None
            }
        }
        Expr::Unary { expr: inner, .. } => primary_secret_var(&inner.node, env),
        Expr::Binary { lhs, rhs, .. } => {
            primary_secret_var(&lhs.node, env).or_else(|| primary_secret_var(&rhs.node, env))
        }
        Expr::Field { base, .. } | Expr::Index { base, .. } | Expr::Slice { base, .. } => {
            primary_secret_var(&base.node, env)
        }
        Expr::Call { args, .. } => args
            .iter()
            .find_map(|a| primary_secret_var(&a.value.node, env)),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => primary_secret_var(&cond.node, env)
            .or_else(|| primary_secret_var(&then_expr.node, env))
            .or_else(|| primary_secret_var(&else_expr.node, env)),
        _ => None,
    }
}

pub(super) fn expr_short_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", expr_short_name(&base.node)),
        Expr::Call { callee, .. } => format!("{}(...)", callee_path(&callee.node)),
        _ => "<secret_expr>".to_string(),
    }
}
