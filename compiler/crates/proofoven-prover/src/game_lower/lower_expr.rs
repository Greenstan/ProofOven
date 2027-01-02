use proofoven_syntax::{BinOp, Expr, LambdaBody, Pattern, UnaryOp};

use super::canon_ir::{CanonBinOp, CanonExpr, CanonUnaryOp};
use super::lower_patterns::{expr_flat_name, is_simple_path_expr, lower_lambda_block_stmts, lower_pattern_tag};
use super::lower_stmt::lower_syntax_stmts_with_counter;
use super::sexp::sanitize_sexp_atom;

// ============================================================================
// 3. Lowering `.oven` AST -> `CanonStmt` / `CanonExpr`
// ============================================================================

fn from_syntax_unary(op: UnaryOp) -> CanonUnaryOp {
    match op {
        UnaryOp::Neg => CanonUnaryOp::Neg,
        UnaryOp::BitNot => CanonUnaryOp::BitNot,
        UnaryOp::Not => CanonUnaryOp::Not,
        UnaryOp::Inv => CanonUnaryOp::Neg, // unreachable: UnaryOp::Inv is lowered to Pow(_, -1) above
    }
}

fn from_syntax_binop(op: BinOp) -> CanonBinOp {
    match op {
        BinOp::Pow => CanonBinOp::Pow,
        BinOp::Mul => CanonBinOp::Mul,
        BinOp::Div => CanonBinOp::Div,
        BinOp::Mod => CanonBinOp::Mod,
        BinOp::Add => CanonBinOp::Add,
        BinOp::Sub => CanonBinOp::Sub,
        BinOp::RotL => CanonBinOp::RotL,
        BinOp::RotR => CanonBinOp::RotR,
        BinOp::Shl => CanonBinOp::Shl,
        BinOp::Shr => CanonBinOp::Shr,
        BinOp::Concat => CanonBinOp::Concat,
        BinOp::BitAnd => CanonBinOp::BitAnd,
        BinOp::Xor => CanonBinOp::Xor,
        BinOp::BitOr => CanonBinOp::BitOr,
        BinOp::Eq => CanonBinOp::Eq,
        BinOp::Ne => CanonBinOp::Ne,
        BinOp::Lt => CanonBinOp::Lt,
        BinOp::Le => CanonBinOp::Le,
        BinOp::Gt => CanonBinOp::Gt,
        BinOp::Ge => CanonBinOp::Ge,
        BinOp::And => CanonBinOp::And,
        BinOp::Or => CanonBinOp::Or,
        _ => CanonBinOp::Other,
    }
}

pub(super) fn pattern_primary_name(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(s) => s.clone(),
        Pattern::Wildcard => "_".to_string(),
        Pattern::Tuple(ps) => ps
            .iter()
            .map(pattern_primary_name)
            .collect::<Vec<_>>()
            .join("_"),
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. } => base.clone(),
        Pattern::Constructor { name, .. } => name.clone(),
        Pattern::Literal(_) => "_lit".to_string(),
    }
}

/// Arbitrary-precision normalizer for `Expr::Bits { raw, width }` (`Kimi:RT-3-12`):
/// parses `0x`/`0b`/`0o`/decimal integer spellings (ignoring `_` separators) into canonical
/// lowercase minimal hex (with `"0"` for zero) so `1:8`, `0x01:8`, `0x0A:8`, `0x0a:8`,
/// `0b00001010:8`, and `0o12:8` all produce identical canonical constant literals.
pub(super) fn canonical_bits_hex(raw: &str) -> String {
    let cleaned: String = raw.chars().filter(|c| !c.is_whitespace() && *c != '_').collect();
    let (base, digits) = if let Some(rest) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
        (16u32, rest)
    } else if let Some(rest) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
        (2u32, rest)
    } else if let Some(rest) = cleaned.strip_prefix("0o").or_else(|| cleaned.strip_prefix("0O")) {
        (8u32, rest)
    } else {
        (10u32, cleaned.as_str())
    };
    if digits.is_empty() {
        return format!("$raw${}", sanitize_sexp_atom(raw));
    }
    let mut bytes_le: Vec<u8> = vec![0];
    for ch in digits.chars() {
        let Some(d) = ch.to_digit(base) else {
            return format!("$raw${}", sanitize_sexp_atom(raw));
        };
        let mut carry = d;
        for b in &mut bytes_le {
            let cur = (*b as u32) * base + carry;
            *b = (cur & 0xff) as u8;
            carry = cur >> 8;
        }
        while carry > 0 {
            bytes_le.push((carry & 0xff) as u8);
            carry >>= 8;
        }
    }
    while bytes_le.len() > 1 && bytes_le.last() == Some(&0) {
        bytes_le.pop();
    }
    if bytes_le.len() == 1 && bytes_le[0] == 0 {
        return "0".to_string();
    }
    use std::fmt::Write as _;
    let mut hex = String::with_capacity(bytes_le.len() * 2);
    for (idx, b) in bytes_le.iter().rev().enumerate() {
        if idx == 0 {
            let _ = write!(&mut hex, "{b:x}");
        } else {
            let _ = write!(&mut hex, "{b:02x}");
        }
    }
    hex
}

pub(super) fn collect_pattern_bound_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_bound_idents(p, out);
            }
        }
        Pattern::Wildcard
        | Pattern::Index { .. }
        | Pattern::Field { .. }
        | Pattern::Place { .. }
        | Pattern::Literal(_) => {}
    }
}

pub fn lower_syntax_expr(expr: &Expr) -> CanonExpr {
    let mut tmp_counter = 0usize;
    lower_syntax_expr_with_counter(expr, &mut tmp_counter)
}

pub(super) fn lower_syntax_expr_with_counter(expr: &Expr, tmp_counter: &mut usize) -> CanonExpr {
    match expr {
        Expr::Int(n) => CanonExpr::Int(*n),
        Expr::BigInt(s) => s
            .parse::<i128>()
            .map(CanonExpr::Int)
            .unwrap_or_else(|_| CanonExpr::Str(format!("$bigint${s}"))),
        Expr::Float(f) => CanonExpr::Call {
            callee: "$float".to_string(),
            args: vec![CanonExpr::Str(format!("$f64${:016x}", f.to_bits()))],
        },
        Expr::Bool(b) => CanonExpr::Bool(*b),
        Expr::Str(s) => CanonExpr::Str(format!("$str${s}")),
        Expr::Bits { raw, width } => {
            let norm = canonical_bits_hex(raw);
            if let Some(w) = width {
                CanonExpr::Str(format!("$bvlit${w}${norm}"))
            } else {
                CanonExpr::Str(format!("$bitslit${norm}"))
            }
        }
        Expr::HexBytes(bs) => {
            use std::fmt::Write as _;
            let mut hex = String::with_capacity(7 + bs.len() * 2);
            hex.push_str("$bytes$");
            for b in bs {
                let _ = write!(&mut hex, "{b:02x}");
            }
            CanonExpr::Str(hex)
        }
        Expr::Ident(s) => CanonExpr::Var(s.clone()),
        Expr::Unary {
            op: UnaryOp::Inv,
            expr,
        } => CanonExpr::Binary {
            op: CanonBinOp::Pow,
            lhs: Box::new(lower_syntax_expr_with_counter(&expr.node, tmp_counter)),
            rhs: Box::new(CanonExpr::Unary {
                op: CanonUnaryOp::Neg,
                expr: Box::new(CanonExpr::Int(1)),
            }),
        },
        Expr::Unary { op, expr } => CanonExpr::Unary {
            op: from_syntax_unary(*op),
            expr: Box::new(lower_syntax_expr_with_counter(&expr.node, tmp_counter)),
        },
        Expr::Binary { op, lhs, rhs } => CanonExpr::Binary {
            op: from_syntax_binop(*op),
            lhs: Box::new(lower_syntax_expr_with_counter(&lhs.node, tmp_counter)),
            rhs: Box::new(lower_syntax_expr_with_counter(&rhs.node, tmp_counter)),
        },
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let mut lowered_args: Vec<CanonExpr> = args
                .iter()
                .map(|a| {
                    let v = lower_syntax_expr_with_counter(&a.value.node, tmp_counter);
                    if let Some(label) = &a.name {
                        CanonExpr::Call {
                            callee: format!("$named${label}"),
                            args: vec![v],
                        }
                    } else {
                        v
                    }
                })
                .collect();
            let base_call = match &callee.node {
                Expr::Ident(s) => CanonExpr::Call {
                    callee: s.clone(),
                    args: lowered_args,
                },
                Expr::Field { base, field } => {
                    if is_simple_path_expr(&base.node) {
                        CanonExpr::Call {
                            callee: format!("{}.{field}", expr_flat_name(&base.node)),
                            args: lowered_args,
                        }
                    } else {
                        // Preserve complex method receiver (e.g. `xs[0].len()` vs `xs[1].len()`, `AUD-PRV-03`).
                        let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
                        full_args.push(lower_syntax_expr_with_counter(&base.node, tmp_counter));
                        full_args.append(&mut lowered_args);
                        CanonExpr::Call {
                            callee: format!("$method${field}"),
                            args: full_args,
                        }
                    }
                }
                other => {
                    // Curried / dynamic callee such as `Z(101)(7)` — preserve full callee expression!
                    let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
                    full_args.push(lower_syntax_expr_with_counter(other, tmp_counter));
                    full_args.append(&mut lowered_args);
                    CanonExpr::Call {
                        callee: "$apply".to_string(),
                        args: full_args,
                    }
                }
            };
            // DS:EXT-GW5-195: Preserve call-site `using` overrides explicitly so differing
            // overrides never equate and all override free vars/effects are retained.
            if using.is_empty() {
                base_call
            } else {
                let binds = using
                    .iter()
                    .map(|(k, v)| CanonExpr::Call {
                        callee: "$using_bind".to_string(),
                        args: vec![
                            CanonExpr::Str(format!("$using${k}")),
                            lower_syntax_expr_with_counter(&v.node, tmp_counter),
                        ],
                    })
                    .collect();
                CanonExpr::Call {
                    callee: "$using_call".to_string(),
                    args: vec![base_call, CanonExpr::Tuple(binds)],
                }
            }
        }
        Expr::Field { base, field } => CanonExpr::Call {
            callee: format!("$field${field}"),
            args: vec![lower_syntax_expr_with_counter(&base.node, tmp_counter)],
        },
        Expr::Index { base, index } => CanonExpr::Call {
            callee: "$index".to_string(),
            args: vec![
                lower_syntax_expr_with_counter(&base.node, tmp_counter),
                lower_syntax_expr_with_counter(&index.node, tmp_counter),
            ],
        },
        Expr::Slice {
            base,
            start,
            end,
            inclusive,
        } => {
            let s_expr = start
                .as_ref()
                .map(|s| lower_syntax_expr_with_counter(&s.node, tmp_counter))
                .unwrap_or_else(|| CanonExpr::Call {
                    callee: "$none".to_string(),
                    args: Vec::new(),
                });
            let e_expr = end
                .as_ref()
                .map(|e| lower_syntax_expr_with_counter(&e.node, tmp_counter))
                .unwrap_or_else(|| CanonExpr::Call {
                    callee: "$none".to_string(),
                    args: Vec::new(),
                });
            CanonExpr::Call {
                callee: if *inclusive { "$slice_inc" } else { "$slice" }.to_string(),
                args: vec![
                    lower_syntax_expr_with_counter(&base.node, tmp_counter),
                    s_expr,
                    e_expr,
                ],
            }
        }
        Expr::Tuple(xs) => CanonExpr::Tuple(
            xs.iter()
                .map(|x| lower_syntax_expr_with_counter(&x.node, tmp_counter))
                .collect(),
        ),
        Expr::List(xs) => CanonExpr::Call {
            callee: "$list".to_string(),
            args: xs
                .iter()
                .map(|x| lower_syntax_expr_with_counter(&x.node, tmp_counter))
                .collect(),
        },
        Expr::Set(xs) => CanonExpr::Call {
            callee: "$set".to_string(),
            args: xs
                .iter()
                .map(|x| lower_syntax_expr_with_counter(&x.node, tmp_counter))
                .collect(),
        },
        Expr::Map(entries) => {
            let mut args = Vec::with_capacity(entries.len() * 2);
            for (k, v) in entries {
                args.push(lower_syntax_expr_with_counter(&k.node, tmp_counter));
                args.push(lower_syntax_expr_with_counter(&v.node, tmp_counter));
            }
            CanonExpr::Call {
                callee: "$map".to_string(),
                args,
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let mut pnames = Vec::new();
            collect_pattern_bound_idents(var, &mut pnames);
            let f_expr = filter
                .as_ref()
                .map(|f| lower_syntax_expr_with_counter(&f.node, tmp_counter))
                .unwrap_or_else(|| CanonExpr::Bool(true));
            let body = CanonExpr::Tuple(vec![
                lower_syntax_expr_with_counter(&elem.node, tmp_counter),
                f_expr,
            ]);
            CanonExpr::Call {
                callee: "$list_comp".to_string(),
                args: vec![
                    lower_pattern_tag(var),
                    lower_syntax_expr_with_counter(&iter.node, tmp_counter),
                    CanonExpr::Lambda {
                        params: pnames,
                        body: Box::new(body),
                    },
                ],
            }
        }
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let mut pnames = Vec::new();
            collect_pattern_bound_idents(var, &mut pnames);
            let f_expr = filter
                .as_ref()
                .map(|f| lower_syntax_expr_with_counter(&f.node, tmp_counter))
                .unwrap_or_else(|| CanonExpr::Bool(true));
            let body = CanonExpr::Tuple(vec![
                lower_syntax_expr_with_counter(&elem.node, tmp_counter),
                f_expr,
            ]);
            CanonExpr::Call {
                callee: "$set_comp".to_string(),
                args: vec![
                    lower_pattern_tag(var),
                    lower_syntax_expr_with_counter(&iter.node, tmp_counter),
                    CanonExpr::Lambda {
                        params: pnames,
                        body: Box::new(body),
                    },
                ],
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(lower_syntax_expr_with_counter(&cond.node, tmp_counter)),
            then_expr: Box::new(lower_syntax_expr_with_counter(&then_expr.node, tmp_counter)),
            else_expr: Box::new(lower_syntax_expr_with_counter(&else_expr.node, tmp_counter)),
        },
        Expr::Lambda { params, body } => {
            let pnames = params.iter().map(|p| p.name.clone()).collect();
            let b = match body {
                LambdaBody::Expr(e) => lower_syntax_expr_with_counter(&e.node, tmp_counter),
                LambdaBody::Block(stmts) => {
                    let cstmts = lower_syntax_stmts_with_counter(stmts, tmp_counter);
                    lower_lambda_block_stmts(&cstmts)
                }
            };
            CanonExpr::Lambda {
                params: pnames,
                body: Box::new(b),
            }
        }
        Expr::InlineSample(d) => CanonExpr::Call {
            callee: "$sample_inline".to_string(),
            args: vec![lower_syntax_expr_with_counter(&d.node, tmp_counter)],
        },
        Expr::Range {
            start,
            end,
            inclusive,
        } => CanonExpr::Call {
            callee: if *inclusive { "$range_inc" } else { "$range" }.to_string(),
            args: vec![
                lower_syntax_expr_with_counter(&start.node, tmp_counter),
                lower_syntax_expr_with_counter(&end.node, tmp_counter),
            ],
        },
        Expr::Card(e) => CanonExpr::Call {
            callee: "$card".to_string(),
            args: vec![lower_syntax_expr_with_counter(&e.node, tmp_counter)],
        },
        Expr::Prob(e) => CanonExpr::Call {
            callee: "$prob".to_string(),
            args: vec![lower_syntax_expr_with_counter(&e.node, tmp_counter)],
        },
        Expr::Realizes { proto, func } => CanonExpr::Call {
            callee: "$realizes".to_string(),
            args: vec![
                lower_syntax_expr_with_counter(&proto.node, tmp_counter),
                lower_syntax_expr_with_counter(&func.node, tmp_counter),
            ],
        },
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            let sim_expr = simulator
                .as_ref()
                .map(|s| lower_syntax_expr_with_counter(&s.node, tmp_counter))
                .unwrap_or_else(|| CanonExpr::Call {
                    callee: "$none".to_string(),
                    args: Vec::new(),
                });
            CanonExpr::Call {
                callee: "$indiff".to_string(),
                args: vec![
                    lower_syntax_expr_with_counter(&construction.node, tmp_counter),
                    lower_syntax_expr_with_counter(&ideal.node, tmp_counter),
                    sim_expr,
                ],
            }
        }
    }
}

