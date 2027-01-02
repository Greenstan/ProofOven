//! Call-expression inversion (`invert_call`).

use proofoven_syntax::*;

use super::types::{Deriver, NotInvertible, Shape, Target, TraceRule};
use super::ast_math::{callee_ident, display_from_internal, shape_dims, sp};

impl<'a> Deriver<'a> {
    pub(super) fn invert_call(
        &mut self,
        callee: &Spanned<Expr>,
        args: &[CallArg],
        target: &Target,
        value_expr: Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        if let Expr::Field { base, field } = &callee.node {
            if matches!(field.as_str(), "map" | "map2d" | "map_deep") {
                if args.len() != 1 || args[0].name.is_some() {
                    return Err(NotInvertible::new(
                        format!("malformed `.{field}` call in data path"),
                        span,
                    ));
                }
                if !self.target_depends(base, target) {
                    return Err(NotInvertible::new(
                        format!("`.{field}` receiver does not depend on the data path"),
                        span,
                    ));
                }
                let f_inv = self.invert_callable_expr(&args[0].value, span)?;
                let inner_rule = self.trace_callable_rule(&args[0].value);
                self.trace.push(TraceRule::MapList { inner: vec![inner_rule] });
                let new_map = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Field {
                        base: Box::new(value_expr.clone()),
                        field: field.clone(),
                    })),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: f_inv,
                    }],
                });
                return self.invert_transform(base, target, new_map, span);
            }
            return Err(NotInvertible::new(
                format!("method call `.{field}` has no known Tier C inverse"),
                span,
            ));
        }

        let Some(name) = callee_ident(callee) else {
            return Err(NotInvertible::new(
                "indirect function call in data path has no known inverse",
                span,
            ));
        };

        match name.as_str() {
            "xor" => {
                if args.len() != 2 {
                    return Err(NotInvertible::new("xor(a, b) expects 2 arguments", span));
                }
                let ad = self.target_depends(&args[0].value, target);
                let bd = self.target_depends(&args[1].value, target);
                if ad == bd {
                    return Err(NotInvertible::new(
                        "xor requires exactly one data-dependent operand",
                        span,
                    ));
                }
                let (dep_idx, other_idx) = if ad { (0, 1) } else { (1, 0) };
                if self.target_is_list(target) {
                    self.trace.push(TraceRule::XorList {
                        other: args[other_idx].value.clone(),
                    });
                } else {
                    self.trace.push(TraceRule::XorScalar {
                        other: args[other_idx].value.clone(),
                    });
                }
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("xor".to_string()))),
                    using: Vec::new(),
                    args: vec![
                        CallArg {
                            name: None,
                            value: value_expr.clone(),
                        },
                        CallArg {
                            name: None,
                            value: args[other_idx].value.clone(),
                        },
                    ],
                });
                return self.invert_transform(&args[dep_idx].value, target, next_val, span);
            }
            "rotl" | "rotr" => {
                if args.len() != 2 {
                    return Err(NotInvertible::new(
                        format!("{name}(xs, k) expects 2 arguments"),
                        span,
                    ));
                }
                if !self.target_depends(&args[0].value, target) {
                    return Err(NotInvertible::new(
                        "rotation argument does not depend on data path",
                        span,
                    ));
                }
                if self.target_depends(&args[1].value, target) {
                    return Err(NotInvertible::new(
                        "rotation amount depends on the data path; not invertible",
                        span,
                    ));
                }
                let opposite = if name == "rotl" { "rotr" } else { "rotl" };
                if self.target_is_list(target) {
                    self.trace.push(TraceRule::RotList {
                        left: name == "rotl",
                        amount: args[1].value.clone(),
                    });
                } else if let Some(width) = self.target_bit_width(target) {
                    self.trace.push(TraceRule::RotBits {
                        width,
                        left: name == "rotl",
                        amount: args[1].value.clone(),
                    });
                } else {
                    self.trace_unsupported("rotate call without known list shape/width");
                }
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident(opposite.to_string()))),
                    using: Vec::new(),
                    args: vec![
                        CallArg {
                            name: None,
                            value: value_expr.clone(),
                        },
                        CallArg {
                            name: None,
                            value: args[1].value.clone(),
                        },
                    ],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "chunks" => {
                if args.len() != 2 || args[0].name.is_some() || args[1].name.is_some() {
                    return Err(NotInvertible::new(
                        "chunks(xs, n) expects 2 arguments",
                        span,
                    ));
                }
                if !self.target_depends(&args[0].value, target) {
                    return Err(NotInvertible::new(
                        "chunks input does not depend on data path",
                        span,
                    ));
                }
                if self.target_depends(&args[1].value, target) {
                    return Err(NotInvertible::new(
                        "chunks width depends on data path; not invertible",
                        span,
                    ));
                }
                self.trace_unsupported("chunks inverse rule not in derived kernel lemma set");
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("flatten".to_string()))),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: value_expr.clone(),
                    }],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "flatten" => {
                if args.len() != 1 || args[0].name.is_some() {
                    return Err(NotInvertible::new(
                        "flatten(xs) expects 1 argument",
                        span,
                    ));
                }
                if !self.target_depends(&args[0].value, target) {
                    return Err(NotInvertible::new(
                        "flatten input does not depend on data path",
                        span,
                    ));
                }
                let shape = self.infer_shape_expr(&args[0].value.node);
                let inner_len = match &shape {
                    Shape::List(inner, _) => inner.inner_len(),
                    Shape::Bytes(Some(_)) => shape.inner_len(),
                    _ => None,
                };
                let Some(w) = inner_len else {
                    return Err(NotInvertible::new(
                        "flatten inverse requires statically known inner chunk width (e.g. a previous `chunks(xs, n)` or declared 2D array type)",
                        span,
                    ));
                };
                self.trace_unsupported("flatten inverse rule not in derived kernel lemma set");
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("chunks".to_string()))),
                    using: Vec::new(),
                    args: vec![
                        CallArg {
                            name: None,
                            value: value_expr.clone(),
                        },
                        CallArg {
                            name: None,
                            value: sp(Expr::Int(w as i128)),
                        },
                    ],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "map" | "map2d" | "map_deep" => {
                if args.len() != 2 {
                    return Err(NotInvertible::new(
                        format!("{name}(xs, f) expects 2 arguments"),
                        span,
                    ));
                }
                let ad = self.target_depends(&args[0].value, target);
                let bd = self.target_depends(&args[1].value, target);
                if ad == bd || !ad {
                    return Err(NotInvertible::new(
                        format!("`{name}` requires exactly one data-dependent sequence argument"),
                        span,
                    ));
                }
                let f_inv = self.invert_callable_expr(&args[1].value, span)?;
                self.trace_unsupported("functional map inverse rule not in derived kernel lemma set");
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident(name.clone()))),
                    using: Vec::new(),
                    args: vec![
                        CallArg {
                            name: None,
                            value: value_expr.clone(),
                        },
                        CallArg {
                            name: None,
                            value: f_inv,
                        },
                    ],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "reshape" => {
                if args.len() < 2 {
                    return Err(NotInvertible::new(
                        "reshape expects at least 2 arguments",
                        span,
                    ));
                }
                let orig_shape = self.infer_shape_expr(&args[0].value.node);
                let Some(dims) = shape_dims(&orig_shape) else {
                    return Err(NotInvertible::new(
                        "reshape inverse requires a statically known input shape",
                        span,
                    ));
                };
                let mut new_args = vec![CallArg {
                    name: None,
                    value: value_expr.clone(),
                }];
                for d in dims {
                    new_args.push(CallArg {
                        name: None,
                        value: sp(Expr::Int(d as i128)),
                    });
                }
                self.trace_unsupported("reshape inverse rule not in derived kernel lemma set");
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("reshape".to_string()))),
                    using: Vec::new(),
                    args: new_args,
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "reverse" | "reversed" => {
                if args.len() != 1 {
                    return Err(NotInvertible::new(
                        format!("{name} expects 1 argument"),
                        span,
                    ));
                }
                if !self.target_depends(&args[0].value, target) {
                    return Err(NotInvertible::new(
                        "reversal argument does not depend on data path",
                        span,
                    ));
                }
                self.trace.push(TraceRule::ReverseList);
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident(name.clone()))),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: value_expr.clone(),
                    }],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "SHA256" | "SHA3_256" | "HMAC_SHA256" | "BLAKE3" | "SHA256_trace"
            | "Poseidon2" | "RandomOracle" | "merkle_root" => {
                return Err(NotInvertible::new(
                    format!("hash/non-injective builtin `{name}` is not invertible"),
                    span,
                ));
            }
            "filter" | "sort" | "from_bits" | "to_bits" | "to_bytes_be" | "to_bytes_le"
            | "from_bytes_be" | "from_bytes_le" | "pad_pkcs7" | "pad_10star" => {
                return Err(NotInvertible::new(
                    format!("builtin `{name}` is not invertible in the Tier C subset"),
                    span,
                ));
            }
            _ => {}
        }

        if self.ctx.sboxes.contains(&name) {
            if args.len() != 1 || args[0].name.is_some() {
                return Err(NotInvertible::new(
                    format!("sbox `{name}` expects exactly one argument"),
                    span,
                ));
            }
            if !self.target_depends(&args[0].value, target) {
                return Err(NotInvertible::new(
                    "sbox argument does not depend on data path",
                    span,
                ));
            }
            if let Some(tbl) = self.ctx.sbox_tables.get(&name) {
                let mut seen = std::collections::BTreeSet::new();
                if let Some(dup) = tbl.iter().find(|v| !seen.insert(**v)) {
                    return Err(NotInvertible::new(
                        format!(
                            "sbox `{name}` is not bijective (duplicate output value {dup})"
                        ),
                        span,
                    ));
                }
                self.trace.push(TraceRule::Sbox { table: tbl.clone() });
            } else {
                self.trace_unsupported(format!("sbox `{name}` table unavailable"));
            }
            let inv_callee = sp(Expr::Unary {
                op: UnaryOp::Inv,
                expr: Box::new(callee.clone()),
            });
            let next_val = sp(Expr::Call {
                callee: Box::new(inv_callee),
                using: Vec::new(),
                args: vec![CallArg {
                    name: None,
                    value: value_expr.clone(),
                }],
            });
            return self.invert_transform(&args[0].value, target, next_val, span);
        }

        let fn_decl = self
            .ctx
            .functions
            .get(&name)
            .cloned()
            .or_else(|| {
                self.ctx.functions.iter().find_map(|(k, v)| {
                    if k == &name || display_from_internal(k) == name {
                        Some(v.clone())
                    } else {
                        None
                    }
                })
            })
            .ok_or_else(|| {
                NotInvertible::new(
                    format!("call to `{name}` has no known or derivable inverse"),
                    span,
                )
            })?;
        let mut dep_indices = Vec::new();
        for (i, a) in args.iter().enumerate() {
            if self.target_depends(&a.value, target) {
                dep_indices.push(i);
            }
        }
        if dep_indices.len() != 1 {
            return Err(NotInvertible::new(
                format!("call to `{name}` must have exactly one data-dependent argument"),
                span,
            ));
        }
        let dep_idx = dep_indices[0];
        let Some(param) = fn_decl.params.get(dep_idx) else {
            return Err(NotInvertible::new(
                format!("call to `{name}` has too many arguments for inverse derivation"),
                span,
            ));
        };
        if let Some(res) = self.verify_small_domain_bijection(&fn_decl, &param.name, span) {
            let table = res?;
            self.trace.push(TraceRule::Sbox { table });
        } else {
            self.ensure_fn_invertible(&fn_decl, &param.name, span)?;
            self.trace_unsupported(format!(
                "helper call `{name}` inverse rule not in derived kernel lemma set"
            ));
        }
        let inv_callee = sp(Expr::Unary {
            op: UnaryOp::Inv,
            expr: Box::new(callee.clone()),
        });
        let mut new_args = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let v = if i == dep_idx {
                value_expr.clone()
            } else {
                a.value.clone()
            };
            new_args.push(CallArg {
                name: a.name.clone(),
                value: v,
            });
        }
        let next_val = sp(Expr::Call {
            callee: Box::new(inv_callee),
            using: Vec::new(),
            args: new_args,
        });
        self.invert_transform(&args[dep_idx].value, target, next_val, span)
    }

}
