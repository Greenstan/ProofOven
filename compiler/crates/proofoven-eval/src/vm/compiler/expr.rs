use super::Compiler;
use crate::eval::comparison_allows_literal;
use crate::stdlib::{bigint_to_be_bytes_fixed, bigint_to_value, math, parse_raw_bigint};
use crate::value::Value;
use crate::vm::builtin_dispatch::extract_i64_imm;
use crate::vm::types::Op;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_syntax::{BinOp, Expr, Spanned, UnaryOp};

impl<'a> Compiler<'a> {
    pub(super) fn compile_expr(&mut self, expr: &Spanned<Expr>) -> Option<()> {
        match &expr.node {
            Expr::Int(n) => {
                if let Ok(small) = i64::try_from(*n) {
                    self.emit(Op::LoadInt(small));
                } else {
                    let c = self.intern_const(Value::Int(*n))?;
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Expr::BigInt(raw) => {
                let b = parse_raw_bigint(raw).ok()?;
                let c = self.intern_const(bigint_to_value(b))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Float(x) => {
                let c = self.intern_const(Value::Float(*x))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Bool(b) => {
                let c = self.intern_const(Value::Bool(*b))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Str(s) => {
                let c = self.intern_const(Value::Str(s.clone()))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Bits { raw, width } => {
                let b = parse_raw_bigint(raw).ok()?;
                let val = match width {
                    Some(8) => Value::Int(
                        math::mod_norm(&b, &BigInt::from(256))
                            .to_i128()
                            .unwrap_or(0),
                    ),
                    Some(w) if *w >= 16 => Value::Bytes(bigint_to_be_bytes_fixed(&b, (*w + 7) / 8)),
                    Some(w) => bigint_to_value(b & ((BigInt::from(1u8) << *w) - 1)),
                    None => bigint_to_value(b),
                };
                let c = self.intern_const(val)?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::HexBytes(bs) => {
                let c = self.intern_const(Value::Bytes(bs.clone()))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Ident(name) => {
                if let Some(slot) = self.lookup_local(name) {
                    if self.local_always_init[slot as usize] {
                        self.emit(Op::LoadLocal(slot));
                    } else {
                        let name_idx = self.intern_name(name)?;
                        self.emit(Op::LoadLocalOrGlobal { slot, name_idx });
                    }
                } else {
                    // EVL-28: If `Z_<ident>` / `F_<ident>` references a local variable `<ident>`,
                    // bail out of VM compilation so the tree-walker resolves `<ident>` in local scope.
                    if let Some(suffix) = name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_")) {
                        if !suffix.is_empty()
                            && !suffix.bytes().all(|b| b.is_ascii_digit())
                            && self.lookup_local(suffix).is_some()
                        {
                            return None;
                        }
                    }
                    let name_idx = self.intern_name(name)?;
                    self.emit(Op::LoadGlobal(name_idx));
                }
                Some(())
            }
            Expr::Unary { op, expr } => {
                if *op == UnaryOp::Inv {
                    // Function/matrix/symbolic inversion needs session-aware resolution
                    // (including E_INVERSE_NOT_FOUND wrapping for unknown targets), so leave
                    // non-local targets to the tree-walker.
                    if matches!(&expr.node, Expr::Field { .. }) {
                        return None;
                    }
                    if let Expr::Ident(name) = &expr.node {
                        if self.lookup_local(name).is_none() {
                            return None;
                        }
                    }
                }
                self.compile_expr(expr)?;
                match op {
                    UnaryOp::Neg => self.emit(Op::Neg),
                    UnaryOp::BitNot => self.emit(Op::BitNot),
                    UnaryOp::Not => self.emit(Op::Not),
                    UnaryOp::Inv => self.emit(Op::Inv),
                };
                Some(())
            }
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::And) {
                    self.compile_expr(lhs)?;
                    let jf = self.emit(Op::JumpIfFalseKeep(0));
                    self.compile_expr(rhs)?;
                    let end = self.cur_pc()?;
                    self.patch_jump(jf, end);
                    return Some(());
                }
                if matches!(op, BinOp::Or) {
                    self.compile_expr(lhs)?;
                    let jt = self.emit(Op::JumpIfTrueKeep(0));
                    self.compile_expr(rhs)?;
                    let end = self.cur_pc()?;
                    self.patch_jump(jt, end);
                    return Some(());
                }

                // Fused `local & imm`
                if matches!(op, BinOp::BitAnd) {
                    if let (Expr::Ident(name), Some(imm)) = (&lhs.node, extract_i64_imm(&rhs.node)) {
                        if let Some(slot) = self.lookup_always_init_local(name) {
                            self.emit(Op::LoadLocalBitAndImm { slot, imm });
                            return Some(());
                        }
                    }
                }

                // Immediate binary op emissions
                if let Some(imm) = extract_i64_imm(&rhs.node) {
                    match op {
                        BinOp::BitAnd => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::BitAndImm(imm));
                            return Some(());
                        }
                        BinOp::Xor => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::BitXorImm(imm));
                            return Some(());
                        }
                        BinOp::BitOr => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::BitOrImm(imm));
                            return Some(());
                        }
                        BinOp::Shl if (0..=63).contains(&imm) => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::ShlImm(imm as u8));
                            return Some(());
                        }
                        BinOp::Shr if (0..=63).contains(&imm) => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::ShrImm(imm as u8));
                            return Some(());
                        }
                        BinOp::Add => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::AddImm(imm));
                            return Some(());
                        }
                        BinOp::Sub => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::SubImm(imm));
                            return Some(());
                        }
                        BinOp::Mod if imm > 0 => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::ModImm(imm));
                            return Some(());
                        }
                        _ => {}
                    }
                }

                if matches!(
                    op,
                    BinOp::Indist
                        | BinOp::IndistComp
                        | BinOp::IndistStat
                        | BinOp::IndistPerf
                        | BinOp::IsNotion
                        | BinOp::Tensor
                        | BinOp::After
                ) {
                    // Proof-only operators: let the tree-walker produce the diagnostic.
                    return None;
                }
                self.compile_expr(lhs)?;
                self.compile_expr(rhs)?;
                let literal_cmp = comparison_allows_literal(&lhs.node, &rhs.node);
                let vm_op = match op {
                    BinOp::Add => Op::Add,
                    BinOp::Sub => Op::Sub,
                    BinOp::Mul => Op::Mul,
                    BinOp::Div => Op::Div,
                    BinOp::Mod => Op::Mod,
                    BinOp::Pow => Op::Pow,
                    BinOp::ClMul => Op::ClMul,
                    BinOp::Xor => Op::BitXor,
                    BinOp::BitAnd => Op::BitAnd,
                    BinOp::BitOr => Op::BitOr,
                    BinOp::Shl => Op::Shl,
                    BinOp::Shr => Op::Shr,
                    BinOp::RotL => Op::RotL,
                    BinOp::RotR => Op::RotR,
                    BinOp::Concat => Op::Concat,
                    BinOp::Inter => Op::Inter,
                    BinOp::Union => Op::Union,
                    BinOp::In => Op::In,
                    BinOp::Implies => Op::Implies,
                    BinOp::Iff => Op::Iff,
                    BinOp::Indist
                    | BinOp::IndistComp
                    | BinOp::IndistStat
                    | BinOp::IndistPerf
                    | BinOp::IsNotion => Op::Indist,
                    BinOp::Tensor | BinOp::After => Op::Tensor,
                    BinOp::Eq => if literal_cmp { Op::EqLit } else { Op::Eq },
                    BinOp::Ne => if literal_cmp { Op::NeLit } else { Op::Ne },
                    BinOp::Lt => if literal_cmp { Op::LtLit } else { Op::Lt },
                    BinOp::Le => if literal_cmp { Op::LeLit } else { Op::Le },
                    BinOp::Gt => if literal_cmp { Op::GtLit } else { Op::Gt },
                    BinOp::Ge => if literal_cmp { Op::GeLit } else { Op::Ge },
                    BinOp::And | BinOp::Or => unreachable!(),
                };
                self.emit(vm_op);
                Some(())
            }
            Expr::Call {
                callee,
                using,
                args,
            } => self.compile_call(callee, using, args),
            Expr::Field { base, field } => {
                self.compile_expr(base)?;
                let field_idx = self.intern_name(field)?;
                self.emit(Op::FieldGet(field_idx));
                Some(())
            }
            Expr::Index { base, index } => {
                // Fast zero-clone path for `a[i][j]` when `a` is a local
                if let Expr::Index {
                    base: inner_base,
                    index: idx1,
                } = &base.node
                {
                    if let Expr::Ident(name) = &inner_base.node {
                        if let Some(slot) = self.lookup_local(name) {
                            self.compile_expr(idx1)?;
                            self.compile_expr(index)?;
                            self.emit(Op::IndexLocalGet2 { slot });
                            return Some(());
                        }
                    }
                }
                // Fast zero-clone path for `a[i]` when `a` is a local
                if let Expr::Ident(name) = &base.node {
                    if let Some(slot) = self.lookup_local(name) {
                        self.compile_expr(index)?;
                        self.emit(Op::IndexLocalGet { slot });
                        return Some(());
                    }
                }
                self.compile_expr(base)?;
                self.compile_expr(index)?;
                self.emit(Op::IndexGet);
                Some(())
            }
            Expr::Slice {
                base,
                start,
                end,
                inclusive,
            } => {
                self.compile_expr(base)?;
                let has_start = if let Some(s) = start {
                    self.compile_expr(s)?;
                    true
                } else {
                    false
                };
                let has_end = if let Some(e) = end {
                    self.compile_expr(e)?;
                    true
                } else {
                    false
                };
                self.emit(Op::Slice {
                    has_start,
                    has_end,
                    inclusive: *inclusive,
                });
                Some(())
            }
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                self.compile_expr(start)?;
                self.compile_expr(end)?;
                self.emit(Op::MakeRange {
                    inclusive: *inclusive,
                });
                Some(())
            }
            Expr::Tuple(xs) => {
                for x in xs {
                    self.compile_expr(x)?;
                }
                let n = u32::try_from(xs.len()).ok()?;
                self.emit(Op::MakeTuple(n));
                Some(())
            }
            Expr::List(xs) => {
                for x in xs {
                    self.compile_expr(x)?;
                }
                let n = u32::try_from(xs.len()).ok()?;
                self.emit(Op::MakeList(n));
                Some(())
            }
            Expr::Set(xs) => {
                for x in xs {
                    self.compile_expr(x)?;
                }
                let n = u32::try_from(xs.len()).ok()?;
                self.emit(Op::MakeSet(n));
                Some(())
            }
            Expr::Map(pairs) => {
                for (k, v) in pairs {
                    match &k.node {
                        Expr::Ident(s) => {
                            if self.lookup_local(s).is_some() {
                                self.compile_expr(k)?;
                            } else {
                                let c = self.intern_const(Value::Str(s.clone()))?;
                                self.emit(Op::LoadConst(c));
                            }
                        }
                        _ => self.compile_expr(k)?,
                    }
                    self.compile_expr(v)?;
                }
                let n = u32::try_from(pairs.len()).ok()?;
                self.emit(Op::MakeMap(n));
                Some(())
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            } => self.compile_list_comp(elem, var, iter, filter.as_deref()),
            Expr::Card(inner) => {
                if let Expr::Ident(name) = &inner.node {
                    if let Some(slot) = self.lookup_local(name) {
                        self.emit(Op::LenLocal(slot));
                        return Some(());
                    }
                }
                self.compile_expr(inner)?;
                self.emit(Op::Len);
                Some(())
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let jf = self.compile_jump_if_false(cond)?;
                self.compile_expr(then_expr)?;
                let je = self.emit(Op::Jump(0));
                let else_pc = self.cur_pc()?;
                self.patch_jump(jf, else_pc);
                self.compile_expr(else_expr)?;
                let end_pc = self.cur_pc()?;
                self.patch_jump(je, end_pc);
                Some(())
            }
            Expr::SetComp { .. }
            | Expr::Lambda { .. }
            | Expr::InlineSample(_)
            | Expr::Prob(_)
            | Expr::Realizes { .. }
            | Expr::Indiff { .. } => None,
        }
    }
}
