//! Pure static bijection verification for single-argument small-domain functions.
//!
//! Used by Tier C inverse derivation when a callable (such as AES's algebraic
//! `sbox(x: Byte) -> Byte`) operates on a finite domain of size `<= 256` and cannot
//! be inverted purely symbolically. Fails closed (`None`) on any unsupported
//! construct, step-budget exhaustion, or runtime error, and rejects non-bijective
//! mappings (`Some(Err(NotInvertible))`) whenever an output collides or leaves the
//! declared codomain.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive};
use proofoven_syntax::*;
use std::collections::BTreeMap;

use super::ast_math::{egcd_big, gf_inv_const, gf_poly_mul_mod_u128};
use super::types::{Deriver, FnDecl, NotInvertible, TyKind};

const MAX_DOMAIN_SIZE: usize = 256;
const MAX_STEPS_PER_INPUT: usize = 256;
const MAX_EVAL_DEPTH: usize = 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DomainSpec {
    Bits(u32),
    Ring(u64),
    Gf { deg: u32, poly: u64 },
}

impl DomainSpec {
    fn from_ty(ty: &TyKind) -> Option<Self> {
        match ty {
            TyKind::Byte => Some(Self::Bits(8)),
            TyKind::Bits(w) if (1..=8).contains(w) => Some(Self::Bits(*w)),
            TyKind::Ring(n) => {
                let m = n.to_u64()?;
                if (1..=(MAX_DOMAIN_SIZE as u64)).contains(&m) {
                    Some(Self::Ring(m))
                } else {
                    None
                }
            }
            TyKind::GF { deg, poly } if (1..=8).contains(deg) => {
                let mask = if *deg >= 64 {
                    u64::MAX
                } else {
                    (1u64 << *deg) - 1
                };
                Some(Self::Gf {
                    deg: *deg,
                    poly: *poly & mask,
                })
            }
            _ => None,
        }
    }

    fn size(self) -> usize {
        match self {
            Self::Bits(w) => 1usize << (w as usize),
            Self::Ring(m) => m as usize,
            Self::Gf { deg, .. } => 1usize << (deg as usize),
        }
    }

    fn value_for_index(self, x: u64) -> SmallVal {
        match self {
            Self::Bits(w) => SmallVal::Bits { val: x, width: w },
            Self::Ring(m) => SmallVal::Ring {
                val: x % m,
                modulus: m,
            },
            Self::Gf { deg, poly } => SmallVal::Gf { val: x, deg, poly },
        }
    }

    fn extract_output(self, v: SmallVal) -> Option<u64> {
        let raw = match (self, v) {
            (Self::Bits(w), SmallVal::Bits { val, width }) if width <= w => val,
            (Self::Bits(_), SmallVal::Int(n)) if n >= 0 => u64::try_from(n).ok()?,
            (Self::Ring(m), SmallVal::Ring { val, modulus }) if modulus == m => val,
            (Self::Ring(m), SmallVal::Int(n)) if n >= 0 && n < m as i128 => n as u64,
            (
                Self::Gf { deg: d1, poly: p1 },
                SmallVal::Gf {
                    val,
                    deg: d2,
                    poly: p2,
                },
            ) if d1 == d2 && p1 == p2 => val,
            _ => return None,
        };
        if (raw as usize) < self.size() {
            Some(raw)
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SmallVal {
    Bits { val: u64, width: u32 },
    Gf { val: u64, deg: u32, poly: u64 },
    Ring { val: u64, modulus: u64 },
    Int(i128),
    Bool(bool),
}

impl SmallVal {
    fn as_u64(self) -> Option<u64> {
        match self {
            Self::Bits { val, .. } | Self::Gf { val, .. } | Self::Ring { val, .. } => Some(val),
            Self::Int(n) => u64::try_from(n).ok(),
            Self::Bool(_) => None,
        }
    }
}

enum EvalFlow {
    Next,
    Return(SmallVal),
}

struct SmallEval<'a> {
    deriver: &'a Deriver<'a>,
    env: BTreeMap<String, SmallVal>,
    steps: usize,
}

impl<'a> SmallEval<'a> {
    fn step(&mut self) -> Option<()> {
        self.steps = self.steps.checked_add(1)?;
        if self.steps > MAX_STEPS_PER_INPUT {
            return None;
        }
        Some(())
    }

    fn eval_block(&mut self, stmts: &[Spanned<Stmt>], depth: usize) -> Option<(EvalFlow, Option<SmallVal>)> {
        if depth > MAX_EVAL_DEPTH {
            return None;
        }
        let mut last = None;
        for st in stmts {
            self.step()?;
            match &st.node {
                Stmt::Assign {
                    pattern: Pattern::Ident(name),
                    ty,
                    value,
                } => {
                    if ty.is_some() {
                        return None;
                    }
                    let v = self.eval_expr(value, depth + 1)?;
                    if name != "_" {
                        self.env.insert(name.clone(), v);
                    }
                    last = Some(v);
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    let SmallVal::Bool(b) = self.eval_expr(cond, depth + 1)? else {
                        return None;
                    };
                    let branch = if b {
                        then_branch.as_slice()
                    } else if let Some(eb) = else_branch {
                        eb.as_slice()
                    } else {
                        last = None;
                        continue;
                    };
                    let (flow, val) = self.eval_block(branch, depth + 1)?;
                    if matches!(flow, EvalFlow::Return(_)) {
                        return Some((flow, val));
                    }
                    last = val;
                }
                Stmt::Return(Some(expr)) => {
                    let v = self.eval_expr(expr, depth + 1)?;
                    return Some((EvalFlow::Return(v), Some(v)));
                }
                Stmt::Expr(expr) => {
                    let v = self.eval_expr(expr, depth + 1)?;
                    last = Some(v);
                }
                _ => return None,
            }
        }
        Some((EvalFlow::Next, last))
    }

    fn eval_expr(&mut self, expr: &Spanned<Expr>, depth: usize) -> Option<SmallVal> {
        if depth > MAX_EVAL_DEPTH {
            return None;
        }
        self.step()?;
        match &expr.node {
            Expr::Int(n) => Some(SmallVal::Int(*n)),
            Expr::Bool(b) => Some(SmallVal::Bool(*b)),
            Expr::Bits { raw, width } => {
                let n = parse_bits_literal(raw)?;
                if let Some(w) = width {
                    let w32 = u32::try_from(*w).ok()?;
                    if !(1..=64).contains(&w32) {
                        return None;
                    }
                    let mask = width_mask(w32);
                    Some(SmallVal::Bits {
                        val: u64::try_from(n).ok()? & mask,
                        width: w32,
                    })
                } else {
                    Some(SmallVal::Int(n))
                }
            }
            Expr::Ident(name) => {
                if let Some(v) = self.env.get(name) {
                    return Some(*v);
                }
                if let Some(c) = self.deriver.ctx.consts.get(name) {
                    let saved_env = std::mem::take(&mut self.env);
                    let res = self.eval_expr(c, depth + 1);
                    self.env = saved_env;
                    return res;
                }
                None
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let SmallVal::Bool(b) = self.eval_expr(cond, depth + 1)? else {
                    return None;
                };
                if b {
                    self.eval_expr(then_expr, depth + 1)
                } else {
                    self.eval_expr(else_expr, depth + 1)
                }
            }
            Expr::Unary { op, expr: inner } => {
                let v = self.eval_expr(inner, depth + 1)?;
                eval_unary(*op, v)
            }
            Expr::Binary { op, lhs, rhs } => self.eval_binary(*op, lhs, rhs, depth + 1),
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if !using.is_empty() || args.len() != 1 || args[0].name.is_some() {
                    return None;
                }
                let Expr::Ident(name) = &callee.node else {
                    return None;
                };
                let arg = self.eval_expr(&args[0].value, depth + 1)?;
                if name == "Byte" {
                    let x = arg.as_u64()?;
                    return if x <= 255 {
                        Some(SmallVal::Bits { val: x, width: 8 })
                    } else {
                        None
                    };
                }
                if let Some(&(deg, poly)) = self.deriver.ctx.gf_fields.get(name) {
                    if !(1..=8).contains(&deg) {
                        return None;
                    }
                    let mask = width_mask(deg as u32);
                    let x = arg.as_u64()?;
                    if x > mask {
                        return None;
                    }
                    return Some(SmallVal::Gf {
                        val: x,
                        deg: deg as u32,
                        poly: poly & mask,
                    });
                }
                if let Some(tbl) = self.deriver.ctx.sbox_tables.get(name) {
                    let idx = usize::try_from(arg.as_u64()?).ok()?;
                    let out = *tbl.get(idx)?;
                    return if out <= 255 {
                        Some(SmallVal::Bits {
                            val: out,
                            width: 8,
                        })
                    } else {
                        None
                    };
                }
                None
            }
            _ => None,
        }
    }

    fn eval_binary(
        &mut self,
        op: BinOp,
        lhs: &Spanned<Expr>,
        rhs: &Spanned<Expr>,
        depth: usize,
    ) -> Option<SmallVal> {
        if op == BinOp::And {
            let SmallVal::Bool(a) = self.eval_expr(lhs, depth)? else {
                return None;
            };
            if !a {
                return Some(SmallVal::Bool(false));
            }
            let SmallVal::Bool(b) = self.eval_expr(rhs, depth)? else {
                return None;
            };
            return Some(SmallVal::Bool(b));
        }
        if op == BinOp::Or {
            let SmallVal::Bool(a) = self.eval_expr(lhs, depth)? else {
                return None;
            };
            if a {
                return Some(SmallVal::Bool(true));
            }
            let SmallVal::Bool(b) = self.eval_expr(rhs, depth)? else {
                return None;
            };
            return Some(SmallVal::Bool(b));
        }
        let a = self.eval_expr(lhs, depth)?;
        let b = self.eval_expr(rhs, depth)?;
        eval_bin_values(op, a, b)
    }
}

fn width_mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

fn parse_bits_literal(raw: &str) -> Option<i128> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        i128::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = cleaned
        .strip_prefix("0b")
        .or_else(|| cleaned.strip_prefix("0B"))
    {
        i128::from_str_radix(bin, 2).ok()
    } else {
        cleaned.parse::<i128>().ok()
    }
}

fn eval_unary(op: UnaryOp, v: SmallVal) -> Option<SmallVal> {
    match (op, v) {
        (UnaryOp::Not, SmallVal::Bool(b)) => Some(SmallVal::Bool(!b)),
        (UnaryOp::BitNot, SmallVal::Bits { val, width }) => Some(SmallVal::Bits {
            val: (!val) & width_mask(width),
            width,
        }),
        (UnaryOp::Neg, SmallVal::Int(n)) => n.checked_neg().map(SmallVal::Int),
        (UnaryOp::Neg, SmallVal::Ring { val, modulus }) => Some(SmallVal::Ring {
            val: if val == 0 { 0 } else { modulus - val },
            modulus,
        }),
        (UnaryOp::Inv, SmallVal::Gf { val, deg, poly }) => {
            let inv = gf_inv_const(val as u128, deg, poly)?;
            Some(SmallVal::Gf {
                val: inv as u64,
                deg,
                poly,
            })
        }
        (UnaryOp::Inv, SmallVal::Ring { val, modulus }) => {
            if val == 0 || modulus <= 1 {
                return None;
            }
            let m = BigInt::from(modulus);
            let a = BigInt::from(val);
            let (g, x, _) = egcd_big(&a, &m);
            if !g.is_one() {
                return None;
            }
            let inv = x.mod_floor(&m).to_u64()?;
            Some(SmallVal::Ring { val: inv, modulus })
        }
        _ => None,
    }
}

fn eval_bin_values(op: BinOp, a: SmallVal, b: SmallVal) -> Option<SmallVal> {
    match (a, b) {
        (
            SmallVal::Gf {
                val: x,
                deg: d1,
                poly: p1,
            },
            SmallVal::Gf {
                val: y,
                deg: d2,
                poly: p2,
            },
        ) if d1 == d2 && p1 == p2 => match op {
            BinOp::Add | BinOp::Sub | BinOp::Xor => Some(SmallVal::Gf {
                val: (x ^ y) & width_mask(d1),
                deg: d1,
                poly: p1,
            }),
            BinOp::Mul => {
                let m = (1u128 << d1) | (p1 as u128);
                let prod = gf_poly_mul_mod_u128(x as u128, y as u128, m) as u64;
                Some(SmallVal::Gf {
                    val: prod & width_mask(d1),
                    deg: d1,
                    poly: p1,
                })
            }
            BinOp::Eq => Some(SmallVal::Bool(x == y)),
            BinOp::Ne => Some(SmallVal::Bool(x != y)),
            _ => None,
        },
        (
            SmallVal::Ring {
                val: x,
                modulus: m1,
            },
            SmallVal::Ring {
                val: y,
                modulus: m2,
            },
        ) if m1 == m2 => eval_ring_bin(op, x, y, m1),
        (SmallVal::Ring { val: x, modulus: m }, SmallVal::Int(n)) => {
            if op == BinOp::Mod {
                if n <= 0 {
                    return None;
                }
                return Some(SmallVal::Ring {
                    val: (x as i128).rem_euclid(n).rem_euclid(m as i128) as u64,
                    modulus: m,
                });
            }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                return None;
            }
            let y = n.rem_euclid(m as i128) as u64;
            eval_ring_bin(op, x, y, m)
        }
        (SmallVal::Int(n), SmallVal::Ring { val: y, modulus: m }) => {
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                return None;
            }
            let x = n.rem_euclid(m as i128) as u64;
            eval_ring_bin(op, x, y, m)
        }
        (SmallVal::Bits { val: x, width: w }, rhs) => eval_bits_bin(op, x, w, rhs),
        (SmallVal::Int(n), SmallVal::Bits { val: y, width: w }) => match op {
            BinOp::Xor | BinOp::BitAnd | BinOp::BitOr => {
                let x = u64::try_from(n).ok()?;
                let mask = width_mask(w);
                if x > mask {
                    return None;
                }
                eval_bits_bin(op, x, w, SmallVal::Bits { val: y, width: w })
            }
            BinOp::Eq => Some(SmallVal::Bool(n == y as i128)),
            BinOp::Ne => Some(SmallVal::Bool(n != y as i128)),
            _ => None,
        },
        (SmallVal::Int(x), SmallVal::Int(y)) => eval_int_bin(op, x, y),
        (SmallVal::Bool(x), SmallVal::Bool(y)) => match op {
            BinOp::Eq => Some(SmallVal::Bool(x == y)),
            BinOp::Ne => Some(SmallVal::Bool(x != y)),
            _ => None,
        },
        _ => None,
    }
}

fn eval_ring_bin(op: BinOp, x: u64, y: u64, m: u64) -> Option<SmallVal> {
    let xi = x as i128;
    let yi = y as i128;
    let mi = m as i128;
    match op {
        BinOp::Add => Some(SmallVal::Ring {
            val: (xi + yi).rem_euclid(mi) as u64,
            modulus: m,
        }),
        BinOp::Sub => Some(SmallVal::Ring {
            val: (xi - yi).rem_euclid(mi) as u64,
            modulus: m,
        }),
        BinOp::Mul => Some(SmallVal::Ring {
            val: (xi * yi).rem_euclid(mi) as u64,
            modulus: m,
        }),
        BinOp::Mod if y != 0 => Some(SmallVal::Ring {
            val: (xi.rem_euclid(yi)).rem_euclid(mi) as u64,
            modulus: m,
        }),
        BinOp::Eq => Some(SmallVal::Bool(x == y)),
        BinOp::Ne => Some(SmallVal::Bool(x != y)),
        BinOp::Lt => Some(SmallVal::Bool(x < y)),
        BinOp::Le => Some(SmallVal::Bool(x <= y)),
        BinOp::Gt => Some(SmallVal::Bool(x > y)),
        BinOp::Ge => Some(SmallVal::Bool(x >= y)),
        _ => None,
    }
}

fn eval_bits_bin(op: BinOp, x: u64, w: u32, rhs: SmallVal) -> Option<SmallVal> {
    if w == 0 || w > 64 {
        return None;
    }
    let mask = width_mask(w);
    if matches!(op, BinOp::RotL | BinOp::RotR | BinOp::Shl | BinOp::Shr) {
        let k_raw = rhs.as_u64()?;
        // Match ops_shift_set.rs bounded_shift_count: allow 0..=w, reject > w.
        if k_raw > w as u64 {
            return None;
        }
        let k = (k_raw % (w as u64)) as u32;
        let out = match op {
            BinOp::RotL => {
                if k == 0 {
                    x & mask
                } else {
                    ((x << k) | (x >> (w - k))) & mask
                }
            }
            BinOp::RotR => {
                if k == 0 {
                    x & mask
                } else {
                    ((x >> k) | (x << (w - k))) & mask
                }
            }
            BinOp::Shl => {
                if k_raw == w as u64 {
                    0
                } else {
                    (x << k) & mask
                }
            }
            BinOp::Shr => {
                if k_raw == w as u64 {
                    0
                } else {
                    (x & mask) >> k
                }
            }
            _ => return None,
        };
        return Some(SmallVal::Bits {
            val: out,
            width: w,
        });
    }
    let y = match rhs {
        SmallVal::Bits { val, width } if width == w => val,
        SmallVal::Int(n) => {
            let u = u64::try_from(n).ok()?;
            if u > mask {
                return None;
            }
            u
        }
        _ => return None,
    };
    match op {
        BinOp::Xor => Some(SmallVal::Bits {
            val: (x ^ y) & mask,
            width: w,
        }),
        BinOp::BitAnd => Some(SmallVal::Bits {
            val: (x & y) & mask,
            width: w,
        }),
        BinOp::BitOr => Some(SmallVal::Bits {
            val: (x | y) & mask,
            width: w,
        }),
        BinOp::Add => Some(SmallVal::Bits {
            val: x.wrapping_add(y) & mask,
            width: w,
        }),
        BinOp::Sub => Some(SmallVal::Bits {
            val: x.wrapping_sub(y) & mask,
            width: w,
        }),
        BinOp::Mul => Some(SmallVal::Bits {
            val: x.wrapping_mul(y) & mask,
            width: w,
        }),
        BinOp::Eq => Some(SmallVal::Bool(x == y)),
        BinOp::Ne => Some(SmallVal::Bool(x != y)),
        BinOp::Lt => Some(SmallVal::Bool(x < y)),
        BinOp::Le => Some(SmallVal::Bool(x <= y)),
        BinOp::Gt => Some(SmallVal::Bool(x > y)),
        BinOp::Ge => Some(SmallVal::Bool(x >= y)),
        _ => None,
    }
}

fn floor_div_i128(a: i128, b: i128) -> Option<i128> {
    if b == 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && ((r < 0) != (b < 0)) {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

fn floor_mod_i128(a: i128, b: i128) -> Option<i128> {
    if b == 0 {
        return None;
    }
    let r = a.checked_rem(b)?;
    if r != 0 && ((r < 0) != (b < 0)) {
        r.checked_add(b)
    } else {
        Some(r)
    }
}

fn eval_int_bin(op: BinOp, x: i128, y: i128) -> Option<SmallVal> {
    match op {
        BinOp::Add => x.checked_add(y).map(SmallVal::Int),
        BinOp::Sub => x.checked_sub(y).map(SmallVal::Int),
        BinOp::Mul => x.checked_mul(y).map(SmallVal::Int),
        BinOp::Div => floor_div_i128(x, y).map(SmallVal::Int),
        BinOp::Mod => floor_mod_i128(x, y).map(SmallVal::Int),
        BinOp::Xor => Some(SmallVal::Int(x ^ y)),
        BinOp::BitAnd => Some(SmallVal::Int(x & y)),
        BinOp::BitOr => Some(SmallVal::Int(x | y)),
        BinOp::Eq => Some(SmallVal::Bool(x == y)),
        BinOp::Ne => Some(SmallVal::Bool(x != y)),
        BinOp::Lt => Some(SmallVal::Bool(x < y)),
        BinOp::Le => Some(SmallVal::Bool(x <= y)),
        BinOp::Gt => Some(SmallVal::Bool(x > y)),
        BinOp::Ge => Some(SmallVal::Bool(x >= y)),
        _ => None,
    }
}

impl<'a> Deriver<'a> {
    /// Statically verify whether a 1-arg function over a small finite domain
    /// (`size <= 256`) is a bijection by exhaustive pure evaluation.
    ///
    /// Returns:
    /// - `None`: domain ineligible, unsupported construct, step budget hit, or runtime error (caller falls back to symbolic derivation).
    /// - `Some(Ok(table))`: verified bijection; `table[x] == f(x)` for all `x in 0..size`.
    /// - `Some(Err(err))`: provably non-bijective (output collision or out-of-range codomain value).
    pub(super) fn verify_small_domain_bijection(
        &self,
        fd: &FnDecl,
        wrt: &str,
        span: Span,
    ) -> Option<Result<Vec<u64>, NotInvertible>> {
        if fd.params.len() != 1 || fd.params[0].name != wrt {
            return None;
        }
        let param_ty = self.resolve_ty(fd.params[0].ty.as_ref(), 0);
        let ret_ty = self.resolve_ty(fd.ret.as_ref(), 0);
        let in_dom = DomainSpec::from_ty(&param_ty)?;
        let out_dom = DomainSpec::from_ty(&ret_ty)?;
        if in_dom.size() != out_dom.size() || in_dom.size() > MAX_DOMAIN_SIZE {
            return None;
        }
        let size = in_dom.size();
        let mut table = Vec::with_capacity(size);
        let mut seen: BTreeMap<u64, u64> = BTreeMap::new();
        for x in 0..(size as u64) {
            let mut env = BTreeMap::new();
            env.insert(wrt.to_string(), in_dom.value_for_index(x));
            let mut ev = SmallEval {
                deriver: self,
                env,
                steps: 0,
            };
            let (flow, last) = ev.eval_block(&fd.body, 0)?;
            let out_val = match flow {
                EvalFlow::Return(v) => v,
                EvalFlow::Next => last?,
            };
            let Some(y) = out_dom.extract_output(out_val) else {
                return Some(Err(NotInvertible::new(
                    format!(
                        "function `{}` output leaves declared small codomain on input {x}",
                        fd.name
                    ),
                    span,
                )));
            };
            if let Some(prev_x) = seen.insert(y, x) {
                return Some(Err(NotInvertible::new(
                    format!(
                        "function `{}` is not bijective on small domain: inputs {prev_x} and {x} both map to {y}",
                        fd.name
                    ),
                    span,
                )));
            }
            table.push(y);
        }
        Some(Ok(table))
    }
}
