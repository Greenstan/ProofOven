use super::session::EvalSession;
use super::types::FiniteDomain;
use super::value_helpers::coerce_for_type_expr;
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use proofoven_syntax::{BinOp, Expr, Spanned, TypeArg, TypeExpr, UnaryOp};

impl EvalSession {
    fn finite_domain_spec(
        &mut self,
        ty: Option<&TypeExpr>,
        depth: usize,
    ) -> Result<Option<FiniteDomain>, String> {
        if depth > 16 {
            return Ok(None);
        }
        let Some(ty) = ty else {
            return Ok(None);
        };
        match ty {
            TypeExpr::Bits(Some(expr)) => {
                let w = self
                    .eval_expr_cf(expr)
                    .map_err(|e| e.into_error_string())?
                    .as_i128()
                    .map_err(|e| format!("invalid Bits width: {e}"))?;
                if w <= 0 {
                    return Err(format!("invalid Bits width {w}"));
                }
                if w > 16 {
                    return Err(format!(
                        "E_NOT_INVERTIBLE: Bits({w}) domain exceeds the tabulation limit Bits(<= 16)"
                    ));
                }
                Ok(Some(FiniteDomain::Bits(w as u32)))
            }
            TypeExpr::Bits(None) => Ok(None),
            TypeExpr::Named { path, args } => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match last {
                    "Byte" => return Ok(Some(FiniteDomain::Byte)),
                    "Bool" => return Ok(Some(FiniteDomain::Bool)),
                    _ => {}
                }
                if let Some(rest) = last.strip_prefix("Z_") {
                    if let Ok(n) = rest.parse::<i128>() {
                        if n <= 0 {
                            return Err(format!("invalid modulus {n}"));
                        }
                        if n > 65_536 {
                            return Err(format!(
                                "E_NOT_INVERTIBLE: Z_{n} domain exceeds the tabulation limit 2^16"
                            ));
                        }
                        return Ok(Some(FiniteDomain::Mod(n)));
                    }
                }
                if last == "Z" && args.len() == 1 {
                    if let TypeArg::Expr(e) = &args[0] {
                        let n = self
                            .eval_expr_cf(e)
                            .map_err(|err| err.into_error_string())?
                            .as_i128()
                            .map_err(|err| format!("invalid modulus: {err}"))?;
                        if n <= 0 {
                            return Err(format!("invalid modulus {n}"));
                        }
                        if n > 65_536 {
                            return Err(format!(
                                "E_NOT_INVERTIBLE: Z({n}) domain exceeds the tabulation limit 2^16"
                            ));
                        }
                        return Ok(Some(FiniteDomain::Mod(n)));
                    }
                }
                if let Some(alias) = self.type_aliases.get(last).cloned() {
                    return self.finite_domain_spec(Some(&alias), depth + 1);
                }
                if let Some(Value::Map(m)) = self.lookup_var(last) {
                    if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing" || t == "GFField") {
                        if let Some(modv) = m.get("modulus") {
                            if let Ok(n) = value_to_bigint(modv)?.try_into() {
                                let n: i128 = n;
                                if n > 0 && n <= 65_536 {
                                    return Ok(Some(FiniteDomain::Mod(n)));
                                }
                            }
                        }
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn finite_domain_values(
        &mut self,
        ty: Option<&TypeExpr>,
        display: &str,
        wrt_name: &str,
    ) -> Result<Vec<Value>, String> {
        let spec = self
            .finite_domain_spec(ty, 0)?
            .ok_or_else(|| {
                format!(
                    "E_NOT_INVERTIBLE: cannot invert `{display}` by tabulation: parameter `{wrt_name}` has no small finite domain (supported: Byte, Bool, Bits(n <= 16), Z(n)/Z_n with n <= 2^16); register an explicit inverse with @inverse"
                )
            })?;
        let raw_vals: Vec<Value> = match spec {
            FiniteDomain::Byte => (0u16..=255).map(|b| Value::Byte(b as u8)).collect(),
            FiniteDomain::Bool => vec![Value::Bool(false), Value::Bool(true)],
            FiniteDomain::Bits(w) => (0u64..(1u64 << w))
                .map(|i| Value::Int(i as i128))
                .collect(),
            FiniteDomain::Mod(n) => (0..n).map(|i| Value::Int(i)).collect(),
        };
        let mut out = Vec::with_capacity(raw_vals.len());
        for v in raw_vals {
            out.push(coerce_for_type_expr(v, ty, self)?);
        }
        Ok(out)
    }

    pub(super) fn has_small_tab_domain(&self, ty: Option<&TypeExpr>) -> bool {
        let Some(ty) = ty else { return false; };
        match ty {
            TypeExpr::Named { path, args } => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match last {
                    "Byte" | "Bool" => true,
                    "Z" if args.len() == 1 => {
                        if let TypeArg::Expr(e) = &args[0] {
                            self.eval_const_i128(e).ok().is_some_and(|n| n > 0 && n <= 65_536)
                        } else { false }
                    }
                    _ => {
                        if let Some(rest) = last.strip_prefix("Z_") {
                            rest.parse::<i128>().ok().is_some_and(|n| n > 0 && n <= 65_536)
                        } else if let Some(alias) = self.type_aliases.get(last) {
                            let alias = alias.clone();
                            self.has_small_tab_domain(Some(&alias))
                        } else { false }
                    }
                }
            }
            TypeExpr::Bits(Some(e)) => self
                .eval_const_i128(e)
                .ok()
                .is_some_and(|w| (1..=16).contains(&w)),
            _ => false,
        }
    }

    fn eval_const_i128(&self, expr: &Spanned<Expr>) -> Result<i128, String> {
        match &expr.node {
            Expr::Int(n) => Ok(*n),
            Expr::Bits { raw, .. } => {
                let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
                if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
                    i128::from_str_radix(hex, 16).map_err(|e| e.to_string())
                } else {
                    cleaned.parse::<i128>().map_err(|e| e.to_string())
                }
            }
            Expr::Unary { op: UnaryOp::Neg, expr: e } => Ok(-self.eval_const_i128(e)?),
            Expr::Binary { op, lhs, rhs } => {
                let a = self.eval_const_i128(lhs)?;
                let b = self.eval_const_i128(rhs)?;
                match op {
                    BinOp::Add => a.checked_add(b).ok_or("overflow".to_string()),
                    BinOp::Sub => a.checked_sub(b).ok_or("overflow".to_string()),
                    BinOp::Mul => a.checked_mul(b).ok_or("overflow".to_string()),
                    BinOp::Pow if (0..=63).contains(&b) => {
                        a.checked_pow(b as u32).ok_or("overflow".to_string())
                    }
                    _ => Err("unsupported constant expression".to_string()),
                }
            }
            Expr::Ident(n) => {
                if let Some(e) = self.const_exprs.get(n) {
                    self.eval_const_i128(e)
                } else if let Some(Value::Int(v)) = self.lookup_var(n) {
                    Ok(v)
                } else {
                    Err(format!("unknown constant `{n}`"))
                }
            }
            _ => Err("unsupported constant expression".to_string()),
        }
    }

    pub(super) fn gf_desc_from_expr(&self, expr: &Expr) -> Option<(u8, u64)> {
        let Expr::Call { callee, args, .. } = expr else { return None };
        let Expr::Ident(name) = &callee.node else { return None };
        if name != "GF" || args.is_empty() {
            return None;
        }
        let order = self.eval_const_i128(&args[0].value).ok()?;
        if order < 2 || (order & (order - 1)) != 0 {
            return None;
        }
        let deg = (127 - order.leading_zeros()) as u8;
        let mask = if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
        let low = if let Some(a1) = args.get(1) {
            let p = self.eval_const_i128(&a1.value).unwrap_or(0x11b) as u64;
            if p & (1u64 << deg) != 0 && deg < 64 { p & mask } else { p & mask }
        } else if deg == 8 {
            0x1b
        } else {
            return None;
        };
        Some((deg, low))
    }
}
