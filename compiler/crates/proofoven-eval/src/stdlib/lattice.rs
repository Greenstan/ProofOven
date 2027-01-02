use crate::eval::EvalSession;
use crate::stdlib::{
    bigint_to_value, make_builtin_fn, make_namespace, value_to_bigint, value_to_f64,
};
use crate::value::{LatticeVal, ReductionState, Value};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive};
use rand::RngCore;
use std::collections::BTreeMap;

const DEFAULT_LLL_DELTA: f64 = 0.99;
const DEFAULT_LLL_MAX_SWAPS: usize = 200_000;
const DEFAULT_BKZ_BLOCK_SIZE: usize = 20;
const DEFAULT_BKZ_MAX_TOURS: usize = 8;

/// Callable `Lattice` namespace (`Lattice(rows)` plus static constructors).
pub fn lattice_namespace() -> Value {
    let mut m = BTreeMap::new();
    m.insert(
        "__type".to_string(),
        Value::Str("CallableNamespace".to_string()),
    );
    m.insert("__call".to_string(), Value::Str("Lattice".to_string()));
    m.insert(
        "from_generating_set".to_string(),
        make_builtin_fn("Lattice.from_generating_set"),
    );
    m.insert(
        "q_ary_perp".to_string(),
        make_builtin_fn("Lattice.q_ary_perp"),
    );
    m.insert(
        "q_ary_image".to_string(),
        make_builtin_fn("Lattice.q_ary_image"),
    );
    m.insert("ntru".to_string(), make_builtin_fn("Lattice.ntru"));
    m.insert("knapsack".to_string(), make_builtin_fn("Lattice.knapsack"));
    m.insert("kannan".to_string(), make_builtin_fn("Lattice.kannan"));
    m.insert("hnp".to_string(), make_builtin_fn("Lattice.hnp"));
    Value::Map(m)
}

/// Deprecated alias namespace for `std.lattice` (STD-30). Canonical static
/// builders live on the global `Lattice` namespace.
fn alias_namespace_value(alias_prefix: &str, mut value: Value) -> Value {
    if let Value::Map(m) = &mut value {
        for (k, v) in m.iter_mut() {
            if k == "__call" {
                if let Value::Str(target) = v {
                    *target = alias_prefix.to_string();
                }
                continue;
            }
            if k.starts_with("__") {
                continue;
            }
            if let Value::BuiltinFn(name) = v {
                *name = format!("{alias_prefix}.{k}");
            }
        }
    }
    value
}

/// `std.lattice` namespace exposing deprecated aliases for the global `Lattice`
/// namespace and its static builders.
pub fn std_lattice_namespace() -> Value {
    make_namespace(
        "std.lattice",
        vec![
            (
                "Lattice",
                alias_namespace_value("std.lattice.Lattice", lattice_namespace()),
            ),
            (
                "from_generating_set",
                make_builtin_fn("std.lattice.from_generating_set"),
            ),
            ("q_ary_perp", make_builtin_fn("std.lattice.q_ary_perp")),
            ("q_ary_image", make_builtin_fn("std.lattice.q_ary_image")),
            ("ntru", make_builtin_fn("std.lattice.ntru")),
            ("knapsack", make_builtin_fn("std.lattice.knapsack")),
            ("kannan", make_builtin_fn("std.lattice.kannan")),
            ("hnp", make_builtin_fn("std.lattice.hnp")),
        ],
    )
}

pub fn is_lattice_method(name: &str) -> bool {
    matches!(
        name,
        "lll"
            | "lll_with_transform"
            | "bkz"
            | "bkz_with_transform"
            | "hnf"
            | "cvp"
            | "cvp_exact"
            | "svp"
            | "sample_gaussian"
            | "det_sq"
            | "covolume"
            | "gso"
            | "dual"
            | "gh"
            | "rhf"
            | "orthogonality_defect"
            | "is_lll_reduced"
    )
}

/// Read-only field or bound method access on `Value::Lattice`.
pub fn get_field(lat: &LatticeVal, field: &str) -> Result<Value, String> {
    match field {
        "basis" => Ok(lattice_basis_to_matrix(lat)),
        "rank" => Ok(Value::Int(lat.rank as i128)),
        "dim" => Ok(Value::Int(lat.dim as i128)),
        "modulus" => Ok(match &lat.modulus {
            Some(q) => bigint_to_value(q.clone()),
            None => Value::Unit,
        }),
        method if is_lattice_method(method) => {
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("LatticeMethod".to_string()));
            m.insert("__method".to_string(), Value::Str(method.to_string()));
            m.insert(
                "__self".to_string(),
                Value::Lattice(Box::new(lat.clone())),
            );
            Ok(Value::Map(m))
        }
        other => Err(format!("unknown Lattice field or method '{other}'")),
    }
}

pub fn lattice_basis_to_matrix(lat: &LatticeVal) -> Value {
    Value::Matrix {
        field: None,
        rows: lat.rank,
        cols: lat.dim,
        data: lat.basis.iter().cloned().map(bigint_to_value).collect(),
    }
}

fn bigint_matrix_to_value(rows: &[Vec<BigInt>]) -> Value {
    let m = rows.len();
    let n = rows.first().map_or(0, Vec::len);
    let mut data = Vec::with_capacity(m * n);
    for row in rows {
        for x in row {
            data.push(bigint_to_value(x.clone()));
        }
    }
    Value::Matrix {
        field: None,
        rows: m,
        cols: n,
        data,
    }
}

fn f64_matrix_to_value(rows: &[Vec<f64>]) -> Value {
    let m = rows.len();
    let n = rows.first().map_or(0, Vec::len);
    let mut data = Vec::with_capacity(m * n);
    for row in rows {
        for &x in row {
            data.push(Value::Float(x));
        }
    }
    Value::Matrix {
        field: None,
        rows: m,
        cols: n,
        data,
    }
}

fn bigint_vec_to_value(v: Vec<BigInt>) -> Value {
    Value::List(v.into_iter().map(bigint_to_value).collect())
}

fn get_arg<'a>(
    pos_args: &'a [Value],
    named_args: &'a [(String, Value)],
    pos_idx: usize,
    name: &str,
) -> Option<&'a Value> {
    named_args
        .iter()
        .find(|(k, _)| k == name)
        .map(|(_, v)| v)
        .or_else(|| pos_args.get(pos_idx))
}

fn check_allowed_named_args(
    named_args: &[(String, Value)],
    allowed: &[&str],
    ctx: &str,
) -> Result<(), String> {
    for (k, _) in named_args {
        if !allowed.contains(&k.as_str()) {
            return Err(format!("{ctx}: unknown named argument '{k}'"));
        }
    }
    Ok(())
}

fn extract_usize_arg(v: &Value, name: &str, ctx: &str) -> Result<usize, String> {
    let n = v
        .as_i128()
        .map_err(|e| format!("{ctx}: invalid {name}: {e}"))?;
    if n < 0 {
        return Err(format!("{ctx}: {name} must be non-negative, got {n}"));
    }
    usize::try_from(n).map_err(|_| format!("{ctx}: {name} out of range: {n}"))
}

fn extract_delta_arg(
    pos_args: &[Value],
    named_args: &[(String, Value)],
    ctx: &str,
) -> Result<f64, String> {
    let delta = match get_arg(pos_args, named_args, 0, "delta") {
        Some(v) => value_to_f64(v).map_err(|e| format!("{ctx}: invalid delta: {e}"))?,
        None => DEFAULT_LLL_DELTA,
    };
    if !delta.is_finite() || delta <= 0.25 || delta > 1.0 {
        return Err(format!(
            "{ctx}: delta must be in (0.25, 1.0], got {delta}"
        ));
    }
    Ok(delta)
}

fn get_unique_alias_arg<'a>(
    pos_args: &'a [Value],
    named_args: &'a [(String, Value)],
    pos_idx: usize,
    name_a: &str,
    name_b: &str,
    ctx: &str,
) -> Result<Option<&'a Value>, String> {
    let mut val_a: Option<&Value> = None;
    let mut val_b: Option<&Value> = None;
    for (k, v) in named_args {
        if k == name_a {
            if val_a.is_some() {
                return Err(format!("{ctx}: duplicate named argument '{name_a}'"));
            }
            val_a = Some(v);
        } else if k == name_b {
            if val_b.is_some() {
                return Err(format!("{ctx}: duplicate named argument '{name_b}'"));
            }
            val_b = Some(v);
        }
    }
    if val_a.is_some() && val_b.is_some() {
        return Err(format!(
            "{ctx}: cannot pass both '{name_a}' and '{name_b}' named arguments"
        ));
    }
    let named = val_a
        .map(|v| (name_a, v))
        .or_else(|| val_b.map(|v| (name_b, v)));
    if let Some((name, v)) = named {
        if pos_args.get(pos_idx).is_some() {
            return Err(format!(
                "{ctx}: argument '{name}' supplied both positionally and by name"
            ));
        }
        return Ok(Some(v));
    }
    Ok(pos_args.get(pos_idx))
}

fn value_to_lattice_bigint(v: &Value) -> Result<BigInt, String> {
    if matches!(v, Value::Bool(_)) {
        return Err(format!("expected integer, got {}", v.type_name()));
    }
    value_to_bigint(v)
}

fn extract_int_vec(v: &Value, ctx: &str) -> Result<Vec<BigInt>, String> {
    let elems = match v {
        Value::List(xs) | Value::Tuple(xs) => xs,
        other => {
            return Err(format!(
                "{ctx}: expected integer List or Tuple, got {}",
                other.type_name()
            ));
        }
    };
    let mut out = Vec::with_capacity(elems.len());
    for (i, x) in elems.iter().enumerate() {
        out.push(
            value_to_lattice_bigint(x).map_err(|e| format!("{ctx}: element {i}: {e}"))?,
        );
    }
    Ok(out)
}

fn extract_int_matrix(v: &Value, ctx: &str) -> Result<Vec<Vec<BigInt>>, String> {
    match v {
        Value::Matrix {
            rows, cols, data, ..
        } => {
            if *rows == 0 || *cols == 0 {
                return Err(format!(
                    "E_LATTICE_RANK_DEFICIENT: {ctx}: basis must not be empty"
                ));
            }
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                let mut row = Vec::with_capacity(*cols);
                for c in 0..*cols {
                    let cell = &data[r * *cols + c];
                    row.push(
                        value_to_lattice_bigint(cell)
                            .map_err(|e| format!("{ctx}: entry ({r}, {c}): {e}"))?,
                    );
                }
                out.push(row);
            }
            Ok(out)
        }
        Value::List(row_vals) => {
            if row_vals.is_empty() {
                return Err(format!(
                    "E_LATTICE_RANK_DEFICIENT: {ctx}: basis must not be empty"
                ));
            }
            let mut out = Vec::with_capacity(row_vals.len());
            let mut expected_cols: Option<usize> = None;
            for (r, rv) in row_vals.iter().enumerate() {
                let elems = match rv {
                    Value::List(xs) | Value::Tuple(xs) => xs,
                    other => {
                        return Err(format!(
                            "{ctx}: row {r} must be a List or Tuple, got {}",
                            other.type_name()
                        ));
                    }
                };
                if elems.is_empty() {
                    return Err(format!(
                        "E_LATTICE_RANK_DEFICIENT: {ctx}: row {r} is empty"
                    ));
                }
                if let Some(cols) = expected_cols {
                    if elems.len() != cols {
                        return Err(format!(
                            "E_LATTICE_RANK_DEFICIENT: {ctx}: jagged basis (row 0 has {cols} cols, row {r} has {})",
                            elems.len()
                        ));
                    }
                } else {
                    expected_cols = Some(elems.len());
                }
                let mut row = Vec::with_capacity(elems.len());
                for (c, cell) in elems.iter().enumerate() {
                    row.push(
                        value_to_lattice_bigint(cell)
                            .map_err(|e| format!("{ctx}: entry ({r}, {c}): {e}"))?,
                    );
                }
                out.push(row);
            }
            Ok(out)
        }
        other => Err(format!(
            "{ctx}: expected 2D List or Matrix of integers, got {}",
            other.type_name()
        )),
    }
}

/// Dispatch `Lattice(...)` constructor and static `Lattice.*` builtins.
pub fn call(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    _session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    match name {
        "Lattice" => Some((|| {
            check_allowed_named_args(named_args, &["rows", "basis"], "Lattice")?;
            if pos_args.len() > 1 {
                return Err(format!(
                    "Lattice(rows) expects 1 argument, got {}",
                    pos_args.len()
                ));
            }
            let arg = get_unique_alias_arg(pos_args, named_args, 0, "rows", "basis", "Lattice")?
                .ok_or_else(|| "Lattice(rows) expects 1 argument".to_string())?;
            let rows = extract_int_matrix(arg, "Lattice")?;
            if !proofoven_lattice::is_full_rank(&rows) {
                let rank = proofoven_lattice::lattice_rank(&rows);
                return Err(format!(
                    "E_LATTICE_RANK_DEFICIENT: Lattice basis has {} rows but rank {rank}",
                    rows.len()
                ));
            }
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                rows,
                None,
                ReductionState::None,
            ))))
        })()),
        "Lattice.from_generating_set" => Some((|| {
            check_allowed_named_args(
                named_args,
                &["rows", "generators"],
                "Lattice.from_generating_set",
            )?;
            if pos_args.len() > 1 {
                return Err(format!(
                    "Lattice.from_generating_set(rows) expects 1 argument, got {}",
                    pos_args.len()
                ));
            }
            let arg = get_unique_alias_arg(
                pos_args,
                named_args,
                0,
                "rows",
                "generators",
                "Lattice.from_generating_set",
            )?
            .ok_or_else(|| "Lattice.from_generating_set(rows) expects 1 argument".to_string())?;
            let rows = extract_int_matrix(arg, "Lattice.from_generating_set")?;
            let h = proofoven_lattice::hnf(&rows);
            if h.is_empty() {
                return Err(
                    "E_LATTICE_RANK_DEFICIENT: Lattice.from_generating_set: all rows are zero"
                        .to_string(),
                );
            }
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                h,
                None,
                ReductionState::Hnf,
            ))))
        })()),
        "Lattice.q_ary_perp" => Some((|| {
            check_allowed_named_args(named_args, &["A", "q"], "Lattice.q_ary_perp")?;
            let a_val = get_arg(pos_args, named_args, 0, "A")
                .ok_or_else(|| "Lattice.q_ary_perp(A, q) expects matrix A and modulus q".to_string())?;
            let q_val = get_arg(pos_args, named_args, 1, "q")
                .ok_or_else(|| "Lattice.q_ary_perp(A, q) expects modulus q".to_string())?;
            let a_rows = extract_int_matrix(a_val, "Lattice.q_ary_perp")?;
            let q = value_to_bigint(q_val)?;
            let basis = proofoven_lattice::q_ary_perp(&a_rows, &q)?;
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                basis,
                Some(q),
                ReductionState::Hnf,
            ))))
        })()),
        "Lattice.q_ary_image" => Some((|| {
            check_allowed_named_args(named_args, &["A", "q"], "Lattice.q_ary_image")?;
            let a_val = get_arg(pos_args, named_args, 0, "A")
                .ok_or_else(|| "Lattice.q_ary_image(A, q) expects matrix A and modulus q".to_string())?;
            let q_val = get_arg(pos_args, named_args, 1, "q")
                .ok_or_else(|| "Lattice.q_ary_image(A, q) expects modulus q".to_string())?;
            let a_rows = extract_int_matrix(a_val, "Lattice.q_ary_image")?;
            let q = value_to_bigint(q_val)?;
            let basis = proofoven_lattice::q_ary_image(&a_rows, &q)?;
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                basis,
                Some(q),
                ReductionState::Hnf,
            ))))
        })()),
        "Lattice.ntru" => Some((|| {
            check_allowed_named_args(named_args, &["h", "q"], "Lattice.ntru")?;
            let h_val = get_arg(pos_args, named_args, 0, "h")
                .ok_or_else(|| "Lattice.ntru(h, q) expects polynomial h and modulus q".to_string())?;
            let q_val = get_arg(pos_args, named_args, 1, "q")
                .ok_or_else(|| "Lattice.ntru(h, q) expects modulus q".to_string())?;
            let h = extract_int_vec(h_val, "Lattice.ntru")?;
            let q = value_to_bigint(q_val)?;
            let basis = proofoven_lattice::ntru_lattice(&h, &q)?;
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                basis,
                Some(q),
                ReductionState::None,
            ))))
        })()),
        "Lattice.knapsack" => Some((|| {
            check_allowed_named_args(
                named_args,
                &["weights", "target_sum"],
                "Lattice.knapsack",
            )?;
            let w_val = get_arg(pos_args, named_args, 0, "weights")
                .ok_or_else(|| "Lattice.knapsack(weights, target_sum) expects weights".to_string())?;
            let t_val = get_arg(pos_args, named_args, 1, "target_sum")
                .ok_or_else(|| "Lattice.knapsack(weights, target_sum) expects target_sum".to_string())?;
            let weights = extract_int_vec(w_val, "Lattice.knapsack")?;
            let target_sum = value_to_bigint(t_val)?;
            let basis = proofoven_lattice::knapsack_lattice(&weights, &target_sum)?;
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                basis,
                None,
                ReductionState::None,
            ))))
        })()),
        "Lattice.kannan" => Some((|| {
            check_allowed_named_args(
                named_args,
                &["basis", "lattice", "target", "weight"],
                "Lattice.kannan",
            )?;
            let src_val = get_unique_alias_arg(
                pos_args,
                named_args,
                0,
                "basis",
                "lattice",
                "Lattice.kannan",
            )?
            .ok_or_else(|| {
                "Lattice.kannan(L_or_rows, target, weight?) expects basis/lattice and target"
                    .to_string()
            })?;
            let target_val = get_arg(pos_args, named_args, 1, "target")
                .ok_or_else(|| "Lattice.kannan(L_or_rows, target, weight?) expects target".to_string())?;
            let weight = match get_arg(pos_args, named_args, 2, "weight") {
                Some(w) => value_to_bigint(w)?,
                None => BigInt::one(),
            };
            let (rows, was_lattice) = match src_val {
                Value::Lattice(lat) => (lat.rows(), true),
                other => (extract_int_matrix(other, "Lattice.kannan")?, false),
            };
            let target = extract_int_vec(target_val, "Lattice.kannan")?;
            let dim = rows[0].len();
            if target.len() != dim {
                return Err(format!(
                    "E_LATTICE_DIM_MISMATCH: Lattice.kannan target dim {} != basis dim {dim}",
                    target.len()
                ));
            }
            let emb = proofoven_lattice::kannan_embedding(&rows, &target, &weight)?;
            if !was_lattice && !proofoven_lattice::is_full_rank(&emb) {
                return Err(
                    "E_LATTICE_RANK_DEFICIENT: Lattice.kannan input basis is rank-deficient"
                        .to_string(),
                );
            }
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                emb,
                None,
                ReductionState::None,
            ))))
        })()),
        "Lattice.hnp" => Some((|| {
            check_allowed_named_args(named_args, &["q", "samples"], "Lattice.hnp")?;
            let q_val = get_arg(pos_args, named_args, 0, "q")
                .ok_or_else(|| "Lattice.hnp(q, samples) expects modulus q".to_string())?;
            let samples_val = get_arg(pos_args, named_args, 1, "samples")
                .ok_or_else(|| "Lattice.hnp(q, samples) expects samples list".to_string())?;
            let q = value_to_bigint(q_val)?;
            let raw_samples = match samples_val {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "Lattice.hnp: samples must be a List, got {}",
                        other.type_name()
                    ));
                }
            };
            let mut parsed = Vec::with_capacity(raw_samples.len());
            for (i, item) in raw_samples.iter().enumerate() {
                let elems = match item {
                    Value::Tuple(xs) | Value::List(xs) => xs,
                    other => {
                        return Err(format!(
                            "Lattice.hnp: sample {i} must be a 2- or 3-tuple/list, got {}",
                            other.type_name()
                        ));
                    }
                };
                if elems.len() != 2 && elems.len() != 3 {
                    return Err(format!(
                        "Lattice.hnp: sample {i} must have 2 or 3 elements (t, u[, leaked_bits]), got {}",
                        elems.len()
                    ));
                }
                let t_i = value_to_bigint(&elems[0])?;
                let u_i = value_to_bigint(&elems[1])?;
                let leaked_bits: u32 = if elems.len() == 3 {
                    let b = value_to_bigint(&elems[2])?;
                    b.to_u32().ok_or_else(|| {
                        format!("Lattice.hnp: sample {i} leaked_bits out of u32 range: {b}")
                    })?
                } else {
                    1
                };
                parsed.push((t_i, u_i, leaked_bits));
            }
            let basis = proofoven_lattice::hnp_lattice(&q, &parsed)?;
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                basis,
                Some(q),
                ReductionState::None,
            ))))
        })()),
        _ => None,
    }
}

/// Dispatch instance methods on `Value::Lattice`.
pub fn call_method(
    lat: &LatticeVal,
    method: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Result<Value, String> {
    match method {
        "lll" => {
            check_allowed_named_args(named_args, &["delta", "max_swaps"], "Lattice.lll")?;
            let delta = extract_delta_arg(pos_args, named_args, "Lattice.lll")?;
            let max_swaps = match get_arg(pos_args, named_args, 1, "max_swaps") {
                Some(v) => extract_usize_arg(v, "max_swaps", "Lattice.lll")?,
                None => DEFAULT_LLL_MAX_SWAPS,
            };
            let (b_red, _u, budget_hit) =
                proofoven_lattice::lll_reduce_with_transform_budget(&lat.rows(), delta, max_swaps);
            if budget_hit {
                session.warnings.push(format!(
                    "W_LATTICE_BUDGET_HIT: LLL hit max_swaps budget ({max_swaps}); basis may not be fully reduced"
                ));
            }
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                b_red,
                lat.modulus.clone(),
                ReductionState::Lll(delta),
            ))))
        }
        "lll_with_transform" => {
            check_allowed_named_args(
                named_args,
                &["delta", "max_swaps"],
                "Lattice.lll_with_transform",
            )?;
            let delta = extract_delta_arg(pos_args, named_args, "Lattice.lll_with_transform")?;
            let max_swaps = match get_arg(pos_args, named_args, 1, "max_swaps") {
                Some(v) => extract_usize_arg(v, "max_swaps", "Lattice.lll_with_transform")?,
                None => DEFAULT_LLL_MAX_SWAPS,
            };
            let (b_red, u, budget_hit) =
                proofoven_lattice::lll_reduce_with_transform_budget(&lat.rows(), delta, max_swaps);
            if budget_hit {
                session.warnings.push(format!(
                    "W_LATTICE_BUDGET_HIT: LLL hit max_swaps budget ({max_swaps}); basis may not be fully reduced"
                ));
            }
            Ok(Value::Tuple(vec![
                Value::Lattice(Box::new(LatticeVal::from_rows(
                    b_red,
                    lat.modulus.clone(),
                    ReductionState::Lll(delta),
                ))),
                bigint_matrix_to_value(&u),
            ]))
        }
        "bkz" => {
            check_allowed_named_args(
                named_args,
                &["block_size", "max_tours", "max_nodes"],
                "Lattice.bkz",
            )?;
            let block_size = match get_arg(pos_args, named_args, 0, "block_size") {
                Some(v) => extract_usize_arg(v, "block_size", "Lattice.bkz")?,
                None => DEFAULT_BKZ_BLOCK_SIZE,
            };
            if block_size < 2 {
                return Err(format!(
                    "Lattice.bkz: block_size must be >= 2, got {block_size}"
                ));
            }
            let max_tours = match get_arg(pos_args, named_args, 1, "max_tours") {
                Some(v) => extract_usize_arg(v, "max_tours", "Lattice.bkz")?,
                None => DEFAULT_BKZ_MAX_TOURS,
            };
            let max_nodes = match get_arg(pos_args, named_args, 2, "max_nodes") {
                Some(v) => extract_usize_arg(v, "max_nodes", "Lattice.bkz")?,
                None => proofoven_lattice::DEFAULT_BKZ_MAX_NODES,
            };
            let (b_red, _u, budget_hit) = proofoven_lattice::bkz_reduce_with_transform(
                &lat.rows(),
                block_size,
                max_tours,
                max_nodes,
            );
            if budget_hit {
                session.warnings.push(format!(
                    "W_LATTICE_BUDGET_HIT: BKZ-{block_size} hit tour/node budget (max_tours={max_tours}, max_nodes={max_nodes})"
                ));
            }
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                b_red,
                lat.modulus.clone(),
                ReductionState::Bkz(block_size),
            ))))
        }
        "bkz_with_transform" => {
            check_allowed_named_args(
                named_args,
                &["block_size", "max_tours", "max_nodes"],
                "Lattice.bkz_with_transform",
            )?;
            let block_size = match get_arg(pos_args, named_args, 0, "block_size") {
                Some(v) => extract_usize_arg(v, "block_size", "Lattice.bkz_with_transform")?,
                None => DEFAULT_BKZ_BLOCK_SIZE,
            };
            if block_size < 2 {
                return Err(format!(
                    "Lattice.bkz_with_transform: block_size must be >= 2, got {block_size}"
                ));
            }
            let max_tours = match get_arg(pos_args, named_args, 1, "max_tours") {
                Some(v) => extract_usize_arg(v, "max_tours", "Lattice.bkz_with_transform")?,
                None => DEFAULT_BKZ_MAX_TOURS,
            };
            let max_nodes = match get_arg(pos_args, named_args, 2, "max_nodes") {
                Some(v) => extract_usize_arg(v, "max_nodes", "Lattice.bkz_with_transform")?,
                None => proofoven_lattice::DEFAULT_BKZ_MAX_NODES,
            };
            let (b_red, u, budget_hit) = proofoven_lattice::bkz_reduce_with_transform(
                &lat.rows(),
                block_size,
                max_tours,
                max_nodes,
            );
            if budget_hit {
                session.warnings.push(format!(
                    "W_LATTICE_BUDGET_HIT: BKZ-{block_size} hit tour/node budget (max_tours={max_tours}, max_nodes={max_nodes})"
                ));
            }
            Ok(Value::Tuple(vec![
                Value::Lattice(Box::new(LatticeVal::from_rows(
                    b_red,
                    lat.modulus.clone(),
                    ReductionState::Bkz(block_size),
                ))),
                bigint_matrix_to_value(&u),
            ]))
        }
        "hnf" => {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("Lattice.hnf() expects 0 arguments".to_string());
            }
            let h = proofoven_lattice::hnf(&lat.rows());
            Ok(Value::Lattice(Box::new(LatticeVal::from_rows(
                h,
                lat.modulus.clone(),
                ReductionState::Hnf,
            ))))
        }
        "cvp" => {
            check_allowed_named_args(named_args, &["target"], "Lattice.cvp")?;
            let target_val = get_arg(pos_args, named_args, 0, "target")
                .ok_or_else(|| "Lattice.cvp(target) expects target vector".to_string())?;
            let target = extract_int_vec(target_val, "Lattice.cvp")?;
            if target.len() != lat.dim {
                return Err(format!(
                    "E_LATTICE_DIM_MISMATCH: Lattice.cvp target dim {} != lattice dim {}",
                    target.len(),
                    lat.dim
                ));
            }
            let v = proofoven_lattice::babai_nearest_plane(&lat.rows(), &target);
            Ok(bigint_vec_to_value(v))
        }
        "cvp_exact" => {
            check_allowed_named_args(named_args, &["target", "max_nodes"], "Lattice.cvp_exact")?;
            let target_val = get_arg(pos_args, named_args, 0, "target")
                .ok_or_else(|| "Lattice.cvp_exact(target, max_nodes?) expects target vector".to_string())?;
            let target = extract_int_vec(target_val, "Lattice.cvp_exact")?;
            if target.len() != lat.dim {
                return Err(format!(
                    "E_LATTICE_DIM_MISMATCH: Lattice.cvp_exact target dim {} != lattice dim {}",
                    target.len(),
                    lat.dim
                ));
            }
            let max_nodes = match get_arg(pos_args, named_args, 1, "max_nodes") {
                Some(v) => extract_usize_arg(v, "max_nodes", "Lattice.cvp_exact")?,
                None => proofoven_lattice::DEFAULT_BKZ_MAX_NODES,
            };
            let (opt_v, budget_hit) = proofoven_lattice::cvp_enum(&lat.rows(), &target, max_nodes);
            if budget_hit {
                session.warnings.push(format!(
                    "W_LATTICE_BUDGET_HIT: cvp_exact hit node budget ({max_nodes}); result may not be globally closest"
                ));
            }
            let v = opt_v.ok_or_else(|| "Lattice.cvp_exact: failed to find lattice vector".to_string())?;
            Ok(bigint_vec_to_value(v))
        }
        "svp" => {
            check_allowed_named_args(named_args, &["max_nodes"], "Lattice.svp")?;
            let max_nodes = match get_arg(pos_args, named_args, 0, "max_nodes") {
                Some(v) => extract_usize_arg(v, "max_nodes", "Lattice.svp")?,
                None => proofoven_lattice::DEFAULT_BKZ_MAX_NODES,
            };
            let (opt_v, budget_hit) = proofoven_lattice::svp_enum(&lat.rows(), max_nodes);
            if budget_hit {
                session.warnings.push(format!(
                    "W_LATTICE_BUDGET_HIT: svp hit node budget ({max_nodes}); result may not be globally shortest"
                ));
            }
            let v = opt_v.ok_or_else(|| {
                "E_LATTICE_RANK_DEFICIENT: Lattice.svp: lattice has no nonzero vectors".to_string()
            })?;
            Ok(bigint_vec_to_value(v))
        }
        "sample_gaussian" => {
            check_allowed_named_args(
                named_args,
                &["center", "sigma"],
                "Lattice.sample_gaussian",
            )?;
            let center_val = get_arg(pos_args, named_args, 0, "center").ok_or_else(|| {
                "Lattice.sample_gaussian(center, sigma) expects center vector".to_string()
            })?;
            let sigma_val = get_arg(pos_args, named_args, 1, "sigma").ok_or_else(|| {
                "Lattice.sample_gaussian(center, sigma) expects sigma".to_string()
            })?;
            let center = extract_int_vec(center_val, "Lattice.sample_gaussian")?;
            if center.len() != lat.dim {
                return Err(format!(
                    "E_LATTICE_DIM_MISMATCH: Lattice.sample_gaussian center dim {} != lattice dim {}",
                    center.len(),
                    lat.dim
                ));
            }
            let sigma = value_to_f64(sigma_val)
                .map_err(|e| format!("Lattice.sample_gaussian: invalid sigma: {e}"))?;
            if !sigma.is_finite() || sigma <= 0.0 {
                return Err(format!(
                    "Lattice.sample_gaussian: sigma must be finite and strictly positive, got {sigma}"
                ));
            }
            let v = proofoven_lattice::sample_discrete_gaussian_lattice(
                &lat.rows(),
                &center,
                sigma,
                &mut || session.rng.next_u64(),
            )?;
            Ok(bigint_vec_to_value(v))
        }
        "det_sq" => {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("Lattice.det_sq() expects 0 arguments".to_string());
            }
            Ok(bigint_to_value(proofoven_lattice::det_sq(&lat.rows())))
        }
        "covolume" => {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("Lattice.covolume() expects 0 arguments".to_string());
            }
            Ok(Value::Float(proofoven_lattice::covolume(&lat.rows())))
        }
        "gso" => {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("Lattice.gso() expects 0 arguments".to_string());
            }
            let (mu, b_star, norm_sq) = proofoven_lattice::gram_schmidt(&lat.rows());
            Ok(Value::Tuple(vec![
                f64_matrix_to_value(&mu),
                f64_matrix_to_value(&b_star),
                Value::List(norm_sq.into_iter().map(Value::Float).collect()),
            ]))
        }
        "dual" => {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("Lattice.dual() expects 0 arguments".to_string());
            }
            let (dual_rows, denom) = proofoven_lattice::dual_scaled(&lat.rows());
            if dual_rows.is_empty() || !denom.is_positive() {
                return Err(
                    "E_LATTICE_RANK_DEFICIENT: Lattice.dual: lattice is rank-deficient".to_string(),
                );
            }
            Ok(Value::Tuple(vec![
                Value::Lattice(Box::new(LatticeVal::from_rows(
                    dual_rows,
                    None,
                    ReductionState::None,
                ))),
                bigint_to_value(denom),
            ]))
        }
        "gh" => {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("Lattice.gh() expects 0 arguments".to_string());
            }
            Ok(Value::Float(proofoven_lattice::gaussian_heuristic(
                &lat.rows(),
            )))
        }
        "rhf" => {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("Lattice.rhf() expects 0 arguments".to_string());
            }
            Ok(Value::Float(proofoven_lattice::root_hermite_factor(
                &lat.rows(),
            )))
        }
        "orthogonality_defect" => {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("Lattice.orthogonality_defect() expects 0 arguments".to_string());
            }
            Ok(Value::Float(proofoven_lattice::orthogonality_defect(
                &lat.rows(),
            )))
        }
        "is_lll_reduced" => {
            check_allowed_named_args(named_args, &["delta"], "Lattice.is_lll_reduced")?;
            let delta = extract_delta_arg(pos_args, named_args, "Lattice.is_lll_reduced")?;
            Ok(Value::Bool(proofoven_lattice::verify_lovasz(
                &lat.rows(),
                delta,
            )))
        }
        other => Err(format!("unknown Lattice method '{other}'")),
    }
}
