use crate::stdlib::crypto::{ec_is_identity, ec_is_on_curve, ristretto_order, EdPoint};
use crate::stdlib::math::mod_norm;
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::Zero;
use rand::RngCore;
use std::collections::BTreeMap;
use std::sync::OnceLock;

use super::utils::sample_ristretto_scalar_nonzero;

// ===========================================================================
// 3. IPFE (ABDP15 DDH Inner-Product Functional Encryption over Ristretto255)
// ===========================================================================

const IPFE_BSGS_BOUND: i64 = 100_000;
const IPFE_BSGS_STEP: i64 = 448; // 448^2 = 200,704 > 2 * 100,000 + 1

struct BsgsTable {
    baby: BTreeMap<[u8; 32], i64>,
    shift_pos: EdPoint, // +BOUND * G
    giant_neg: EdPoint, // -STEP * G
}

fn ipfe_bsgs_table() -> &'static BsgsTable {
    static TABLE: OnceLock<BsgsTable> = OnceLock::new();
    TABLE.get_or_init(|| {
        let g = EdPoint::generator();
        let mut pts = Vec::with_capacity(IPFE_BSGS_STEP as usize);
        let mut cur = EdPoint::ID;
        for _ in 0..IPFE_BSGS_STEP {
            pts.push(cur);
            cur = cur.add(g);
        }
        // Single Montgomery batch inversion for all 448 baby-step points.
        let encoded = EdPoint::batch_to_be_bytes(&pts);
        let mut baby = BTreeMap::new();
        for (j, arr) in encoded.into_iter().enumerate() {
            baby.insert(arr, j as i64);
        }
        let shift_pos = EdPoint::mul_base(&BigInt::from(IPFE_BSGS_BOUND));
        let giant_neg = cur.neg(); // cur == IPFE_BSGS_STEP * G
        BsgsTable {
            baby,
            shift_pos,
            giant_neg,
        }
    })
}

/// Solve `target == x * G` for `x in [-bound, bound]` using the shared batched BSGS table.
pub(crate) fn ipfe_bsgs_solve(target: EdPoint, bound: i64) -> Option<i64> {
    if bound < 0 {
        return None;
    }
    let eff_bound = bound.min(IPFE_BSGS_BOUND);
    let tbl = ipfe_bsgs_table();
    let mut cur = target.add(tbl.shift_pos);
    const BATCH: usize = 32;
    let mut batch_pts = Vec::with_capacity(BATCH);
    let mut i: i64 = 0;
    while i <= IPFE_BSGS_STEP {
        batch_pts.clear();
        let count = ((IPFE_BSGS_STEP - i + 1) as usize).min(BATCH);
        for _ in 0..count {
            batch_pts.push(cur);
            cur = cur.add(tbl.giant_neg);
        }
        let encoded = EdPoint::batch_to_be_bytes(&batch_pts);
        for (offset, arr) in encoded.iter().enumerate() {
            if let Some(&j) = tbl.baby.get(arr) {
                let shifted_val = (i + offset as i64) * IPFE_BSGS_STEP + j;
                let val = shifted_val - IPFE_BSGS_BOUND;
                if (-eff_bound..=eff_bound).contains(&val) {
                    return Some(val);
                }
            }
        }
        i += count as i64;
    }
    None
}

pub(super) fn ipfe_setup(dim: usize, rng: &mut impl RngCore) -> Result<Value, String> {
    if dim == 0 || dim > 128 {
        return Err("IPFE.setup(dim) requires 1 <= dim <= 128".to_string());
    }
    let mut s_vec = Vec::with_capacity(dim);
    let mut h_pts = Vec::with_capacity(dim);
    for _ in 0..dim {
        let s_i = sample_ristretto_scalar_nonzero(rng);
        h_pts.push(EdPoint::mul_base(&s_i));
        s_vec.push(bigint_to_value(s_i));
    }
    let h_vec = EdPoint::batch_to_values(&h_pts);
    let mut pk = BTreeMap::new();
    pk.insert("__type".to_string(), Value::Str("IPFE_PK".to_string()));
    pk.insert("dim".to_string(), Value::Int(dim as i128));
    pk.insert("h".to_string(), Value::List(h_vec));

    let mut msk = BTreeMap::new();
    msk.insert("__type".to_string(), Value::Str("IPFE_MSK".to_string()));
    msk.insert("dim".to_string(), Value::Int(dim as i128));
    msk.insert("s".to_string(), Value::List(s_vec));

    Ok(Value::Tuple(vec![Value::Map(pk), Value::Map(msk)]))
}

fn parse_int_vec(v: &Value, expected_dim: usize, name: &str) -> Result<Vec<BigInt>, String> {
    let xs = match v {
        Value::List(xs) | Value::Tuple(xs) => xs,
        _ => return Err(format!("{name} must be a list/tuple of integers")),
    };
    if xs.len() != expected_dim {
        return Err(format!(
            "{name} dimension mismatch: expected {expected_dim}, got {}",
            xs.len()
        ));
    }
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(value_to_bigint(x)?);
    }
    Ok(out)
}

pub(super) fn ipfe_keygen(msk: &Value, y_vec: &Value) -> Result<Value, String> {
    let Value::Map(mm) = msk else {
        return Err("IPFE.keygen expects msk map".to_string());
    };
    let dim = mm.get("dim").ok_or("msk missing dim")?.as_i128()? as usize;
    let Value::List(s_vals) = mm.get("s").ok_or("msk missing s")? else {
        return Err("invalid s vector in msk".to_string());
    };
    let y = parse_int_vec(y_vec, dim, "IPFE.keygen y_vec")?;
    let l = ristretto_order();

    let mut acc = BigInt::zero();
    for i in 0..dim {
        let s_i = value_to_bigint(&s_vals[i])?;
        acc = mod_norm(&(acc + &s_i * &y[i]), &l);
    }

    let mut sk = BTreeMap::new();
    sk.insert("__type".to_string(), Value::Str("IPFE_SK".to_string()));
    sk.insert("dim".to_string(), Value::Int(dim as i128));
    sk.insert(
        "y".to_string(),
        Value::List(y.into_iter().map(bigint_to_value).collect()),
    );
    sk.insert("sk_y".to_string(), bigint_to_value(acc));
    Ok(Value::Map(sk))
}

pub(super) fn ipfe_encrypt(pk: &Value, x_vec: &Value, rng: &mut impl RngCore) -> Result<Value, String> {
    let Value::Map(pm) = pk else {
        return Err("IPFE.encrypt expects pk map".to_string());
    };
    let dim = pm.get("dim").ok_or("pk missing dim")?.as_i128()? as usize;
    let Value::List(h_vals) = pm.get("h").ok_or("pk missing h")? else {
        return Err("invalid h vector in pk".to_string());
    };
    if dim == 0 || h_vals.len() != dim {
        return Err(format!(
            "IPFE.encrypt pk.h length mismatch: expected {dim}, got {}",
            h_vals.len()
        ));
    }
    let x = parse_int_vec(x_vec, dim, "IPFE.encrypt x_vec")?;

    let r = sample_ristretto_scalar_nonzero(rng);
    let g_pt = EdPoint::generator();
    let mut pts = Vec::with_capacity(dim + 1);
    pts.push(EdPoint::mul_base(&r));
    for i in 0..dim {
        if !ec_is_on_curve(&h_vals[i])? || ec_is_identity(&h_vals[i]) {
            return Err("IPFE.encrypt: pk.h entries must be valid non-identity Ristretto255 points".to_string());
        }
        let h_i = EdPoint::from_value(&h_vals[i])?;
        let rh_i = h_i.mul_scalar(&r);
        let gx_i = g_pt.mul_public_scalar(&x[i]);
        pts.push(rh_i.add(gx_i));
    }
    let mut vals = EdPoint::batch_to_values(&pts);
    let ct0 = vals.remove(0);
    let cts = vals;

    let mut ct = BTreeMap::new();
    ct.insert("__type".to_string(), Value::Str("IPFE_CT".to_string()));
    ct.insert("dim".to_string(), Value::Int(dim as i128));
    ct.insert("ct0".to_string(), ct0);
    ct.insert("cts".to_string(), Value::List(cts));
    Ok(Value::Map(ct))
}

pub(super) fn ipfe_decrypt(sk_y: &Value, ct: &Value) -> Result<Value, String> {
    let Value::Map(sm) = sk_y else {
        return Err("IPFE.decrypt expects sk_y map".to_string());
    };
    let Value::Map(cm) = ct else {
        return Err("IPFE.decrypt expects ct map".to_string());
    };
    let dim = sm.get("dim").ok_or("sk_y missing dim")?.as_i128()? as usize;
    let ct_dim = cm.get("dim").ok_or("ct missing dim")?.as_i128()? as usize;
    if dim != ct_dim {
        return Err(format!("IPFE.decrypt dimension mismatch: sk={dim} vs ct={ct_dim}"));
    }
    let y = parse_int_vec(sm.get("y").ok_or("sk_y missing y")?, dim, "sk_y.y")?;
    let sk_scalar = value_to_bigint(sm.get("sk_y").ok_or("sk_y missing sk_y")?)?;
    let ct0 = cm.get("ct0").ok_or("ct missing ct0")?;
    if !ec_is_on_curve(ct0)? || ec_is_identity(ct0) {
        return Err("IPFE.decrypt: ct0 must be a valid non-identity Ristretto255 point".to_string());
    }
    let Value::List(cts) = cm.get("cts").ok_or("ct missing cts")? else {
        return Err("ct missing cts list".to_string());
    };
    if cts.len() != dim {
        return Err("ct.cts length mismatch".to_string());
    }

    // Compute num = sum_i y_i * ct_i and den = sk_y * ct0 directly in extended coordinates.
    let mut num = EdPoint::ID;
    for i in 0..dim {
        if !y[i].is_zero() {
            if !ec_is_on_curve(&cts[i])? {
                return Err("IPFE.decrypt: ciphertext point is not on Ristretto255".to_string());
            }
            let ct_pt = EdPoint::from_value(&cts[i])?;
            num = num.add(ct_pt.mul_public_scalar(&y[i]));
        }
    }
    let den = EdPoint::from_value(ct0)?.mul_scalar(&sk_scalar);
    let target = num.add(den.neg());

    // Batched Baby-Step Giant-Step over [-IPFE_BSGS_BOUND, IPFE_BSGS_BOUND]
    // (32 giant steps per single Montgomery batch inversion).
    if let Some(val) = ipfe_bsgs_solve(target, IPFE_BSGS_BOUND) {
        return Ok(Value::Int(val as i128));
    }
    Err(format!(
        "IPFE.decrypt: discrete log outside [-{IPFE_BSGS_BOUND}, {IPFE_BSGS_BOUND}]"
    ))
}

