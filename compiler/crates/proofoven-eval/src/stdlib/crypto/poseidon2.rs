use crate::stdlib::math::mod_norm;
use crate::stdlib::value_to_bigint;
use crate::stdlib::value_to_bytes_compact;
use crate::value::Value;
use num_bigint::BigInt;
use std::sync::OnceLock;

// ---------------------------------------------------------------------------
// Concrete Algebraic Poseidon2 over Goldilocks Field (p = 2^64 - 2^32 + 1)
// Width t = 8, S-box d = 7, R_F = 8 full external rounds, R_P = 22 partial rounds
// ---------------------------------------------------------------------------

pub(super) const POSEIDON2_GOLDILOCKS_P: u64 = 0xffff_ffff_0000_0001u64;
const POSEIDON2_T: usize = 8;
const POSEIDON2_RF_HALF: usize = 4;
const POSEIDON2_RP: usize = 22;
const POSEIDON2_D_INV: u64 = 10_540_996_611_094_048_183u64; // 7^-1 mod (p - 1)
const POSEIDON2_DIAG: [u64; POSEIDON2_T] = [1, 2, 4, 8, 16, 32, 64, 128];

#[inline(always)]
fn gl_add(a: u64, b: u64) -> u64 {
    let s = (a as u128) + (b as u128);
    (s % (POSEIDON2_GOLDILOCKS_P as u128)) as u64
}

#[inline(always)]
fn gl_sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        POSEIDON2_GOLDILOCKS_P - (b - a)
    }
}

#[inline(always)]
fn gl_mul(a: u64, b: u64) -> u64 {
    (((a as u128) * (b as u128)) % (POSEIDON2_GOLDILOCKS_P as u128)) as u64
}

fn gl_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = gl_mul(acc, base);
        }
        base = gl_mul(base, base);
        exp >>= 1;
    }
    acc
}

#[inline(always)]
fn gl_pow7(x: u64) -> u64 {
    let x2 = gl_mul(x, x);
    let x4 = gl_mul(x2, x2);
    let x6 = gl_mul(x4, x2);
    gl_mul(x6, x)
}

#[inline(always)]
fn gl_inv(x: u64) -> u64 {
    gl_pow(x, POSEIDON2_GOLDILOCKS_P - 2)
}

struct Poseidon2RoundConstants {
    ext_pre: [[u64; POSEIDON2_T]; POSEIDON2_RF_HALF],
    internal: [u64; POSEIDON2_RP],
    ext_post: [[u64; POSEIDON2_T]; POSEIDON2_RF_HALF],
    inv_3: u64,
    inv_35: u64,
    diag_inv: [u64; POSEIDON2_T],
    sm_alpha: u64,
}

fn poseidon2_rc() -> &'static Poseidon2RoundConstants {
    static RC: OnceLock<Poseidon2RoundConstants> = OnceLock::new();
    RC.get_or_init(|| {
        let mut idx = 0u32;
        let mut next_rc = || -> u64 {
            let mut h = blake3::Hasher::new();
            h.update(b"ProofOven::Poseidon2::Goldilocks::t8::RC::");
            h.update(&idx.to_le_bytes());
            idx += 1;
            let out = h.finalize();
            let mut raw_buf = [0u8; 8];
            raw_buf.copy_from_slice(&out.as_bytes()[0..8]);
            let raw = u64::from_le_bytes(raw_buf);
            raw % POSEIDON2_GOLDILOCKS_P
        };
        let mut ext_pre = [[0u64; POSEIDON2_T]; POSEIDON2_RF_HALF];
        for r in 0..POSEIDON2_RF_HALF {
            for j in 0..POSEIDON2_T {
                ext_pre[r][j] = next_rc();
            }
        }
        let mut internal = [0u64; POSEIDON2_RP];
        for r in 0..POSEIDON2_RP {
            internal[r] = next_rc();
        }
        let mut ext_post = [[0u64; POSEIDON2_T]; POSEIDON2_RF_HALF];
        for r in 0..POSEIDON2_RF_HALF {
            for j in 0..POSEIDON2_T {
                ext_post[r][j] = next_rc();
            }
        }
        let mut diag_inv = [0u64; POSEIDON2_T];
        let mut sum_inv = 1u64;
        for i in 0..POSEIDON2_T {
            diag_inv[i] = gl_inv(POSEIDON2_DIAG[i]);
            sum_inv = gl_add(sum_inv, diag_inv[i]);
        }
        Poseidon2RoundConstants {
            ext_pre,
            internal,
            ext_post,
            inv_3: gl_inv(3),
            inv_35: gl_inv(35),
            diag_inv,
            sm_alpha: gl_inv(sum_inv),
        }
    })
}

/// 4x4 circulant MDS matrix M_4 = circ(2, 3, 1, 1) over Goldilocks field.
#[inline]
fn poseidon2_m4(x: &mut [u64]) {
    let [a, b, c, d] = [x[0], x[1], x[2], x[3]];
    let s = gl_add(gl_add(a, b), gl_add(c, d));
    // Row 0: 2a + 3b + c + d = s + a + 2b
    x[0] = gl_add(gl_add(s, a), gl_add(b, b));
    // Row 1: a + 2b + 3c + d = s + b + 2c
    x[1] = gl_add(gl_add(s, b), gl_add(c, c));
    // Row 2: a + b + 2c + 3d = s + c + 2d
    x[2] = gl_add(gl_add(s, c), gl_add(d, d));
    // Row 3: 3a + b + c + 2d = s + d + 2a
    x[3] = gl_add(gl_add(s, d), gl_add(a, a));
}

/// Exact inverse of M_4 = circ(2, 3, 1, 1): 35^-1 * circ(-4, 3, -11, 17).
#[inline]
fn poseidon2_m4_inv(x: &mut [u64], inv_35: u64) {
    let p = POSEIDON2_GOLDILOCKS_P;
    let c0 = p - 4;
    let c1 = 3u64;
    let c2 = p - 11;
    let c3 = 17u64;
    let [a, b, c, d] = [x[0], x[1], x[2], x[3]];
    let dot = |v0: u64, v1: u64, v2: u64, v3: u64| -> u64 {
        let t = gl_add(
            gl_add(gl_mul(c0, v0), gl_mul(c1, v1)),
            gl_add(gl_mul(c2, v2), gl_mul(c3, v3)),
        );
        gl_mul(t, inv_35)
    };
    x[0] = dot(a, b, c, d);
    x[1] = dot(b, c, d, a);
    x[2] = dot(c, d, a, b);
    x[3] = dot(d, a, b, c);
}

/// External linear layer M_E = circ(2*M_4, M_4) for t = 8.
fn poseidon2_external_linear(s: &mut [u64; POSEIDON2_T]) {
    poseidon2_m4(&mut s[0..4]);
    poseidon2_m4(&mut s[4..8]);
    for i in 0..4 {
        let sum = gl_add(s[i], s[i + 4]);
        s[i] = gl_add(s[i], sum);
        s[i + 4] = gl_add(s[i + 4], sum);
    }
}

fn poseidon2_external_linear_inv(s: &mut [u64; POSEIDON2_T], rc: &Poseidon2RoundConstants) {
    for i in 0..4 {
        let a = s[i];
        let b = s[i + 4];
        // Inverse of [[2, 1], [1, 2]] is (1/3) * [[2, -1], [-1, 2]]
        s[i] = gl_mul(gl_sub(gl_add(a, a), b), rc.inv_3);
        s[i + 4] = gl_mul(gl_sub(gl_add(b, b), a), rc.inv_3);
    }
    poseidon2_m4_inv(&mut s[0..4], rc.inv_35);
    poseidon2_m4_inv(&mut s[4..8], rc.inv_35);
}

/// Internal linear layer M_I = diag(mu) + J: y_i = mu_i * x_i + sum(x).
fn poseidon2_internal_linear(s: &mut [u64; POSEIDON2_T]) {
    let mut sum = 0u64;
    for &x in s.iter() {
        sum = gl_add(sum, x);
    }
    for i in 0..POSEIDON2_T {
        s[i] = gl_add(gl_mul(POSEIDON2_DIAG[i], s[i]), sum);
    }
}

/// Exact inverse of M_I = diag(mu) + 1*1^T via Sherman-Morrison.
fn poseidon2_internal_linear_inv(s: &mut [u64; POSEIDON2_T], rc: &Poseidon2RoundConstants) {
    let mut w = [0u64; POSEIDON2_T];
    let mut sum_w = 0u64;
    for i in 0..POSEIDON2_T {
        w[i] = gl_mul(rc.diag_inv[i], s[i]);
        sum_w = gl_add(sum_w, w[i]);
    }
    let scale = gl_mul(rc.sm_alpha, sum_w);
    for i in 0..POSEIDON2_T {
        s[i] = gl_sub(w[i], gl_mul(rc.diag_inv[i], scale));
    }
}

pub fn poseidon2_permute(state: &mut [u64; POSEIDON2_T]) {
    let rc = poseidon2_rc();
    for x in state.iter_mut() {
        *x %= POSEIDON2_GOLDILOCKS_P;
    }
    poseidon2_external_linear(state);
    for r in 0..POSEIDON2_RF_HALF {
        for j in 0..POSEIDON2_T {
            state[j] = gl_pow7(gl_add(state[j], rc.ext_pre[r][j]));
        }
        poseidon2_external_linear(state);
    }
    for r in 0..POSEIDON2_RP {
        state[0] = gl_pow7(gl_add(state[0], rc.internal[r]));
        poseidon2_internal_linear(state);
    }
    for r in 0..POSEIDON2_RF_HALF {
        for j in 0..POSEIDON2_T {
            state[j] = gl_pow7(gl_add(state[j], rc.ext_post[r][j]));
        }
        poseidon2_external_linear(state);
    }
}

pub fn poseidon2_permute_inv(state: &mut [u64; POSEIDON2_T]) {
    let rc = poseidon2_rc();
    for x in state.iter_mut() {
        *x %= POSEIDON2_GOLDILOCKS_P;
    }
    for r in (0..POSEIDON2_RF_HALF).rev() {
        poseidon2_external_linear_inv(state, rc);
        for j in 0..POSEIDON2_T {
            state[j] = gl_sub(gl_pow(state[j], POSEIDON2_D_INV), rc.ext_post[r][j]);
        }
    }
    for r in (0..POSEIDON2_RP).rev() {
        poseidon2_internal_linear_inv(state, rc);
        state[0] = gl_sub(gl_pow(state[0], POSEIDON2_D_INV), rc.internal[r]);
    }
    for r in (0..POSEIDON2_RF_HALF).rev() {
        poseidon2_external_linear_inv(state, rc);
        for j in 0..POSEIDON2_T {
            state[j] = gl_sub(gl_pow(state[j], POSEIDON2_D_INV), rc.ext_pre[r][j]);
        }
    }
    poseidon2_external_linear_inv(state, rc);
}

pub(super) fn poseidon2_sponge_hash(inputs: &[u64]) -> u64 {
    const RATE: usize = 4;
    let mut state = [0u64; POSEIDON2_T];
    // Capacity domain separator encodes input length
    state[RATE] = (inputs.len() as u64) % POSEIDON2_GOLDILOCKS_P;

    let mut padded = Vec::with_capacity(inputs.len() + RATE);
    for &x in inputs {
        padded.push(x % POSEIDON2_GOLDILOCKS_P);
    }
    padded.push(1u64);
    while padded.len() % RATE != 0 {
        padded.push(0u64);
    }
    for chunk in padded.chunks_exact(RATE) {
        for i in 0..RATE {
            state[i] = gl_add(state[i], chunk[i]);
        }
        poseidon2_permute(&mut state);
    }
    state[0]
}

fn push_bytes_framed(tag: u64, bs: &[u8], out: &mut Vec<u64>) {
    out.push(tag);
    out.push((bs.len() as u64) % POSEIDON2_GOLDILOCKS_P);
    for chunk in bs.chunks(7) {
        let mut acc = 0u64;
        for &b in chunk {
            acc = (acc << 8) | (b as u64);
        }
        out.push(acc % POSEIDON2_GOLDILOCKS_P);
    }
}

fn value_to_goldilocks_elems(v: &Value, out: &mut Vec<u64>) -> Result<(), String> {
    const TAG_INT: u64 = 1;
    const TAG_BYTES: u64 = 2;
    const TAG_STR: u64 = 3;
    const TAG_BYTE: u64 = 4;
    const TAG_SEQ: u64 = 6;
    const TAG_OTHER: u64 = 7;
    let p_big = BigInt::from(POSEIDON2_GOLDILOCKS_P);
    match v {
        Value::List(xs) | Value::Tuple(xs) => {
            out.push(TAG_SEQ);
            out.push((xs.len() as u64) % POSEIDON2_GOLDILOCKS_P);
            for x in xs {
                value_to_goldilocks_elems(x, out)?;
            }
            Ok(())
        }
        Value::Int(n) => {
            let m = mod_norm(&BigInt::from(*n), &p_big);
            out.push(TAG_INT);
            out.push(m.magnitude().iter_u64_digits().next().unwrap_or(0));
            Ok(())
        }
        Value::Byte(b) => {
            out.push(TAG_BYTE);
            out.push(*b as u64);
            Ok(())
        }
        Value::BigInt(b) | Value::ModInt { val: b, .. } => {
            let m = mod_norm(b, &p_big);
            out.push(TAG_INT);
            out.push(m.magnitude().iter_u64_digits().next().unwrap_or(0));
            Ok(())
        }
        Value::Bytes(bs) => {
            push_bytes_framed(TAG_BYTES, bs, out);
            Ok(())
        }
        Value::Str(s) => {
            push_bytes_framed(TAG_STR, s.as_bytes(), out);
            Ok(())
        }
        other => {
            let bs = value_to_bytes_compact(other)?;
            push_bytes_framed(TAG_OTHER, &bs, out);
            Ok(())
        }
    }
}

pub(super) fn poseidon2_parse_inputs(args: &[Value]) -> Result<Vec<u64>, String> {
    let items: &[Value] = if args.len() == 1 {
        if let Value::List(xs) = &args[0] {
            xs.as_slice()
        } else {
            args
        }
    } else {
        args
    };
    let mut elems = Vec::new();
    for a in items {
        value_to_goldilocks_elems(a, &mut elems)?;
    }
    Ok(elems)
}

pub(super) fn poseidon2_parse_state(args: &[Value]) -> Result<[u64; POSEIDON2_T], String> {
    if args.len() != 1 {
        return Err(format!(
            "Poseidon2.permute expects 1 list of {POSEIDON2_T} field elements"
        ));
    }
    let items = match &args[0] {
        Value::List(xs) | Value::Tuple(xs) => xs,
        other => {
            return Err(format!(
                "Poseidon2.permute expects a list of {POSEIDON2_T} integers, got {}",
                other.type_name()
            ));
        }
    };
    if items.len() != POSEIDON2_T {
        return Err(format!(
            "Poseidon2 state width must be {POSEIDON2_T}, got {}",
            items.len()
        ));
    }
    let p_big = BigInt::from(POSEIDON2_GOLDILOCKS_P);
    let mut st = [0u64; POSEIDON2_T];
    for (i, item) in items.iter().enumerate() {
        let bi = mod_norm(&value_to_bigint(item)?, &p_big);
        st[i] = bi.magnitude().iter_u64_digits().next().unwrap_or(0);
    }
    Ok(st)
}

