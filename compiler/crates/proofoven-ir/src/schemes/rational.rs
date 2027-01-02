// ===========================================================================
// 8. Arbitrary-Precision Exact Positive Rational Formatting
// ===========================================================================

pub(super) fn parse_decimal_ratio_f64(num_str: &str, den_str: &str) -> Option<f64> {
    let (neg, num_abs) = match num_str.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, num_str),
    };
    let sign = if neg { -1.0 } else { 1.0 };
    // Support decimal / scientific float strings passed through from invalid `@correctness(delta = -0.1)` etc.
    if num_abs.contains('.') || num_abs.contains('e') || num_abs.contains('E') {
        let n: f64 = num_str.parse().ok()?;
        let d: f64 = den_str.parse().ok()?;
        if d == 0.0 {
            return None;
        }
        let val = n / d;
        return if val.is_nan() { None } else { Some(val) };
    }
    let n_trim = num_abs.trim_start_matches('0');
    let d_trim = den_str.trim_start_matches('0');
    if d_trim.is_empty() {
        return None;
    }
    if n_trim.is_empty() {
        return Some(0.0);
    }
    // Scale mantissas to avoid `f64::INFINITY / f64::INFINITY` on huge exponents (e.g. 2^2048).
    let n_sig = &n_trim[..n_trim.len().min(18)];
    let d_sig = &d_trim[..d_trim.len().min(18)];
    let n_m: f64 = n_sig.parse().ok()?;
    let d_m: f64 = d_sig.parse().ok()?;
    if d_m == 0.0 {
        return None;
    }
    let exp10 = (n_trim.len() as i32 - n_sig.len() as i32)
        - (d_trim.len() as i32 - d_sig.len() as i32);
    let val = sign * (n_m / d_m) * 10.0_f64.powi(exp10);
    if val.is_nan() {
        None
    } else {
        Some(val)
    }
}
