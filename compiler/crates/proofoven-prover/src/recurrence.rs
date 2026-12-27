use serde::{Deserialize, Serialize};

/// Parameters of a divide-and-conquer recurrence:
/// `T(n) = a * T(n / b) + Theta(n^d * log^k n)`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MasterRecurrence {
    pub a: f64,
    pub b: f64,
    pub d: f64,
    pub k: u32,
}

/// Exact closed-form solution produced by the Master Theorem.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MasterSolution {
    /// Master-Theorem case (1, 2, or 3).
    pub case: u8,
    /// Canonical Big-Theta notation, e.g. `"Theta(n log n)"` or `"Theta(n^1.585)"`.
    pub big_theta: String,
    /// Leading polynomial exponent of `n`.
    pub exponent: f64,
    /// Exponent of `log n`.
    pub log_power: u32,
    /// Human-readable derivation showing `log_b(a)` vs `d`.
    pub explanation: String,
}

/// Solve `T(n) = a * T(n / b) + Theta(n^d * log^k n)` via the Master Theorem.
pub fn solve_master(rec: &MasterRecurrence) -> Result<MasterSolution, String> {
    if !rec.a.is_finite() || rec.a < 1.0 {
        return Err(format!("Master Theorem requires a >= 1, got {}", rec.a));
    }
    if !rec.b.is_finite() || rec.b <= 1.0 {
        return Err(format!("Master Theorem requires b > 1, got {}", rec.b));
    }
    if !rec.d.is_finite() || rec.d < 0.0 {
        return Err(format!("Master Theorem requires d >= 0, got {}", rec.d));
    }

    let c_crit = rec.a.log(rec.b);
    let eps = 1e-9;

    if c_crit > rec.d + eps {
        // Case 1: work dominated by recursion leaves.
        let big_theta = format!("Theta({})", format_n_log(c_crit, 0));
        let explanation = format!(
            "Case 1: log_{}({}) = {:.4} > d = {:.4} => {}",
            fmt_num(rec.b),
            fmt_num(rec.a),
            c_crit,
            rec.d,
            big_theta
        );
        Ok(MasterSolution {
            case: 1,
            big_theta,
            exponent: c_crit,
            log_power: 0,
            explanation,
        })
    } else if (c_crit - rec.d).abs() <= eps {
        // Case 2: balanced work across levels.
        let log_pow = rec.k + 1;
        let big_theta = format!("Theta({})", format_n_log(rec.d, log_pow));
        let explanation = format!(
            "Case 2: log_{}({}) = {:.4} == d = {:.4} (k={}) => {}",
            fmt_num(rec.b),
            fmt_num(rec.a),
            c_crit,
            rec.d,
            rec.k,
            big_theta
        );
        Ok(MasterSolution {
            case: 2,
            big_theta,
            exponent: rec.d,
            log_power: log_pow,
            explanation,
        })
    } else {
        // Case 3: work dominated by root split/combine cost.
        let big_theta = format!("Theta({})", format_n_log(rec.d, rec.k));
        let explanation = format!(
            "Case 3: log_{}({}) = {:.4} < d = {:.4} (k={}) => {}",
            fmt_num(rec.b),
            fmt_num(rec.a),
            c_crit,
            rec.d,
            rec.k,
            big_theta
        );
        Ok(MasterSolution {
            case: 3,
            big_theta,
            exponent: rec.d,
            log_power: rec.k,
            explanation,
        })
    }
}

/// Convenience wrapper for textbook divide-and-conquer recurrences (`k = 0`).
pub fn solve_simple(a: f64, b: f64, d: f64) -> Result<MasterSolution, String> {
    solve_master(&MasterRecurrence { a, b, d, k: 0 })
}

/// Parse a recurrence string such as `"T(n) = 2 * T(n/2) + O(n)"`,
/// `"T(n) = 3 T(n/2) + Theta(n)"`, `"T(n) = 7*T(n/2) + n^2"`, or `"T(n) = T(n/2) + O(1)"`
/// and solve it using the Master Theorem.
pub fn parse_and_solve(input: &str) -> Result<MasterSolution, String> {
    let cleaned = input.replace(' ', "");
    let rhs = cleaned
        .split_once('=')
        .map(|(_, r)| r)
        .unwrap_or(cleaned.as_str());
    let (rec_part, f_part) = rhs
        .split_once('+')
        .ok_or_else(|| format!("expected '+' separating recursive term and f(n) in '{input}'"))?;

    // Parse `a * T(n/b)` or `T(n/b)`
    let (a, t_part) = if let Some(idx) = rec_part.find("T(") {
        let prefix = rec_part[..idx].trim_end_matches('*');
        let a_val = if prefix.is_empty() {
            1.0
        } else {
            prefix
                .parse::<f64>()
                .map_err(|_| format!("invalid branching factor '{prefix}' in '{input}'"))?
        };
        (a_val, &rec_part[idx..])
    } else {
        return Err(format!("missing recursive call T(n/b) in '{input}'"));
    };

    let inner = t_part
        .strip_prefix("T(")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| format!("malformed recursive call '{t_part}'"))?;
    let b = inner
        .strip_prefix("n/")
        .ok_or_else(|| format!("expected n/b inside T(...), got '{inner}'"))?
        .parse::<f64>()
        .map_err(|_| format!("invalid divisor in '{inner}'"))?;

    let (d, k) = parse_f_term(f_part)?;
    solve_master(&MasterRecurrence { a, b, d, k })
}

fn parse_f_term(raw: &str) -> Result<(f64, u32), String> {
    let mut s = raw;
    for prefix in ["Theta(", "theta(", "O(", "o(", "Ω(", "Omega("] {
        if let Some(rest) = s.strip_prefix(prefix).and_then(|r| r.strip_suffix(')')) {
            s = rest;
            break;
        }
    }
    if s == "1" || s == "c" {
        return Ok((0.0, 0));
    }
    // Separate optional `log^k(n)` / `logn` factor.
    let (poly_s, k) = if let Some(idx) = s.find("log") {
        let before = s[..idx].trim_end_matches('*');
        let log_part = &s[idx + 3..];
        let k_val = if let Some(rest) = log_part.strip_prefix('^') {
            let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
            digits.parse::<u32>().unwrap_or(1)
        } else {
            1
        };
        (before, k_val)
    } else {
        (s, 0)
    };

    let d = if poly_s.is_empty() || poly_s == "1" {
        0.0
    } else if poly_s == "n" {
        1.0
    } else if let Some(exp_s) = poly_s.strip_prefix("n^") {
        exp_s
            .parse::<f64>()
            .map_err(|_| format!("invalid exponent '{exp_s}' in '{raw}'"))?
    } else {
        return Err(format!("unrecognized combine term '{raw}'"));
    };

    Ok((d, k))
}

fn format_n_log(exp: f64, log_pow: u32) -> String {
    let n_part = if exp.abs() <= 1e-9 {
        String::new()
    } else if (exp - 1.0).abs() <= 1e-9 {
        "n".to_string()
    } else if (exp - exp.round()).abs() <= 1e-9 {
        format!("n^{}", exp.round() as i64)
    } else {
        format!("n^{exp:.3}")
    };

    let log_part = match log_pow {
        0 => String::new(),
        1 => "log n".to_string(),
        k => format!("log^{k} n"),
    };

    match (n_part.is_empty(), log_part.is_empty()) {
        (true, true) => "1".to_string(),
        (true, false) => log_part,
        (false, true) => n_part,
        (false, false) => format!("{n_part} {log_part}"),
    }
}

fn fmt_num(v: f64) -> String {
    if (v - v.round()).abs() <= 1e-9 {
        format!("{}", v.round() as i64)
    } else {
        format!("{v:.2}")
    }
}
