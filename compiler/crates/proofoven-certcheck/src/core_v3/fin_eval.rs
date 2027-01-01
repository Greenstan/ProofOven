//! Exact finite-group `CoreV3` executor and small-instance advantage curve analyzer.

use super::types::{CoreExpr, CoreProg, CoreStmt, DEFAULT_FIN_EVAL_BUDGET};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Built-in adversary strategies for exact small-instance `CoreV3` execution (Spec 15 §3.5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum FinAdvStrategy {
    /// Submits `(g^0, g^1)` and guesses `c2 == g^1`.
    /// Catches mask-dropped schemes with advantage 0.500; shrinks as `1/(2q)` on honest ElGamal.
    MaskDropDistinguisher,
    /// Submits `(g^0, g^1)` and guesses `c2 == c1 * g^1`.
    /// Catches missing-`sk` / `c2 = m * c1` schemes with advantage 0.500; shrinks on honest ElGamal.
    CiphertextMatchDistinguisher,
    /// Submits `(g^0, g^1)`. If `AdvChoose.arg` leaks a raw scalar `sk` (directly or in a pair),
    /// decrypts `c2 * (c1^sk)^-1 == g^1` (advantage 0.500). Otherwise tests `c2 == pk * g^1`
    /// (catches `r`-dropped encryption; shrinks as `1/(2q)` on honest ElGamal).
    KeyRecoveryDistinguisher,
    /// Fixed deterministic strategy submitting `(g^m0, g^m1)` and guessing `c2 == g^guess_if_c2`.
    DeterministicConstant {
        m0: u64,
        m1: u64,
        guess_if_c2: u64,
    },
}

/// Concrete adversary specification for exact finite-group evaluation over `Fin q`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FinAdversary {
    pub name: String,
    pub coins: u64,
    pub strategy: FinAdvStrategy,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct FinAdvState {
    seen_pk: Option<u64>,
    leaked_scalar: Option<u128>,
    last_coin: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FinVal {
    Nat(u128),
    Bool(bool),
    Group(u64),
    State(FinAdvState),
    Pair(Box<FinVal>, Box<FinVal>),
}

impl FinVal {
    fn as_nat(&self) -> u128 {
        match self {
            FinVal::Nat(n) => *n,
            FinVal::Group(g) => *g as u128,
            FinVal::Bool(b) => u128::from(*b),
            FinVal::State(_) | FinVal::Pair(_, _) => 0,
        }
    }

    fn as_group(&self, q: u64) -> u64 {
        match self {
            FinVal::Group(g) => *g % q,
            FinVal::Nat(n) => (*n % q as u128) as u64,
            FinVal::Bool(b) => u64::from(*b) % q,
            FinVal::State(_) | FinVal::Pair(_, _) => 0,
        }
    }

    fn as_bool(&self) -> bool {
        match self {
            FinVal::Bool(b) => *b,
            FinVal::Nat(n) => *n != 0,
            FinVal::Group(g) => *g != 0,
            FinVal::State(_) | FinVal::Pair(_, _) => false,
        }
    }

    fn as_state(&self) -> FinAdvState {
        match self {
            FinVal::State(s) => s.clone(),
            _ => FinAdvState::default(),
        }
    }

    fn extract_leaked_scalar(&self) -> Option<u128> {
        match self {
            FinVal::Nat(n) => Some(*n),
            FinVal::Pair(a, b) => a
                .extract_leaked_scalar()
                .or_else(|| b.extract_leaked_scalar()),
            _ => None,
        }
    }

    fn extract_group(&self, q: u64) -> Option<u64> {
        match self {
            FinVal::Group(g) => Some(*g % q),
            FinVal::Pair(a, b) => a.extract_group(q).or_else(|| b.extract_group(q)),
            _ => None,
        }
    }
}

fn eval_expr_fin(q: u64, expr: &CoreExpr, env: &BTreeMap<String, FinVal>) -> FinVal {
    let q128 = q as u128;
    match expr {
        CoreExpr::Var(v) => env.get(v).cloned().unwrap_or(FinVal::Nat(0)),
        CoreExpr::BoolLit(b) => FinVal::Bool(*b),
        CoreExpr::NatLit(n) => FinVal::Nat(*n as u128),
        CoreExpr::AdvInit => FinVal::State(FinAdvState::default()),
        CoreExpr::GGen => FinVal::Group(1 % q),
        CoreExpr::GExp(e) => {
            let x = eval_expr_fin(q, e, env).as_nat();
            FinVal::Group((x % q128) as u64)
        }
        CoreExpr::GMul(a, b) => {
            let va = eval_expr_fin(q, a, env).as_group(q) as u128;
            let vb = eval_expr_fin(q, b, env).as_group(q) as u128;
            FinVal::Group(((va + vb) % q128) as u64)
        }
        CoreExpr::GPow(a, b) => {
            let va = eval_expr_fin(q, a, env).as_group(q) as u128;
            let vb = eval_expr_fin(q, b, env).as_nat();
            FinVal::Group(((va.saturating_mul(vb % q128)) % q128) as u64)
        }
        CoreExpr::GInv(a) => {
            let va = eval_expr_fin(q, a, env).as_group(q) % q;
            FinVal::Group((q - va) % q)
        }
        CoreExpr::NatAdd(a, b) => {
            let va = eval_expr_fin(q, a, env).as_nat();
            let vb = eval_expr_fin(q, b, env).as_nat();
            FinVal::Nat(va.saturating_add(vb))
        }
        CoreExpr::NatMul(a, b) => {
            let va = eval_expr_fin(q, a, env).as_nat();
            let vb = eval_expr_fin(q, b, env).as_nat();
            FinVal::Nat(va.saturating_mul(vb))
        }
        CoreExpr::Pair(a, b) => FinVal::Pair(
            Box::new(eval_expr_fin(q, a, env)),
            Box::new(eval_expr_fin(q, b, env)),
        ),
        CoreExpr::Fst(p) => match eval_expr_fin(q, p, env) {
            FinVal::Pair(a, _) => *a,
            _ => FinVal::Nat(0),
        },
        CoreExpr::Snd(p) => match eval_expr_fin(q, p, env) {
            FinVal::Pair(_, b) => *b,
            _ => FinVal::Nat(0),
        },
        CoreExpr::Ite(c, t, f) => {
            if eval_expr_fin(q, c, env).as_bool() {
                eval_expr_fin(q, t, env)
            } else {
                eval_expr_fin(q, f, env)
            }
        }
        CoreExpr::EqBool(a, b) => {
            FinVal::Bool(eval_expr_fin(q, a, env).as_bool() == eval_expr_fin(q, b, env).as_bool())
        }
        CoreExpr::EqGroup(a, b) => FinVal::Bool(
            eval_expr_fin(q, a, env).as_group(q) == eval_expr_fin(q, b, env).as_group(q),
        ),
        CoreExpr::WrongOp { .. } => FinVal::Nat(0),
    }
}

fn run_adv_choose(
    q: u64,
    strategy: &FinAdvStrategy,
    st_in: &FinVal,
    arg: &FinVal,
    coin: u64,
) -> (u64, u64, FinAdvState) {
    let mut st = st_in.as_state();
    st.seen_pk = arg.extract_group(q);
    st.leaked_scalar = arg.extract_leaked_scalar();
    st.last_coin = coin;
    match strategy {
        FinAdvStrategy::MaskDropDistinguisher
        | FinAdvStrategy::CiphertextMatchDistinguisher
        | FinAdvStrategy::KeyRecoveryDistinguisher => (0, 1 % q, st),
        FinAdvStrategy::DeterministicConstant { m0, m1, .. } => (*m0 % q, *m1 % q, st),
    }
}

fn run_adv_guess(
    q: u64,
    strategy: &FinAdvStrategy,
    st_in: &FinVal,
    c1: u64,
    c2: u64,
) -> (bool, FinAdvState) {
    let st = st_in.as_state();
    let one = 1 % q;
    let guess = match strategy {
        FinAdvStrategy::MaskDropDistinguisher => c2 == one,
        FinAdvStrategy::CiphertextMatchDistinguisher => {
            let expected = ((c1 as u128 + one as u128) % q as u128) as u64;
            c2 == expected
        }
        FinAdvStrategy::KeyRecoveryDistinguisher => {
            if let Some(sk) = st.leaked_scalar {
                let q128 = q as u128;
                let mask = ((sk % q128) * (c1 as u128)) % q128;
                let dec = ((c2 as u128 + q128 - mask) % q128) as u64;
                dec == one
            } else if let Some(pk) = st.seen_pk {
                let expected = ((pk as u128 + one as u128) % q as u128) as u64;
                c2 == expected
            } else {
                c2 == one
            }
        }
        FinAdvStrategy::DeterministicConstant { guess_if_c2, .. } => c2 == (*guess_if_c2 % q),
    };
    (guess, st)
}

fn eval_stmts_fin(
    q: u64,
    adv: &FinAdversary,
    stmts: &[CoreStmt],
    env: &mut BTreeMap<String, FinVal>,
    budget: &mut u128,
) -> Result<(u128, u128), String> {
    let Some((first, rest)) = stmts.split_first() else {
        if *budget == 0 {
            return Err("exact finite-group evaluation budget exceeded".to_string());
        }
        *budget -= 1;
        return Ok((0, 1));
    };

    match first {
        CoreStmt::SampleScalar { var } => {
            let mut wins = 0u128;
            let mut total = 0u128;
            let prev = env.get(var).cloned();
            for v in 0..q {
                env.insert(var.clone(), FinVal::Nat(v as u128));
                let (w, t) = eval_stmts_fin(q, adv, rest, env, budget)?;
                wins += w;
                total += t;
            }
            match prev {
                Some(old) => {
                    env.insert(var.clone(), old);
                }
                None => {
                    env.remove(var);
                }
            }
            Ok((wins, total))
        }
        CoreStmt::SampleBool { var } => {
            let mut wins = 0u128;
            let mut total = 0u128;
            let prev = env.get(var).cloned();
            for b in [false, true] {
                env.insert(var.clone(), FinVal::Bool(b));
                let (w, t) = eval_stmts_fin(q, adv, rest, env, budget)?;
                wins += w;
                total += t;
            }
            match prev {
                Some(old) => {
                    env.insert(var.clone(), old);
                }
                None => {
                    env.remove(var);
                }
            }
            Ok((wins, total))
        }
        CoreStmt::LetBind { var, expr } => {
            let val = eval_expr_fin(q, expr, env);
            let prev = env.insert(var.clone(), val);
            let res = eval_stmts_fin(q, adv, rest, env, budget);
            match prev {
                Some(old) => {
                    env.insert(var.clone(), old);
                }
                None => {
                    env.remove(var);
                }
            }
            res
        }
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => {
            let st_val = eval_expr_fin(q, st_in, env);
            let arg_val = eval_expr_fin(q, arg, env);
            let mut wins = 0u128;
            let mut total = 0u128;
            for coin in 0..adv.coins {
                let (vm0, vm1, vst) = run_adv_choose(q, &adv.strategy, &st_val, &arg_val, coin);
                let prev_m0 = env.insert(m0.clone(), FinVal::Group(vm0));
                let prev_m1 = env.insert(m1.clone(), FinVal::Group(vm1));
                let prev_st = env.insert(st_out.clone(), FinVal::State(vst));
                let step_res = eval_stmts_fin(q, adv, rest, env, budget);
                match prev_st {
                    Some(old) => {
                        env.insert(st_out.clone(), old);
                    }
                    None => {
                        env.remove(st_out);
                    }
                }
                match prev_m1 {
                    Some(old) => {
                        env.insert(m1.clone(), old);
                    }
                    None => {
                        env.remove(m1);
                    }
                }
                match prev_m0 {
                    Some(old) => {
                        env.insert(m0.clone(), old);
                    }
                    None => {
                        env.remove(m0);
                    }
                }
                let (w, t) = step_res?;
                wins += w;
                total += t;
            }
            Ok((wins, total))
        }
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => {
            let st_val = eval_expr_fin(q, st_in, env);
            let vc1 = eval_expr_fin(q, c1, env).as_group(q);
            let vc2 = eval_expr_fin(q, c2, env).as_group(q);
            let mut wins = 0u128;
            let mut total = 0u128;
            for _coin in 0..adv.coins {
                let (guess_b, vst) = run_adv_guess(q, &adv.strategy, &st_val, vc1, vc2);
                let prev_out = env.insert(out.clone(), FinVal::Bool(guess_b));
                let prev_st = env.insert(st_out.clone(), FinVal::State(vst));
                let step_res = eval_stmts_fin(q, adv, rest, env, budget);
                match prev_st {
                    Some(old) => {
                        env.insert(st_out.clone(), old);
                    }
                    None => {
                        env.remove(st_out);
                    }
                }
                match prev_out {
                    Some(old) => {
                        env.insert(out.clone(), old);
                    }
                    None => {
                        env.remove(out);
                    }
                }
                let (w, t) = step_res?;
                wins += w;
                total += t;
            }
            Ok((wins, total))
        }
        CoreStmt::ReturnBool { expr } => {
            if *budget == 0 {
                return Err("exact finite-group evaluation budget exceeded".to_string());
            }
            *budget -= 1;
            let won = eval_expr_fin(q, expr, env).as_bool();
            Ok((u128::from(won), 1))
        }
    }
}

/// Exact finite-group evaluator over `Fin q` additive group (matching `CoreV3.lean`'s `finGroup q`),
/// returning `Ok((wins, total_outcomes))` or `Err` if `q == 0`, `adv.coins == 0`, or `max_evals` is exceeded.
pub fn eval_prog_fin_rust_with_budget(
    q: u64,
    adv: &FinAdversary,
    prog: &CoreProg,
    max_evals: u128,
) -> Result<(u128, u128), String> {
    if q == 0 {
        return Err("group order q must be >= 1".to_string());
    }
    if adv.coins == 0 {
        return Err("adversary coins must be >= 1".to_string());
    }
    let mut env = BTreeMap::new();
    let mut budget = max_evals;
    eval_stmts_fin(q, adv, prog, &mut env, &mut budget)
}

/// Exact finite-group evaluator over `Fin q` additive group using `DEFAULT_FIN_EVAL_BUDGET`
/// (`2_000_000`). Returns `(wins, total_outcomes)`, or `(0, 0)` if invalid/over-budget.
pub fn eval_prog_fin_rust(q: u64, adv: &FinAdversary, prog: &CoreProg) -> (u128, u128) {
    eval_prog_fin_rust_with_budget(q, adv, prog, DEFAULT_FIN_EVAL_BUDGET).unwrap_or((0, 0))
}

/// Single exact small-instance evaluation point on an advantage curve.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdvantagePoint {
    pub q: u64,
    pub wins: u128,
    pub total: u128,
    pub advantage: f64,
}

/// Advantage curve report across increasing group orders `qs` for the strongest built-in adversary.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdvantageCurveReport {
    pub adversary: String,
    pub points: Vec<AdvantagePoint>,
    pub non_shrinking_attack: bool,
}

/// Run the built-in strategy adversaries on `prog` across `qs` (e.g. `&[5, 11, 23]`),
/// pick the strongest adversary at the largest `q`, and set `non_shrinking_attack = true`
/// iff its advantage remains `>= 0.25` at the largest `q`.
pub fn compute_advantage_curve(prog: &CoreProg, qs: &[u64]) -> AdvantageCurveReport {
    let adversaries = [
        FinAdversary {
            name: "mask_drop_distinguisher".to_string(),
            coins: 1,
            strategy: FinAdvStrategy::MaskDropDistinguisher,
        },
        FinAdversary {
            name: "ciphertext_match_distinguisher".to_string(),
            coins: 1,
            strategy: FinAdvStrategy::CiphertextMatchDistinguisher,
        },
        FinAdversary {
            name: "key_recovery_distinguisher".to_string(),
            coins: 1,
            strategy: FinAdvStrategy::KeyRecoveryDistinguisher,
        },
    ];

    let max_q = qs.iter().copied().max().unwrap_or(0);
    let mut best: Option<(f64, f64, AdvantageCurveReport)> = None;

    for adv in &adversaries {
        let mut points = Vec::with_capacity(qs.len());
        let mut adv_at_max_q = 0.0f64;
        let mut sum_adv = 0.0f64;

        for &q in qs {
            let (wins, total) = eval_prog_fin_rust(q, adv, prog);
            let advantage = if total == 0 {
                0.0
            } else {
                ((wins as f64) / (total as f64) - 0.5).abs()
            };
            if q == max_q {
                adv_at_max_q = advantage;
            }
            sum_adv += advantage;
            points.push(AdvantagePoint {
                q,
                wins,
                total,
                advantage,
            });
        }

        let report = AdvantageCurveReport {
            adversary: adv.name.clone(),
            points,
            non_shrinking_attack: !qs.is_empty() && adv_at_max_q >= 0.25,
        };

        let is_better = match &best {
            None => true,
            Some((best_max, best_sum, _)) => {
                adv_at_max_q > *best_max + 1e-12
                    || ((adv_at_max_q - *best_max).abs() <= 1e-12 && sum_adv > *best_sum + 1e-12)
            }
        };
        if is_better {
            best = Some((adv_at_max_q, sum_adv, report));
        }
    }

    best.map(|(_, _, r)| r).unwrap_or(AdvantageCurveReport {
        adversary: "none".to_string(),
        points: Vec::new(),
        non_shrinking_attack: false,
    })
}
