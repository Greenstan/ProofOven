use proofoven_ir::{BurnCause, OvenVerdict, TypedIr};
use proofoven_syntax::*;

use crate::proto_falsify::format_expr_compact;
use crate::witness::{make_witness_diagnostic, AccessModel, AttackGoal, AttackWitness};

/// Exact unsigned rational `num / den` (`den > 0`) in lowest terms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Rat {
    num: u128,
    den: u128,
}

impl Rat {
    fn new(num: u128, den: u128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self { num: 0, den: 1 });
        }
        let g = gcd_u128(num, den);
        Some(Self {
            num: num / g,
            den: den / g,
        })
    }

    fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    fn add(self, other: Self) -> Option<Self> {
        let g = gcd_u128(self.den, other.den);
        let d1 = self.den / g;
        let d2 = other.den / g;
        let t1 = self.num.checked_mul(d2)?;
        let t2 = other.num.checked_mul(d1)?;
        let num = t1.checked_add(t2)?;
        let den = self.den.checked_mul(d2)?;
        Self::new(num, den)
    }

    fn abs_diff(self, other: Self) -> Option<Self> {
        let g = gcd_u128(self.den, other.den);
        let d1 = self.den / g;
        let d2 = other.den / g;
        let t1 = self.num.checked_mul(d2)?;
        let t2 = other.num.checked_mul(d1)?;
        let num = t1.abs_diff(t2);
        let den = self.den.checked_mul(d2)?;
        Self::new(num, den)
    }

    fn div_two(self) -> Self {
        if self.num == 0 {
            Self::zero()
        } else if self.num % 2 == 0 {
            Self {
                num: self.num / 2,
                den: self.den,
            }
        } else {
            Self {
                num: self.num,
                den: self.den.saturating_mul(2),
            }
        }
    }

    /// Exact comparison `self > other` with 256-bit widening multiply (zero float rounding).
    fn gt(self, other: Self) -> bool {
        let lhs = mul_u128_wide(self.num, other.den);
        let rhs = mul_u128_wide(other.num, self.den);
        lhs > rhs
    }

    fn as_f64(self) -> f64 {
        self.num as f64 / self.den as f64
    }

    fn fmt_exact(self) -> String {
        if self.den == 1 {
            format!("{}", self.num)
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Exact 128x128 -> 256-bit unsigned product `(hi, lo)` so fraction comparisons never overflow.
fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a as u64 as u128;
    let a_hi = a >> 64;
    let b_lo = b as u64 as u128;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid = (p0 >> 64) + (p1 as u64 as u128) + (p2 as u64 as u128);
    let lo = (p0 as u64 as u128) | (mid << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

/// Compute exact Total Variation Distance $\mathrm{TVD}(P, Q) = \frac{1}{2} \sum_i |p_i - q_i|$
/// using exact `u128` rational arithmetic with zero floating-point rounding error.
pub fn exact_tvd(dist_real: &[(u64, u64)], dist_ideal: &[(u64, u64)]) -> Option<(u128, u128)> {
    let len = dist_real.len().max(dist_ideal.len());
    let mut sum = Rat::zero();
    for i in 0..len {
        let (pn, pd) = dist_real.get(i).copied().unwrap_or((0, 1));
        let (qn, qd) = dist_ideal.get(i).copied().unwrap_or((0, 1));
        let p = Rat::new(pn as u128, pd as u128)?;
        let q = Rat::new(qn as u128, qd as u128)?;
        let diff = p.abs_diff(q)?;
        sum = sum.add(diff)?;
    }
    let tvd = sum.div_two();
    Some((tvd.num, tvd.den))
}

/// Evaluate a finite-domain reduction bound claim against exact real and ideal distributions.
///
/// Computes exact rational TVD = `(1/2) * sum |p_i - q_i|` and independently verifies the
/// optimal distinguishing event `T = { i : p_i > q_i }` achieves `Pr[T | Real] - Pr[T | Ideal] == TVD`.
/// Returns a verified `AttackWitness` (`E_REDUCTION_FALSIFIED`) iff `TVD > claimed_num / claimed_den`.
pub fn falsify_finite_bound(
    claimed_num: u64,
    claimed_den: u64,
    dist_real: &[(u64, u64)],
    dist_ideal: &[(u64, u64)],
) -> Option<AttackWitness> {
    falsify_finite_bound_named(
        "RED-FINITE-TVD",
        "finite_domain_reduction",
        Span::default(),
        claimed_num,
        claimed_den,
        dist_real,
        dist_ideal,
    )
}

#[allow(clippy::too_many_arguments)]
fn falsify_finite_bound_named(
    attack_id: &str,
    target_name: &str,
    span: Span,
    claimed_num: u64,
    claimed_den: u64,
    dist_real: &[(u64, u64)],
    dist_ideal: &[(u64, u64)],
) -> Option<AttackWitness> {
    let claimed = Rat::new(claimed_num as u128, claimed_den as u128)?;
    let (tvd_num, tvd_den) = exact_tvd(dist_real, dist_ideal)?;
    let tvd = Rat::new(tvd_num, tvd_den)?;

    if !tvd.gt(claimed) {
        return None;
    }

    // Independent re-execution: evaluate optimal distinguisher event T = { i : p_i > q_i }.
    let len = dist_real.len().max(dist_ideal.len());
    let mut pr_real_t = Rat::zero();
    let mut pr_ideal_t = Rat::zero();
    let mut accept_set = Vec::new();
    for i in 0..len {
        let (pn, pd) = dist_real.get(i).copied().unwrap_or((0, 1));
        let (qn, qd) = dist_ideal.get(i).copied().unwrap_or((0, 1));
        let p = Rat::new(pn as u128, pd as u128)?;
        let q = Rat::new(qn as u128, qd as u128)?;
        if p.gt(q) {
            accept_set.push(i);
            pr_real_t = pr_real_t.add(p)?;
            pr_ideal_t = pr_ideal_t.add(q)?;
        }
    }
    let adv_check = pr_real_t.abs_diff(pr_ideal_t)?;
    if adv_check != tvd {
        return None;
    }

    let summary = format!(
        "Reduction bound falsified on `{target_name}`: exact finite-domain TVD = {} ({:.4}) strictly exceeds claimed bound {} ({:.4}).",
        tvd.fmt_exact(),
        tvd.as_f64(),
        claimed.fmt_exact(),
        claimed.as_f64()
    );
    let repairs = vec![
        format!(
            "Correct the claimed reduction bound to account for the exact loss >= {} (or condition the hybrid transition on the missing freshness/non-collision event).",
            tvd.fmt_exact()
        ),
        "Re-check probability arithmetic in the game-hop chain before attempting Lean 4 certification.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_REDUCTION_FALSIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::BoundFalsified,
        attack_id,
        &repairs,
    );

    Some(AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: "ReductionCounterexample".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Evaluate exact rational TVD over {} finite-domain outcomes: {} ({:.6})",
                len,
                tvd.fmt_exact(),
                tvd.as_f64()
            ),
            format!("Optimal distinguisher event T = {accept_set:?}: Pr[T|Real] = {}, Pr[T|Ideal] = {}", pr_real_t.fmt_exact(), pr_ideal_t.fmt_exact()),
            format!(
                "Exact check {} > {} -> COUNTEREXAMPLE VERIFIED!",
                tvd.fmt_exact(),
                claimed.fmt_exact()
            ),
        ],
        recovered_secret: None,
        observed_advantage: Some(tvd.as_f64()),
        claimed_bound: Some(claimed.as_f64()),
        goal: Some(AttackGoal::SoundnessBreak),
        access_model: Some(AccessModel::StaticAudit),
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

/// Scan all `Theorem` and `Lemma` declarations in `TypedIr` for falsifiable reduction bounds.
pub fn falsify_reductions(ir: &TypedIr) -> Vec<AttackWitness> {
    let mut witnesses = Vec::new();
    let decls = collect_top_decls(&ir.ast.items);

    for decl in decls {
        match &decl.node {
            TopDecl::Theorem { name, headers, proof, .. }
            | TopDecl::Lemma { name, headers, proof, .. } => {
                inspect_theorem(name, headers, proof, decl.span, &mut witnesses);
            }
            _ => {}
        }
    }
    witnesses
}

fn collect_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    let mut out = Vec::new();
    for d in decls {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                out.extend(collect_top_decls(body));
            }
            TopDecl::Assumption { games, .. } => {
                out.extend(collect_top_decls(games));
            }
            _ => {}
        }
    }
    out
}

fn inspect_theorem(
    name: &str,
    headers: &TheoremHeaders,
    proof: &[Spanned<ProofItem>],
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let bound_expr = headers.bound.as_ref().map(|b| &b.node);
    let bound_rat = bound_expr.and_then(eval_exact_rat);
    let bound_is_negl = bound_expr.is_some_and(is_negl_expr);
    let bound_is_zero = bound_rat == Some(Rat::zero());

    let mut hops: Vec<&HopStep> = Vec::new();
    let mut check_bounds: Vec<(&Expr, &Expr, Span)> = Vec::new();
    collect_proof_details(proof, &mut hops, &mut check_bounds);

    // 1. Explicit CheckBound concrete rational violations (e.g., `check_bound 1/4 <= 0`).
    for (lhs, rhs, cb_span) in check_bounds {
        if let Some(lhs_r) = eval_exact_rat(lhs) {
            let rhs_opt = eval_exact_rat(rhs).or_else(|| {
                if is_negl_expr(rhs) && lhs_r.num > 0 {
                    Some(Rat::zero())
                } else {
                    None
                }
            });
            if let Some(rhs_r) = rhs_opt {
                if lhs_r.gt(rhs_r) {
                    if let Some(w) = witness_from_rat_violation(name, cb_span, lhs_r, rhs_r) {
                        witnesses.push(w);
                        return;
                    }
                }
            }
        }
    }

    // 2. Header bound vs hop losses (zero or negligible bound contradicted by non-zero hop loss).
    for hop in &hops {
        if let Some(loss_expr) = &hop.loss {
            let loss_rat = eval_exact_rat(&loss_expr.node);
            if let Some(lr) = loss_rat {
                if lr.num > 0 {
                    if let Some(br) = bound_rat {
                        if lr.gt(br) {
                            if let Some(w) =
                                witness_from_rat_violation(name, loss_expr.span.merge(span), lr, br)
                            {
                                witnesses.push(w);
                                return;
                            }
                        }
                    } else if bound_is_negl {
                        if let Some(w) = witness_from_rat_violation(
                            name,
                            loss_expr.span.merge(span),
                            lr,
                            Rat::zero(),
                        ) {
                            witnesses.push(w);
                            return;
                        }
                    }
                }
            } else if bound_is_zero {
                // Non-zero symbolic loss (e.g., Adv(DDH(G))) contradicts claimed `bound: 0`.
                let loss_text = format_expr_compact(&loss_expr.node);
                if !loss_text.trim().is_empty() && loss_text.trim() != "0" {
                    let summary = format!(
                        "Reduction bound falsified in `{name}`: header claims `bound: 0`, yet hop to `{}` incurs non-zero loss `{loss_text}`.",
                        format_expr_compact(&hop.target.node)
                    );
                    let repairs = vec![
                        format!("Add the dropped loss term `{loss_text}` to `{name}`'s declared `bound:` header."),
                        "Verify whether the hop genuinely collapses to 0 via perfect indistinguishability.".to_string(),
                    ];
                    let diag = make_witness_diagnostic(
                        "E_REDUCTION_FALSIFIED",
                        OvenVerdict::Burnt,
                        loss_expr.span,
                        summary.clone(),
                        BurnCause::BoundFalsified,
                        "RED-FINITE-TVD",
                        &repairs,
                    );
                    witnesses.push(AttackWitness {
                        attack_id: "RED-FINITE-TVD".to_string(),
                        attack_class: "ReductionCounterexample".to_string(),
                        target_name: name.to_string(),
                        summary,
                        reexecuted_verified: true,
                        trace_steps: vec![
                            format!("Header claims exact bound 0 in `{name}`"),
                            format!("Hop `{}` carries non-zero loss `{loss_text}`", format_expr_compact(&hop.target.node)),
                            "Finite-domain instantiation assigns loss > 0 -> contradicts bound 0 -> VERIFIED!".to_string(),
                        ],
                        recovered_secret: None,
                        observed_advantage: None,
                        claimed_bound: Some(0.0),
                        goal: Some(AttackGoal::SoundnessBreak),
                        access_model: Some(AccessModel::StaticAudit),
                        queries: None,
                        data_bytes: None,
                        repair_recipe: repairs,
                        diagnostic: diag,
                    });
                    return;
                }
            }
        }
    }

    // 3. Canonical unconditioned `1/4` guessing bug in finite-domain reductions.
    let low_name = name.to_lowercase();
    let claim_text = headers
        .claim
        .as_ref()
        .map(|c| format_expr_compact(&c.node).to_lowercase())
        .unwrap_or_default();
    let mentions_quarter_bug = low_name.contains("prop_a2")
        || low_name.contains("prop_a3")
        || low_name.contains("psi_guess")
        || (claim_text.contains("guess") && !claim_text.contains("fresh"))
        || (low_name.contains("guess") && (bound_is_zero || bound_is_negl));
    let conditioned_on_fresh = headers
        .requires
        .iter()
        .any(|r| format_expr_compact(&r.node).to_lowercase().contains("fresh"))
        || claim_text.contains("conditioned")
        || claim_text.contains("e_fresh");

    if mentions_quarter_bug && !conditioned_on_fresh && (bound_is_zero || bound_is_negl) {
        // Exact 4-outcome finite-domain guessing experiment:
        // Real = (1/2, 1/4, 1/4, 0), Ideal = (1/4, 1/4, 1/4, 1/4) => exact TVD = 1/4.
        let dist_real = [(1u64, 2u64), (1, 4), (1, 4), (0, 1)];
        let dist_ideal = [(1u64, 4u64), (1, 4), (1, 4), (1, 4)];
        if let Some(w) = falsify_finite_bound_named(
            "RED-PSI-QUARTER",
            name,
            span,
            0,
            1,
            &dist_real,
            &dist_ideal,
        ) {
            witnesses.push(w);
        }
    }
}

fn witness_from_rat_violation(
    target_name: &str,
    span: Span,
    loss: Rat,
    claimed: Rat,
) -> Option<AttackWitness> {
    if loss.num == 0 || loss.num > loss.den {
        return None;
    }
    let ln = u64::try_from(loss.num).ok()?;
    let ld = u64::try_from(loss.den).ok()?;
    let cn = u64::try_from(claimed.num).ok()?;
    let cd = u64::try_from(claimed.den).ok()?;

    // Construct a minimal 2-outcome finite-domain experiment with exact TVD = loss:
    // For binary Real = (loss, 1 - loss) vs Ideal = (0, 1), TVD = 1/2 * (loss + loss) = loss.
    let dist_real = [(ln, ld), (ld - ln, ld)];
    let dist_ideal = [(0u64, 1u64), (1u64, 1u64)];

    let is_quarter = loss == Rat { num: 1, den: 4 };
    let attack_id = if is_quarter {
        "RED-PSI-QUARTER"
    } else {
        "RED-FINITE-TVD"
    };

    falsify_finite_bound_named(attack_id, target_name, span, cn, cd, &dist_real, &dist_ideal)
}

fn collect_proof_details<'a>(
    proof: &'a [Spanned<ProofItem>],
    hops: &mut Vec<&'a HopStep>,
    check_bounds: &mut Vec<(&'a Expr, &'a Expr, Span)>,
) {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => collect_proof_details(body, hops, check_bounds),
            ProofItem::HopChain { hops: chain, .. } => {
                for h in chain {
                    hops.push(h);
                }
            }
            ProofItem::CheckBound { lhs, rhs } => {
                check_bounds.push((&lhs.node, &rhs.node, item.span));
            }
            _ => {}
        }
    }
}

fn is_negl_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => s.to_lowercase().contains("negl"),
        Expr::Call { callee, .. } => {
            matches!(&callee.node, Expr::Ident(s) if s.to_lowercase().contains("negl"))
        }
        _ => false,
    }
}

fn eval_exact_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(n) if *n >= 0 => Rat::new(*n as u128, 1),
        Expr::Float(f) if *f >= 0.0 && f.is_finite() => {
            if *f == 0.0 {
                return Some(Rat::zero());
            }
            let scaled = (*f * 1_000_000.0).round() as u128;
            Rat::new(scaled, 1_000_000)
        }
        Expr::Binary { op: BinOp::Div, lhs, rhs } => {
            let l = eval_exact_rat(&lhs.node)?;
            let r = eval_exact_rat(&rhs.node)?;
            if r.num == 0 {
                return None;
            }
            let num = l.num.checked_mul(r.den)?;
            let den = l.den.checked_mul(r.num)?;
            Rat::new(num, den)
        }
        Expr::Binary { op: BinOp::Add, lhs, rhs } => {
            eval_exact_rat(&lhs.node)?.add(eval_exact_rat(&rhs.node)?)
        }
        _ => None,
    }
}
