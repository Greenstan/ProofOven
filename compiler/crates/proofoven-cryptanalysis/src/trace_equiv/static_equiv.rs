use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::symbolic_msr::Term;

use super::biframe_closure::compute_biframe_closure;
use super::biterm::is_unreduced_destructor;
use super::recipe::{Recipe, RecipeTest, StaticDiffWitness};

/// Verdict from checking static equivalence of two Dolev–Yao frames.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StaticEquivResult {
    Equivalent { derived_terms: usize },
    Distinguished(StaticDiffWitness),
    Inconclusive { reason: String, derived_terms: usize },
}

/// Derived deductive entry in a bi-frame closure.
#[derive(Debug, Clone)]
pub(super) struct BiEntry {
    pub(super) recipe: Recipe,
    pub(super) left: Term,
    pub(super) right: Term,
}

/// Check static equivalence of two frames `(left_frame, right_frame)` under Dolev–Yao
/// equational theories (DH commutativity, XOR cancellation, symmetric/asymmetric encryption,
/// signing, hashing, KDFs, and optional bilinear pairings).
pub fn check_static_equivalence(
    left_frame: &[Term],
    right_frame: &[Term],
    public_names: &[String],
    enable_pairings: bool,
    max_terms: usize,
    max_term_size: usize,
) -> StaticEquivResult {
    if left_frame.len() != right_frame.len() {
        let idx = left_frame.len().min(right_frame.len());
        let test = RecipeTest::DestructorSuccess(Recipe::Handle(idx));
        if let Some(w) = test.verify_on_frames(left_frame, right_frame, max_term_size) {
            return StaticEquivResult::Distinguished(w);
        }
    }

    let left_norm: Vec<Term> = left_frame.iter().map(Term::normalize).collect();
    let right_norm: Vec<Term> = right_frame.iter().map(Term::normalize).collect();

    let (entries, early_witness, mut truncation_reason) = compute_biframe_closure(
        &left_norm,
        &right_norm,
        public_names,
        enable_pairings,
        max_terms.max(32),
        max_term_size.max(32),
    );
    if let Some(w) = early_witness {
        return StaticEquivResult::Distinguished(w);
    }

    // 1. Check all pairwise equalities across derived entries.
    if let Some(w) = find_equality_mismatch(&entries, &left_norm, &right_norm, max_term_size) {
        return StaticEquivResult::Distinguished(w);
    }

    // 2. Targeted constructor synthesis against every entry (left and right sides):
    //    If the attacker can synthesize an opaque term `l_i` (e.g., `H(v)`, `senc(m, k)`,
    //    `exp(g^a, b)`, `pair(x, y)`, `a ^ b`) from known entries via recipe `r_syn`,
    //    test `Equality(r_i, r_syn)`.
    for entry in &entries {
        if let Some(r_syn) = synthesize_for_term(&entry.left, true, &entries, 0) {
            if r_syn != entry.recipe {
                let test = RecipeTest::Equality(entry.recipe.clone(), r_syn);
                if let Some(w) = test.verify_on_frames(&left_norm, &right_norm, max_term_size) {
                    return StaticEquivResult::Distinguished(w);
                }
            }
        }
        if let Some(r_syn) = synthesize_for_term(&entry.right, false, &entries, 0) {
            if r_syn != entry.recipe {
                let test = RecipeTest::Equality(entry.recipe.clone(), r_syn);
                if let Some(w) = test.verify_on_frames(&left_norm, &right_norm, max_term_size) {
                    return StaticEquivResult::Distinguished(w);
                }
            }
        }
    }

    // 3. Bilinear pairing distinguishing tests (when enabled or pairing terms appear in frame):
    let has_pairing_or_dh = enable_pairings
        || left_norm.iter().chain(right_norm.iter()).any(|t| {
            term_contains_fn(t, "pair_e") || (enable_pairings && term_contains_dh(t))
        });
    if has_pairing_or_dh {
        let all_dh_indices: Vec<usize> = entries
            .iter()
            .enumerate()
            .filter(|(_, e)| {
                matches!(e.left, Term::DhExp(_, _) | Term::Pub(_))
                    || matches!(e.right, Term::DhExp(_, _) | Term::Pub(_))
            })
            .map(|(i, _)| i)
            .collect();
        if all_dh_indices.len() > 16 {
            truncation_reason.get_or_insert_with(|| {
                format!(
                    "pairing closure truncated to 16 of {} DH/public candidates",
                    all_dh_indices.len()
                )
            });
        }
        let dh_indices: Vec<usize> = all_dh_indices.into_iter().take(16).collect();
        let mut paired: Vec<BiEntry> = Vec::new();
        'pair_outer: for &i in &dh_indices {
            for &j in &dh_indices {
                if paired.len() >= 128 {
                    truncation_reason.get_or_insert_with(|| {
                        "pairing closure hit 128-term cap".to_string()
                    });
                    break 'pair_outer;
                }
                let r = Recipe::pair_e(entries[i].recipe.clone(), entries[j].recipe.clone());
                let lt = Term::pair_e(entries[i].left.clone(), entries[j].left.clone()).normalize();
                let rt =
                    Term::pair_e(entries[i].right.clone(), entries[j].right.clone()).normalize();
                if lt.size() <= max_term_size && rt.size() <= max_term_size {
                    paired.push(BiEntry {
                        recipe: r,
                        left: lt,
                        right: rt,
                    });
                } else {
                    truncation_reason.get_or_insert_with(|| {
                        format!("pairing term exceeded max_term_size ({max_term_size})")
                    });
                }
            }
        }
        let mut all = entries.clone();
        all.extend(paired);
        if let Some(w) = find_equality_mismatch(&all, &left_norm, &right_norm, max_term_size) {
            return StaticEquivResult::Distinguished(w);
        }
    }

    if let Some(reason) = truncation_reason {
        return StaticEquivResult::Inconclusive {
            reason,
            derived_terms: entries.len(),
        };
    }

    StaticEquivResult::Equivalent {
        derived_terms: entries.len(),
    }
}

pub(super) fn find_equality_mismatch(
    entries: &[BiEntry],
    left_frame: &[Term],
    right_frame: &[Term],
    max_term_size: usize,
) -> Option<StaticDiffWitness> {
    for i in 0..entries.len() {
        for j in (i + 1)..entries.len() {
            let eq_l = entries[i].left == entries[j].left;
            let eq_r = entries[i].right == entries[j].right;
            if eq_l != eq_r {
                let test =
                    RecipeTest::Equality(entries[i].recipe.clone(), entries[j].recipe.clone());
                if let Some(w) = test.verify_on_frames(left_frame, right_frame, max_term_size) {
                    return Some(w);
                }
            }
        }
    }
    None
}

pub(super) fn push_closure_entry(
    entries: &mut Vec<BiEntry>,
    seen: &mut BTreeSet<(Term, Term)>,
    truncation_reason: &mut Option<String>,
    max_terms: usize,
    max_term_size: usize,
    recipe: Recipe,
    left: Term,
    right: Term,
) -> bool {
    let key = (left, right);
    if seen.contains(&key) {
        return false;
    }
    if entries.len() >= max_terms {
        truncation_reason.get_or_insert_with(|| {
            format!("static equivalence closure hit max_terms cap ({max_terms})")
        });
        return false;
    }
    if key.0.size() > max_term_size || key.1.size() > max_term_size {
        truncation_reason.get_or_insert_with(|| {
            format!("static equivalence closure term exceeded max_term_size ({max_term_size})")
        });
        return false;
    }
    seen.insert(key.clone());
    entries.push(BiEntry {
        recipe,
        left: key.0,
        right: key.1,
    });
    true
}

fn xor_summands(t: &Term, out: &mut Vec<Term>) {
    match t {
        Term::Xor(a, b) => {
            xor_summands(a, out);
            xor_summands(b, out);
        }
        x if x.is_zero() => {}
        x => out.push(x.clone()),
    }
}

pub(super) fn xor_shares_summand(a: &Term, b: &Term) -> bool {
    if !matches!(a, Term::Xor(_, _)) && !matches!(b, Term::Xor(_, _)) {
        return false;
    }
    let mut sa = Vec::new();
    let mut sb = Vec::new();
    xor_summands(a, &mut sa);
    xor_summands(b, &mut sb);
    sa.iter().any(|x| sb.contains(x))
}

pub(super) fn term_contains_xor(t: &Term) -> bool {
    match t {
        Term::Xor(_, _) => true,
        Term::Hash(a) => term_contains_xor(a),
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b) => term_contains_xor(a) || term_contains_xor(b),
        Term::Kdf(args) | Term::App(_, args) => args.iter().any(term_contains_xor),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

pub(super) fn term_contains_dh(t: &Term) -> bool {
    match t {
        Term::DhExp(_, _) => true,
        Term::Hash(a) => term_contains_dh(a),
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b)
        | Term::Xor(a, b) => term_contains_dh(a) || term_contains_dh(b),
        Term::Kdf(args) | Term::App(_, args) => args.iter().any(term_contains_dh),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

fn term_contains_fn(t: &Term, fn_name: &str) -> bool {
    match t {
        Term::App(n, args) => n == fn_name || args.iter().any(|a| term_contains_fn(a, fn_name)),
        Term::Hash(a) => term_contains_fn(a, fn_name),
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => term_contains_fn(a, fn_name) || term_contains_fn(b, fn_name),
        Term::Kdf(args) => args.iter().any(|a| term_contains_fn(a, fn_name)),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

/// Try to synthesize a constructor recipe for `target` (on `is_left` side) from `entries`,
/// preferring genuine decomposition/reconstruction over directly returning an existing handle
/// at depth 0 so we detect equalities like `ax_0 == H(v_Alice)`!
pub(super) fn synthesize_for_term(
    target: &Term,
    is_left: bool,
    entries: &[BiEntry],
    depth: usize,
) -> Option<Recipe> {
    if depth > 5 {
        return None;
    }
    if depth > 0 {
        for e in entries {
            let side = if is_left { &e.left } else { &e.right };
            if side == target {
                return Some(e.recipe.clone());
            }
        }
    }
    match target {
        Term::Pub(s) => {
            // Only synthesize public constants that are actually in the attacker's public set.
            entries.iter().find_map(|e| {
                let side = if is_left { &e.left } else { &e.right };
                if side == &Term::Pub(s.clone()) {
                    Some(e.recipe.clone())
                } else {
                    None
                }
            })
        }
        Term::Fresh(_, _) | Term::Var(_) => None,
        Term::Hash(m) => {
            let rm = synthesize_for_term(m, is_left, entries, depth + 1)?;
            Some(Recipe::hash(rm))
        }
        Term::Pair(a, b) => {
            let ra = synthesize_for_term(a, is_left, entries, depth + 1)?;
            let rb = synthesize_for_term(b, is_left, entries, depth + 1)?;
            Some(Recipe::pair(ra, rb))
        }
        Term::SEnc(m, k) => {
            let rm = synthesize_for_term(m, is_left, entries, depth + 1)?;
            let rk = synthesize_for_term(k, is_left, entries, depth + 1)?;
            Some(Recipe::senc(rm, rk))
        }
        Term::AEnc(m, pk) => {
            let rm = synthesize_for_term(m, is_left, entries, depth + 1)?;
            let rpk = synthesize_for_term(pk, is_left, entries, depth + 1)?;
            Some(Recipe::aenc(rm, rpk))
        }
        Term::Sign(m, sk) => {
            let rm = synthesize_for_term(m, is_left, entries, depth + 1)?;
            let rsk = synthesize_for_term(sk, is_left, entries, depth + 1)?;
            Some(Recipe::sign(rm, rsk))
        }
        Term::Kdf(args) => {
            let mut rargs = Vec::with_capacity(args.len());
            for a in args {
                rargs.push(synthesize_for_term(a, is_left, entries, depth + 1)?);
            }
            Some(Recipe::kdf(rargs))
        }
        Term::DhExp(b, e) => {
            if let (Some(rb), Some(re)) = (
                synthesize_for_term(b, is_left, entries, depth + 1),
                synthesize_for_term(e, is_left, entries, depth + 1),
            ) {
                return Some(Recipe::dh_exp(rb, re));
            }
            // Commutative DH split: `exp(exp(g, a), b)` when `exp(g, b)` and `a` are known!
            if let Term::DhExp(inner_b, inner_e) = b.as_ref() {
                let alt_base = Term::dh_exp((**inner_b).clone(), (**e).clone()).normalize();
                if let (Some(rb), Some(re)) = (
                    synthesize_for_term(&alt_base, is_left, entries, depth + 1),
                    synthesize_for_term(inner_e, is_left, entries, depth + 1),
                ) {
                    return Some(Recipe::dh_exp(rb, re));
                }
            }
            None
        }
        Term::Xor(a, b) => {
            let ra = synthesize_for_term(a, is_left, entries, depth + 1)?;
            let rb = synthesize_for_term(b, is_left, entries, depth + 1)?;
            Some(Recipe::xor(ra, rb))
        }
        Term::App(name, args) => {
            if name == "pk" && args.len() == 1 {
                let rsk = synthesize_for_term(&args[0], is_left, entries, depth + 1)?;
                return Some(Recipe::pk(rsk));
            }
            if name == "pair_e" && args.len() == 2 {
                let ra = synthesize_for_term(&args[0], is_left, entries, depth + 1)?;
                let rb = synthesize_for_term(&args[1], is_left, entries, depth + 1)?;
                return Some(Recipe::pair_e(ra, rb));
            }
            if is_unreduced_destructor(target) {
                return None;
            }
            let mut rargs = Vec::with_capacity(args.len());
            for a in args {
                rargs.push(synthesize_for_term(a, is_left, entries, depth + 1)?);
            }
            Some(Recipe::app(name.clone(), rargs))
        }
    }
}
