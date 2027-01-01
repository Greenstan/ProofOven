use std::collections::BTreeSet;

use crate::symbolic_msr::Term;

use super::recipe::{Recipe, RecipeTest, StaticDiffWitness};
use super::static_equiv::{
    find_equality_mismatch, push_closure_entry, synthesize_for_term, term_contains_dh,
    term_contains_xor, xor_shares_summand, BiEntry,
};

pub(super) fn compute_biframe_closure(
    left_frame: &[Term],
    right_frame: &[Term],
    public_names: &[String],
    enable_pairings: bool,
    max_terms: usize,
    max_term_size: usize,
) -> (Vec<BiEntry>, Option<StaticDiffWitness>, Option<String>) {
    let mut entries: Vec<BiEntry> = Vec::new();
    let mut seen: BTreeSet<(Term, Term)> = BTreeSet::new();
    let mut truncation_reason: Option<String> = None;

    // Frame handles ax_0 .. ax_{n-1}.
    for i in 0..left_frame.len().min(right_frame.len()) {
        let li = left_frame[i].clone();
        let ri = right_frame[i].clone();
        for prev in &entries {
            if (prev.left == li) != (prev.right == ri) {
                let test = RecipeTest::Equality(prev.recipe.clone(), Recipe::Handle(i));
                if let Some(w) = test.verify_on_frames(left_frame, right_frame, max_term_size) {
                    return (entries, Some(w), None);
                }
            }
        }
        push_closure_entry(
            &mut entries,
            &mut seen,
            &mut truncation_reason,
            max_terms,
            max_term_size,
            Recipe::Handle(i),
            li,
            ri,
        );
    }

    // Standard public constants + protocol public names.
    for std_pub in ["zero", "one", "g", "true"] {
        let t = Term::pub_const(std_pub);
        push_closure_entry(
            &mut entries,
            &mut seen,
            &mut truncation_reason,
            max_terms,
            max_term_size,
            Recipe::pub_const(std_pub),
            t.clone(),
            t,
        );
    }
    for name in public_names {
        let t = Term::pub_const(name);
        push_closure_entry(
            &mut entries,
            &mut seen,
            &mut truncation_reason,
            max_terms,
            max_term_size,
            Recipe::pub_const(name),
            t.clone(),
            t,
        );
    }

    let has_xor = left_frame
        .iter()
        .chain(right_frame.iter())
        .any(term_contains_xor);
    let has_dh = enable_pairings
        || left_frame
            .iter()
            .chain(right_frame.iter())
            .any(term_contains_dh);

    // Fixpoint destructor + algebraic cancellation closure.
    let mut converged = false;
    for _round in 0..16 {
        let prev_len = entries.len();
        let snapshot = entries.clone();

        // (a) Projections Fst/Snd
        for e in &snapshot {
            let l_pair = matches!(&e.left, Term::Pair(_, _));
            let r_pair = matches!(&e.right, Term::Pair(_, _));
            if l_pair != r_pair {
                let test = RecipeTest::DestructorSuccess(Recipe::fst(e.recipe.clone()));
                if let Some(w) = test.verify_on_frames(left_frame, right_frame, max_term_size) {
                    return (entries, Some(w), None);
                }
            }
            if let (Term::Pair(la, lb), Term::Pair(ra, rb)) = (&e.left, &e.right) {
                push_closure_entry(
                    &mut entries,
                    &mut seen,
                    &mut truncation_reason,
                    max_terms,
                    max_term_size,
                    Recipe::fst(e.recipe.clone()),
                    (**la).clone(),
                    (**ra).clone(),
                );
                push_closure_entry(
                    &mut entries,
                    &mut seen,
                    &mut truncation_reason,
                    max_terms,
                    max_term_size,
                    Recipe::snd(e.recipe.clone()),
                    (**lb).clone(),
                    (**rb).clone(),
                );
            }
        }

        // (b) Symmetric decryption SDec
        for ct in &snapshot {
            if matches!(ct.left, Term::SEnc(_, _)) || matches!(ct.right, Term::SEnc(_, _)) {
                let mut candidate_keys: Vec<(Recipe, Term, Term)> = snapshot
                    .iter()
                    .map(|k| (k.recipe.clone(), k.left.clone(), k.right.clone()))
                    .collect();
                // Also synthesize derived encryption keys (e.g. `kdf(k, (n, ad))`) from known
                // frame entries and public constants so AEAD ciphertexts open when all key
                // ingredients are attacker-computable.
                if let Term::SEnc(_, k_l) = &ct.left {
                    if !matches!(k_l.as_ref(), Term::Fresh(_, _) | Term::Var(_))
                        && !snapshot.iter().any(|e| e.left == **k_l)
                    {
                        if let Some(rk) = synthesize_for_term(k_l, true, &snapshot, 0) {
                            if let Ok(kr) = rk.eval(right_frame, max_term_size) {
                                candidate_keys.push((rk, (**k_l).clone(), kr));
                            }
                        }
                    }
                }
                if let Term::SEnc(_, k_r) = &ct.right {
                    if !matches!(k_r.as_ref(), Term::Fresh(_, _) | Term::Var(_))
                        && !snapshot.iter().any(|e| e.right == **k_r)
                    {
                        if let Some(rk) = synthesize_for_term(k_r, false, &snapshot, 0) {
                            if let Ok(kl) = rk.eval(left_frame, max_term_size) {
                                candidate_keys.push((rk, kl, (**k_r).clone()));
                            }
                        }
                    }
                }
                for (k_recipe, k_left, k_right) in &candidate_keys {
                    let l_ok = match &ct.left {
                        Term::SEnc(m, k) if k.eq_modulo(k_left) => Some((**m).clone()),
                        _ => None,
                    };
                    let r_ok = match &ct.right {
                        Term::SEnc(m, k) if k.eq_modulo(k_right) => Some((**m).clone()),
                        _ => None,
                    };
                    match (l_ok, r_ok) {
                        (Some(_), None) | (None, Some(_)) => {
                            let test = RecipeTest::DestructorSuccess(Recipe::sdec(
                                ct.recipe.clone(),
                                k_recipe.clone(),
                            ));
                            if let Some(w) =
                                test.verify_on_frames(left_frame, right_frame, max_term_size)
                            {
                                return (entries, Some(w), None);
                            }
                        }
                        (Some(lm), Some(rm)) => {
                            push_closure_entry(
                                &mut entries,
                                &mut seen,
                                &mut truncation_reason,
                                max_terms,
                                max_term_size,
                                Recipe::sdec(ct.recipe.clone(), k_recipe.clone()),
                                lm,
                                rm,
                            );
                        }
                        (None, None) => {}
                    }
                }
            }
        }

        // (c) Asymmetric decryption ADec
        for ct in &snapshot {
            if matches!(ct.left, Term::AEnc(_, _)) || matches!(ct.right, Term::AEnc(_, _)) {
                for sk in &snapshot {
                    let pk_l = Term::pk(sk.left.clone()).normalize();
                    let pk_r = Term::pk(sk.right.clone()).normalize();
                    let l_ok = match &ct.left {
                        Term::AEnc(m, pk) if pk.eq_modulo(&pk_l) => Some((**m).clone()),
                        _ => None,
                    };
                    let r_ok = match &ct.right {
                        Term::AEnc(m, pk) if pk.eq_modulo(&pk_r) => Some((**m).clone()),
                        _ => None,
                    };
                    match (l_ok, r_ok) {
                        (Some(_), None) | (None, Some(_)) => {
                            let test = RecipeTest::DestructorSuccess(Recipe::adec(
                                ct.recipe.clone(),
                                sk.recipe.clone(),
                            ));
                            if let Some(w) =
                                test.verify_on_frames(left_frame, right_frame, max_term_size)
                            {
                                return (entries, Some(w), None);
                            }
                        }
                        (Some(lm), Some(rm)) => {
                            push_closure_entry(
                                &mut entries,
                                &mut seen,
                                &mut truncation_reason,
                                max_terms,
                                max_term_size,
                                Recipe::adec(ct.recipe.clone(), sk.recipe.clone()),
                                lm,
                                rm,
                            );
                        }
                        (None, None) => {}
                    }
                }
            }
        }

        // (d) Signature opening OpenSig + verification VerifySig
        for sig in &snapshot {
            if matches!(sig.left, Term::Sign(_, _)) || matches!(sig.right, Term::Sign(_, _)) {
                for pk_entry in &snapshot {
                    let l_ok = match &sig.left {
                        Term::Sign(m, sk) if Term::pk((**sk).clone()).eq_modulo(&pk_entry.left) => {
                            Some((**m).clone())
                        }
                        _ => None,
                    };
                    let r_ok = match &sig.right {
                        Term::Sign(m, sk)
                            if Term::pk((**sk).clone()).eq_modulo(&pk_entry.right) =>
                        {
                            Some((**m).clone())
                        }
                        _ => None,
                    };
                    match (l_ok, r_ok) {
                        (Some(_), None) | (None, Some(_)) => {
                            let test = RecipeTest::DestructorSuccess(Recipe::open_sig(
                                sig.recipe.clone(),
                                pk_entry.recipe.clone(),
                            ));
                            if let Some(w) =
                                test.verify_on_frames(left_frame, right_frame, max_term_size)
                            {
                                return (entries, Some(w), None);
                            }
                        }
                        (Some(lm), Some(rm)) => {
                            push_closure_entry(
                                &mut entries,
                                &mut seen,
                                &mut truncation_reason,
                                max_terms,
                                max_term_size,
                                Recipe::open_sig(sig.recipe.clone(), pk_entry.recipe.clone()),
                                lm,
                                rm,
                            );
                        }
                        (None, None) => {}
                    }
                }
            }
        }

        // (e) XOR cancellation closure
        if has_xor {
            let cap = snapshot.len().min(32);
            if snapshot.len() > cap
                && snapshot[cap..]
                    .iter()
                    .any(|e| term_contains_xor(&e.left) || term_contains_xor(&e.right))
            {
                truncation_reason.get_or_insert_with(|| {
                    format!(
                        "XOR closure truncated to {cap} of {} derived terms",
                        snapshot.len()
                    )
                });
            }
            'xor_outer: for i in 0..cap {
                for j in (i + 1)..cap {
                    if entries.len() >= max_terms {
                        truncation_reason.get_or_insert_with(|| {
                            format!("static equivalence closure hit max_terms cap ({max_terms}) during XOR closure")
                        });
                        break 'xor_outer;
                    }
                    let shares_l = xor_shares_summand(&snapshot[i].left, &snapshot[j].left);
                    let shares_r = xor_shares_summand(&snapshot[i].right, &snapshot[j].right);
                    if shares_l || shares_r {
                        let xl =
                            Term::xor(snapshot[i].left.clone(), snapshot[j].left.clone()).normalize();
                        let xr = Term::xor(snapshot[i].right.clone(), snapshot[j].right.clone())
                            .normalize();
                        push_closure_entry(
                            &mut entries,
                            &mut seen,
                            &mut truncation_reason,
                            max_terms,
                            max_term_size,
                            Recipe::xor(snapshot[i].recipe.clone(), snapshot[j].recipe.clone()),
                            xl,
                            xr,
                        );
                    }
                }
            }
        }

        // (f) DH exponentiation closure (when known exponents combine with DH group elements)
        if has_dh {
            let is_gen = |t: &Term| {
                *t == Term::generator() || matches!(t, Term::Pub(s) if s == "ident:g")
            };
            let cap = snapshot.len().min(24);
            if snapshot.len() > cap
                && snapshot[cap..].iter().any(|e| {
                    matches!(e.left, Term::DhExp(_, _))
                        || matches!(e.right, Term::DhExp(_, _))
                        || is_gen(&e.left)
                        || is_gen(&e.right)
                })
            {
                truncation_reason.get_or_insert_with(|| {
                    format!(
                        "DH closure truncated to {cap} of {} derived terms",
                        snapshot.len()
                    )
                });
            }
            for base_e in &snapshot[..cap] {
                let is_group_base = matches!(base_e.left, Term::DhExp(_, _))
                    || matches!(base_e.right, Term::DhExp(_, _))
                    || is_gen(&base_e.left)
                    || is_gen(&base_e.right);
                if !is_group_base {
                    continue;
                }
                for exp_e in &snapshot[..cap] {
                    if entries.len() >= max_terms {
                        truncation_reason.get_or_insert_with(|| {
                            format!("static equivalence closure hit max_terms cap ({max_terms}) during DH closure")
                        });
                        break;
                    }
                    // Avoid building towers of DH-inside-exponent.
                    if matches!(exp_e.left, Term::DhExp(_, _) | Term::Pair(_, _))
                        || matches!(exp_e.right, Term::DhExp(_, _) | Term::Pair(_, _))
                        || exp_e.left.is_one()
                        || exp_e.left.is_zero()
                    {
                        continue;
                    }
                    if base_e.left.depth() >= 3 || base_e.right.depth() >= 3 {
                        continue;
                    }
                    let dl = Term::dh_exp(base_e.left.clone(), exp_e.left.clone()).normalize();
                    let dr = Term::dh_exp(base_e.right.clone(), exp_e.right.clone()).normalize();
                    // Add if it simplifies (e.g. inv cancellation) OR matches an existing entry on either side!
                    let simplifies = dl.size() < base_e.left.size() + exp_e.left.size()
                        || dr.size() < base_e.right.size() + exp_e.right.size();
                    let matches_existing = snapshot
                        .iter()
                        .any(|s| s.left == dl || s.right == dr);
                    if simplifies || matches_existing {
                        push_closure_entry(
                            &mut entries,
                            &mut seen,
                            &mut truncation_reason,
                            max_terms,
                            max_term_size,
                            Recipe::dh_exp(base_e.recipe.clone(), exp_e.recipe.clone()),
                            dl,
                            dr,
                        );
                    }
                }
            }
        }

        // Check if any newly added entries already witness an equality mismatch.
        if entries.len() > prev_len {
            if let Some(w) = find_equality_mismatch(&entries, left_frame, right_frame, max_term_size)
            {
                return (entries, Some(w), None);
            }
        } else {
            converged = true;
            break;
        }
    }

    if !converged {
        truncation_reason.get_or_insert_with(|| {
            "static equivalence closure reached 16-round limit without converging".to_string()
        });
    }

    (entries, None, truncation_reason)
}
