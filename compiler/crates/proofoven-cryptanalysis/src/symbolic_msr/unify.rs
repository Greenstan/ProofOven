use std::collections::{BTreeMap, BTreeSet};

use super::term::{flatten_dh, flatten_xor, rebuild_dh, rebuild_xor, Term};

/// First-order substitution mapping variable names to terms.
pub type Subst = BTreeMap<String, Term>;

/// Apply a substitution to a term and normalize the result modulo the equational theory.
pub fn apply_subst(term: &Term, subst: &Subst) -> Term {
    apply_subst_raw(term, subst).normalize()
}

fn apply_subst_raw(term: &Term, subst: &Subst) -> Term {
    match term {
        Term::Var(v) => match subst.get(v) {
            Some(replacement) => replacement.clone(),
            None => Term::Var(v.clone()),
        },
        Term::Fresh(_, _) | Term::Pub(_) => term.clone(),
        Term::Pair(a, b) => Term::pair(apply_subst_raw(a, subst), apply_subst_raw(b, subst)),
        Term::AEnc(m, k) => Term::aenc(apply_subst_raw(m, subst), apply_subst_raw(k, subst)),
        Term::SEnc(m, k) => Term::senc(apply_subst_raw(m, subst), apply_subst_raw(k, subst)),
        Term::Sign(m, k) => Term::sign(apply_subst_raw(m, subst), apply_subst_raw(k, subst)),
        Term::Hash(a) => Term::hash(apply_subst_raw(a, subst)),
        Term::DhExp(b, e) => Term::dh_exp(apply_subst_raw(b, subst), apply_subst_raw(e, subst)),
        Term::Xor(a, b) => Term::xor(apply_subst_raw(a, subst), apply_subst_raw(b, subst)),
        Term::Kdf(args) => Term::kdf(args.iter().map(|a| apply_subst_raw(a, subst)).collect()),
        Term::App(name, args) => Term::app(
            name.clone(),
            args.iter().map(|a| apply_subst_raw(a, subst)).collect(),
        ),
    }
}

/// Compose two substitutions: `(second ∘ first)(x) = second(first(x))`.
pub fn compose_subst(first: &Subst, second: &Subst) -> Subst {
    let mut out = BTreeMap::new();
    for (k, v) in first {
        let applied = apply_subst(v, second);
        if applied != Term::Var(k.clone()) {
            out.insert(k.clone(), applied);
        }
    }
    for (k, v) in second {
        if !out.contains_key(k) {
            let norm = v.normalize();
            if norm != Term::Var(k.clone()) {
                out.insert(k.clone(), norm);
            }
        }
    }
    out
}

/// First-order Robinson unification with occurs-check over normalized terms,
/// with equational alignment for DH exponent commutativity and XOR commutativity.
pub fn unify(t1: &Term, t2: &Term) -> Option<Subst> {
    let n1 = t1.normalize();
    let n2 = t2.normalize();
    if let Some(s) = unify_robinson_pairs(vec![(n1.clone(), n2.clone())], BTreeMap::new()) {
        return Some(s);
    }
    unify_equational(&n1, &n2).into_iter().next()
}

/// Pure Robinson unification with occurs-check over a queue of term equations.
fn unify_robinson_pairs(mut eqs: Vec<(Term, Term)>, mut subst: Subst) -> Option<Subst> {
    while let Some((raw_l, raw_r)) = eqs.pop() {
        let l = apply_subst(&raw_l, &subst);
        let r = apply_subst(&raw_r, &subst);
        if l == r {
            continue;
        }
        match (l, r) {
            (Term::Var(v), t) | (t, Term::Var(v)) => {
                if t.contains_var(&v) {
                    return None; // Occurs-check failure
                }
                let mut single = BTreeMap::new();
                single.insert(v, t);
                subst = compose_subst(&subst, &single);
            }
            (Term::Pair(a1, b1), Term::Pair(a2, b2))
            | (Term::AEnc(a1, b1), Term::AEnc(a2, b2))
            | (Term::SEnc(a1, b1), Term::SEnc(a2, b2))
            | (Term::Sign(a1, b1), Term::Sign(a2, b2))
            | (Term::DhExp(a1, b1), Term::DhExp(a2, b2))
            | (Term::Xor(a1, b1), Term::Xor(a2, b2)) => {
                eqs.push((*a1, *a2));
                eqs.push((*b1, *b2));
            }
            (Term::Hash(a1), Term::Hash(a2)) => {
                eqs.push((*a1, *a2));
            }
            (Term::Kdf(args1), Term::Kdf(args2)) if args1.len() == args2.len() => {
                for (x, y) in args1.into_iter().zip(args2) {
                    eqs.push((x, y));
                }
            }
            (Term::App(n1, args1), Term::App(n2, args2))
                if n1 == n2 && args1.len() == args2.len() =>
            {
                for (x, y) in args1.into_iter().zip(args2) {
                    eqs.push((x, y));
                }
            }
            _ => return None,
        }
    }
    Some(subst)
}

/// Finite-variant equational unification modulo DH commutativity, XOR cancellation/AC,
/// and bilinear pairing `pair_e`.
pub fn unify_equational(t1: &Term, t2: &Term) -> Vec<Subst> {
    let n1 = t1.normalize();
    let n2 = t2.normalize();

    if !term_has_eq_ops(&n1) && !term_has_eq_ops(&n2) {
        return unify_robinson_pairs(vec![(n1, n2)], BTreeMap::new())
            .into_iter()
            .collect();
    }

    let mut results = Vec::new();
    let mut seen: BTreeSet<Subst> = BTreeSet::new();

    let mut push = |s: Subst| {
        if seen.insert(s.clone()) {
            results.push(s);
        }
    };

    if let Some(s) = unify_robinson_pairs(vec![(n1.clone(), n2.clone())], BTreeMap::new()) {
        push(s);
    }

    // 1. DH exponent splitting & permutation unification (also handles lifted `pair_e` exponents!)
    match (&n1, &n2) {
        (Term::DhExp(_, _), Term::DhExp(_, _)) => {
            let (root1, exps1) = flatten_dh(&n1);
            let (root2, exps2) = flatten_dh(&n2);

            // Case 1a: Same exponent multiplicity — try exponent permutations (for len <= 4).
            if exps1.len() == exps2.len() && exps1.len() <= 4 {
                for perm in permutations(exps2.len()) {
                    let mut eqs = vec![(root1.clone(), root2.clone())];
                    for (i, &j) in perm.iter().enumerate() {
                        eqs.push((exps1[i].clone(), exps2[j].clone()));
                    }
                    if let Some(s) = unify_robinson_pairs(eqs, BTreeMap::new()) {
                        push(s);
                    }
                }
            }

            // Case 1b: One side is `DhExp(Var(B), E)` and the other has >= 2 exponents:
            // split any single exponent `e_i` as `E`, binding `B` to the remaining DH tower.
            if let Term::DhExp(b1, e1) = &n1 {
                if matches!(b1.as_ref(), Term::Var(_)) && exps2.len() >= 2 {
                    for i in 0..exps2.len() {
                        let mut rest = exps2.clone();
                        let picked = rest.remove(i);
                        let rem_base = rebuild_dh(root2.clone(), rest);
                        if let Some(s) = unify_robinson_pairs(
                            vec![((**b1).clone(), rem_base), ((**e1).clone(), picked)],
                            BTreeMap::new(),
                        ) {
                            push(s);
                        }
                    }
                }
            }
            if let Term::DhExp(b2, e2) = &n2 {
                if matches!(b2.as_ref(), Term::Var(_)) && exps1.len() >= 2 {
                    for i in 0..exps1.len() {
                        let mut rest = exps1.clone();
                        let picked = rest.remove(i);
                        let rem_base = rebuild_dh(root1.clone(), rest);
                        if let Some(s) = unify_robinson_pairs(
                            vec![((**b2).clone(), rem_base), ((**e2).clone(), picked)],
                            BTreeMap::new(),
                        ) {
                            push(s);
                        }
                    }
                }
            }
        }
        _ => {}
    }

    // 2. XOR finite-variant / AC unification:
    //    `xor(Var(X), A) = B`  ==>  `X = xor(A, B).normalize()`
    //    and commutative splits `xor(p1, p2) = xor(a, b)`
    if matches!(&n1, Term::Xor(_, _)) || matches!(&n2, Term::Xor(_, _)) {
        unify_xor_variants(&n1, &n2, &mut push);
        unify_xor_variants(&n2, &n1, &mut push);
    }

    // 3. Recursive structural equational unification for compound terms wrapping DH/XOR
    match (&n1, &n2) {
        (Term::Pair(a1, b1), Term::Pair(a2, b2))
        | (Term::AEnc(a1, b1), Term::AEnc(a2, b2))
        | (Term::SEnc(a1, b1), Term::SEnc(a2, b2))
        | (Term::Sign(a1, b1), Term::Sign(a2, b2)) => {
            for s1 in unify_equational(a1, a2) {
                let nb1 = apply_subst(b1, &s1);
                let nb2 = apply_subst(b2, &s1);
                for s2 in unify_equational(&nb1, &nb2) {
                    push(compose_subst(&s1, &s2));
                }
            }
        }
        (Term::Hash(a1), Term::Hash(a2)) => {
            for s in unify_equational(a1, a2) {
                push(s);
            }
        }
        (Term::Kdf(args1), Term::Kdf(args2)) if args1.len() == args2.len() => {
            for s in unify_term_lists_eq(args1, args2) {
                push(s);
            }
        }
        (Term::App(fn1, args1), Term::App(fn2, args2))
            if fn1 == fn2 && args1.len() == args2.len() =>
        {
            for s in unify_term_lists_eq(args1, args2) {
                push(s);
            }
        }
        _ => {}
    }

    results
}

pub(super) fn unify_term_lists_eq(xs: &[Term], ys: &[Term]) -> Vec<Subst> {
    let mut acc = vec![BTreeMap::new()];
    for (x, y) in xs.iter().zip(ys.iter()) {
        let mut next = Vec::new();
        for s in acc {
            let nx = apply_subst(x, &s);
            let ny = apply_subst(y, &s);
            for s2 in unify_equational(&nx, &ny) {
                next.push(compose_subst(&s, &s2));
            }
        }
        acc = next;
        if acc.is_empty() {
            break;
        }
    }
    acc
}

fn term_has_eq_ops(term: &Term) -> bool {
    match term {
        Term::DhExp(_, _) | Term::Xor(_, _) => true,
        Term::App(n, args) => n == "pair_e" || args.iter().any(term_has_eq_ops),
        Term::Hash(a) => term_has_eq_ops(a),
        Term::Pair(a, b) | Term::AEnc(a, b) | Term::SEnc(a, b) | Term::Sign(a, b) => {
            term_has_eq_ops(a) || term_has_eq_ops(b)
        }
        Term::Kdf(args) => args.iter().any(term_has_eq_ops),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

fn unify_xor_variants<F: FnMut(Subst)>(lhs: &Term, rhs: &Term, push: &mut F) {
    if let Term::Xor(a, b) = lhs {
        // Solving `Xor(Var(v), rest) = rhs` => `v = Xor(rest, rhs).normalize()`
        // Guard: only solve when `rest` is concrete (not a bare Var), preventing
        // infinite XOR expansion when matching `Xor(Var(x), Var(y))` against non-XOR terms.
        if let Term::Var(v) = a.as_ref() {
            if !matches!(b.as_ref(), Term::Var(_)) {
                let candidate = Term::xor((**b).clone(), rhs.clone()).normalize();
                if !candidate.contains_var(v) {
                    let mut s = BTreeMap::new();
                    s.insert(v.clone(), candidate);
                    push(s);
                }
            }
        }
        if let Term::Var(v) = b.as_ref() {
            if !matches!(a.as_ref(), Term::Var(_)) {
                let candidate = Term::xor((**a).clone(), rhs.clone()).normalize();
                if !candidate.contains_var(v) {
                    let mut s = BTreeMap::new();
                    s.insert(v.clone(), candidate);
                    push(s);
                }
            }
        }

        // Commutative matching `Xor(a, b)` against flattened `rhs` operands
        let mut rhs_ops = Vec::new();
        flatten_xor(rhs, &mut rhs_ops);
        if rhs_ops.len() >= 2 && rhs_ops.len() <= 4 {
            for i in 0..rhs_ops.len() {
                let mut rest = rhs_ops.clone();
                let picked = rest.remove(i);
                let rem = rebuild_xor(rest);
                if let Some(s) = unify_robinson_pairs(
                    vec![((**a).clone(), picked.clone()), ((**b).clone(), rem.clone())],
                    BTreeMap::new(),
                ) {
                    push(s);
                }
                if let Some(s) = unify_robinson_pairs(
                    vec![((**a).clone(), rem), ((**b).clone(), picked)],
                    BTreeMap::new(),
                ) {
                    push(s);
                }
            }
        }
    }
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut items: Vec<usize> = (0..n).collect();
    let mut out = Vec::new();
    permute_rec(&mut items, 0, &mut out);
    out
}

fn permute_rec(items: &mut [usize], start: usize, out: &mut Vec<Vec<usize>>) {
    if start == items.len() {
        out.push(items.to_vec());
        return;
    }
    for i in start..items.len() {
        items.swap(start, i);
        permute_rec(items, start + 1, out);
        items.swap(start, i);
    }
}

/// One-way matching: find substitution `subst` such that `apply_subst(pattern, subst) == target`
/// without binding variables in `target`.
pub(super) fn match_term(pattern: &Term, target: &Term, subst: &mut Subst) -> bool {
    match (pattern, target) {
        (Term::Var(v), t) => {
            if let Some(existing) = subst.get(v) {
                existing == t
            } else {
                subst.insert(v.clone(), t.clone());
                true
            }
        }
        (Term::Fresh(n1, i1), Term::Fresh(n2, i2)) => n1 == n2 && i1 == i2,
        (Term::Pub(a), Term::Pub(b)) => a == b,
        (Term::Pair(a1, b1), Term::Pair(a2, b2))
        | (Term::AEnc(a1, b1), Term::AEnc(a2, b2))
        | (Term::SEnc(a1, b1), Term::SEnc(a2, b2))
        | (Term::Sign(a1, b1), Term::Sign(a2, b2))
        | (Term::DhExp(a1, b1), Term::DhExp(a2, b2))
        | (Term::Xor(a1, b1), Term::Xor(a2, b2)) => {
            match_term(a1, a2, subst) && match_term(b1, b2, subst)
        }
        (Term::Hash(a1), Term::Hash(a2)) => match_term(a1, a2, subst),
        (Term::Kdf(a1), Term::Kdf(a2)) if a1.len() == a2.len() => a1
            .iter()
            .zip(a2.iter())
            .all(|(x, y)| match_term(x, y, subst)),
        (Term::App(n1, a1), Term::App(n2, a2)) if n1 == n2 && a1.len() == a2.len() => a1
            .iter()
            .zip(a2.iter())
            .all(|(x, y)| match_term(x, y, subst)),
        _ => false,
    }
}
