use std::collections::BTreeSet;

use super::term::{flatten_dh, flatten_xor, rebuild_dh, Term};

/// Close a Dolev–Yao intruder knowledge set under all destructor / analysis rules
/// (pair projection, symmetric/asymmetric decryption, signature opening, XOR cancellation)
/// modulo the equational theory.
pub fn close_intruder_knowledge(knowledge: &mut BTreeSet<Term>) {
    let _ = close_intruder_knowledge_bounded(knowledge, 32, 4096);
}

/// Bounded intruder knowledge closure that reports `Some(reason)` if it hits
/// the iteration cap or term cap before reaching a fixpoint.
pub(super) fn close_intruder_knowledge_bounded(
    knowledge: &mut BTreeSet<Term>,
    max_iters: usize,
    max_terms: usize,
) -> Option<String> {
    // Normalize everything first
    let normalized: BTreeSet<Term> = knowledge.iter().map(Term::normalize).collect();
    *knowledge = normalized;
    let mut deriv_truncated = false;

    for iter in 0..max_iters {
        let snapshot: Vec<Term> = knowledge.iter().cloned().collect();
        let mut added = Vec::new();

        for term in &snapshot {
            match term {
                Term::Pair(a, b) => {
                    if !knowledge.contains(a.as_ref()) {
                        added.push((**a).clone());
                    }
                    if !knowledge.contains(b.as_ref()) {
                        added.push((**b).clone());
                    }
                }
                Term::SEnc(m, k) => {
                    if attacker_can_derive_tracked(knowledge, k, &mut deriv_truncated)
                        && !knowledge.contains(m.as_ref())
                    {
                        added.push((**m).clone());
                    }
                }
                Term::AEnc(m, pk_term) => {
                    if let Term::App(name, args) = pk_term.as_ref() {
                        if name == "pk"
                            && args.len() == 1
                            && attacker_can_derive_tracked(
                                knowledge,
                                &args[0],
                                &mut deriv_truncated,
                            )
                            && !knowledge.contains(m.as_ref())
                        {
                            added.push((**m).clone());
                        }
                    }
                }
                Term::Sign(m, _) => {
                    if !knowledge.contains(m.as_ref()) {
                        added.push((**m).clone());
                    }
                }
                Term::Xor(_, _) => {
                    let mut ops = Vec::new();
                    flatten_xor(term, &mut ops);
                    if ops.len() >= 2 {
                        for i in 0..ops.len() {
                            let all_others_known = ops.iter().enumerate().all(|(j, op)| {
                                j == i
                                    || attacker_can_derive_tracked(
                                        knowledge,
                                        op,
                                        &mut deriv_truncated,
                                    )
                            });
                            if all_others_known && !knowledge.contains(&ops[i]) {
                                added.push(ops[i].clone());
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        // Pairwise XOR cancellation between two known XOR terms that yields a strictly smaller term
        let xor_terms: Vec<&Term> = snapshot
            .iter()
            .filter(|t| matches!(t, Term::Xor(_, _)))
            .collect();
        for i in 0..xor_terms.len() {
            for j in (i + 1)..xor_terms.len() {
                let combined = Term::xor(xor_terms[i].clone(), xor_terms[j].clone()).normalize();
                if combined.size() < xor_terms[i].size().max(xor_terms[j].size())
                    && !knowledge.contains(&combined)
                {
                    added.push(combined);
                }
            }
        }

        if added.is_empty() {
            return deriv_truncated
                .then(|| "intruder derivation fuel cap (12) reached during knowledge closure".to_string());
        }
        let mut inserted_any = false;
        for t in added {
            let nt = t.normalize();
            if !knowledge.contains(&nt) {
                if knowledge.len() >= max_terms {
                    return Some(format!(
                        "intruder knowledge closure hit term cap ({max_terms})"
                    ));
                }
                knowledge.insert(nt);
                inserted_any = true;
            }
        }
        if !inserted_any {
            return deriv_truncated
                .then(|| "intruder derivation fuel cap (12) reached during knowledge closure".to_string());
        }
        if iter + 1 == max_iters {
            return Some(format!(
                "intruder knowledge closure hit iteration cap ({max_iters})"
            ));
        }
    }
    deriv_truncated
        .then(|| "intruder derivation fuel cap (12) reached during knowledge closure".to_string())
}

/// Decide whether the Dolev–Yao intruder can synthesize `target` from closed knowledge `K`,
/// modulo DH commutativity, XOR cancellation, pairing bilinearity, and standard constructors.
pub fn attacker_can_derive(knowledge: &BTreeSet<Term>, target: &Term) -> bool {
    let mut visited = BTreeSet::new();
    let mut _truncated = false;
    can_derive_rec(knowledge, &target.normalize(), 12, &mut visited, &mut _truncated)
}

pub(super) fn attacker_can_derive_tracked(
    knowledge: &BTreeSet<Term>,
    target: &Term,
    truncated: &mut bool,
) -> bool {
    let mut visited = BTreeSet::new();
    let mut local_trunc = false;
    let ok = can_derive_rec(
        knowledge,
        &target.normalize(),
        12,
        &mut visited,
        &mut local_trunc,
    );
    if !ok && local_trunc {
        *truncated = true;
    }
    ok
}

fn term_is_constructible_compound(term: &Term) -> bool {
    match term {
        Term::Pair(_, _)
        | Term::SEnc(_, _)
        | Term::AEnc(_, _)
        | Term::Sign(_, _)
        | Term::Hash(_)
        | Term::Kdf(_)
        | Term::DhExp(_, _)
        | Term::Xor(_, _) => true,
        Term::App(name, _) => matches!(
            name.as_str(),
            "pk" | "pair_e" | "dec" | "inc" | "tag" | "mac" | "tuple"
        ),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

fn can_derive_rec(
    knowledge: &BTreeSet<Term>,
    target: &Term,
    fuel: usize,
    visited: &mut BTreeSet<Term>,
    truncated: &mut bool,
) -> bool {
    if knowledge.contains(target) {
        return true;
    }
    if matches!(target, Term::Pub(_)) {
        return true;
    }
    if fuel == 0 {
        if term_is_constructible_compound(target) {
            *truncated = true;
        }
        return false;
    }
    if !visited.insert(target.clone()) {
        return false;
    }

    let ok = match target {
        Term::Var(_) | Term::Fresh(_, _) => false,
        Term::Pub(_) => true,
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b) => {
            can_derive_rec(knowledge, a, fuel - 1, visited, truncated)
                && can_derive_rec(knowledge, b, fuel - 1, visited, truncated)
        }
        Term::Hash(a) => can_derive_rec(knowledge, a, fuel - 1, visited, truncated),
        Term::Kdf(args) => args
            .iter()
            .all(|a| can_derive_rec(knowledge, a, fuel - 1, visited, truncated)),
        Term::App(name, args) => {
            if matches!(
                name.as_str(),
                "pk" | "pair_e" | "dec" | "inc" | "tag" | "mac" | "tuple"
            ) {
                args.iter()
                    .all(|a| can_derive_rec(knowledge, a, fuel - 1, visited, truncated))
            } else {
                false
            }
        }
        Term::DhExp(_, _) => {
            let (root, exps) = flatten_dh(target);
            // Direct construction from root + all exponents
            if can_derive_rec(knowledge, &root, fuel - 1, visited, truncated)
                && exps
                    .iter()
                    .all(|e| can_derive_rec(knowledge, e, fuel - 1, visited, truncated))
            {
                true
            } else if exps.len() <= 6 {
                // Commutative DH subset check: if `root^{subset} ∈ K` and all remaining
                // exponents in `exps \ subset` are derivable, attacker can raise to them!
                let n = exps.len();
                let mut found = false;
                for mask in 1usize..((1usize << n) - 1) {
                    let mut sub = Vec::new();
                    let mut rest = Vec::new();
                    for (i, e) in exps.iter().enumerate() {
                        if (mask & (1 << i)) != 0 {
                            sub.push(e.clone());
                        } else {
                            rest.push(e.clone());
                        }
                    }
                    let partial = rebuild_dh(root.clone(), sub);
                    if (knowledge.contains(&partial)
                        || (matches!(&root, Term::App(n, _) if n == "pair_e")
                            && can_derive_rec(knowledge, &partial, fuel - 1, visited, truncated)))
                        && rest
                            .iter()
                            .all(|e| can_derive_rec(knowledge, e, fuel - 1, visited, truncated))
                    {
                        found = true;
                        break;
                    }
                }
                found
            } else {
                *truncated = true;
                false
            }
        }
        Term::Xor(_, _) => {
            let mut ops = Vec::new();
            flatten_xor(target, &mut ops);
            if ops
                .iter()
                .all(|o| can_derive_rec(knowledge, o, fuel - 1, visited, truncated))
            {
                true
            } else {
                // Check if XORing with a known term cancels down to a derivable term
                knowledge.iter().any(|k_term| {
                    if matches!(k_term, Term::Xor(_, _)) {
                        let residual = Term::xor(target.clone(), k_term.clone()).normalize();
                        residual.size() < target.size()
                            && can_derive_rec(knowledge, &residual, fuel - 1, visited, truncated)
                    } else {
                        false
                    }
                })
            }
        }
    };

    visited.remove(target);
    ok
}
