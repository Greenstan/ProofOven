use super::terms::{can_derive, DTerm, DISHONEST_I, MAX_DERIVE_DEPTH};
use std::collections::BTreeSet;

/// Adversary observational distinguisher comparing Left and Right output sequences
/// under Dolev–Yao intruder knowledge `know_l` / `know_r`.
pub(super) fn distinguish_worlds(
    outs_l: &[DTerm],
    know_l: &BTreeSet<DTerm>,
    outs_r: &[DTerm],
    know_r: &BTreeSet<DTerm>,
) -> Option<String> {
    if outs_l.len() != outs_r.len() {
        return Some(format!(
            "output count differs ({} vs {})",
            outs_l.len(),
            outs_r.len()
        ));
    }

    // 1. Recursive observable frame test on each output term.
    for (idx, (l, r)) in outs_l.iter().zip(outs_r.iter()).enumerate() {
        if let Some(msg) = distinguish_term(l, know_l, r, know_r, MAX_DERIVE_DEPTH) {
            return Some(format!("output[{idx}]: {msg}"));
        }
    }

    // 2. Pairwise equality-pattern test across outputs (static equivalence).
    for i in 0..outs_l.len() {
        for j in (i + 1)..outs_l.len() {
            let eq_l = outs_l[i] == outs_l[j];
            let eq_r = outs_r[i] == outs_r[j];
            if eq_l != eq_r {
                return Some(format!(
                    "equality test out[{i}] == out[{j}] yields {eq_l} on Left vs {eq_r} on Right"
                ));
            }
        }
    }

    // 2b. Flattened tuple-component equality-pattern test across outputs (catches nested and
    //     cross-tuple equalities such as `((H(m0), a), (H(m0), b))` vs `((H(m1), a), (H(m0), b))`).
    let mut flat_l = Vec::new();
    let mut flat_r = Vec::new();
    for o in outs_l {
        flatten_tuple_components(o, &mut flat_l, MAX_DERIVE_DEPTH, 64);
    }
    for o in outs_r {
        flatten_tuple_components(o, &mut flat_r, MAX_DERIVE_DEPTH, 64);
    }
    if flat_l.len() == flat_r.len() {
        for i in 0..flat_l.len() {
            for j in (i + 1)..flat_l.len() {
                let eq_l = flat_l[i] == flat_l[j];
                let eq_r = flat_r[i] == flat_r[j];
                if eq_l != eq_r {
                    return Some(format!(
                        "flattened component equality comp[{i}] == comp[{j}] yields {eq_l} on Left vs {eq_r} on Right"
                    ));
                }
            }
        }
    }

    // 3. Distinguisher checks whether a public/previously known term appears in one world's outputs.
    for (idx, (l, r)) in outs_l.iter().zip(outs_r.iter()).enumerate() {
        let l_is_pub = is_attacker_distinguishable_atom(l);
        let r_is_pub = is_attacker_distinguishable_atom(r);
        if l_is_pub != r_is_pub {
            return Some(format!(
                "output[{idx}] visibility differs ({} vs {})",
                l.render(),
                r.render()
            ));
        }
    }

    None
}

fn flatten_tuple_components<'a>(
    term: &'a DTerm,
    out: &mut Vec<&'a DTerm>,
    depth: usize,
    limit: usize,
) {
    if out.len() >= limit {
        return;
    }
    if depth > 0 {
        if let DTerm::Tuple(xs) = term {
            for x in xs {
                flatten_tuple_components(x, out, depth - 1, limit);
            }
            return;
        }
    }
    out.push(term);
}

fn is_attacker_distinguishable_atom(t: &DTerm) -> bool {
    matches!(t, DTerm::Const(_) | DTerm::Agent(_))
        || matches!(t, DTerm::Sk(s) if s == DISHONEST_I)
}

fn distinguish_term(
    l: &DTerm,
    know_l: &BTreeSet<DTerm>,
    r: &DTerm,
    know_r: &BTreeSet<DTerm>,
    depth: usize,
) -> Option<String> {
    if depth == 0 {
        return None;
    }
    match (l, r) {
        (DTerm::Fresh { .. }, DTerm::Fresh { .. }) => None,
        (DTerm::Const(a), DTerm::Const(b)) => {
            if a != b {
                Some(format!("distinct public constants `{a}` vs `{b}`"))
            } else {
                None
            }
        }
        (DTerm::Agent(a), DTerm::Agent(b)) => {
            if a != b {
                Some(format!("distinct public agents `{a}` vs `{b}`"))
            } else {
                None
            }
        }
        (DTerm::Tuple(xs), DTerm::Tuple(ys)) => {
            if xs.len() != ys.len() {
                return Some(format!("tuple arity differs ({} vs {})", xs.len(), ys.len()));
            }
            // Kimi:RT-6-11: intra-tuple equality-pattern distinguisher
            // (catches `(H(m0), H(m0))` vs `(H(m1), H(m0))`).
            for i in 0..xs.len() {
                for j in (i + 1)..xs.len() {
                    let eq_l = xs[i] == xs[j];
                    let eq_r = ys[i] == ys[j];
                    if eq_l != eq_r {
                        return Some(format!(
                            "intra-tuple equality test tuple[{i}] == tuple[{j}] yields {eq_l} on Left vs {eq_r} on Right"
                        ));
                    }
                }
            }
            for (i, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                if let Some(m) = distinguish_term(x, know_l, y, know_r, depth - 1) {
                    return Some(format!("tuple[{i}]: {m}"));
                }
            }
            None
        }
        (DTerm::Aenc { msg: ml, pk: pkl }, DTerm::Aenc { msg: mr, pk: pkr }) => {
            let dec_l = matches!(pkl.as_ref(), DTerm::Pk(sk) if can_derive(know_l, sk, MAX_DERIVE_DEPTH));
            let dec_r = matches!(pkr.as_ref(), DTerm::Pk(sk) if can_derive(know_r, sk, MAX_DERIVE_DEPTH));
            if dec_l != dec_r {
                return Some(format!("asymmetric decryption succeeds on Left={dec_l} vs Right={dec_r}"));
            }
            if dec_l && dec_r {
                return distinguish_term(ml, know_l, mr, know_r, depth - 1);
            }
            None
        }
        (DTerm::Senc { msg: ml, key: kl }, DTerm::Senc { msg: mr, key: kr }) => {
            let dec_l = can_derive(know_l, kl, MAX_DERIVE_DEPTH);
            let dec_r = can_derive(know_r, kr, MAX_DERIVE_DEPTH);
            if dec_l != dec_r {
                return Some(format!("symmetric decryption succeeds on Left={dec_l} vs Right={dec_r}"));
            }
            if dec_l && dec_r {
                return distinguish_term(ml, know_l, mr, know_r, depth - 1);
            }
            None
        }
        (DTerm::Hash(xl), DTerm::Hash(xr)) => {
            let l_known = can_derive(know_l, xl, depth - 1);
            let r_known = can_derive(know_r, xr, depth - 1);
            if l_known != r_known {
                return Some(format!("hash preimage derivable Left={l_known} vs Right={r_known}"));
            }
            if l_known && r_known {
                return distinguish_term(xl, know_l, xr, know_r, depth - 1);
            }
            None
        }
        (DTerm::Sign { msg: ml, sk: skl }, DTerm::Sign { msg: mr, sk: skr }) => {
            if let Some(m) = distinguish_term(ml, know_l, mr, know_r, depth - 1) {
                return Some(format!("signed msg: {m}"));
            }
            let pk_match = DTerm::Pk(skl.clone()) == DTerm::Pk(skr.clone());
            if !pk_match {
                return Some("signatures verify under different public keys".to_string());
            }
            None
        }
        (DTerm::Dh { exps: el }, DTerm::Dh { exps: er }) => {
            if el.len() != er.len() {
                return Some("DH exponent count differs".to_string());
            }
            None
        }
        (DTerm::Xor(_), DTerm::Xor(_)) => {
            if l != r {
                let l_der = can_derive(know_l, l, depth - 1);
                let r_der = can_derive(know_r, r, depth - 1);
                if l_der != r_der {
                    return Some("XOR term derivability differs".to_string());
                }
            }
            None
        }
        _ => {
            let tag = |t: &DTerm| match t {
                DTerm::Const(_) => "Const",
                DTerm::Fresh { .. } => "Fresh",
                DTerm::Agent(_) => "Agent",
                DTerm::Pk(_) => "Pk",
                DTerm::Sk(_) => "Sk",
                DTerm::Shk { .. } => "Shk",
                DTerm::Tuple(_) => "Tuple",
                DTerm::Aenc { .. } => "Aenc",
                DTerm::Senc { .. } => "Senc",
                DTerm::Hash(_) => "Hash",
                DTerm::Hmac { .. } => "Hmac",
                DTerm::Sign { .. } => "Sign",
                DTerm::Dh { .. } => "Dh",
                DTerm::Xor(_) => "Xor",
                DTerm::FuncApp { .. } => "FuncApp",
            };
            if tag(l) != tag(r) {
                Some(format!(
                    "observable term shape differs ({} vs {})",
                    tag(l),
                    tag(r)
                ))
            } else {
                None
            }
        }
    }
}
