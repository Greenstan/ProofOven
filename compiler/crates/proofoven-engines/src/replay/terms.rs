use std::collections::{BTreeMap, BTreeSet};

pub(super) const DISHONEST_I: &str = "DishonestI";
pub(super) const MAX_DFS_NODES: usize = 4096;
const MAX_KNOW_SIZE: usize = 512;
pub(super) const MAX_DERIVE_DEPTH: usize = 5;

/// Independent canonical symbolic Dolev–Yao term used during replay.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum DTerm {
    Const(String),
    /// Fresh nonce/key uniquely scoped to `(role, session, var)` so identically
    /// named secrets in different roles or sessions NEVER collide.
    Fresh {
        role: String,
        session: usize,
        var: String,
    },
    Agent(String),
    Pk(Box<DTerm>),
    Sk(String),
    Shk {
        key_name: String,
        a: String,
        b: String,
    },
    Tuple(Vec<DTerm>),
    Aenc {
        msg: Box<DTerm>,
        pk: Box<DTerm>,
    },
    Senc {
        msg: Box<DTerm>,
        key: Box<DTerm>,
    },
    Hash(Box<DTerm>),
    Hmac {
        key: Box<DTerm>,
        msg: Box<DTerm>,
    },
    Sign {
        msg: Box<DTerm>,
        sk: Box<DTerm>,
    },
    /// DH group element `g^(prod exps)` with canonical sorted exponent multiset
    /// (captures abelian commutativity `(g^a)^b == (g^b)^a`).
    Dh {
        exps: Vec<DTerm>,
    },
    /// AC XOR canonical term list (pairs cancel out: `x XOR x = 0`).
    Xor(Vec<DTerm>),
    FuncApp {
        name: String,
        args: Vec<DTerm>,
    },
}

impl DTerm {
    pub(super) fn render(&self) -> String {
        match self {
            Self::Const(c) => c.clone(),
            Self::Fresh { role, session, var } => format!("~{var}[{role}#{session}]"),
            Self::Agent(a) => a.clone(),
            Self::Pk(sk) => format!("pk({})", sk.render()),
            Self::Sk(s) => format!("sk_{s}"),
            Self::Shk { key_name, a, b } => format!("shk_{key_name}({a},{b})"),
            Self::Tuple(xs) => format!(
                "({})",
                xs.iter().map(Self::render).collect::<Vec<_>>().join(", ")
            ),
            Self::Aenc { msg, pk } => format!("aenc({}, {})", msg.render(), pk.render()),
            Self::Senc { msg, key } => format!("senc({}, {})", msg.render(), key.render()),
            Self::Hash(x) => format!("H({})", x.render()),
            Self::Hmac { key, msg } => format!("HMAC({}, {})", key.render(), msg.render()),
            Self::Sign { msg, sk } => format!("Sign({}, {})", msg.render(), sk.render()),
            Self::Dh { exps } => {
                if exps.is_empty() {
                    "g".to_string()
                } else {
                    format!(
                        "g^({})",
                        exps.iter().map(Self::render).collect::<Vec<_>>().join("*")
                    )
                }
            }
            Self::Xor(xs) => {
                if xs.is_empty() {
                    "0".to_string()
                } else {
                    xs.iter().map(Self::render).collect::<Vec<_>>().join(" XOR ")
                }
            }
            Self::FuncApp { name, args } => format!(
                "{name}({})",
                args.iter().map(Self::render).collect::<Vec<_>>().join(", ")
            ),
        }
    }

    pub(super) fn dh_exp(base: DTerm, exp: DTerm) -> DTerm {
        match base {
            Self::Dh { mut exps } => {
                exps.push(exp);
                exps.sort();
                Self::Dh { exps }
            }
            other => {
                let mut exps = vec![other, exp];
                exps.sort();
                Self::Dh { exps }
            }
        }
    }

    pub(super) fn xor_canonical(a: DTerm, b: DTerm) -> DTerm {
        let mut counts: BTreeMap<DTerm, usize> = BTreeMap::new();
        let mut push_one = |t: DTerm| match t {
            Self::Xor(items) => {
                for it in items {
                    *counts.entry(it).or_insert(0) += 1;
                }
            }
            other => {
                *counts.entry(other).or_insert(0) += 1;
            }
        };
        push_one(a);
        push_one(b);
        let mut remaining: Vec<DTerm> = counts
            .into_iter()
            .filter_map(|(k, c)| if c % 2 == 1 { Some(k) } else { None })
            .collect();
        remaining.sort();
        if remaining.len() == 1 {
            remaining.remove(0)
        } else {
            Self::Xor(remaining)
        }
    }
}

/// Check whether `sub` is a sub-multiset of `sup` and return the remaining items.
fn multiset_diff(sup: &[DTerm], sub: &[DTerm]) -> Option<Vec<DTerm>> {
    let mut rem: Vec<DTerm> = sup.to_vec();
    for item in sub {
        if let Some(pos) = rem.iter().position(|x| x == item) {
            rem.remove(pos);
        } else {
            return None;
        }
    }
    Some(rem)
}

/// Decide whether the Dolev–Yao intruder can construct `target` from saturated knowledge `know`.
pub(super) fn can_derive(know: &BTreeSet<DTerm>, target: &DTerm, depth: usize) -> bool {
    // Kimi:RT-6-15: check direct membership and public base atoms BEFORE the depth cutoff
    // so leaves at `depth == 0` are never falsely rejected as underivable.
    if know.contains(target) || matches!(target, DTerm::Const(_) | DTerm::Agent(_)) {
        return true;
    }
    if depth == 0 {
        return false;
    }
    match target {
        DTerm::Const(_) | DTerm::Agent(_) => true,
        DTerm::Fresh { .. } | DTerm::Sk(_) | DTerm::Shk { .. } => false,
        DTerm::Pk(sk) => can_derive(know, sk, depth - 1),
        DTerm::Tuple(items) => items.iter().all(|it| can_derive(know, it, depth - 1)),
        DTerm::Aenc { msg, pk } => {
            can_derive(know, msg, depth - 1) && can_derive(know, pk, depth - 1)
        }
        DTerm::Senc { msg, key } => {
            can_derive(know, msg, depth - 1) && can_derive(know, key, depth - 1)
        }
        DTerm::Hash(inner) => can_derive(know, inner, depth - 1),
        DTerm::Hmac { key, msg } => {
            can_derive(know, key, depth - 1) && can_derive(know, msg, depth - 1)
        }
        DTerm::Sign { msg, sk } => {
            can_derive(know, msg, depth - 1) && can_derive(know, sk, depth - 1)
        }
        DTerm::Dh { exps } => {
            if exps.is_empty() {
                return true;
            }
            if exps.iter().all(|e| can_derive(know, e, depth - 1)) {
                return true;
            }
            for known in know {
                if let DTerm::Dh { exps: base } = known {
                    if !base.is_empty() {
                        if let Some(rem) = multiset_diff(exps, base) {
                            if rem.iter().all(|e| can_derive(know, e, depth - 1)) {
                                return true;
                            }
                        }
                    }
                }
            }
            false
        }
        DTerm::Xor(items) => {
            items.is_empty() || items.iter().all(|it| can_derive(know, it, depth - 1))
        }
        DTerm::FuncApp { args, .. } => args.iter().all(|a| can_derive(know, a, depth - 1)),
    }
}

/// Saturate Dolev–Yao intruder analysis closure:
/// `Unpair`, `Adec`, `Sdec` (using full `can_derive` for derived keys such as DH/HMAC),
/// `Sign` message extraction (when `pk(sk)` is known), and AC `Xor` cancellation.
///
/// Kimi:RT-6-9: decomposes all tuples/pairs/ciphertexts/signatures first and tracks the
/// `MAX_KNOW_SIZE` cap against non-`Const` protocol terms so filler `Const` atoms can
/// never crowd out cleartext nonces, keys, or compound terms.
/// Kimi:RT-6-8: cancels known/derivable constituent terms out of `DTerm::Xor` in addition
/// to pairwise XOR cancellation.
pub(super) fn saturate_intruder(initial: &BTreeSet<DTerm>) -> BTreeSet<DTerm> {
    let mut know = initial.clone();
    for _round in 0..10 {
        let before = know.len();
        let snapshot: Vec<DTerm> = know.iter().cloned().collect();
        let mut priority_add: Vec<DTerm> = Vec::new();
        let mut const_add: Vec<DTerm> = Vec::new();
        let mut push_derived = |t: DTerm| {
            if matches!(t, DTerm::Const(_)) {
                const_add.push(t);
            } else {
                priority_add.push(t);
            }
        };

        // 1. Decompose all tuples/pairs/ciphertexts/signatures first.
        for term in &snapshot {
            match term {
                DTerm::Tuple(items) => {
                    for it in items {
                        push_derived(it.clone());
                    }
                }
                DTerm::Aenc { msg, pk } => {
                    if let DTerm::Pk(sk_box) = pk.as_ref() {
                        if can_derive(&know, sk_box, MAX_DERIVE_DEPTH) {
                            push_derived(msg.as_ref().clone());
                        }
                    }
                }
                DTerm::Senc { msg, key } => {
                    if can_derive(&know, key, MAX_DERIVE_DEPTH) {
                        push_derived(msg.as_ref().clone());
                    }
                }
                DTerm::Sign { msg, sk } => {
                    let pk = DTerm::Pk(sk.clone());
                    if can_derive(&know, &pk, 2) {
                        push_derived(msg.as_ref().clone());
                    }
                }
                _ => {}
            }
        }

        // 2. Single-term XOR cancellation against all known/derivable non-XOR and XOR items
        //    (e.g. `Xor(a, b)` + `b` => `a`, `Xor(a, b, c)` + `b` + `c` => `a`).
        let xors: Vec<DTerm> = snapshot
            .iter()
            .filter(|t| matches!(t, DTerm::Xor(_)))
            .cloned()
            .collect();
        for xor_term in &xors {
            if let DTerm::Xor(items) = xor_term {
                let mut rem = Vec::new();
                let mut removed_any = false;
                for it in items {
                    if can_derive(&know, it, MAX_DERIVE_DEPTH) {
                        removed_any = true;
                    } else {
                        rem.push(it.clone());
                    }
                }
                if removed_any {
                    let reduced = if rem.len() == 1 {
                        rem.remove(0)
                    } else {
                        DTerm::Xor(rem)
                    };
                    push_derived(reduced);
                }
            }
        }

        // 3. Pairwise XOR cancellation (bounded to avoid combinatorial blowup).
        for i in 0..xors.len().min(24) {
            for j in (i + 1)..xors.len().min(24) {
                let c = DTerm::xor_canonical(xors[i].clone(), xors[j].clone());
                push_derived(c);
            }
        }

        // Insert non-Const protocol terms first, bounding only non-Const count by MAX_KNOW_SIZE
        // so filler Const atoms can never starve derived protocol secrets/keys/terms.
        let mut non_const_len = know
            .iter()
            .filter(|t| !matches!(t, DTerm::Const(_)))
            .count();
        for t in priority_add {
            if non_const_len >= MAX_KNOW_SIZE {
                break;
            }
            if know.insert(t) {
                non_const_len += 1;
            }
        }
        for t in const_add {
            if know.len() >= MAX_KNOW_SIZE {
                break;
            }
            know.insert(t);
        }
        if know.len() == before {
            break;
        }
    }
    know
}
