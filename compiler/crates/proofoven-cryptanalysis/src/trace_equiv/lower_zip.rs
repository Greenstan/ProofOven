use std::collections::{BTreeMap, BTreeSet};

use crate::symbolic_msr::Term;

use super::biterm::BiTerm;
use super::model::BiAction;

fn collect_term_vars(t: &Term, out: &mut BTreeSet<String>) {
    match t {
        Term::Var(v) => {
            out.insert(v.clone());
        }
        Term::Hash(a) => collect_term_vars(a, out),
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            collect_term_vars(a, out);
            collect_term_vars(b, out);
        }
        Term::Kdf(args) | Term::App(_, args) => {
            for a in args {
                collect_term_vars(a, out);
            }
        }
        Term::Fresh(_, _) | Term::Pub(_) => {}
    }
}

fn collect_actions_vars(actions: &[BiAction], out: &mut BTreeSet<String>) {
    let bt_vars = |bt: &BiTerm, out: &mut BTreeSet<String>| {
        collect_term_vars(&bt.left, out);
        collect_term_vars(&bt.right, out);
    };
    for a in actions {
        match a {
            BiAction::New { var } | BiAction::NewDiff { var, .. } => {
                out.insert(var.clone());
            }
            BiAction::Let { var, expr } => {
                out.insert(var.clone());
                bt_vars(expr, out);
            }
            BiAction::Out { msg, .. } => bt_vars(msg, out),
            BiAction::In { var, pattern, .. } => {
                out.insert(var.clone());
                if let Some(p) = pattern {
                    bt_vars(p, out);
                }
            }
            BiAction::Guard { lhs, rhs, .. } => {
                bt_vars(lhs, out);
                bt_vars(rhs, out);
            }
            BiAction::Event { args, .. } => {
                for arg in args {
                    bt_vars(arg, out);
                }
            }
            BiAction::IfElse {
                lhs,
                rhs,
                then_branch,
                else_branch,
            } => {
                bt_vars(lhs, out);
                bt_vars(rhs, out);
                collect_actions_vars(then_branch, out);
                collect_actions_vars(else_branch, out);
            }
        }
    }
}

fn alpha_rename_term(t: &Term, map: &BTreeMap<String, String>) -> Term {
    match t {
        Term::Var(v) => Term::Var(map.get(v).cloned().unwrap_or_else(|| v.clone())),
        Term::Hash(a) => Term::hash(alpha_rename_term(a, map)),
        Term::Pair(a, b) => Term::pair(alpha_rename_term(a, map), alpha_rename_term(b, map)),
        Term::SEnc(a, b) => Term::senc(alpha_rename_term(a, map), alpha_rename_term(b, map)),
        Term::AEnc(a, b) => Term::aenc(alpha_rename_term(a, map), alpha_rename_term(b, map)),
        Term::Sign(a, b) => Term::sign(alpha_rename_term(a, map), alpha_rename_term(b, map)),
        Term::DhExp(a, b) => Term::dh_exp(alpha_rename_term(a, map), alpha_rename_term(b, map)),
        Term::Xor(a, b) => Term::xor(alpha_rename_term(a, map), alpha_rename_term(b, map)),
        Term::Kdf(args) => Term::kdf(args.iter().map(|a| alpha_rename_term(a, map)).collect()),
        Term::App(n, args) => {
            Term::app(n.clone(), args.iter().map(|a| alpha_rename_term(a, map)).collect())
        }
        Term::Fresh(_, _) | Term::Pub(_) => t.clone(),
    }
}

fn fresh_zip_var(used: &mut BTreeSet<String>, counter: &mut usize) -> String {
    loop {
        let cand = format!("__zip_alpha_{}", *counter);
        *counter += 1;
        if used.insert(cand.clone()) {
            return cand;
        }
    }
}

fn zip_divergent_branches_alpha(
    left: &[BiAction],
    right: &[BiAction],
    left_map: &mut BTreeMap<String, String>,
    right_map: &mut BTreeMap<String, String>,
    used: &mut BTreeSet<String>,
    counter: &mut usize,
) -> Option<Vec<BiAction>> {
    if left.len() != right.len() {
        return None;
    }
    let mut out = Vec::with_capacity(left.len());
    for (la, ra) in left.iter().zip(right.iter()) {
        match (la, ra) {
            (
                BiAction::Out {
                    channel: cl,
                    msg: ml,
                },
                BiAction::Out {
                    channel: cr,
                    msg: mr,
                },
            ) if cl == cr => out.push(BiAction::Out {
                channel: cl.clone(),
                msg: BiTerm::diff(
                    alpha_rename_term(&ml.left, left_map),
                    alpha_rename_term(&mr.right, right_map),
                ),
            }),
            (
                BiAction::Let { var: vl, expr: el },
                BiAction::Let { var: vr, expr: er },
            ) => {
                let el_l = alpha_rename_term(&el.left, left_map);
                let er_r = alpha_rename_term(&er.right, right_map);
                let zvar = if vl == vr
                    && !left_map.values().any(|v| v == vl)
                    && !right_map.values().any(|v| v == vr)
                {
                    left_map.remove(vl);
                    right_map.remove(vr);
                    used.insert(vl.clone());
                    vl.clone()
                } else {
                    let zv = fresh_zip_var(used, counter);
                    left_map.insert(vl.clone(), zv.clone());
                    right_map.insert(vr.clone(), zv.clone());
                    zv
                };
                out.push(BiAction::Let {
                    var: zvar,
                    expr: BiTerm::diff(el_l, er_r),
                });
            }
            (BiAction::New { var: vl }, BiAction::New { var: vr }) => {
                let zvar = if vl == vr
                    && !left_map.values().any(|v| v == vl)
                    && !right_map.values().any(|v| v == vr)
                {
                    left_map.remove(vl);
                    right_map.remove(vr);
                    used.insert(vl.clone());
                    vl.clone()
                } else {
                    let zv = fresh_zip_var(used, counter);
                    left_map.insert(vl.clone(), zv.clone());
                    right_map.insert(vr.clone(), zv.clone());
                    zv
                };
                out.push(BiAction::New { var: zvar });
            }
            (
                BiAction::NewDiff {
                    var: vl,
                    left_name,
                    ..
                },
                BiAction::NewDiff {
                    var: vr,
                    right_name,
                    ..
                },
            ) => {
                let zvar = if vl == vr
                    && !left_map.values().any(|v| v == vl)
                    && !right_map.values().any(|v| v == vr)
                {
                    left_map.remove(vl);
                    right_map.remove(vr);
                    used.insert(vl.clone());
                    vl.clone()
                } else {
                    let zv = fresh_zip_var(used, counter);
                    left_map.insert(vl.clone(), zv.clone());
                    right_map.insert(vr.clone(), zv.clone());
                    zv
                };
                out.push(BiAction::NewDiff {
                    var: zvar,
                    left_name: left_name.clone(),
                    right_name: right_name.clone(),
                });
            }
            (
                BiAction::Event {
                    label: ll,
                    args: al,
                },
                BiAction::Event {
                    label: lr,
                    args: ar,
                },
            ) if ll == lr && al.len() == ar.len() => out.push(BiAction::Event {
                label: ll.clone(),
                args: al
                    .iter()
                    .zip(ar.iter())
                    .map(|(a, b)| {
                        BiTerm::diff(
                            alpha_rename_term(&a.left, left_map),
                            alpha_rename_term(&b.right, right_map),
                        )
                    })
                    .collect(),
            }),
            (
                BiAction::Guard {
                    lhs: l1,
                    rhs: r1,
                    negate: n1,
                },
                BiAction::Guard {
                    lhs: l2,
                    rhs: r2,
                    negate: n2,
                },
            ) if n1 == n2 => out.push(BiAction::Guard {
                lhs: BiTerm::diff(
                    alpha_rename_term(&l1.left, left_map),
                    alpha_rename_term(&l2.right, right_map),
                ),
                rhs: BiTerm::diff(
                    alpha_rename_term(&r1.left, left_map),
                    alpha_rename_term(&r2.right, right_map),
                ),
                negate: *n1,
            }),
            (
                BiAction::IfElse {
                    lhs: l1,
                    rhs: r1,
                    then_branch: t1,
                    else_branch: e1,
                },
                BiAction::IfElse {
                    lhs: l2,
                    rhs: r2,
                    then_branch: t2,
                    else_branch: e2,
                },
            ) => {
                let mut t_lmap = left_map.clone();
                let mut t_rmap = right_map.clone();
                let mut e_lmap = left_map.clone();
                let mut e_rmap = right_map.clone();
                let zt = zip_divergent_branches_alpha(
                    t1, t2, &mut t_lmap, &mut t_rmap, used, counter,
                )?;
                let ze = zip_divergent_branches_alpha(
                    e1, e2, &mut e_lmap, &mut e_rmap, used, counter,
                )?;
                out.push(BiAction::IfElse {
                    lhs: BiTerm::diff(
                        alpha_rename_term(&l1.left, left_map),
                        alpha_rename_term(&l2.right, right_map),
                    ),
                    rhs: BiTerm::diff(
                        alpha_rename_term(&r1.left, left_map),
                        alpha_rename_term(&r2.right, right_map),
                    ),
                    then_branch: zt,
                    else_branch: ze,
                });
            }
            _ => return None,
        }
    }
    Some(out)
}

/// Structurally zip two divergent `IfElse` branches into a single unified bi-action
/// continuation with capture-avoiding branch-local alpha-renaming so observationally
/// identical (or statically comparable) branches are verified instead of triggering a
/// spurious `BranchDivergence`.
pub(super) fn try_zip_divergent_branches(
    left: &[BiAction],
    right: &[BiAction],
) -> Option<Vec<BiAction>> {
    let mut used = BTreeSet::new();
    collect_actions_vars(left, &mut used);
    collect_actions_vars(right, &mut used);
    let mut left_map = BTreeMap::new();
    let mut right_map = BTreeMap::new();
    let mut counter = 0usize;
    zip_divergent_branches_alpha(left, right, &mut left_map, &mut right_map, &mut used, &mut counter)
}

pub(super) fn zip_bi_actions(la: &BiAction, ra: &BiAction, diff_sites: &mut usize) -> Result<BiAction, String> {
    if la == ra {
        return Ok(la.clone());
    }
    *diff_sites += 1;
    match (la, ra) {
        (BiAction::New { var: vl }, BiAction::New { var: vr }) => {
            if vl == vr {
                Ok(BiAction::New { var: vl.clone() })
            } else {
                Ok(BiAction::NewDiff {
                    var: vl.clone(),
                    left_name: vl.clone(),
                    right_name: vr.clone(),
                })
            }
        }
        (BiAction::Let { var: vl, expr: el }, BiAction::Let { var: vr, expr: er })
            if vl == vr =>
        {
            Ok(BiAction::Let {
                var: vl.clone(),
                expr: BiTerm::diff(el.left.clone(), er.right.clone()),
            })
        }
        (BiAction::Out { channel: cl, msg: ml }, BiAction::Out { channel: cr, msg: mr })
            if cl == cr =>
        {
            Ok(BiAction::Out {
                channel: cl.clone(),
                msg: BiTerm::diff(ml.left.clone(), mr.right.clone()),
            })
        }
        (
            BiAction::In {
                channel: cl,
                var: vl,
                pattern: pl,
            },
            BiAction::In {
                channel: cr,
                var: vr,
                pattern: pr,
            },
        ) if cl == cr && vl == vr => {
            let pat = match (pl, pr) {
                (Some(a), Some(b)) => Some(BiTerm::diff(a.left.clone(), b.right.clone())),
                (None, None) => None,
                _ => {
                    return Err("mismatched input pattern presence between left and right".to_string());
                }
            };
            Ok(BiAction::In {
                channel: cl.clone(),
                var: vl.clone(),
                pattern: pat,
            })
        }
        (
            BiAction::Guard {
                lhs: l1,
                rhs: r1,
                negate: n1,
            },
            BiAction::Guard {
                lhs: l2,
                rhs: r2,
                negate: n2,
            },
        ) if n1 == n2 => Ok(BiAction::Guard {
            lhs: BiTerm::diff(l1.left.clone(), l2.right.clone()),
            rhs: BiTerm::diff(r1.left.clone(), r2.right.clone()),
            negate: *n1,
        }),
        (
            BiAction::Event {
                label: ll,
                args: al,
            },
            BiAction::Event {
                label: lr,
                args: ar,
            },
        ) if ll == lr && al.len() == ar.len() => Ok(BiAction::Event {
            label: ll.clone(),
            args: al
                .iter()
                .zip(ar.iter())
                .map(|(a, b)| BiTerm::diff(a.left.clone(), b.right.clone()))
                .collect(),
        }),
        (
            BiAction::IfElse {
                lhs: l1,
                rhs: r1,
                then_branch: t1,
                else_branch: e1,
            },
            BiAction::IfElse {
                lhs: l2,
                rhs: r2,
                then_branch: t2,
                else_branch: e2,
            },
        ) => {
            let zt = try_zip_divergent_branches(t1, t2)
                .ok_or_else(|| "mismatched IfElse then-branch actions".to_string())?;
            let ze = try_zip_divergent_branches(e1, e2)
                .ok_or_else(|| "mismatched IfElse else-branch actions".to_string())?;
            Ok(BiAction::IfElse {
                lhs: BiTerm::diff(l1.left.clone(), l2.right.clone()),
                rhs: BiTerm::diff(r1.left.clone(), r2.right.clone()),
                then_branch: zt,
                else_branch: ze,
            })
        }
        _ => Err(format!(
            "incompatible action pair between left and right ({la:?} vs {ra:?})"
        )),
    }
}
