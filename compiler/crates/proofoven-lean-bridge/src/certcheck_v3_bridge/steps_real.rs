//! Sound `CoreV3` rewrite step synthesis for the real half (`real_game -> ddh_real_composed`).

use proofoven_certcheck::core_v3::{
    apply_step_v3, check_equiv_steps_v3, expr_free_vars, AlgRule, CoreProg, CoreStepV3, CoreStmt,
};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StmtKind {
    SampleScalar,
    SampleBool,
    LetBind,
    AdvChoose,
    AdvGuess,
    ReturnBool,
}

fn stmt_kind(s: &CoreStmt) -> StmtKind {
    match s {
        CoreStmt::SampleScalar { .. } => StmtKind::SampleScalar,
        CoreStmt::SampleBool { .. } => StmtKind::SampleBool,
        CoreStmt::LetBind { .. } => StmtKind::LetBind,
        CoreStmt::AdvChoose { .. } => StmtKind::AdvChoose,
        CoreStmt::AdvGuess { .. } => StmtKind::AdvGuess,
        CoreStmt::ReturnBool { .. } => StmtKind::ReturnBool,
    }
}

fn collect_all_prog_names(prog: &[CoreStmt]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for s in prog {
        match s {
            CoreStmt::SampleScalar { var } | CoreStmt::SampleBool { var } => {
                names.insert(var.clone());
            }
            CoreStmt::LetBind { var, expr } => {
                names.insert(var.clone());
                names.extend(expr_free_vars(expr));
            }
            CoreStmt::AdvChoose {
                m0,
                m1,
                st_out,
                st_in,
                arg,
            } => {
                names.insert(m0.clone());
                names.insert(m1.clone());
                names.insert(st_out.clone());
                names.extend(expr_free_vars(st_in));
                names.extend(expr_free_vars(arg));
            }
            CoreStmt::AdvGuess {
                out,
                st_out,
                st_in,
                c1,
                c2,
            } => {
                names.insert(out.clone());
                names.insert(st_out.clone());
                names.extend(expr_free_vars(st_in));
                names.extend(expr_free_vars(c1));
                names.extend(expr_free_vars(c2));
            }
            CoreStmt::ReturnBool { expr } => {
                names.extend(expr_free_vars(expr));
            }
        }
    }
    names
}

fn fresh_alpha_name(used: &BTreeSet<String>, hint: &str) -> String {
    let mut idx = 0usize;
    loop {
        let cand = format!("__alpha_{hint}_{idx}");
        if !used.contains(&cand) {
            return cand;
        }
        idx += 1;
    }
}

pub(super) fn push_step(
    cur: &mut CoreProg,
    steps: &mut Vec<CoreStepV3>,
    step: CoreStepV3,
) -> Result<(), String> {
    let next = apply_step_v3(cur, &step)?;
    *cur = next;
    steps.push(step);
    Ok(())
}

/// Eliminate all `LetBind` statements (preferring `DropDeadLet` for unused bindings,
/// then `InlineLet` from back to front) and normalize algebraic expressions.
pub(super) fn normalize_lets_and_alg(cur: &mut CoreProg, steps: &mut Vec<CoreStepV3>) -> Result<(), String> {
    // 1. Eliminate LetBinds (back-to-front avoids quadratic expression blowup).
    let mut guard = 0usize;
    while let Some(idx) = cur
        .iter()
        .rposition(|s| matches!(s, CoreStmt::LetBind { .. }))
    {
        guard += 1;
        if guard > 512 {
            return Err("exceeded LetBind elimination iteration budget".to_string());
        }
        let drop_step = CoreStepV3::DropDeadLet { stmt_idx: idx };
        if let Ok(next) = apply_step_v3(cur, &drop_step) {
            *cur = next;
            steps.push(drop_step);
            continue;
        }
        push_step(cur, steps, CoreStepV3::InlineLet { stmt_idx: idx })?;
    }

    // 2. Normalize FstPair / SndPair / GenPowToExp / PowExp across all statements.
    let norm_rules = [
        AlgRule::FstPair,
        AlgRule::SndPair,
        AlgRule::GenPowToExp,
        AlgRule::PowExp,
    ];
    for idx in 0..cur.len() {
        let mut changed = true;
        let mut iter_guard = 0usize;
        while changed && iter_guard < 32 {
            changed = false;
            iter_guard += 1;
            for &rule in &norm_rules {
                let step = CoreStepV3::RewriteExprAt {
                    stmt_idx: idx,
                    rule,
                };
                if let Ok(next) = apply_step_v3(cur, &step) {
                    *cur = next;
                    steps.push(step);
                    changed = true;
                }
            }
        }
    }
    Ok(())
}

fn alpha_align_binders(
    cur: &mut CoreProg,
    target: &CoreProg,
    steps: &mut Vec<CoreStepV3>,
) -> Result<(), String> {
    let mut guard = 0usize;
    loop {
        guard += 1;
        if guard > 128 {
            return Err("alpha-renaming did not converge".to_string());
        }

        let mut mismatches: Vec<(usize, String, String)> = Vec::new();
        for i in 0..cur.len() {
            let pair = match (&cur[i], &target[i]) {
                (CoreStmt::SampleScalar { var: a }, CoreStmt::SampleScalar { var: b })
                | (CoreStmt::SampleBool { var: a }, CoreStmt::SampleBool { var: b })
                | (CoreStmt::LetBind { var: a, .. }, CoreStmt::LetBind { var: b, .. })
                    if a != b =>
                {
                    Some((i, a.clone(), b.clone()))
                }
                _ => None,
            };
            if let Some(m) = pair {
                mismatches.push(m);
            }
        }
        if mismatches.is_empty() {
            return Ok(());
        }

        let used = collect_all_prog_names(cur);
        // Prefer renaming any binder whose target name does not currently appear in `cur`.
        if let Some((idx, _, new_name)) = mismatches
            .iter()
            .find(|(_, _, new_name)| !used.contains(new_name))
            .cloned()
        {
            push_step(
                cur,
                steps,
                CoreStepV3::AlphaRename {
                    stmt_idx: idx,
                    new_name,
                },
            )?;
            continue;
        }

        // Cycle breaker: move the first mismatched binder to a fresh temporary name.
        let (idx, old_name, _) = &mismatches[0];
        let tmp = fresh_alpha_name(&used, old_name);
        push_step(
            cur,
            steps,
            CoreStepV3::AlphaRename {
                stmt_idx: *idx,
                new_name: tmp,
            },
        )?;
    }
}

fn try_commutativity_fixups(
    cur: &mut CoreProg,
    target: &CoreProg,
    steps: &mut Vec<CoreStepV3>,
) {
    let comm_rules = [AlgRule::GMulComm, AlgRule::NatMulComm, AlgRule::EqBoolComm];
    for idx in 0..cur.len() {
        if cur[idx] == target[idx] {
            continue;
        }
        for &rule in &comm_rules {
            let step = CoreStepV3::RewriteExprAt {
                stmt_idx: idx,
                rule,
            };
            if let Ok(next) = apply_step_v3(cur, &step) {
                if next[idx] == target[idx] {
                    *cur = next;
                    steps.push(step);
                    break;
                }
            }
        }
    }
}

/// Synthesize verified `real_steps: Vec<CoreStepV3>` proving `real_game ≡ ddh_real_composed`.
pub fn synthesize_real_steps(
    real_game: &CoreProg,
    ddh_real_composed: &CoreProg,
) -> Result<Vec<CoreStepV3>, String> {
    let mut base_cur = real_game.clone();
    let mut base_steps = Vec::new();
    normalize_lets_and_alg(&mut base_cur, &mut base_steps)?;

    if base_cur.len() != ddh_real_composed.len() {
        return Err(format!(
            "real_game ({} stmts after normalization) cannot match ddh_real_composed ({} stmts)",
            base_cur.len(),
            ddh_real_composed.len()
        ));
    }

    // Align statement kinds using SwapAdjacent (bubbling matching kinds into place).
    for i in 0..base_cur.len() {
        let want = stmt_kind(&ddh_real_composed[i]);
        if stmt_kind(&base_cur[i]) == want {
            continue;
        }
        let Some(j) = ((i + 1)..base_cur.len()).find(|&k| stmt_kind(&base_cur[k]) == want) else {
            return Err(format!(
                "cannot align statement kind at index {i}: expected {want:?}"
            ));
        };
        for k in (i..j).rev() {
            push_step(&mut base_cur, &mut base_steps, CoreStepV3::SwapAdjacent { stmt_idx: k })?;
        }
    }

    // Helper: try alpha-renaming + commutativity fixups from a candidate statement ordering.
    let finish = |mut cand: CoreProg, mut cand_steps: Vec<CoreStepV3>| -> Result<Vec<CoreStepV3>, String> {
        alpha_align_binders(&mut cand, ddh_real_composed, &mut cand_steps)?;
        try_commutativity_fixups(&mut cand, ddh_real_composed, &mut cand_steps);
        check_equiv_steps_v3(real_game, ddh_real_composed, &cand_steps)?;
        Ok(cand_steps)
    };

    if let Ok(ok_steps) = finish(base_cur.clone(), base_steps.clone()) {
        return Ok(ok_steps);
    }

    // If two adjacent independent same-kind samples (e.g., `SampleScalar sk; SampleScalar r`)
    // were paired in reverse order, try swapping each adjacent same-kind pair.
    for i in 0..base_cur.len().saturating_sub(1) {
        if stmt_kind(&base_cur[i]) == stmt_kind(&base_cur[i + 1])
            && matches!(
                base_cur[i],
                CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. }
            )
        {
            let mut alt_cur = base_cur.clone();
            let mut alt_steps = base_steps.clone();
            if push_step(&mut alt_cur, &mut alt_steps, CoreStepV3::SwapAdjacent { stmt_idx: i }).is_ok() {
                if let Ok(ok_steps) = finish(alt_cur, alt_steps) {
                    return Ok(ok_steps);
                }
            }
        }
    }

    Err(
        "could not synthesize a valid CoreV3 equivalence proof from real_game to ddh_real_composed"
            .to_string(),
    )
}

