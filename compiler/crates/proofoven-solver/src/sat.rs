//! Clean-room CDCL SAT solver with 2-watched literals, VSIDS, Luby restarts,
//! 1-UIP conflict analysis, and exact LRAT proof logging.

use serde::{Deserialize, Serialize};

use crate::lrat::{LratProof, LratStep};

/// DIMACS-style signed literal: positive = variable `1..=n`, negative = negated variable.
pub type Lit = i32;

/// A propositional formula in Conjunctive Normal Form (CNF).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct CnfFormula {
    /// Number of propositional variables (`1..=num_vars`).
    pub num_vars: usize,
    /// List of clauses (1-based IDs `1..=clauses.len()` in LRAT proofs).
    pub clauses: Vec<Vec<Lit>>,
}

impl CnfFormula {
    /// Evaluate the formula under a 0-indexed variable assignment
    /// (`assignment[v - 1]` is the Boolean value of variable `v`).
    pub fn eval(&self, assignment: &[bool]) -> bool {
        for clause in &self.clauses {
            let mut clause_sat = false;
            for &lit in clause {
                if lit == 0 || lit == i32::MIN {
                    return false;
                }
                let var = lit.unsigned_abs() as usize;
                let val = assignment.get(var.wrapping_sub(1)).copied().unwrap_or(false);
                if (lit > 0 && val) || (lit < 0 && !val) {
                    clause_sat = true;
                    break;
                }
            }
            if !clause_sat {
                return false;
            }
        }
        true
    }
}

/// Result of SAT solving.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SatResult {
    /// Satisfiable with a 0-indexed assignment (`model[v - 1]` for var `v in 1..=num_vars`),
    /// concretely verified against every clause in the input formula.
    Sat(Vec<bool>),
    /// Unsatisfiable with an independently verifiable LRAT proof.
    Unsat(LratProof),
    /// Solver hit its safety budget (`max_conflicts` or `max_decisions`).
    Unknown,
}

/// Resource budget configuration for the CDCL SAT solver.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolverConfig {
    pub max_conflicts: u64,
    pub max_decisions: u64,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self {
            max_conflicts: 200_000,
            max_decisions: 2_000_000,
        }
    }
}

/// Solve a CNF formula with default safety budgets.
pub fn solve_sat(formula: &CnfFormula) -> SatResult {
    solve_sat_with_config(formula, SolverConfig::default())
}

/// Solve a CNF formula with explicit safety budgets.
pub fn solve_sat_with_config(formula: &CnfFormula, config: SolverConfig) -> SatResult {
    for clause in &formula.clauses {
        for &lit in clause {
            if lit == 0 || lit == i32::MIN {
                return SatResult::Unknown;
            }
        }
    }
    let mut solver = CdclSolver::new(formula, config);
    let result = solver.solve();
    match result {
        SatResult::Sat(model) => {
            if formula.eval(&model) {
                SatResult::Sat(model)
            } else {
                // Defensive check: never return an unverified model.
                SatResult::Unknown
            }
        }
        other => other,
    }
}

#[derive(Debug, Clone)]
struct Clause {
    lrat_id: usize,
    lits: Vec<Lit>,
}

/// Binary max-heap over variables `1..=num_vars`, ordered by VSIDS activity.
struct VarHeap {
    heap: Vec<usize>,
    pos: Vec<usize>, // pos[var] = index in heap, or usize::MAX if absent
}

impl VarHeap {
    fn new(num_vars: usize) -> Self {
        let mut heap = Vec::with_capacity(num_vars);
        let mut pos = vec![usize::MAX; num_vars + 1];
        for (v, slot) in pos.iter_mut().enumerate().skip(1) {
            *slot = heap.len();
            heap.push(v);
        }
        Self { heap, pos }
    }

    fn contains(&self, v: usize) -> bool {
        self.pos[v] != usize::MAX
    }

    fn insert(&mut self, v: usize, activity: &[f64]) {
        if !self.contains(v) {
            let idx = self.heap.len();
            self.heap.push(v);
            self.pos[v] = idx;
            self.sift_up(idx, activity);
        }
    }

    fn bump(&mut self, v: usize, activity: &[f64]) {
        if self.contains(v) {
            let idx = self.pos[v];
            self.sift_up(idx, activity);
        }
    }

    fn pop(&mut self, activity: &[f64]) -> Option<usize> {
        let first = *self.heap.first()?;
        let last = self.heap.pop()?;
        self.pos[first] = usize::MAX;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            self.sift_down(0, activity);
        }
        Some(first)
    }

    fn sift_up(&mut self, mut idx: usize, activity: &[f64]) {
        let v = self.heap[idx];
        let act_v = activity[v];
        while idx > 0 {
            let parent = (idx - 1) >> 1;
            let pv = self.heap[parent];
            if act_v > activity[pv] {
                self.heap[idx] = pv;
                self.pos[pv] = idx;
                idx = parent;
            } else {
                break;
            }
        }
        self.heap[idx] = v;
        self.pos[v] = idx;
    }

    fn sift_down(&mut self, mut idx: usize, activity: &[f64]) {
        let len = self.heap.len();
        let v = self.heap[idx];
        let act_v = activity[v];
        loop {
            let left = (idx << 1) + 1;
            if left >= len {
                break;
            }
            let right = left + 1;
            let best = if right < len && activity[self.heap[right]] > activity[self.heap[left]] {
                right
            } else {
                left
            };
            let bv = self.heap[best];
            if activity[bv] > act_v {
                self.heap[idx] = bv;
                self.pos[bv] = idx;
                idx = best;
            } else {
                break;
            }
        }
        self.heap[idx] = v;
        self.pos[v] = idx;
    }
}

/// 0-indexed Luby sequence: 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...
fn luby(mut i: u64) -> u64 {
    let mut size = 1u64;
    let mut seq = 0u32;
    while size < i + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != i {
        size = (size - 1) >> 1;
        seq -= 1;
        i %= size;
    }
    1u64 << seq
}

struct CdclSolver {
    num_vars: usize,
    config: SolverConfig,
    clauses: Vec<Clause>,
    next_lrat_id: usize,
    proof_steps: Vec<LratStep>,

    // 2-watched literals: indexed by lit_idx(lit) in 0..(2 * num_vars).
    watches: Vec<Vec<usize>>,

    // Variable state (1-indexed: 1..=num_vars).
    assigns: Vec<i8>,         // 0 = unassigned, 1 = true, -1 = false
    level: Vec<usize>,        // decision level at which var was assigned
    reason: Vec<Option<usize>>, // clause index that propagated var (None for decisions)
    trail_pos: Vec<usize>,    // index in `trail`
    saved_phase: Vec<bool>,   // phase saving

    // Trail & propagation queue.
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,

    // VSIDS activity & heap.
    activity: Vec<f64>,
    var_inc: f64,
    var_decay: f64,
    order_heap: VarHeap,

    // Reusable scratch buffers for conflict analysis.
    seen: Vec<bool>,
    l0_seen: Vec<bool>,

    // Early UNSAT detected during clause ingestion.
    initial_unsat: bool,
}

impl CdclSolver {
    fn new(formula: &CnfFormula, config: SolverConfig) -> Self {
        let mut num_vars = formula.num_vars;
        for clause in &formula.clauses {
            for &lit in clause {
                if lit != 0 && lit != i32::MIN {
                    num_vars = num_vars.max(lit.unsigned_abs() as usize);
                }
            }
        }

        let next_lrat_id = formula.clauses.len() + 1;
        let mut solver = Self {
            num_vars,
            config,
            clauses: Vec::with_capacity(formula.clauses.len() + 64),
            next_lrat_id,
            proof_steps: Vec::new(),
            watches: vec![Vec::new(); 2 * num_vars],
            assigns: vec![0; num_vars + 1],
            level: vec![0; num_vars + 1],
            reason: vec![None; num_vars + 1],
            trail_pos: vec![0; num_vars + 1],
            saved_phase: vec![false; num_vars + 1],
            trail: Vec::with_capacity(num_vars),
            trail_lim: Vec::new(),
            qhead: 0,
            activity: vec![0.0; num_vars + 1],
            var_inc: 1.0,
            var_decay: 0.95,
            order_heap: VarHeap::new(num_vars),
            seen: vec![false; num_vars + 1],
            l0_seen: vec![false; num_vars + 1],
            initial_unsat: false,
        };

        // Ingest original clauses with exact 1-based LRAT IDs 1..=m.
        for (idx, raw_clause) in formula.clauses.iter().enumerate() {
            let lrat_id = idx + 1;
            if solver.initial_unsat {
                break;
            }
            solver.add_original_clause(lrat_id, raw_clause);
        }

        solver
    }

    #[inline]
    fn lit_idx(lit: Lit) -> usize {
        let var = lit.unsigned_abs() as usize;
        debug_assert!(var >= 1);
        let base = (var - 1) << 1;
        if lit > 0 { base } else { base | 1 }
    }

    #[inline]
    fn lit_val(&self, lit: Lit) -> i8 {
        let var = lit.unsigned_abs() as usize;
        let v = self.assigns[var];
        if lit > 0 { v } else { -v }
    }

    #[inline]
    fn current_level(&self) -> usize {
        self.trail_lim.len()
    }

    fn enqueue(&mut self, lit: Lit, reason: Option<usize>) {
        let var = lit.unsigned_abs() as usize;
        debug_assert_eq!(self.assigns[var], 0);
        self.assigns[var] = if lit > 0 { 1 } else { -1 };
        self.level[var] = self.current_level();
        self.reason[var] = reason;
        self.trail_pos[var] = self.trail.len();
        self.saved_phase[var] = lit > 0;
        self.trail.push(lit);
    }

    fn add_original_clause(&mut self, lrat_id: usize, raw_clause: &[Lit]) {
        // Deduplicate literals and check for tautology.
        let mut lits = Vec::with_capacity(raw_clause.len());
        for &lit in raw_clause {
            if lit == 0 || lit == i32::MIN {
                // Invalid literal; never silently drop it (which could corrupt LRAT IDs).
                return;
            }
            if lits.contains(&-lit) {
                // Tautological clause: always satisfied, skip adding to solver.
                return;
            }
            if !lits.contains(&lit) {
                lits.push(lit);
            }
        }

        if lits.is_empty() {
            // Original empty clause -> immediate UNSAT!
            self.emit_empty_clause(vec![lrat_id]);
            self.initial_unsat = true;
            return;
        }

        if lits.len() == 1 {
            let u = lits[0];
            let c_idx = self.clauses.len();
            self.clauses.push(Clause { lrat_id, lits });
            match self.lit_val(u) {
                0 => self.enqueue(u, Some(c_idx)),
                1 => {} // already satisfied at level 0
                -1 => {
                    // Level-0 conflict with unit clause `c_idx`.
                    let hints = self.build_level0_conflict_hints(c_idx);
                    self.emit_empty_clause(hints);
                    self.initial_unsat = true;
                }
                _ => unreachable!(),
            }
            return;
        }

        // Clause of length >= 2: attach 2-watched literals.
        // Note: some literals may already be assigned at level 0; we still
        // check if the clause is already falsified or unit under current level-0 trail
        // by reordering an unassigned/true literal to positions 0 and 1 if possible.
        let mut first_non_false = None;
        let mut second_non_false = None;
        for (i, &lit) in lits.iter().enumerate() {
            if self.lit_val(lit) != -1 {
                if first_non_false.is_none() {
                    first_non_false = Some(i);
                } else if second_non_false.is_none() {
                    second_non_false = Some(i);
                    break;
                }
            }
        }

        let c_idx = self.clauses.len();
        match (first_non_false, second_non_false) {
            (None, _) => {
                // All literals already false at level 0 -> immediate level-0 conflict.
                self.clauses.push(Clause { lrat_id, lits });
                let hints = self.build_level0_conflict_hints(c_idx);
                self.emit_empty_clause(hints);
                self.initial_unsat = true;
            }
            (Some(i0), None) => {
                // Only one non-false literal: if unassigned, unit propagate at level 0!
                lits.swap(0, i0);
                let u = lits[0];
                let w0 = Self::lit_idx(lits[0]);
                let w1 = Self::lit_idx(lits[1]);
                self.clauses.push(Clause { lrat_id, lits });
                self.watches[w0].push(c_idx);
                self.watches[w1].push(c_idx);
                if self.lit_val(u) == 0 {
                    self.enqueue(u, Some(c_idx));
                }
            }
            (Some(i0), Some(i1)) => {
                // Ensure positions 0 and 1 hold the two non-false literals.
                lits.swap(0, i0);
                let i1 = if i1 == 0 { i0 } else { i1 };
                lits.swap(1, i1);
                let w0 = Self::lit_idx(lits[0]);
                let w1 = Self::lit_idx(lits[1]);
                self.clauses.push(Clause { lrat_id, lits });
                self.watches[w0].push(c_idx);
                self.watches[w1].push(c_idx);
            }
        }
    }

    fn emit_step(&mut self, clause: Vec<Lit>, hints: Vec<usize>) -> usize {
        let id = self.next_lrat_id;
        self.next_lrat_id += 1;
        self.proof_steps.push(LratStep { id, clause, hints });
        id
    }

    fn emit_empty_clause(&mut self, hints: Vec<usize>) {
        self.emit_step(Vec::new(), hints);
    }

    /// Boolean Constraint Propagation (BCP) using 2-watched literals.
    /// Returns `Some(conflict_clause_idx)` on conflict, or `None`.
    fn propagate(&mut self) -> Option<usize> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = -p;
            let w_idx = Self::lit_idx(false_lit);

            // Take watch list to iterate cleanly without borrow conflicts.
            let mut wlist = std::mem::take(&mut self.watches[w_idx]);
            let mut i = 0;
            let mut j = 0;
            let mut confl = None;

            while i < wlist.len() {
                let c_idx = wlist[i];
                i += 1;

                // Ensure `false_lit` is at `lits[1]`.
                if self.clauses[c_idx].lits[0] == false_lit {
                    self.clauses[c_idx].lits.swap(0, 1);
                }

                let first = self.clauses[c_idx].lits[0];
                if self.lit_val(first) == 1 {
                    // Clause is already satisfied.
                    wlist[j] = c_idx;
                    j += 1;
                    continue;
                }

                // Look for a replacement watch in `lits[2..]`.
                let mut found_replacement = None;
                for k in 2..self.clauses[c_idx].lits.len() {
                    let lit = self.clauses[c_idx].lits[k];
                    if self.lit_val(lit) != -1 {
                        found_replacement = Some((k, lit));
                        break;
                    }
                }

                if let Some((k, new_watch)) = found_replacement {
                    self.clauses[c_idx].lits.swap(1, k);
                    let new_w_idx = Self::lit_idx(new_watch);
                    self.watches[new_w_idx].push(c_idx);
                    continue;
                }

                // No replacement found: keep watch on `false_lit`.
                wlist[j] = c_idx;
                j += 1;

                if self.lit_val(first) == -1 {
                    // Conflict! Preserve remaining watches and abort BCP.
                    confl = Some(c_idx);
                    while i < wlist.len() {
                        wlist[j] = wlist[i];
                        i += 1;
                        j += 1;
                    }
                    break;
                } else {
                    // Unit propagation!
                    self.enqueue(first, Some(c_idx));
                }
            }

            wlist.truncate(j);
            // Append any newly added watches on `w_idx` (if any) back cleanly.
            if self.watches[w_idx].is_empty() {
                self.watches[w_idx] = wlist;
            } else {
                wlist.extend_from_slice(&self.watches[w_idx]);
                self.watches[w_idx] = wlist;
            }

            if confl.is_some() {
                self.qhead = self.trail.len();
                return confl;
            }
        }
        None
    }

    /// Collect the transitive dependency cone of level-0 variables in `seeds`
    /// and return their reason clause LRAT IDs in ascending chronological trail order.
    fn collect_level0_hints(&mut self, seeds: &[usize]) -> Vec<usize> {
        let mut stack: Vec<usize> = Vec::new();
        let mut collected: Vec<usize> = Vec::new();

        for &v in seeds {
            if !self.l0_seen[v] {
                self.l0_seen[v] = true;
                stack.push(v);
                collected.push(v);
            }
        }

        while let Some(v) = stack.pop() {
            if let Some(c_idx) = self.reason[v] {
                let len = self.clauses[c_idx].lits.len();
                for k in 0..len {
                    let lit = self.clauses[c_idx].lits[k];
                    let u = lit.unsigned_abs() as usize;
                    if u != v && !self.l0_seen[u] {
                        debug_assert_eq!(self.level[u], 0);
                        self.l0_seen[u] = true;
                        stack.push(u);
                        collected.push(u);
                    }
                }
            }
        }

        // Clear `l0_seen` marks.
        for &v in &collected {
            self.l0_seen[v] = false;
        }

        // Sort by ascending trail position so every reason clause is strictly unit in RUP order.
        collected.sort_unstable_by_key(|&v| self.trail_pos[v]);

        let mut hints = Vec::with_capacity(collected.len());
        for v in collected {
            if let Some(c_idx) = self.reason[v] {
                hints.push(self.clauses[c_idx].lrat_id);
            }
        }
        hints
    }

    /// Build exact LRAT hints for a conflict at decision level 0.
    fn build_level0_conflict_hints(&mut self, confl_idx: usize) -> Vec<usize> {
        let seeds: Vec<usize> = self.clauses[confl_idx]
            .lits
            .iter()
            .map(|&lit| lit.unsigned_abs() as usize)
            .collect();
        let mut hints = self.collect_level0_hints(&seeds);
        hints.push(self.clauses[confl_idx].lrat_id);
        hints
    }

    fn bump_var_activity(&mut self, var: usize) {
        self.activity[var] += self.var_inc;
        if self.activity[var] > 1e100 {
            for a in &mut self.activity[1..] {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        self.order_heap.bump(var, &self.activity);
    }

    fn decay_var_activity(&mut self) {
        self.var_inc /= self.var_decay;
    }

    /// 1-UIP conflict analysis at `current_level() > 0`.
    /// Returns `(learned_clause, backtrack_level, exact_lrat_hints)`.
    fn analyze(&mut self, mut confl_idx: usize) -> Option<(Vec<Lit>, usize, Vec<usize>)> {
        let dl = self.current_level();
        debug_assert!(dl > 0);

        // Slot 0 reserved for the negated UIP literal.
        let mut learned: Vec<Lit> = vec![0];
        let mut res_chain: Vec<usize> = Vec::new();
        let mut l0_seeds: Vec<usize> = Vec::new();
        let mut seen_vars: Vec<usize> = Vec::new();

        let mut path_c = 0usize;
        let mut trail_idx = self.trail.len();
        let mut p_opt: Option<Lit> = None;

        loop {
            res_chain.push(self.clauses[confl_idx].lrat_id);
            let clause_len = self.clauses[confl_idx].lits.len();
            for k in 0..clause_len {
                let q = self.clauses[confl_idx].lits[k];
                let var = q.unsigned_abs() as usize;
                if let Some(p) = p_opt
                    && var == p.unsigned_abs() as usize
                {
                    continue;
                }
                if !self.seen[var] {
                    self.seen[var] = true;
                    seen_vars.push(var);
                    self.bump_var_activity(var);

                    let lv = self.level[var];
                    if lv == 0 {
                        l0_seeds.push(var);
                    } else if lv == dl {
                        path_c += 1;
                    } else {
                        learned.push(q);
                    }
                }
            }

            // Walk backwards along the trail to find the next seen literal at level `dl`.
            let next_p = loop {
                trail_idx -= 1;
                let lit = self.trail[trail_idx];
                if self.seen[lit.unsigned_abs() as usize] {
                    break lit;
                }
            };

            let var = next_p.unsigned_abs() as usize;
            self.seen[var] = false;
            path_c -= 1;

            if path_c == 0 {
                // `next_p` is the 1-UIP!
                learned[0] = -next_p;
                break;
            }

            p_opt = Some(next_p);
            let Some(reason_idx) = self.reason[var] else {
                for v in seen_vars {
                    self.seen[v] = false;
                }
                return None;
            };
            confl_idx = reason_idx;
        }

        // Clear all `seen` marks.
        for v in seen_vars {
            self.seen[v] = false;
        }

        // Compute backtrack level and place a literal from `bt_level` at index 1.
        let bt_level = if learned.len() == 1 {
            0
        } else {
            let mut max_i = 1;
            let mut max_lv = self.level[learned[1].unsigned_abs() as usize];
            for i in 2..learned.len() {
                let lv = self.level[learned[i].unsigned_abs() as usize];
                if lv > max_lv {
                    max_lv = lv;
                    max_i = i;
                }
            }
            learned.swap(1, max_i);
            max_lv
        };

        // Construct exact LRAT RUP hints:
        // 1. Level-0 dependency cone in ascending trail order.
        // 2. Resolution chain in reverse order (from earliest resolved reason to conflict clause).
        let mut hints = self.collect_level0_hints(&l0_seeds);
        hints.extend(res_chain.into_iter().rev());

        Some((learned, bt_level, hints))
    }

    fn backtrack(&mut self, target_level: usize) {
        if self.current_level() <= target_level {
            return;
        }
        let target_trail_len = self.trail_lim[target_level];
        while self.trail.len() > target_trail_len {
            let Some(lit) = self.trail.pop() else {
                break;
            };
            let var = lit.unsigned_abs() as usize;
            self.assigns[var] = 0;
            self.reason[var] = None;
            self.order_heap.insert(var, &self.activity);
        }
        self.qhead = self.trail.len();
        self.trail_lim.truncate(target_level);
    }

    fn pick_branch_lit(&mut self) -> Option<Lit> {
        while let Some(var) = self.order_heap.pop(&self.activity) {
            if self.assigns[var] == 0 {
                let lit = if self.saved_phase[var] {
                    var as Lit
                } else {
                    -(var as Lit)
                };
                return Some(lit);
            }
        }
        None
    }

    fn solve(&mut self) -> SatResult {
        if self.initial_unsat {
            return SatResult::Unsat(LratProof {
                steps: std::mem::take(&mut self.proof_steps),
            });
        }

        let mut conflicts = 0u64;
        let mut decisions = 0u64;
        let mut restart_index = 0u64;
        let mut conflicts_since_restart = 0u64;
        let restart_base = 100u64;
        let mut next_restart = luby(restart_index) * restart_base;

        loop {
            if let Some(confl_idx) = self.propagate() {
                conflicts += 1;
                conflicts_since_restart += 1;

                if self.current_level() == 0 {
                    let hints = self.build_level0_conflict_hints(confl_idx);
                    self.emit_empty_clause(hints);
                    return SatResult::Unsat(LratProof {
                        steps: std::mem::take(&mut self.proof_steps),
                    });
                }

                if conflicts >= self.config.max_conflicts {
                    return SatResult::Unknown;
                }

                let Some((learned, bt_level, hints)) = self.analyze(confl_idx) else {
                    return SatResult::Unknown;
                };
                let lrat_id = self.emit_step(learned.clone(), hints);

                self.backtrack(bt_level);

                let uip_lit = learned[0];
                let c_idx = self.clauses.len();
                if learned.len() == 1 {
                    self.clauses.push(Clause {
                        lrat_id,
                        lits: learned,
                    });
                    self.enqueue(uip_lit, Some(c_idx));
                } else {
                    let w0 = Self::lit_idx(learned[0]);
                    let w1 = Self::lit_idx(learned[1]);
                    self.clauses.push(Clause {
                        lrat_id,
                        lits: learned,
                    });
                    self.watches[w0].push(c_idx);
                    self.watches[w1].push(c_idx);
                    self.enqueue(uip_lit, Some(c_idx));
                }

                self.decay_var_activity();
            } else {
                // No conflict: check restart policy.
                if conflicts_since_restart >= next_restart && self.current_level() > 0 {
                    self.backtrack(0);
                    conflicts_since_restart = 0;
                    restart_index += 1;
                    next_restart = luby(restart_index) * restart_base;
                }

                match self.pick_branch_lit() {
                    Some(lit) => {
                        decisions += 1;
                        if decisions > self.config.max_decisions {
                            return SatResult::Unknown;
                        }
                        self.trail_lim.push(self.trail.len());
                        self.enqueue(lit, None);
                    }
                    None => {
                        // All variables assigned without conflict -> SAT!
                        let model: Vec<bool> = self.assigns[1..=self.num_vars]
                            .iter()
                            .map(|&v| v == 1)
                            .collect();
                        return SatResult::Sat(model);
                    }
                }
            }
        }
    }
}
