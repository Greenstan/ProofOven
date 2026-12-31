//! Relational Stateful-Frame Fact Store (Datalog-style predicates across `egg` saturation rounds).
//!
//! Tracks `fresh(var)`, `disjoint(dom(T1), dom(T2))`, `indep(x, y)`, and `pure(expr)` along with
//! negative/invalidation facts (`reused`, `overlap`, `dependent`, `impure`) so relational rewrite
//! rules ONLY fire when their side-conditions are provably derived in the fact store and NEVER
//! fire when a key is reused, domains overlap, variables are dependent, or expressions are impure.

use crate::lang::{root_id, subtree_free_vars, subtree_var_counts, CryptoAnalysis, CryptoLang};
use egg::{EGraph, Id, Language, RecExpr, Symbol};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Individual relational fact in the stateful-frame Datalog store.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RelationalFact {
    /// `fresh(var)`: variable is freshly sampled / linear-use and not reused.
    Fresh(String),
    /// `reused(var)`: variable is reused or aliased (strictly invalidates `fresh(var)`).
    Reused(String),
    /// `disjoint(dom(t1), dom(t2))`: table/oracle domains `t1` and `t2` are provably disjoint.
    Disjoint(String, String),
    /// `overlap(dom(t1), dom(t2))`: table/oracle domains `t1` and `t2` overlap (invalidates `disjoint`).
    Overlap(String, String),
    /// `indep(x, y)`: variables/handles `x` and `y` are independent.
    Indep(String, String),
    /// `dependent(x, y)`: `x` depends on `y` (strictly invalidates `indep(x, y)`).
    Dependent(String, String),
    /// `pure(expr)`: expression/symbol has no observable side effects (no oracle/table mutation).
    Pure(String),
    /// `impure(expr)`: expression/symbol performs stateful/oracle effects (invalidates `pure`).
    Impure(String),
}

fn canon_pair(a: Symbol, b: Symbol) -> (Symbol, Symbol) {
    if a.as_str() <= b.as_str() {
        (a, b)
    } else {
        (b, a)
    }
}

/// Returns `true` if `node` performs observable state, oracle, or probabilistic side-effects.
pub fn is_effectful_node(node: &CryptoLang) -> bool {
    matches!(
        node,
        CryptoLang::RO(_)
            | CryptoLang::LazyRO(_)
            | CryptoLang::EagerRO(_)
            | CryptoLang::Presample(_)
            | CryptoLang::IndepRO(_)
            | CryptoLang::RoRepeat(_)
            | CryptoLang::RoDomSep(_)
            | CryptoLang::TablePut(_)
            | CryptoLang::RoCommit(_)
            | CryptoLang::PresampleVal(_)
            | CryptoLang::TapeRead(_)
            | CryptoLang::TapeNext(_)
            | CryptoLang::TapeStep(_)
            | CryptoLang::RoReprogram(_)
            | CryptoLang::RoLookup(_)
            | CryptoLang::ItreeReject(_)
            | CryptoLang::ItreeBranch(_)
            | CryptoLang::SimPerm(_)
            | CryptoLang::LazyPerm(_)
            | CryptoLang::Sample(_)
            | CryptoLang::AeadEnc(_)
            | CryptoLang::KemEncaps(_)
            | CryptoLang::TdpEval(_)
            | CryptoLang::GameLet(_)
            | CryptoLang::EffectBind(_)
            | CryptoLang::OpaqueCall(_)
    )
}

/// Bounded, deterministic Datalog-style relational fact store synchronized with `egg` e-graphs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelationalFactStore {
    fresh: BTreeSet<Symbol>,
    reused: BTreeSet<Symbol>,
    disjoint: BTreeSet<(Symbol, Symbol)>,
    overlap: BTreeSet<(Symbol, Symbol)>,
    indep: BTreeSet<(Symbol, Symbol)>,
    dependent: BTreeSet<(Symbol, Symbol)>,
    pure_exprs: BTreeSet<String>,
    pub(crate) impure_exprs: BTreeSet<String>,
    pure_eclasses: BTreeSet<Id>,
    impure_eclasses: BTreeSet<Id>,
    /// Number of Datalog saturation rounds executed.
    pub rounds_saturated: usize,
    /// Hard ceiling on total stored facts to prevent memory blowup.
    pub max_facts: usize,
}

impl Default for RelationalFactStore {
    fn default() -> Self {
        Self::new()
    }
}

impl RelationalFactStore {
    /// Create an empty relational fact store with a default ceiling of 16,384 facts.
    pub fn new() -> Self {
        Self {
            fresh: BTreeSet::new(),
            reused: BTreeSet::new(),
            disjoint: BTreeSet::new(),
            overlap: BTreeSet::new(),
            indep: BTreeSet::new(),
            dependent: BTreeSet::new(),
            pure_exprs: BTreeSet::new(),
            impure_exprs: BTreeSet::new(),
            pure_eclasses: BTreeSet::new(),
            impure_eclasses: BTreeSet::new(),
            rounds_saturated: 0,
            max_facts: 16_384,
        }
    }

    /// Create a relational fact store with an explicit `max_facts` ceiling.
    pub fn with_max_facts(max_facts: usize) -> Self {
        let mut s = Self::new();
        s.max_facts = max_facts.max(16);
        s
    }

    /// Total number of logical facts currently stored.
    pub fn total_facts(&self) -> usize {
        self.fresh.len()
            + self.reused.len()
            + self.disjoint.len()
            + self.overlap.len()
            + self.indep.len()
            + self.dependent.len()
            + self.pure_exprs.len()
            + self.impure_exprs.len()
    }

    /// Deterministic memory estimate in bytes (for `max_mem_bytes` ceiling enforcement).
    pub fn estimated_mem_bytes(&self) -> usize {
        let sym_sets = (self.fresh.len() + self.reused.len()) * 24;
        let pair_sets =
            (self.disjoint.len() + self.overlap.len() + self.indep.len() + self.dependent.len())
                * 40;
        let str_sets: usize = self
            .pure_exprs
            .iter()
            .chain(self.impure_exprs.iter())
            .map(|s| 32 + s.len())
            .sum();
        let eclass_sets = (self.pure_eclasses.len() + self.impure_eclasses.len()) * 16;
        256 + sym_sets + pair_sets + str_sets + eclass_sets
    }

    /// Insert a single `RelationalFact` into the store.
    pub fn assert_fact(&mut self, fact: RelationalFact) -> &mut Self {
        match fact {
            RelationalFact::Fresh(v) => self.assert_fresh(&v),
            RelationalFact::Reused(v) => self.assert_reused(&v),
            RelationalFact::Disjoint(t1, t2) => self.assert_disjoint(&t1, &t2),
            RelationalFact::Overlap(t1, t2) => self.assert_overlap(&t1, &t2),
            RelationalFact::Indep(x, y) => self.assert_indep(&x, &y),
            RelationalFact::Dependent(x, y) => self.assert_dependent(&x, &y),
            RelationalFact::Pure(e) => self.assert_pure(&e),
            RelationalFact::Impure(e) => self.assert_impure(&e),
        }
    }

    /// Assert `fresh(var)` (ignored if `reused(var)` is already recorded).
    pub fn assert_fresh(&mut self, var: &str) -> &mut Self {
        let sym = Symbol::from(var.trim());
        if !self.reused.contains(&sym) && self.total_facts() < self.max_facts {
            self.fresh.insert(sym);
        }
        self
    }

    /// Assert `reused(var)` — strictly revokes `fresh(var)`.
    /// Negative invalidation facts are soundness-critical and are never dropped at `max_facts`.
    pub fn assert_reused(&mut self, var: &str) -> &mut Self {
        let sym = Symbol::from(var.trim());
        self.fresh.remove(&sym);
        self.reused.insert(sym);
        self
    }

    /// Assert `disjoint(dom(t1), dom(t2))` (symmetric; ignored if `t1 == t2` or `overlap`).
    pub fn assert_disjoint(&mut self, t1: &str, t2: &str) -> &mut Self {
        let s1 = Symbol::from(t1.trim());
        let s2 = Symbol::from(t2.trim());
        if s1 == s2 {
            return self;
        }
        let pair = canon_pair(s1, s2);
        if !self.overlap.contains(&pair) && self.total_facts() < self.max_facts {
            self.disjoint.insert(pair);
        }
        self
    }

    /// Assert `overlap(dom(t1), dom(t2))` — strictly revokes `disjoint(dom(t1), dom(t2))`.
    /// Negative invalidation facts are soundness-critical and are never dropped at `max_facts`.
    pub fn assert_overlap(&mut self, t1: &str, t2: &str) -> &mut Self {
        let s1 = Symbol::from(t1.trim());
        let s2 = Symbol::from(t2.trim());
        let pair = canon_pair(s1, s2);
        self.disjoint.remove(&pair);
        self.overlap.insert(pair);
        self
    }

    /// Assert `indep(x, y)` (symmetric; ignored if `x == y` or `dependent`).
    pub fn assert_indep(&mut self, x: &str, y: &str) -> &mut Self {
        let sx = Symbol::from(x.trim());
        let sy = Symbol::from(y.trim());
        if sx == sy {
            return self;
        }
        let pair = canon_pair(sx, sy);
        if !self.dependent.contains(&pair) && self.total_facts() < self.max_facts {
            self.indep.insert(pair);
        }
        self
    }

    /// Assert `dependent(x, y)` — strictly revokes `indep(x, y)`.
    /// Negative invalidation facts are soundness-critical and are never dropped at `max_facts`.
    pub fn assert_dependent(&mut self, x: &str, y: &str) -> &mut Self {
        let sx = Symbol::from(x.trim());
        let sy = Symbol::from(y.trim());
        let pair = canon_pair(sx, sy);
        self.indep.remove(&pair);
        self.dependent.insert(pair);
        self
    }

    /// Assert `pure(expr)` (ignored if `impure(expr)` is already recorded).
    pub fn assert_pure(&mut self, expr: &str) -> &mut Self {
        let key = expr.trim().to_string();
        if !self.impure_exprs.contains(&key) && self.total_facts() < self.max_facts {
            self.pure_exprs.insert(key);
        }
        self
    }

    /// Assert `impure(expr)` — strictly revokes `pure(expr)`.
    /// Negative invalidation facts are soundness-critical and are never dropped at `max_facts`.
    pub fn assert_impure(&mut self, expr: &str) -> &mut Self {
        let key = expr.trim().to_string();
        self.pure_exprs.remove(&key);
        self.impure_exprs.insert(key);
        self
    }

    /// Query `fresh(var)` (returns `false` if `reused(var)` holds).
    pub fn is_fresh(&self, var: Symbol) -> bool {
        self.fresh.contains(&var) && !self.reused.contains(&var)
    }

    /// Query `reused(var)`.
    pub fn is_reused(&self, var: Symbol) -> bool {
        self.reused.contains(&var)
    }

    /// Query `disjoint(dom(t1), dom(t2))` (strictly `false` if `t1 == t2` or overlapping).
    pub fn are_disjoint(&self, t1: Symbol, t2: Symbol) -> bool {
        if t1 == t2 {
            return false;
        }
        let pair = canon_pair(t1, t2);
        self.disjoint.contains(&pair) && !self.overlap.contains(&pair)
    }

    /// Query `indep(x, y)` (strictly `false` if `x == y` or dependent).
    pub fn are_indep(&self, x: Symbol, y: Symbol) -> bool {
        if x == y {
            return false;
        }
        let pair = canon_pair(x, y);
        self.indep.contains(&pair) && !self.dependent.contains(&pair)
    }

    /// Query whether `x` is provably independent of every variable in `vars`.
    pub fn is_indep_of_vars(&self, x: Symbol, vars: &BTreeSet<Symbol>) -> bool {
        if self.is_reused(x) {
            return false;
        }
        for &v in vars {
            if v == x {
                return false;
            }
            if !self.are_indep(x, v) {
                return false;
            }
        }
        // If `vars` is empty (closed pure body), require `x` to not be marked dependent on anything
        // or be fresh/independent.
        if vars.is_empty() {
            return self.is_fresh(x)
                || !self.dependent.iter().any(|(a, b)| *a == x || *b == x);
        }
        true
    }

    /// Query `pure(expr)` by string key.
    pub fn is_pure_str(&self, expr: &str) -> bool {
        let key = expr.trim();
        self.pure_exprs.contains(key) && !self.impure_exprs.contains(key)
    }

    /// Query whether a concrete `RecExpr<CryptoLang>` subtree rooted at `id` is pure.
    pub fn is_pure_subtree(&self, expr: &RecExpr<CryptoLang>, id: Id) -> bool {
        let mut stack = vec![id];
        while let Some(cur) = stack.pop() {
            let node = &expr[cur];
            if is_effectful_node(node) {
                return false;
            }
            if let CryptoLang::Symbol(sym) = node {
                if self.impure_exprs.contains(sym.as_str()) {
                    return false;
                }
            }
            for &child in node.children() {
                stack.push(child);
            }
        }
        let sub_str = crate::lang::extract_subtree(expr, id).to_string();
        !self.impure_exprs.contains(&sub_str)
    }

    /// Query whether an e-class in `egraph` is provably pure (union-sound: `false` if ANY node
    /// in the e-class is effectful, references an impure symbol, or has an impure child).
    pub fn is_pure_eclass(&self, egraph: &EGraph<CryptoLang, CryptoAnalysis>, id: Id) -> bool {
        let cid = egraph.find(id);
        if egraph[cid].data.has_effect || self.impure_eclasses.contains(&cid) {
            return false;
        }
        if self.impure_exprs.is_empty() || self.pure_eclasses.contains(&cid) {
            return true;
        }
        // Only walk if `impure_exprs` was populated after e-graph construction and not yet synced.
        let mut visited = BTreeSet::new();
        self.check_eclass_pure_rec(egraph, cid, &mut visited)
    }

    fn check_eclass_pure_rec(
        &self,
        egraph: &EGraph<CryptoLang, CryptoAnalysis>,
        id: Id,
        visited: &mut BTreeSet<Id>,
    ) -> bool {
        let cid = egraph.find(id);
        if self.impure_eclasses.contains(&cid) {
            return false;
        }
        if self.pure_eclasses.contains(&cid) {
            return true;
        }
        if !visited.insert(cid) {
            return true;
        }
        for node in &egraph[cid].nodes {
            if is_effectful_node(node) {
                return false;
            }
            if let CryptoLang::Symbol(sym) = node {
                if self.impure_exprs.contains(sym.as_str()) {
                    return false;
                }
            }
            for &child in node.children() {
                if !self.check_eclass_pure_rec(egraph, child, visited) {
                    return false;
                }
            }
        }
        true
    }

    /// Run Datalog fixpoint derivation rules to saturation (bounded by `max_facts`).
    ///
    /// Rules:
    /// 1. Invalidation priority: `reused(v) => !fresh(v)`, `overlap(a,b) => !disjoint(a,b)`,
    ///    `dependent(a,b) => !indep(a,b)`, `impure(e) => !pure(e)`.
    /// 2. Fresh-pair independence: `fresh(x) ∧ fresh(y) ∧ x != y ∧ ¬dependent(x, y) => indep(x, y)`.
    /// 3. Fresh-pure independence: `fresh(x) ∧ pure(y) ∧ x != y ∧ ¬dependent(x, y) => indep(x, y)`.
    /// 4. Disjoint-domain independence: `disjoint(t1, t2) ∧ ¬dependent(t1, t2) => indep(t1, t2)`.
    ///
    /// Returns the number of newly derived facts.
    pub fn saturate_datalog(&mut self) -> usize {
        let mut total_added = 0usize;
        // Phase 1: transitive closure of `dependent` (soundness-critical negative facts),
        // then enforce strict negative invalidation priority.
        loop {
            let dep_vec: Vec<(Symbol, Symbol)> = self.dependent.iter().copied().collect();
            let mut new_deps: Vec<(Symbol, Symbol)> = Vec::new();
            for &(a, b) in &dep_vec {
                for &(c, d) in &dep_vec {
                    let cand = if b == c && a != d {
                        Some(canon_pair(a, d))
                    } else if b == d && a != c {
                        Some(canon_pair(a, c))
                    } else if a == c && b != d {
                        Some(canon_pair(b, d))
                    } else if a == d && b != c {
                        Some(canon_pair(b, c))
                    } else {
                        None
                    };
                    if let Some(p) = cand {
                        if !self.dependent.contains(&p) {
                            new_deps.push(p);
                        }
                    }
                }
            }
            if new_deps.is_empty() {
                break;
            }
            for p in new_deps {
                self.dependent.insert(p);
            }
        }
        for sym in &self.reused {
            self.fresh.remove(sym);
        }
        for pair in &self.overlap {
            self.disjoint.remove(pair);
        }
        for pair in &self.dependent {
            self.indep.remove(pair);
        }
        for imp in &self.impure_exprs {
            self.pure_exprs.remove(imp);
        }

        // Phase 2: fixpoint derivation loop.
        loop {
            let mut new_indep: Vec<(Symbol, Symbol)> = Vec::new();
            let fresh_vec: Vec<Symbol> = self.fresh.iter().copied().collect();

            // Rule 2: fresh(x) ∧ fresh(y) ∧ x != y => indep(x, y)
            for i in 0..fresh_vec.len() {
                for j in (i + 1)..fresh_vec.len() {
                    let pair = canon_pair(fresh_vec[i], fresh_vec[j]);
                    if !self.dependent.contains(&pair) && !self.indep.contains(&pair) {
                        new_indep.push(pair);
                    }
                }
            }

            // Rule 3: fresh(x) ∧ pure_sym(y) ∧ x != y => indep(x, y)
            for &fx in &fresh_vec {
                for ps in &self.pure_exprs {
                    if is_bare_ident(ps) {
                        let sy = Symbol::from(ps.as_str());
                        if fx != sy {
                            let pair = canon_pair(fx, sy);
                            if !self.dependent.contains(&pair) && !self.indep.contains(&pair) {
                                new_indep.push(pair);
                            }
                        }
                    }
                }
            }

            // Rule 4: disjoint(t1, t2) => indep(t1, t2)
            for &(t1, t2) in &self.disjoint {
                let pair = canon_pair(t1, t2);
                if !self.dependent.contains(&pair) && !self.indep.contains(&pair) {
                    new_indep.push(pair);
                }
            }

            let mut added_this_round = 0usize;
            for pair in new_indep {
                if self.total_facts() >= self.max_facts {
                    break;
                }
                if self.indep.insert(pair) {
                    added_this_round += 1;
                }
            }

            self.rounds_saturated += 1;
            total_added += added_this_round;
            if added_this_round == 0 || self.total_facts() >= self.max_facts {
                break;
            }
        }
        total_added
    }

    /// Extract structural purity, dependency, and variable-reuse facts from an expression AST.
    ///
    /// - Marks any variable used >= 2 times inside a `sample` or `frame_bind` body as `reused`
    ///   (so key reuse strictly invalidates `fresh`).
    /// - Marks `(v, fv)` as `dependent` for every free variable `fv` of a binding's RHS expression.
    /// - Marks pure bare variables as `pure` unless explicitly `impure`.
    pub fn seed_from_expr(&mut self, expr: &RecExpr<CryptoLang>) {
        if expr.as_ref().is_empty() {
            return;
        }
        self.seed_node(expr, root_id(expr));
        self.saturate_datalog();
    }

    fn seed_node(&mut self, expr: &RecExpr<CryptoLang>, id: Id) {
        match &expr[id] {
            CryptoLang::FrameBind([var_id, rhs_id, body_id])
            | CryptoLang::GameLet([var_id, rhs_id, body_id])
            | CryptoLang::Sample([var_id, rhs_id, body_id])
            | CryptoLang::EffectBind([var_id, rhs_id, body_id]) => {
                if let CryptoLang::Symbol(v_sym) = expr[*var_id] {
                    // Any free variable in RHS induces a dependency `dependent(v, fv)`.
                    for fv in subtree_free_vars(expr, *rhs_id) {
                        if fv != v_sym {
                            self.assert_dependent(v_sym.as_str(), fv.as_str());
                        }
                    }
                    // Multi-use of `v` in `body` marks `reused(v)` -> blocks `fresh(v)`!
                    let counts = subtree_var_counts(expr, *body_id);
                    if counts.get(&v_sym).copied().unwrap_or(0) >= 2 {
                        self.assert_reused(v_sym.as_str());
                    }
                }
                self.seed_node(expr, *rhs_id);
                self.seed_node(expr, *body_id);
            }
            CryptoLang::Symbol(sym) => {
                let s = sym.as_str();
                if !self.impure_exprs.contains(s) && self.total_facts() < self.max_facts {
                    self.pure_exprs.insert(s.to_string());
                }
            }
            other => {
                for &child in other.children() {
                    self.seed_node(expr, child);
                }
            }
        }
    }

    /// Synchronize e-class purity and Datalog consequences across an `egg` saturation round.
    ///
    /// Computes the union-sound least fixpoint of `impure_eclasses` (any e-class containing an
    /// effectful e-node, impure symbol, or child in `impure_eclasses` is impure), marks all
    /// remaining e-classes pure, and runs a Datalog saturation pass.
    pub fn sync_with_egraph(&mut self, egraph: &EGraph<CryptoLang, CryptoAnalysis>) {
        self.pure_eclasses.clear();
        self.impure_eclasses.clear();

        // Step 1: direct impure e-classes.
        for eclass in egraph.classes() {
            let cid = egraph.find(eclass.id);
            let mut directly_impure = false;
            for node in &eclass.nodes {
                if is_effectful_node(node) {
                    directly_impure = true;
                    break;
                }
                if let CryptoLang::Symbol(sym) = node {
                    if self.impure_exprs.contains(sym.as_str()) {
                        directly_impure = true;
                        break;
                    }
                }
            }
            if directly_impure {
                self.impure_eclasses.insert(cid);
            }
        }

        // Step 2: propagate impurity bottom-up to fixpoint.
        loop {
            let mut changed = false;
            for eclass in egraph.classes() {
                let cid = egraph.find(eclass.id);
                if self.impure_eclasses.contains(&cid) {
                    continue;
                }
                let child_impure = eclass.nodes.iter().any(|node| {
                    node.children()
                        .iter()
                        .any(|&ch| self.impure_eclasses.contains(&egraph.find(ch)))
                });
                if child_impure {
                    self.impure_eclasses.insert(cid);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Step 3: remaining e-classes are provably pure.
        for eclass in egraph.classes() {
            let cid = egraph.find(eclass.id);
            if !self.impure_eclasses.contains(&cid) {
                self.pure_eclasses.insert(cid);
            }
        }

        self.saturate_datalog();
    }
}

fn is_bare_ident(s: &str) -> bool {
    !s.is_empty()
        && !s.contains(' ')
        && !s.contains('(')
        && !s.contains(')')
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
}
