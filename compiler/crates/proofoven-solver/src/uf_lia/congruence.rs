use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;

use super::linexpr::{ArithConstraint, LinExpr};
use super::rat::Rat;

// ============================================================================
// Uninterpreted Functions (`EUF`) + Combined `QF_UFLIA`
// ============================================================================

/// A term in the theory of uninterpreted functions and arithmetic.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UfTerm {
    Var(String),
    Const(BigInt),
    App(String, Vec<UfTerm>),
}

impl UfTerm {
    pub fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }

    pub fn constant(v: i64) -> Self {
        Self::Const(BigInt::from(v))
    }

    pub fn app(func: impl Into<String>, args: Vec<UfTerm>) -> Self {
        Self::App(func.into(), args)
    }
}

/// An equality or disequality constraint between `UfTerm`s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UfConstraint {
    Eq(UfTerm, UfTerm),
    Ne(UfTerm, UfTerm),
}

/// Concrete, independently verifiable model for `QF_UFLIA`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UfliaModel {
    /// Assignment for arithmetic and UF variables.
    pub arith: BTreeMap<String, Rat>,
    /// Concrete finite lookup table for uninterpreted function applications:
    /// `(func_name, evaluated_args) -> value`.
    pub uf_table: BTreeMap<(String, Vec<Rat>), Rat>,
}

impl UfliaModel {
    /// Evaluate a `UfTerm` under this model.
    pub fn eval_term(&self, term: &UfTerm) -> Option<Rat> {
        match term {
            UfTerm::Var(name) => self.arith.get(name).cloned(),
            UfTerm::Const(c) => Some(Rat::from_bigint(c.clone())),
            UfTerm::App(func, args) => {
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    eval_args.push(self.eval_term(a)?);
                }
                self.uf_table.get(&(func.clone(), eval_args)).cloned()
            }
        }
    }

    /// Independently verify that this model satisfies all arithmetic constraints,
    /// integrality requirements, and EUF equalities/disequalities.
    pub fn verify(
        &self,
        arith: &[ArithConstraint],
        uf: &[UfConstraint],
        int_vars: &[String],
    ) -> bool {
        for c in arith {
            if !c.is_satisfied(&self.arith) {
                return false;
            }
        }
        for v in int_vars {
            if let Some(val) = self.arith.get(v)
                && !val.is_integer()
            {
                return false;
            }
        }
        for c in uf {
            match c {
                UfConstraint::Eq(a, b) => {
                    let Some(va) = self.eval_term(a) else {
                        return false;
                    };
                    let Some(vb) = self.eval_term(b) else {
                        return false;
                    };
                    if va != vb {
                        return false;
                    }
                }
                UfConstraint::Ne(a, b) => {
                    let Some(va) = self.eval_term(a) else {
                        return false;
                    };
                    let Some(vb) = self.eval_term(b) else {
                        return false;
                    };
                    if va == vb {
                        return false;
                    }
                }
            }
        }
        true
    }
}

/// Result of `solve_uflia`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UfliaResult {
    Sat(UfliaModel),
    Unsat(String),
    Unknown,
}

// ============================================================================
// Congruence Closure (Union-Find + Congruence Propagation)
// ============================================================================

#[derive(Debug, Clone)]
pub(super) enum InternedNode {
    Var(String),
    Const(BigInt),
    App(String, Vec<usize>),
}

#[derive(Debug, Clone)]
pub(super) struct CongruenceClosure {
    term_to_id: BTreeMap<UfTerm, usize>,
    pub(super) nodes: Vec<InternedNode>,
    parent: Vec<usize>,
    diseqs: Vec<(usize, usize)>,
}

impl CongruenceClosure {
    pub(super) fn new() -> Self {
        Self {
            term_to_id: BTreeMap::new(),
            nodes: Vec::new(),
            parent: Vec::new(),
            diseqs: Vec::new(),
        }
    }

    pub(super) fn intern(&mut self, term: &UfTerm) -> usize {
        if let Some(&id) = self.term_to_id.get(term) {
            return id;
        }
        let node = match term {
            UfTerm::Var(name) => InternedNode::Var(name.clone()),
            UfTerm::Const(c) => InternedNode::Const(c.clone()),
            UfTerm::App(func, args) => {
                let arg_ids = args.iter().map(|a| self.intern(a)).collect();
                InternedNode::App(func.clone(), arg_ids)
            }
        };
        let id = self.nodes.len();
        self.nodes.push(node);
        self.parent.push(id);
        self.term_to_id.insert(term.clone(), id);
        id
    }

    pub(super) fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            let p = self.parent[x];
            self.parent[x] = self.parent[p];
            x = p;
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        if ra < rb {
            self.parent[rb] = ra;
        } else {
            self.parent[ra] = rb;
        }
        true
    }

    pub(super) fn add_eq(&mut self, a: usize, b: usize) {
        self.union(a, b);
    }

    pub(super) fn add_ne(&mut self, a: usize, b: usize) {
        self.diseqs.push((a, b));
    }

    /// Propagate congruence `a == b => f(a) == f(b)` to fixed point and check
    /// for disequality or distinct-constant conflicts.
    pub(super) fn propagate_and_check(&mut self) -> Result<(), String> {
        loop {
            let mut merged = false;
            let mut sig_table: BTreeMap<(String, Vec<usize>), usize> = BTreeMap::new();
            let n = self.nodes.len();
            for id in 0..n {
                if let InternedNode::App(func, args) = self.nodes[id].clone() {
                    let rep_args: Vec<usize> = args.into_iter().map(|a| self.find(a)).collect();
                    let key = (func, rep_args);
                    if let Some(&prev_id) = sig_table.get(&key) {
                        if self.union(id, prev_id) {
                            merged = true;
                        }
                    } else {
                        sig_table.insert(key, id);
                    }
                }
            }
            if !merged {
                break;
            }
        }

        // Check distinct constants in the same equivalence class.
        let mut class_const: BTreeMap<usize, BigInt> = BTreeMap::new();
        for id in 0..self.nodes.len() {
            if let InternedNode::Const(c) = self.nodes[id].clone() {
                let r = self.find(id);
                if let Some(prev) = class_const.get(&r) {
                    if prev != &c {
                        return Err(format!(
                            "EUF conflict: distinct constants {prev} and {c} equated"
                        ));
                    }
                } else {
                    class_const.insert(r, c);
                }
            }
        }

        // Check all disequalities.
        let diseqs = self.diseqs.clone();
        for (a, b) in diseqs {
            if self.find(a) == self.find(b) {
                return Err(format!(
                    "EUF congruence conflict: terms {a} and {b} are both equal and disequal"
                ));
            }
        }

        Ok(())
    }

    pub(super) fn build_model(
        &mut self,
        arith_model: &BTreeMap<String, Rat>,
        int_var_set: &BTreeSet<String>,
    ) -> UfliaModel {
        let mut full_arith = arith_model.clone();
        let mut class_val: BTreeMap<usize, Rat> = BTreeMap::new();
        let mut used_vals: BTreeSet<Rat> = arith_model.values().cloned().collect();

        // First bind classes containing constants or already-assigned arithmetic variables.
        for id in 0..self.nodes.len() {
            let r = self.find(id);
            match self.nodes[id].clone() {
                InternedNode::Const(c) => {
                    let v = Rat::from_bigint(c);
                    used_vals.insert(v.clone());
                    class_val.insert(r, v);
                }
                InternedNode::Var(name) => {
                    if let Some(v) = full_arith.get(&name) {
                        used_vals.insert(v.clone());
                        class_val.insert(r, v.clone());
                    }
                }
                InternedNode::App(_, _) => {}
            }
        }

        // Assign fresh distinct integer values to any remaining equivalence classes.
        let mut next_fresh: i64 = 0;
        for id in 0..self.nodes.len() {
            let r = self.find(id);
            if !class_val.contains_key(&r) {
                while used_vals.contains(&Rat::from_int(next_fresh)) {
                    next_fresh += 1;
                }
                let fresh = Rat::from_int(next_fresh);
                used_vals.insert(fresh.clone());
                class_val.insert(r, fresh);
            }
        }

        // Fill in any UF-only variables into `full_arith` (and ensure int_vars are integer).
        for id in 0..self.nodes.len() {
            if let InternedNode::Var(name) = self.nodes[id].clone() {
                let r = self.find(id);
                let v = class_val[&r].clone();
                full_arith.entry(name).or_insert(v);
            }
        }
        for v in int_var_set {
            full_arith.entry(v.clone()).or_insert_with(Rat::zero);
        }

        // Build concrete `uf_table`.
        let mut uf_table = BTreeMap::new();
        for id in 0..self.nodes.len() {
            if let InternedNode::App(func, args) = self.nodes[id].clone() {
                let arg_vals: Vec<Rat> = args
                    .into_iter()
                    .map(|a| {
                        let ra = self.find(a);
                        class_val[&ra].clone()
                    })
                    .collect();
                let res_val = class_val[&self.find(id)].clone();
                uf_table.insert((func, arg_vals), res_val);
            }
        }

        UfliaModel {
            arith: full_arith,
            uf_table,
        }
    }
}

/// Convert a shared `UfTerm` (`Var` or `Const`) into a `LinExpr`.
pub(super) fn shared_term_to_linexpr(node: &InternedNode) -> Option<LinExpr> {
    match node {
        InternedNode::Var(name) => Some(LinExpr::var(name.clone())),
        InternedNode::Const(c) => Some(LinExpr::constant(Rat::from_bigint(c.clone()))),
        InternedNode::App(_, _) => None,
    }
}

pub(super) fn shared_term_is_int(node: &InternedNode, int_var_set: &BTreeSet<String>) -> bool {
    match node {
        InternedNode::Var(name) => int_var_set.contains(name),
        InternedNode::Const(_) => true,
        InternedNode::App(_, _) => false,
    }
}
