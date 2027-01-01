use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

// ---------------------------------------------------------------------------
// Finite-Domain Exact Game Distribution Evaluator (`AUD-CA-1`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum GameVal {
    Bool(bool),
    Int(BigInt),
    ModInt { val: BigInt, modulus: BigInt },
    Str(String),
    Tuple(Vec<GameVal>),
    List(Vec<GameVal>),
    Unit,
}

impl GameVal {
    pub(super) fn mod_int(val: BigInt, modulus: BigInt) -> Option<Self> {
        if modulus <= BigInt::zero() {
            return None;
        }
        let norm = val.mod_floor(&modulus);
        Some(GameVal::ModInt { val: norm, modulus })
    }

    /// Injective tagged length-prefixed encoding so distinct values (including
    /// strings containing quotes, commas, or parens inside tuples) never collide.
    pub(super) fn canonical_key(&self) -> String {
        match self {
            GameVal::Bool(b) => if *b { "B1" } else { "B0" }.to_string(),
            GameVal::Int(n) => format!("I{n};"),
            GameVal::ModInt { val, modulus } => format!("M{modulus}:{val};"),
            GameVal::Str(s) => format!("S{}:{s};", s.len()),
            GameVal::Tuple(xs) => {
                let inner: String = xs.iter().map(GameVal::canonical_key).collect();
                format!("T{}({inner})", xs.len())
            }
            GameVal::List(xs) => {
                let inner: String = xs.iter().map(GameVal::canonical_key).collect();
                format!("L{}[{inner}]", xs.len())
            }
            GameVal::Unit => "U".to_string(),
        }
    }

    pub(super) fn label(&self) -> String {
        match self {
            GameVal::Bool(b) => b.to_string(),
            GameVal::Int(n) => n.to_string(),
            GameVal::ModInt { val, .. } => val.to_string(),
            GameVal::Str(s) => format!("{s:?}"),
            GameVal::Tuple(xs) => {
                let inner: Vec<String> = xs.iter().map(GameVal::label).collect();
                format!("({})", inner.join(", "))
            }
            GameVal::List(xs) => {
                let inner: Vec<String> = xs.iter().map(GameVal::label).collect();
                format!("[{}]", inner.join(", "))
            }
            GameVal::Unit => "()".to_string(),
        }
    }
}

pub(super) struct FiniteGameDef<'a> {
    pub(super) params: &'a [Param],
    pub(super) has_base_or_patches: bool,
    pub(super) body: &'a [Spanned<Stmt>],
}

pub(super) const MAX_GAME_OUTCOMES: usize = 1024;
pub(super) const MAX_SINGLE_SAMPLE: usize = 64;
pub(super) const MAX_GAME_STEPS: usize = 10_000;

pub(super) fn collect_games<'a>(
    decls: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeMap<String, FiniteGameDef<'a>>,
) {
    for d in decls {
        match &d.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_games(body, &next, out);
            }
            TopDecl::Impl { body, .. } => {
                collect_games(body, prefix, out);
            }
            TopDecl::Game {
                name,
                params,
                base,
                patches,
                body,
                ..
            } => {
                let qual = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                out.insert(
                    qual,
                    FiniteGameDef {
                        params,
                        has_base_or_patches: base.is_some() || !patches.is_empty(),
                        body,
                    },
                );
            }
            TopDecl::Assumption { games, .. } => collect_games(games, prefix, out),
            _ => {}
        }
    }
}

pub(super) fn collect_consts<'a>(
    decls: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeMap<String, &'a Expr>,
) {
    for d in decls {
        match &d.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_consts(body, &next, out);
            }
            TopDecl::Impl { body, .. } => {
                collect_consts(body, prefix, out);
            }
            TopDecl::Const { name, value, .. } => {
                let qual = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                out.insert(qual, &value.node);
            }
            _ => {}
        }
    }
}

pub(super) fn dedup_game_vals(vals: Vec<GameVal>) -> Vec<GameVal> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(vals.len());
    for v in vals {
        if seen.insert(v.canonical_key()) {
            out.push(v);
        }
    }
    out
}

