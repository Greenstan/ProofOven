//! Pillar 6.1a — Direct `.oven` Game AST Canonicalizer & Semantic Lowering into
//! deep-embedded `CryptoExpr` AST nodes and Lean 4 `StatePkg` / `PRHL` proof obligations.
//!
//! ProofFrog-style adjacent-game canonicalization:
//! 1. Capture-avoiding alpha-renaming of local binders (`Assign`, `Sample`, `For`, `Recv`, `Lambda`)
//! 2. Dead pure local assignment elimination
//! 3. Independent-statement commuting (disjoint pure `Assign` / `Sample` statements)
//! 4. Branch normalization (`if true`, `if false`, `if !c`, identical-branch collapse, boolean simplification)
//!
//! Fixed-point canonicalization guarantees strict idempotence: `canon(canon(G)) == canon(G)`.

use std::collections::{BTreeMap, BTreeSet};

use proofoven_rewrite::{EggBudget, EquivOutcome, RewriteProofTrace, RewriteStep};
use proofoven_syntax::{
    BinOp, CallArg, Expr, GamePatch, LambdaBody, Param, Pattern, Span, Spanned, Stmt, TopDecl,
    TypeArg, TypeExpr, UnaryOp,
};
use serde::{Deserialize, Serialize};

use crate::types::ReductionEndpointTraceIR;

// ============================================================================
// 1. Deep-Embedded `CryptoExpr` AST Mirroring `ProofOven.Kernel.CryptoExpr`
// ============================================================================

/// Symbolic or numeric constants matching `ProofOven.Kernel.CryptoConst`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DeepCryptoConst {
    Zero,
    One,
    Id,
    Bot,
    AllOnes,
    Nat(u64),
    Sym(String),
}

impl DeepCryptoConst {
    pub fn to_lean(&self) -> String {
        match self {
            DeepCryptoConst::Zero => ".zero".to_string(),
            DeepCryptoConst::One => ".one".to_string(),
            DeepCryptoConst::Id => ".id".to_string(),
            DeepCryptoConst::Bot => ".bot".to_string(),
            DeepCryptoConst::AllOnes => ".allOnes".to_string(),
            DeepCryptoConst::Nat(n) => format!("(.nat {n})"),
            DeepCryptoConst::Sym(s) => format!("(.sym {})", lean_str(s)),
        }
    }

    pub fn to_sexp(&self) -> String {
        match self {
            DeepCryptoConst::Zero => "0".to_string(),
            DeepCryptoConst::One => "1".to_string(),
            DeepCryptoConst::Id => "gid".to_string(),
            DeepCryptoConst::Bot => "bot".to_string(),
            DeepCryptoConst::AllOnes => "all_ones".to_string(),
            DeepCryptoConst::Nat(n) => n.to_string(),
            DeepCryptoConst::Sym(s) => sanitize_sexp_atom(s),
        }
    }
}

/// Unary operators matching `ProofOven.Kernel.CryptoUnOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DeepCryptoUnOp {
    Neg,
    BvNeg,
    BvNot,
    GrpInv,
    Ntt,
    Intt,
    RoHash,
    SpongePad,
    MdChop,
    BlindHandle,
    ProjFst,
    ProjSnd,
}

impl DeepCryptoUnOp {
    pub fn to_lean(self) -> &'static str {
        match self {
            DeepCryptoUnOp::Neg => ".neg",
            DeepCryptoUnOp::BvNeg => ".bvNeg",
            DeepCryptoUnOp::BvNot => ".bvNot",
            DeepCryptoUnOp::GrpInv => ".grpInv",
            DeepCryptoUnOp::Ntt => ".ntt",
            DeepCryptoUnOp::Intt => ".intt",
            DeepCryptoUnOp::RoHash => ".roHash",
            DeepCryptoUnOp::SpongePad => ".spongePad",
            DeepCryptoUnOp::MdChop => ".mdChop",
            DeepCryptoUnOp::BlindHandle => ".blindHandle",
            DeepCryptoUnOp::ProjFst => ".projFst",
            DeepCryptoUnOp::ProjSnd => ".projSnd",
        }
    }

    pub fn to_sexp_op(self) -> &'static str {
        match self {
            DeepCryptoUnOp::Neg => "neg",
            DeepCryptoUnOp::BvNeg => "bneg",
            DeepCryptoUnOp::BvNot => "bnot",
            DeepCryptoUnOp::GrpInv => "ginv",
            DeepCryptoUnOp::Ntt => "ntt",
            DeepCryptoUnOp::Intt => "intt",
            DeepCryptoUnOp::RoHash => "ro_hash",
            DeepCryptoUnOp::SpongePad => "sponge_pad",
            DeepCryptoUnOp::MdChop => "chop",
            DeepCryptoUnOp::BlindHandle => "blind_handle",
            DeepCryptoUnOp::ProjFst => "fst",
            DeepCryptoUnOp::ProjSnd => "snd",
        }
    }
}

/// Binary operators matching `ProofOven.Kernel.CryptoBinOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DeepCryptoBinOp {
    Xor,
    BvAnd,
    BvOr,
    BvAdd,
    BvSub,
    BvShl,
    BvShr,
    Rotl,
    Rotr,
    ModAdd,
    ModSub,
    ModMul,
    Gmul,
    Gexp,
    Pairing,
    CtMul,
    Dec,
    TdpEval,
    TdpInv,
    PedersenCom,
    GlInnerProd,
    RoQuery,
    RoDomainSplit,
    PkgSeq,
    PkgPar,
    FrameSep,
    PresampleCommit,
    PresampleReprogram,
    RejectUnroll,
    HcoeffSplit,
    IndiffSim,
    AgmLinRep,
    AgmPairCheck,
    KzgOpen,
}

impl DeepCryptoBinOp {
    pub fn to_lean(self) -> &'static str {
        match self {
            DeepCryptoBinOp::Xor => ".xor",
            DeepCryptoBinOp::BvAnd => ".bvAnd",
            DeepCryptoBinOp::BvOr => ".bvOr",
            DeepCryptoBinOp::BvAdd => ".bvAdd",
            DeepCryptoBinOp::BvSub => ".bvSub",
            DeepCryptoBinOp::BvShl => ".bvShl",
            DeepCryptoBinOp::BvShr => ".bvShr",
            DeepCryptoBinOp::Rotl => ".rotl",
            DeepCryptoBinOp::Rotr => ".rotr",
            DeepCryptoBinOp::ModAdd => ".modAdd",
            DeepCryptoBinOp::ModSub => ".modSub",
            DeepCryptoBinOp::ModMul => ".modMul",
            DeepCryptoBinOp::Gmul => ".gmul",
            DeepCryptoBinOp::Gexp => ".gexp",
            DeepCryptoBinOp::Pairing => ".pairing",
            DeepCryptoBinOp::CtMul => ".ctMul",
            DeepCryptoBinOp::Dec => ".dec",
            DeepCryptoBinOp::TdpEval => ".tdpEval",
            DeepCryptoBinOp::TdpInv => ".tdpInv",
            DeepCryptoBinOp::PedersenCom => ".pedersenCom",
            DeepCryptoBinOp::GlInnerProd => ".glInnerProd",
            DeepCryptoBinOp::RoQuery => ".roQuery",
            DeepCryptoBinOp::RoDomainSplit => ".roDomainSplit",
            DeepCryptoBinOp::PkgSeq => ".pkgSeq",
            DeepCryptoBinOp::PkgPar => ".pkgPar",
            DeepCryptoBinOp::FrameSep => ".frameSep",
            DeepCryptoBinOp::PresampleCommit => ".presampleCommit",
            DeepCryptoBinOp::PresampleReprogram => ".presampleReprogram",
            DeepCryptoBinOp::RejectUnroll => ".rejectUnroll",
            DeepCryptoBinOp::HcoeffSplit => ".hcoeffSplit",
            DeepCryptoBinOp::IndiffSim => ".indiffSim",
            DeepCryptoBinOp::AgmLinRep => ".agmLinRep",
            DeepCryptoBinOp::AgmPairCheck => ".agmPairCheck",
            DeepCryptoBinOp::KzgOpen => ".kzgOpen",
        }
    }

    pub fn to_sexp_op(self) -> &'static str {
        match self {
            DeepCryptoBinOp::Xor => "xor",
            DeepCryptoBinOp::BvAnd => "and",
            DeepCryptoBinOp::BvOr => "or",
            DeepCryptoBinOp::BvAdd => "badd",
            DeepCryptoBinOp::BvSub => "bsub",
            DeepCryptoBinOp::BvShl => "shl",
            DeepCryptoBinOp::BvShr => "shr",
            DeepCryptoBinOp::Rotl => "rotl",
            DeepCryptoBinOp::Rotr => "rotr",
            DeepCryptoBinOp::ModAdd => "add",
            DeepCryptoBinOp::ModSub => "sub",
            DeepCryptoBinOp::ModMul => "mul",
            DeepCryptoBinOp::Gmul => "gmul",
            DeepCryptoBinOp::Gexp => "gexp",
            DeepCryptoBinOp::Pairing => "pairing",
            DeepCryptoBinOp::CtMul => "ct_mul",
            DeepCryptoBinOp::Dec => "dec",
            DeepCryptoBinOp::TdpEval => "tdp_eval",
            DeepCryptoBinOp::TdpInv => "tdp_inv",
            DeepCryptoBinOp::PedersenCom => "pedersen_commit",
            DeepCryptoBinOp::GlInnerProd => "gl_bit",
            DeepCryptoBinOp::RoQuery => "ro",
            DeepCryptoBinOp::RoDomainSplit => "ro_dom_sep",
            DeepCryptoBinOp::PkgSeq => "pkg_seq",
            DeepCryptoBinOp::PkgPar => "par",
            DeepCryptoBinOp::FrameSep => "frame_sep",
            DeepCryptoBinOp::PresampleCommit => "presample_commit",
            DeepCryptoBinOp::PresampleReprogram => "presample_reprogram",
            DeepCryptoBinOp::RejectUnroll => "reject_unroll",
            DeepCryptoBinOp::HcoeffSplit => "hcoeff_split",
            DeepCryptoBinOp::IndiffSim => "indiff_sim",
            DeepCryptoBinOp::AgmLinRep => "agm_lin_rep",
            DeepCryptoBinOp::AgmPairCheck => "agm_pair_check",
            DeepCryptoBinOp::KzgOpen => "kzg_open",
        }
    }
}

/// Deep-embedded cryptographic expression AST matching `ProofOven.Kernel.CryptoExpr` 1-to-1.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DeepCryptoExpr {
    Var(String),
    Const(DeepCryptoConst),
    UnOp(DeepCryptoUnOp, Box<DeepCryptoExpr>),
    BinOp(DeepCryptoBinOp, Box<DeepCryptoExpr>, Box<DeepCryptoExpr>),
    LetBind(String, Box<DeepCryptoExpr>, Box<DeepCryptoExpr>),
    Sample(String, String, Box<DeepCryptoExpr>),
    App(String, Vec<DeepCryptoExpr>),
}

impl DeepCryptoExpr {
    /// Emit exact Lean 4 `ProofOven.Kernel.CryptoExpr` term syntax.
    pub fn to_lean(&self) -> String {
        match self {
            DeepCryptoExpr::Var(x) => format!("(.var {})", lean_str(x)),
            DeepCryptoExpr::Const(c) => format!("(.const {})", c.to_lean()),
            DeepCryptoExpr::UnOp(op, e) => format!("(.unOp {} {})", op.to_lean(), e.to_lean()),
            DeepCryptoExpr::BinOp(op, l, r) => {
                format!("(.binOp {} {} {})", op.to_lean(), l.to_lean(), r.to_lean())
            }
            DeepCryptoExpr::LetBind(x, r, b) => {
                format!("(.letBind {} {} {})", lean_str(x), r.to_lean(), b.to_lean())
            }
            DeepCryptoExpr::Sample(x, d, b) => {
                let lean_dist = if d.starts_with("$bits$") {
                    "BitVec"
                } else if d.starts_with("$zq$") || d.starts_with("$zqstar$") {
                    "ZMod"
                } else {
                    d.as_str()
                };
                format!(
                    "(.sample {} {} {})",
                    lean_str(x),
                    lean_str(lean_dist),
                    b.to_lean()
                )
            }
            DeepCryptoExpr::App(fn_name, args) => {
                let args_str = args
                    .iter()
                    .map(DeepCryptoExpr::to_lean)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("(.app {} [{}])", lean_str(fn_name), args_str)
            }
        }
    }

    /// Emit `CryptoLang` S-expression suitable for `proofoven-rewrite::prove_equiv`.
    pub fn to_sexp(&self) -> String {
        match self {
            DeepCryptoExpr::Var(x) => sanitize_sexp_atom(x),
            DeepCryptoExpr::Const(c) => c.to_sexp(),
            DeepCryptoExpr::UnOp(op, e) => format!("({} {})", op.to_sexp_op(), e.to_sexp()),
            DeepCryptoExpr::BinOp(op, l, r) => {
                format!("({} {} {})", op.to_sexp_op(), l.to_sexp(), r.to_sexp())
            }
            DeepCryptoExpr::LetBind(x, r, b) => {
                format!("(game_let {} {} {})", sanitize_sexp_atom(x), r.to_sexp(), b.to_sexp())
            }
            DeepCryptoExpr::Sample(x, d, b) => {
                let dist_tok = if d.starts_with('$') {
                    d.clone()
                } else {
                    match d.as_str() {
                        "BitVec" | "Bits" | "U" => "U".to_string(),
                        "ZMod" | "Z_q" | "Zq" => "Zq".to_string(),
                        other => other.to_string(),
                    }
                };
                format!("(sample {} {} {})", sanitize_sexp_atom(x), dist_tok, b.to_sexp())
            }
            DeepCryptoExpr::App(fn_name, args) => {
                if fn_name == "tuple" && args.len() >= 2 {
                    let mut iter = args.iter().rev();
                    let mut acc = iter.next().unwrap().to_sexp();
                    for a in iter {
                        acc = format!("(pair {} {acc})", a.to_sexp());
                    }
                    acc
                } else if args.is_empty() {
                    sanitize_sexp_atom(fn_name)
                } else if is_native_grammar_app(fn_name, args.len()) {
                    let inner = args
                        .iter()
                        .map(DeepCryptoExpr::to_sexp)
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("({} {inner})", sanitize_sexp_atom(fn_name))
                } else {
                    // Encode arbitrary n-ary calls in the grammar's opaque-call form so
                    // every lowered `.oven` game expression is parseable by CryptoLang.
                    let mut args_list = "opaque_nil".to_string();
                    for a in args.iter().rev() {
                        args_list = format!("(opaque_args {} {args_list})", a.to_sexp());
                    }
                    format!(
                        "(opaque {} {args_list})",
                        sanitize_sexp_atom(fn_name)
                    )
                }
            }
        }
    }

    /// Parse a `CryptoLang` S-expression into a deep-embedded `DeepCryptoExpr` matching
    /// `ProofOven.Kernel.CryptoExpr`'s `canonicalRuleTable` conventions.
    pub fn from_sexp(input: &str) -> Result<Self, String> {
        let tokens = tokenize_sexp(input)?;
        if tokens.is_empty() {
            return Err("empty S-expression".to_string());
        }
        let (expr, next) = parse_sexp_tokens(&tokens, 0)?;
        if next != tokens.len() {
            return Err(format!("trailing S-expression tokens at index {next}"));
        }
        Ok(expr)
    }

    /// Check whether variable `x` appears free in `self`.
    pub fn has_free_var(&self, x: &str) -> bool {
        match self {
            DeepCryptoExpr::Var(y) => y == x,
            DeepCryptoExpr::Const(_) => false,
            DeepCryptoExpr::UnOp(_, e) => e.has_free_var(x),
            DeepCryptoExpr::BinOp(_, l, r) => l.has_free_var(x) || r.has_free_var(x),
            DeepCryptoExpr::LetBind(y, r, b) => r.has_free_var(x) || (y != x && b.has_free_var(x)),
            DeepCryptoExpr::Sample(y, _, b) => y != x && b.has_free_var(x),
            DeepCryptoExpr::App(f, args) => {
                if f == "effect_bind" && args.len() == 3 {
                    if let DeepCryptoExpr::Var(y) = &args[0] {
                        return args[1].has_free_var(x) || (y != x && args[2].has_free_var(x));
                    }
                }
                args.iter().any(|a| a.has_free_var(x))
            }
        }
    }

    /// Check whether variable `x` appears anywhere (free OR bound) in `self`.
    pub fn has_any_var(&self, x: &str) -> bool {
        match self {
            DeepCryptoExpr::Var(y) => y == x,
            DeepCryptoExpr::Const(_) => false,
            DeepCryptoExpr::UnOp(_, e) => e.has_any_var(x),
            DeepCryptoExpr::BinOp(_, l, r) => l.has_any_var(x) || r.has_any_var(x),
            DeepCryptoExpr::LetBind(y, r, b) => y == x || r.has_any_var(x) || b.has_any_var(x),
            DeepCryptoExpr::Sample(y, _, b) => y == x || b.has_any_var(x),
            DeepCryptoExpr::App(_, args) => args.iter().any(|a| a.has_any_var(x)),
        }
    }

    fn collect_free_vars(&self, bound: &mut std::collections::BTreeSet<String>, out: &mut std::collections::BTreeSet<String>) {
        match self {
            DeepCryptoExpr::Var(y) => {
                if !bound.contains(y) {
                    out.insert(y.clone());
                }
            }
            DeepCryptoExpr::Const(_) => {}
            DeepCryptoExpr::UnOp(_, e) => e.collect_free_vars(bound, out),
            DeepCryptoExpr::BinOp(_, l, r) => {
                l.collect_free_vars(bound, out);
                r.collect_free_vars(bound, out);
            }
            DeepCryptoExpr::LetBind(y, r, b) => {
                r.collect_free_vars(bound, out);
                let inserted = bound.insert(y.clone());
                b.collect_free_vars(bound, out);
                if inserted {
                    bound.remove(y);
                }
            }
            DeepCryptoExpr::Sample(y, _, b) => {
                let inserted = bound.insert(y.clone());
                b.collect_free_vars(bound, out);
                if inserted {
                    bound.remove(y);
                }
            }
            DeepCryptoExpr::App(f, args) => {
                if f == "effect_bind" && args.len() == 3 {
                    if let DeepCryptoExpr::Var(y) = &args[0] {
                        args[1].collect_free_vars(bound, out);
                        let inserted = bound.insert(y.clone());
                        args[2].collect_free_vars(bound, out);
                        if inserted {
                            bound.remove(y);
                        }
                        return;
                    }
                }
                for a in args {
                    a.collect_free_vars(bound, out);
                }
            }
        }
    }

    fn collect_all_vars(&self, out: &mut std::collections::BTreeSet<String>) {
        match self {
            DeepCryptoExpr::Var(y) => {
                out.insert(y.clone());
            }
            DeepCryptoExpr::Const(_) => {}
            DeepCryptoExpr::UnOp(_, e) => e.collect_all_vars(out),
            DeepCryptoExpr::BinOp(_, l, r) => {
                l.collect_all_vars(out);
                r.collect_all_vars(out);
            }
            DeepCryptoExpr::LetBind(y, r, b) => {
                out.insert(y.clone());
                r.collect_all_vars(out);
                b.collect_all_vars(out);
            }
            DeepCryptoExpr::Sample(y, _, b) => {
                out.insert(y.clone());
                b.collect_all_vars(out);
            }
            DeepCryptoExpr::App(_, args) => {
                for a in args {
                    a.collect_all_vars(out);
                }
            }
        }
    }

    fn fresh_binder(base: &str, avoid: &std::collections::BTreeSet<String>) -> String {
        let mut idx = 1usize;
        loop {
            let cand = format!("{base}_{idx}");
            if !avoid.contains(&cand) {
                return cand;
            }
            idx += 1;
        }
    }

    /// Capture-avoiding substitution beneath a single binder `(y, body)` (`RT-W14-24`).
    fn subst_binder(y: &str, body: &DeepCryptoExpr, x: &str, repl: &DeepCryptoExpr) -> (String, DeepCryptoExpr) {
        if y == x {
            return (y.to_string(), body.clone());
        }
        if repl.has_free_var(y) {
            let mut avoid = std::collections::BTreeSet::new();
            body.collect_all_vars(&mut avoid);
            repl.collect_free_vars(&mut std::collections::BTreeSet::new(), &mut avoid);
            avoid.insert(x.to_string());
            avoid.insert(y.to_string());
            let y_fresh = Self::fresh_binder(y, &avoid);
            let renamed = body.subst_var(y, &DeepCryptoExpr::Var(y_fresh.clone()));
            (y_fresh, renamed.subst_var(x, repl))
        } else {
            (y.to_string(), body.subst_var(x, repl))
        }
    }

    /// Substitute variable `x` with `repl` (capture-avoiding on binders).
    pub fn subst_var(&self, x: &str, repl: &DeepCryptoExpr) -> DeepCryptoExpr {
        match self {
            DeepCryptoExpr::Var(y) => {
                if y == x {
                    repl.clone()
                } else {
                    self.clone()
                }
            }
            DeepCryptoExpr::Const(_) => self.clone(),
            DeepCryptoExpr::UnOp(op, e) => DeepCryptoExpr::UnOp(*op, Box::new(e.subst_var(x, repl))),
            DeepCryptoExpr::BinOp(op, l, r) => DeepCryptoExpr::BinOp(
                *op,
                Box::new(l.subst_var(x, repl)),
                Box::new(r.subst_var(x, repl)),
            ),
            DeepCryptoExpr::LetBind(y, r, b) => {
                let r2 = r.subst_var(x, repl);
                let (y2, b2) = Self::subst_binder(y, b, x, repl);
                DeepCryptoExpr::LetBind(y2, Box::new(r2), Box::new(b2))
            }
            DeepCryptoExpr::Sample(y, d, b) => {
                let (y2, b2) = Self::subst_binder(y, b, x, repl);
                DeepCryptoExpr::Sample(y2, d.clone(), Box::new(b2))
            }
            DeepCryptoExpr::App(f, args) => {
                if f == "effect_bind" && args.len() == 3 {
                    if let DeepCryptoExpr::Var(y) = &args[0] {
                        let rhs2 = args[1].subst_var(x, repl);
                        let (y2, body2) = Self::subst_binder(y, &args[2], x, repl);
                        return DeepCryptoExpr::App(
                            f.clone(),
                            vec![DeepCryptoExpr::Var(y2), rhs2, body2],
                        );
                    }
                }
                DeepCryptoExpr::App(f.clone(), args.iter().map(|a| a.subst_var(x, repl)).collect())
            }
        }
    }
}

/// Returns `true` if calling `callee` with `arity` arguments would collide with either a
/// builtin cryptographic operator dispatched in `CanonExpr::Call`, a native `CryptoLang`
/// S-expression grammar head (`is_native_grammar_app`), or a reserved `DeepCryptoConst` atom.
fn collides_with_builtin_crypto_head(callee: &str, arity: usize) -> bool {
    let low = callee.to_ascii_lowercase();
    if is_native_grammar_app(callee, arity) || is_native_grammar_app(&low, arity) {
        return true;
    }
    if arity == 0 && matches!(low.as_str(), "gid" | "bot" | "all_ones" | "0" | "1") {
        return true;
    }
    (arity == 2 && matches!(low.as_str(), "xor" | "gmul" | "gexp" | "e" | "pairing" | "h" | "ro"))
        || (arity == 1
            && matches!(
                low.as_str(),
                "h" | "ro_hash" | "chop" | "md_chop" | "ntt" | "intt"
            ))
}

fn is_native_grammar_app(fn_name: &str, arity: usize) -> bool {
    matches!(
        fn_name,
        "$bvlit" | "opaque_args" if arity == 2
    ) || matches!(
        (fn_name, arity),
        ("neg" | "bneg" | "bnot" | "not" | "ginv" | "inv" | "ntt" | "intt" | "ro_hash" | "sponge_pad" | "chop" | "md_chop" | "blind_handle" | "fst" | "snd" | "fresh_frame" | "unused_frame", 1)
            | ("xor" | "and" | "or" | "badd" | "bsub" | "bmul" | "rotl" | "rotr" | "shl" | "shr" | "concat" | "add" | "sub" | "mul" | "pow" | "mod" | "gexp" | "gmul" | "pairing" | "tdp_eval" | "tdp_inv" | "pedersen_commit" | "gl_bit" | "pair" | "seq" | "ro" | "lazy_ro" | "eager_ro" | "presample" | "indep_ro" | "ro_repeat" | "comp" | "pkg_seq" | "par" | "hybrid" | "inline" | "prf_stretch" | "prg_stretch" | "tape_read" | "tape_step" | "ro_lookup" | "itree_reject" | "pr_bad" | "perm_eval" | "bc_eval" | "sim_perm" | "lazy_perm" | "ggm_encode" | "ggm_handle", 2)
            | ("ro_dom_sep" | "paillier_rerand" | "gm_rerand" | "elgamal_rerand" | "lwe_sample" | "fo_enc" | "fo_derand_enc" | "frame_bind" | "ro_commit" | "presample_val" | "itree_branch" | "game_let" | "game_rename" | "effect_bind" | "hcoeff_adv" | "good_ratio" | "em_enc" | "cbc_block" | "chop_md" | "md_comp", 3)
            | ("aead_enc" | "aead_dec" | "table_put" | "ro_reprogram" | "sponge_absorb" | "agm_rep" | "agm_pair_check" | "kzg_open" | "kzg_pair", 4)
    )
}

fn lean_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Lossless, strictly injective S-expression atom sanitizer (`AUD-PRV-02`).
/// Preserves normal identifiers and `$bits$`/`$zq$`/`$t$` tags verbatim while hex-escaping
/// spaces, punctuation, and literal `$x` sequences so `"a b" != "a_b"`.
fn sanitize_sexp_atom(s: &str) -> String {
    if s.is_empty() {
        return "$empty$".to_string();
    }
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '$' && chars.peek() == Some(&'x') {
            out.push_str("$xx");
            chars.next();
        } else if c.is_ascii_alphanumeric() || c == '_' || c == '-' || c == '$' {
            out.push(c);
        } else {
            use std::fmt::Write as _;
            let _ = write!(&mut out, "$x{:x}$", c as u32);
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SexpTok {
    LParen,
    RParen,
    Atom(String),
}

fn tokenize_sexp(input: &str) -> Result<Vec<SexpTok>, String> {
    let mut toks = Vec::new();
    let mut chars = input.chars().peekable();
    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() {
            chars.next();
        } else if ch == '(' {
            chars.next();
            toks.push(SexpTok::LParen);
        } else if ch == ')' {
            chars.next();
            toks.push(SexpTok::RParen);
        } else if ch == '"' {
            chars.next();
            let mut s = String::new();
            while let Some(c) = chars.next() {
                if c == '"' {
                    break;
                }
                if c == '\\' {
                    if let Some(esc) = chars.next() {
                        s.push(esc);
                    }
                } else {
                    s.push(c);
                }
            }
            toks.push(SexpTok::Atom(s));
        } else {
            let mut atom = String::new();
            while let Some(&c) = chars.peek() {
                if c.is_whitespace() || c == '(' || c == ')' {
                    break;
                }
                atom.push(c);
                chars.next();
            }
            toks.push(SexpTok::Atom(atom));
        }
    }
    Ok(toks)
}

fn parse_sexp_tokens(toks: &[SexpTok], idx: usize) -> Result<(DeepCryptoExpr, usize), String> {
    let tok = toks
        .get(idx)
        .ok_or_else(|| "unexpected end of S-expression".to_string())?;
    match tok {
        SexpTok::Atom(a) => Ok((sexp_atom_to_crypto_expr(a), idx + 1)),
        SexpTok::RParen => Err(format!("unexpected ')' at token {idx}")),
        SexpTok::LParen => {
            let head_tok = toks
                .get(idx + 1)
                .ok_or_else(|| "expected operator after '('".to_string())?;
            let head = match head_tok {
                SexpTok::Atom(s) => s.as_str(),
                _ => return Err(format!("expected operator atom after '(' at {idx}")),
            };
            let mut cur = idx + 2;
            let mut raw_args = Vec::new();
            while cur < toks.len() && toks[cur] != SexpTok::RParen {
                let (arg, next) = parse_sexp_tokens(toks, cur)?;
                raw_args.push(arg);
                cur = next;
            }
            if toks.get(cur) != Some(&SexpTok::RParen) {
                return Err(format!("unclosed '(' at token {idx}"));
            }
            let node = sexp_list_to_crypto_expr(head, raw_args)?;
            Ok((node, cur + 1))
        }
    }
}

fn sexp_atom_to_crypto_expr(a: &str) -> DeepCryptoExpr {
    match a {
        "0" => DeepCryptoExpr::Const(DeepCryptoConst::Zero),
        "1" => DeepCryptoExpr::Const(DeepCryptoConst::One),
        "gid" | "id_pkg" => DeepCryptoExpr::Const(DeepCryptoConst::Id),
        "bot" => DeepCryptoExpr::Const(DeepCryptoConst::Bot),
        "all_ones" | "allOnes" => DeepCryptoExpr::Const(DeepCryptoConst::AllOnes),
        other => {
            if let Ok(n) = other.parse::<u64>() {
                DeepCryptoExpr::Const(DeepCryptoConst::Nat(n))
            } else {
                DeepCryptoExpr::Var(other.to_string())
            }
        }
    }
}

fn normalize_sample_dist(d: &str) -> String {
    if d.starts_with('$') {
        return d.to_string();
    }
    match d {
        "U" | "Bits" | "BitVec" | "Uniform" => "BitVec".to_string(),
        "Zq" | "Z_q" | "ZMod" | "UniformZq" => "ZMod".to_string(),
        "ZqStar" | "ZModStar" => "ZqStar".to_string(),
        other => {
            if let Some(rest) = other.strip_prefix("Bits(").and_then(|s| s.strip_suffix(')')) {
                if let Ok(n) = rest.parse::<u64>() {
                    return format!("$bits${n}");
                }
            }
            if let Some(rest) = other.strip_prefix("BitVec(").and_then(|s| s.strip_suffix(')')) {
                if let Ok(n) = rest.parse::<u64>() {
                    return format!("$bits${n}");
                }
            }
            if let Some(rest) = other.strip_prefix("ZMod(").and_then(|s| s.strip_suffix(')')) {
                if let Ok(q) = rest.parse::<u64>() {
                    return format!("$zq${q}");
                }
            }
            other.to_string()
        }
    }
}

fn expr_to_atom_name(e: &DeepCryptoExpr) -> String {
    match e {
        DeepCryptoExpr::Var(s) => s.clone(),
        DeepCryptoExpr::Const(DeepCryptoConst::Sym(s)) => s.clone(),
        other => other.to_sexp(),
    }
}

fn decode_opaque_args(
    expr: DeepCryptoExpr,
    out: &mut Vec<DeepCryptoExpr>,
) -> Result<(), String> {
    match expr {
        DeepCryptoExpr::App(ref head, ref args) if head == "opaque_args" && args.len() == 2 => {
            out.push(args[0].clone());
            decode_opaque_args(args[1].clone(), out)
        }
        DeepCryptoExpr::Var(ref name) if name == "opaque_nil" => Ok(()),
        other => Err(format!("malformed opaque argument list: {:?}", other)),
    }
}

fn sexp_list_to_crypto_expr(head: &str, mut args: Vec<DeepCryptoExpr>) -> Result<DeepCryptoExpr, String> {
    // Special binder forms: `(sample x D body)` and `(game_let x rhs body)`
    if head == "sample" && args.len() == 3 {
        let body = args.pop().unwrap();
        let dist = normalize_sample_dist(&expr_to_atom_name(&args.pop().unwrap()));
        let var = expr_to_atom_name(&args.pop().unwrap());
        return Ok(DeepCryptoExpr::Sample(var, dist, Box::new(body)));
    }
    if (head == "game_let" || head == "let" || head == "letBind") && args.len() == 3 {
        let body = args.pop().unwrap();
        let rhs = args.pop().unwrap();
        let var = expr_to_atom_name(&args.pop().unwrap());
        return Ok(DeepCryptoExpr::LetBind(var, Box::new(rhs), Box::new(body)));
    }
    if head == "opaque" && args.len() == 2 {
        let args_list = args.pop().unwrap();
        let fn_expr = args.pop().unwrap();
        let fn_name = expr_to_atom_name(&fn_expr);
        let mut out_args = Vec::new();
        decode_opaque_args(args_list, &mut out_args)?;
        return Ok(DeepCryptoExpr::App(fn_name, out_args));
    }

    // Unary ops (1 arg)
    if args.len() == 1 {
        let un_op = match head {
            "neg" => Some(DeepCryptoUnOp::Neg),
            "bneg" => Some(DeepCryptoUnOp::BvNeg),
            "bnot" | "not" => Some(DeepCryptoUnOp::BvNot),
            "ginv" | "inv" => Some(DeepCryptoUnOp::GrpInv),
            "ntt" => Some(DeepCryptoUnOp::Ntt),
            "intt" => Some(DeepCryptoUnOp::Intt),
            "ro_hash" => Some(DeepCryptoUnOp::RoHash),
            "sponge_pad" => Some(DeepCryptoUnOp::SpongePad),
            "chop" | "md_chop" => Some(DeepCryptoUnOp::MdChop),
            "blind_handle" => Some(DeepCryptoUnOp::BlindHandle),
            "fst" => Some(DeepCryptoUnOp::ProjFst),
            "snd" => Some(DeepCryptoUnOp::ProjSnd),
            _ => None,
        };
        if let Some(op) = un_op {
            let e = args.pop().unwrap();
            return Ok(DeepCryptoExpr::UnOp(op, Box::new(e)));
        }
    }

    // Binary ops (2 args)
    if args.len() == 2 {
        let bin_op = match head {
            "xor" => Some(DeepCryptoBinOp::Xor),
            "and" => Some(DeepCryptoBinOp::BvAnd),
            "or" => Some(DeepCryptoBinOp::BvOr),
            "badd" => Some(DeepCryptoBinOp::BvAdd),
            "bsub" => Some(DeepCryptoBinOp::BvSub),
            "shl" => Some(DeepCryptoBinOp::BvShl),
            "shr" => Some(DeepCryptoBinOp::BvShr),
            "rotl" => Some(DeepCryptoBinOp::Rotl),
            "rotr" => Some(DeepCryptoBinOp::Rotr),
            "add" => Some(DeepCryptoBinOp::ModAdd),
            "sub" => Some(DeepCryptoBinOp::ModSub),
            "mul" | "bmul" => Some(DeepCryptoBinOp::ModMul),
            "gmul" => Some(DeepCryptoBinOp::Gmul),
            "gexp" | "pow" => Some(DeepCryptoBinOp::Gexp),
            "pairing" => Some(DeepCryptoBinOp::Pairing),
            "ct_mul" => Some(DeepCryptoBinOp::CtMul),
            "dec" | "paillier_dec" | "gm_dec" | "elgamal_dec" => Some(DeepCryptoBinOp::Dec),
            "tdp_eval" => Some(DeepCryptoBinOp::TdpEval),
            "tdp_inv" => Some(DeepCryptoBinOp::TdpInv),
            "pedersen_commit" => Some(DeepCryptoBinOp::PedersenCom),
            "gl_bit" => Some(DeepCryptoBinOp::GlInnerProd),
            "ro" => Some(DeepCryptoBinOp::RoQuery),
            "ro_dom_sep" => Some(DeepCryptoBinOp::RoDomainSplit),
            "comp" | "pkg_seq" => Some(DeepCryptoBinOp::PkgSeq),
            "par" => Some(DeepCryptoBinOp::PkgPar),
            "frame_sep" => Some(DeepCryptoBinOp::FrameSep),
            "presample_commit" => Some(DeepCryptoBinOp::PresampleCommit),
            "presample_reprogram" => Some(DeepCryptoBinOp::PresampleReprogram),
            "reject_unroll" => Some(DeepCryptoBinOp::RejectUnroll),
            "hcoeff_split" => Some(DeepCryptoBinOp::HcoeffSplit),
            "indiff_sim" => Some(DeepCryptoBinOp::IndiffSim),
            "agm_lin_rep" => Some(DeepCryptoBinOp::AgmLinRep),
            "agm_pair_check" => Some(DeepCryptoBinOp::AgmPairCheck),
            "kzg_open" => Some(DeepCryptoBinOp::KzgOpen),
            _ => None,
        };
        if let Some(op) = bin_op {
            let rhs = args.pop().unwrap();
            let lhs = args.pop().unwrap();
            return Ok(DeepCryptoExpr::BinOp(op, Box::new(lhs), Box::new(rhs)));
        }
    }

    Ok(DeepCryptoExpr::App(head.to_string(), args))
}

// ============================================================================
// 2. Canonical Game AST (`CanonExpr`, `CanonStmt`, `CanonGame`)
// ============================================================================

/// Canonicalized pure/cryptographic expression AST with total ordering for deterministic sorting.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonExpr {
    Int(i128),
    Bool(bool),
    Str(String),
    Var(String),
    Unary {
        op: CanonUnaryOp,
        expr: Box<CanonExpr>,
    },
    Binary {
        op: CanonBinOp,
        lhs: Box<CanonExpr>,
        rhs: Box<CanonExpr>,
    },
    Call {
        callee: String,
        args: Vec<CanonExpr>,
    },
    Tuple(Vec<CanonExpr>),
    IfExpr {
        cond: Box<CanonExpr>,
        then_expr: Box<CanonExpr>,
        else_expr: Box<CanonExpr>,
    },
    Lambda {
        params: Vec<String>,
        body: Box<CanonExpr>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonUnaryOp {
    Neg,
    BitNot,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonBinOp {
    Pow,
    Mul,
    Div,
    Mod,
    Add,
    Sub,
    RotL,
    RotR,
    Shl,
    Shr,
    Concat,
    BitAnd,
    Xor,
    BitOr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Other,
}

impl CanonBinOp {
    fn is_commutative(self) -> bool {
        matches!(
            self,
            CanonBinOp::Add
                | CanonBinOp::Mul
                | CanonBinOp::Xor
                | CanonBinOp::BitAnd
                | CanonBinOp::BitOr
                | CanonBinOp::Eq
                | CanonBinOp::Ne
                | CanonBinOp::And
                | CanonBinOp::Or
        )
    }
}

/// Canonicalized game statement AST.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonStmt {
    Assign {
        var: String,
        rhs: CanonExpr,
    },
    Sample {
        var: String,
        dist: CanonExpr,
    },
    /// Effectful randomized/adversary/oracle call (`x <- f(...)`): NEVER CSE'd, reordered, or dead-eliminated.
    Recv {
        var: String,
        source: CanonExpr,
    },
    Return(Option<CanonExpr>),
    Verify {
        cond: CanonExpr,
        abort_msg: Option<String>,
    },
    If {
        cond: CanonExpr,
        then_branch: Vec<CanonStmt>,
        else_branch: Vec<CanonStmt>,
    },
    For {
        var: String,
        iter: CanonExpr,
        body: Vec<CanonStmt>,
    },
    While {
        cond: CanonExpr,
        expected_iters: Option<CanonExpr>,
        body: Vec<CanonStmt>,
    },
    Send {
        to: String,
        msg: CanonExpr,
    },
    EffectExpr(CanonExpr),
}

/// A canonicalized `.oven` game along with its lowered deep `CryptoExpr` and BLAKE3 digest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CanonGame {
    pub name: String,
    pub stmts: Vec<CanonStmt>,
    pub crypto_expr: DeepCryptoExpr,
    pub digest: String,
}

// ============================================================================
// 3. Lowering `.oven` AST -> `CanonStmt` / `CanonExpr`
// ============================================================================

fn from_syntax_unary(op: UnaryOp) -> CanonUnaryOp {
    match op {
        UnaryOp::Neg => CanonUnaryOp::Neg,
        UnaryOp::BitNot => CanonUnaryOp::BitNot,
        UnaryOp::Not => CanonUnaryOp::Not,
        UnaryOp::Inv => CanonUnaryOp::Neg, // unreachable: UnaryOp::Inv is lowered to Pow(_, -1) above
    }
}

fn from_syntax_binop(op: BinOp) -> CanonBinOp {
    match op {
        BinOp::Pow => CanonBinOp::Pow,
        BinOp::Mul => CanonBinOp::Mul,
        BinOp::Div => CanonBinOp::Div,
        BinOp::Mod => CanonBinOp::Mod,
        BinOp::Add => CanonBinOp::Add,
        BinOp::Sub => CanonBinOp::Sub,
        BinOp::RotL => CanonBinOp::RotL,
        BinOp::RotR => CanonBinOp::RotR,
        BinOp::Shl => CanonBinOp::Shl,
        BinOp::Shr => CanonBinOp::Shr,
        BinOp::Concat => CanonBinOp::Concat,
        BinOp::BitAnd => CanonBinOp::BitAnd,
        BinOp::Xor => CanonBinOp::Xor,
        BinOp::BitOr => CanonBinOp::BitOr,
        BinOp::Eq => CanonBinOp::Eq,
        BinOp::Ne => CanonBinOp::Ne,
        BinOp::Lt => CanonBinOp::Lt,
        BinOp::Le => CanonBinOp::Le,
        BinOp::Gt => CanonBinOp::Gt,
        BinOp::Ge => CanonBinOp::Ge,
        BinOp::And => CanonBinOp::And,
        BinOp::Or => CanonBinOp::Or,
        _ => CanonBinOp::Other,
    }
}

fn pattern_primary_name(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(s) => s.clone(),
        Pattern::Wildcard => "_".to_string(),
        Pattern::Tuple(ps) => ps
            .iter()
            .map(pattern_primary_name)
            .collect::<Vec<_>>()
            .join("_"),
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => base.clone(),
        Pattern::Constructor { name, .. } => name.clone(),
        Pattern::Literal(_) => "_lit".to_string(),
    }
}

pub fn lower_syntax_expr(expr: &Expr) -> CanonExpr {
    match expr {
        Expr::Int(n) => CanonExpr::Int(*n),
        Expr::BigInt(s) => s
            .parse::<i128>()
            .map(CanonExpr::Int)
            .unwrap_or_else(|_| CanonExpr::Str(format!("$bigint${s}"))),
        Expr::Float(f) => CanonExpr::Call {
            callee: "__float".to_string(),
            args: vec![CanonExpr::Str(format!("$f64${:016x}", f.to_bits()))],
        },
        Expr::Bool(b) => CanonExpr::Bool(*b),
        Expr::Str(s) => CanonExpr::Str(format!("$str${s}")),
        Expr::Bits { raw, width } => {
            if let Some(w) = width {
                CanonExpr::Call {
                    callee: "$bvlit".to_string(),
                    args: vec![CanonExpr::Int(*w as i128), CanonExpr::Str(raw.clone())],
                }
            } else {
                CanonExpr::Str(format!("$bitslit${raw}"))
            }
        }
        Expr::HexBytes(bs) => {
            use std::fmt::Write as _;
            let mut hex = String::with_capacity(7 + bs.len() * 2);
            hex.push_str("$bytes$");
            for b in bs {
                let _ = write!(&mut hex, "{b:02x}");
            }
            CanonExpr::Str(hex)
        }
        Expr::Ident(s) => CanonExpr::Var(s.clone()),
        Expr::Unary {
            op: UnaryOp::Inv,
            expr,
        } => CanonExpr::Binary {
            op: CanonBinOp::Pow,
            lhs: Box::new(lower_syntax_expr(&expr.node)),
            rhs: Box::new(CanonExpr::Unary {
                op: CanonUnaryOp::Neg,
                expr: Box::new(CanonExpr::Int(1)),
            }),
        },
        Expr::Unary { op, expr } => CanonExpr::Unary {
            op: from_syntax_unary(*op),
            expr: Box::new(lower_syntax_expr(&expr.node)),
        },
        Expr::Binary { op, lhs, rhs } => CanonExpr::Binary {
            op: from_syntax_binop(*op),
            lhs: Box::new(lower_syntax_expr(&lhs.node)),
            rhs: Box::new(lower_syntax_expr(&rhs.node)),
        },
        Expr::Call { callee, args, .. } => {
            let lower_call_arg = |a: &CallArg| {
                let v = lower_syntax_expr(&a.value.node);
                if let Some(label) = &a.name {
                    CanonExpr::Call {
                        callee: format!("__named_{label}"),
                        args: vec![v],
                    }
                } else {
                    v
                }
            };
            let mut lowered_args: Vec<CanonExpr> = args.iter().map(lower_call_arg).collect();
            match &callee.node {
                Expr::Ident(s) => CanonExpr::Call {
                    callee: s.clone(),
                    args: lowered_args,
                },
                Expr::Field { base, field } => {
                    if is_simple_path_expr(&base.node) {
                        CanonExpr::Call {
                            callee: format!("{}.{field}", expr_flat_name(&base.node)),
                            args: lowered_args,
                        }
                    } else {
                        // Preserve complex method receiver (e.g. `xs[0].len()` vs `xs[1].len()`, `AUD-PRV-03`).
                        let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
                        full_args.push(lower_syntax_expr(&base.node));
                        full_args.append(&mut lowered_args);
                        CanonExpr::Call {
                            callee: format!("__method_{field}"),
                            args: full_args,
                        }
                    }
                }
                other => {
                    // Curried / dynamic callee such as `Z(101)(7)` — preserve full callee expression!
                    let mut full_args = Vec::with_capacity(lowered_args.len() + 1);
                    full_args.push(lower_syntax_expr(other));
                    full_args.append(&mut lowered_args);
                    CanonExpr::Call {
                        callee: "__apply".to_string(),
                        args: full_args,
                    }
                }
            }
        }
        Expr::Field { base, field } => CanonExpr::Call {
            callee: format!("field.{field}"),
            args: vec![lower_syntax_expr(&base.node)],
        },
        Expr::Index { base, index } => CanonExpr::Call {
            callee: "index".to_string(),
            args: vec![lower_syntax_expr(&base.node), lower_syntax_expr(&index.node)],
        },
        Expr::Tuple(xs) => CanonExpr::Tuple(xs.iter().map(|x| lower_syntax_expr(&x.node)).collect()),
        Expr::List(xs) => CanonExpr::Call {
            callee: "__list".to_string(),
            args: xs.iter().map(|x| lower_syntax_expr(&x.node)).collect(),
        },
        Expr::Set(xs) => CanonExpr::Call {
            callee: "__set".to_string(),
            args: xs.iter().map(|x| lower_syntax_expr(&x.node)).collect(),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(lower_syntax_expr(&cond.node)),
            then_expr: Box::new(lower_syntax_expr(&then_expr.node)),
            else_expr: Box::new(lower_syntax_expr(&else_expr.node)),
        },
        Expr::Lambda { params, body } => {
            let pnames = params.iter().map(|p| p.name.clone()).collect();
            let b = match body {
                LambdaBody::Expr(e) => lower_syntax_expr(&e.node),
                LambdaBody::Block(stmts) => {
                    let cstmts = lower_syntax_stmts(stmts);
                    lower_lambda_block_stmts(&cstmts)
                }
            };
            CanonExpr::Lambda {
                params: pnames,
                body: Box::new(b),
            }
        }
        Expr::InlineSample(d) => CanonExpr::Call {
            callee: "sample_inline".to_string(),
            args: vec![lower_syntax_expr(&d.node)],
        },
        Expr::Range { start, end, inclusive } => CanonExpr::Call {
            callee: if *inclusive { "range_inc" } else { "range" }.to_string(),
            args: vec![lower_syntax_expr(&start.node), lower_syntax_expr(&end.node)],
        },
        _ => CanonExpr::Str(format!("{expr:?}")),
    }
}

fn lower_lambda_block_stmts(stmts: &[CanonStmt]) -> CanonExpr {
    let Some((head, tail)) = stmts.split_first() else {
        return CanonExpr::Int(0);
    };
    if tail.is_empty() {
        return match head {
            CanonStmt::Return(Some(e)) | CanonStmt::EffectExpr(e) => e.clone(),
            CanonStmt::Return(None) => CanonExpr::Call {
                callee: "__unit".to_string(),
                args: Vec::new(),
            },
            other => lower_lambda_block_seq_head(other, CanonExpr::Call {
                callee: "__unit".to_string(),
                args: Vec::new(),
            }),
        };
    }
    let rest = lower_lambda_block_stmts(tail);
    lower_lambda_block_seq_head(head, rest)
}

fn lower_lambda_block_seq_head(head: &CanonStmt, rest: CanonExpr) -> CanonExpr {
    match head {
        CanonStmt::Assign { var, rhs } => CanonExpr::Call {
            callee: "__lambda_let".to_string(),
            args: vec![CanonExpr::Var(var.clone()), rhs.clone(), rest],
        },
        CanonStmt::Sample { var, dist } => CanonExpr::Call {
            callee: "__lambda_sample".to_string(),
            args: vec![CanonExpr::Var(var.clone()), dist.clone(), rest],
        },
        CanonStmt::Recv { var, source } => CanonExpr::Call {
            callee: "__lambda_recv".to_string(),
            args: vec![CanonExpr::Var(var.clone()), source.clone(), rest],
        },
        CanonStmt::Return(Some(e)) => CanonExpr::Call {
            callee: "__lambda_ret_seq".to_string(),
            args: vec![e.clone(), rest],
        },
        CanonStmt::Return(None) => CanonExpr::Call {
            callee: "__lambda_ret_seq".to_string(),
            args: vec![
                CanonExpr::Call {
                    callee: "__unit".to_string(),
                    args: Vec::new(),
                },
                rest,
            ],
        },
        CanonStmt::Verify { cond, abort_msg } => {
            let mut args = vec![cond.clone()];
            if let Some(msg) = abort_msg {
                args.push(CanonExpr::Str(msg.clone()));
            }
            args.push(rest);
            CanonExpr::Call {
                callee: "__lambda_verify".to_string(),
                args,
            }
        }
        CanonStmt::If {
            cond,
            then_branch,
            else_branch,
        } => CanonExpr::Call {
            callee: "__lambda_if_seq".to_string(),
            args: vec![
                cond.clone(),
                lower_lambda_block_stmts(then_branch),
                lower_lambda_block_stmts(else_branch),
                rest,
            ],
        },
        CanonStmt::For { var, iter, body } => CanonExpr::Call {
            callee: "__lambda_for".to_string(),
            args: vec![
                CanonExpr::Var(var.clone()),
                iter.clone(),
                lower_lambda_block_stmts(body),
                rest,
            ],
        },
        CanonStmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let mut args = vec![cond.clone()];
            if let Some(exp) = expected_iters {
                args.push(exp.clone());
            }
            args.push(lower_lambda_block_stmts(body));
            args.push(rest);
            CanonExpr::Call {
                callee: "__lambda_while".to_string(),
                args,
            }
        }
        CanonStmt::Send { to, msg } => CanonExpr::Call {
            callee: "__lambda_send".to_string(),
            args: vec![CanonExpr::Str(to.clone()), msg.clone(), rest],
        },
        CanonStmt::EffectExpr(e) => CanonExpr::Call {
            callee: "__lambda_seq".to_string(),
            args: vec![e.clone(), rest],
        },
    }
}

fn is_simple_path_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Field { base, .. } => is_simple_path_expr(&base.node),
        _ => false,
    }
}

fn expr_flat_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", expr_flat_name(&base.node)),
        _ => "fn".to_string(),
    }
}

fn lower_pattern_tag(pat: &Pattern) -> CanonExpr {
    match pat {
        Pattern::Ident(s) => CanonExpr::Str(format!("$pat_id${s}")),
        Pattern::Wildcard => CanonExpr::Str("$pat_wild$".to_string()),
        Pattern::Literal(e) => lower_syntax_expr(&e.node),
        Pattern::Tuple(ps) => CanonExpr::Tuple(ps.iter().map(lower_pattern_tag).collect()),
        Pattern::Constructor { name, args } => CanonExpr::Call {
            callee: format!("__pat_ctor_{name}"),
            args: args.iter().map(lower_pattern_tag).collect(),
        },
        Pattern::Index { base, index } => CanonExpr::Call {
            callee: "__pat_index".to_string(),
            args: vec![CanonExpr::Var(base.clone()), lower_syntax_expr(&index.node)],
        },
        Pattern::Field { base, field } => CanonExpr::Call {
            callee: format!("__pat_field_{field}"),
            args: vec![CanonExpr::Var(base.clone())],
        },
    }
}

/// Lower a pattern assignment into `CanonStmt`s without collapsing index/field writes (`W1-P2-24`).
/// - `T[idx] = val` -> `T = tbl_upd(T, idx, val)`
/// - `obj.f = val` -> `obj = field_upd(obj, "$field$f", val)`
fn emit_pattern_assign(pattern: &Pattern, rhs: CanonExpr, out: &mut Vec<CanonStmt>) {
    match pattern {
        Pattern::Wildcard => {}
        Pattern::Ident(name) => {
            out.push(CanonStmt::Assign {
                var: name.clone(),
                rhs,
            });
        }
        Pattern::Index { base, index } => {
            out.push(CanonStmt::Assign {
                var: base.clone(),
                rhs: CanonExpr::Call {
                    callee: "tbl_upd".to_string(),
                    args: vec![
                        CanonExpr::Var(base.clone()),
                        lower_syntax_expr(&index.node),
                        rhs,
                    ],
                },
            });
        }
        Pattern::Field { base, field } => {
            out.push(CanonStmt::Assign {
                var: base.clone(),
                rhs: CanonExpr::Call {
                    callee: "field_upd".to_string(),
                    args: vec![
                        CanonExpr::Var(base.clone()),
                        CanonExpr::Str(format!("$field${field}")),
                        rhs,
                    ],
                },
            });
        }
        Pattern::Tuple(pats) => {
            if let CanonExpr::Tuple(elems) = rhs {
                if elems.len() == pats.len() {
                    for (p, el) in pats.iter().zip(elems.into_iter()) {
                        emit_pattern_assign(p, el, out);
                    }
                    return;
                }
                let tmp = format!("__tup_tmp_{}", out.len());
                out.push(CanonStmt::Assign {
                    var: tmp.clone(),
                    rhs: CanonExpr::Tuple(elems),
                });
                for (idx, p) in pats.iter().enumerate() {
                    if !matches!(p, Pattern::Wildcard) {
                        emit_pattern_assign(
                            p,
                            CanonExpr::Call {
                                callee: format!("__proj_{idx}"),
                                args: vec![CanonExpr::Var(tmp.clone())],
                            },
                            out,
                        );
                    }
                }
                return;
            }
            let tmp = format!("__tup_tmp_{}", out.len());
            out.push(CanonStmt::Assign {
                var: tmp.clone(),
                rhs,
            });
            for (idx, p) in pats.iter().enumerate() {
                if !matches!(p, Pattern::Wildcard) {
                    emit_pattern_assign(
                        p,
                        CanonExpr::Call {
                            callee: format!("__proj_{idx}"),
                            args: vec![CanonExpr::Var(tmp.clone())],
                        },
                        out,
                    );
                }
            }
        }
        other => {
            out.push(CanonStmt::Assign {
                var: pattern_primary_name(other),
                rhs,
            });
        }
    }
}

pub fn lower_syntax_stmts(stmts: &[Spanned<Stmt>]) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                emit_pattern_assign(pattern, lower_syntax_expr(&value.node), &mut out);
            }
            Stmt::Sample { pattern, dist } => {
                let d = lower_syntax_expr(&dist.node);
                if matches!(
                    pattern,
                    Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Tuple(_)
                ) {
                    let tmp = format!("__samp_tmp_{}", out.len());
                    out.push(CanonStmt::Sample {
                        var: tmp.clone(),
                        dist: d,
                    });
                    emit_pattern_assign(pattern, CanonExpr::Var(tmp), &mut out);
                } else {
                    out.push(CanonStmt::Sample {
                        var: pattern_primary_name(pattern),
                        dist: d,
                    });
                }
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let src = lower_syntax_expr(&source.node);
                if matches!(
                    pattern,
                    Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Tuple(_)
                ) {
                    let tmp = format!("__recv_tmp_{}", out.len());
                    out.push(CanonStmt::Recv {
                        var: tmp.clone(),
                        source: src,
                    });
                    emit_pattern_assign(pattern, CanonExpr::Var(tmp), &mut out);
                } else {
                    out.push(CanonStmt::Recv {
                        var: pattern_primary_name(pattern),
                        source: src,
                    });
                }
            }
            Stmt::Return(e) => {
                out.push(CanonStmt::Return(e.as_ref().map(|x| lower_syntax_expr(&x.node))));
            }
            Stmt::Output(e) | Stmt::Yield(e) => {
                out.push(CanonStmt::Return(Some(lower_syntax_expr(&e.node))));
            }
            Stmt::Verify { cond, abort_msg } => {
                out.push(CanonStmt::Verify {
                    cond: lower_syntax_expr(&cond.node),
                    abort_msg: abort_msg.clone(),
                });
            }
            Stmt::Assert { cond, msg } => {
                out.push(CanonStmt::Verify {
                    cond: lower_syntax_expr(&cond.node),
                    abort_msg: msg.clone(),
                });
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                out.push(CanonStmt::If {
                    cond: lower_syntax_expr(&cond.node),
                    then_branch: lower_syntax_stmts(then_branch),
                    else_branch: else_branch
                        .as_deref()
                        .map(lower_syntax_stmts)
                        .unwrap_or_default(),
                });
            }
            Stmt::For { var, iter, body } => {
                out.push(CanonStmt::For {
                    var: pattern_primary_name(var),
                    iter: lower_syntax_expr(&iter.node),
                    body: lower_syntax_stmts(body),
                });
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                out.push(CanonStmt::While {
                    cond: lower_syntax_expr(&cond.node),
                    expected_iters: expected_iters
                        .as_ref()
                        .map(|e| lower_syntax_expr(&e.node)),
                    body: lower_syntax_stmts(body),
                });
            }
            Stmt::Send { msg, to } => {
                out.push(CanonStmt::Send {
                    to: to.clone(),
                    msg: lower_syntax_expr(&msg.node),
                });
            }
            Stmt::Expr(e) => {
                out.push(CanonStmt::EffectExpr(lower_syntax_expr(&e.node)));
            }
            // R3-PRV-03: Never silently drop control-flow / leakage / abort statements!
            Stmt::Match { scrutinee, arms } => {
                let mut args = vec![lower_syntax_expr(&scrutinee.node)];
                for (pat, body) in arms {
                    let body_stmts = lower_syntax_stmts(body);
                    let arm_val = body_stmts
                        .into_iter()
                        .map(|bs| match bs {
                            CanonStmt::Return(Some(e)) | CanonStmt::EffectExpr(e) => e,
                            CanonStmt::Assign { var, rhs } => CanonExpr::Call {
                                callee: format!("__arm_assign_{var}"),
                                args: vec![rhs],
                            },
                            other => CanonExpr::Str(format!("{other:?}")),
                        })
                        .collect();
                    args.push(CanonExpr::Call {
                        callee: "__match_arm".to_string(),
                        args: vec![lower_pattern_tag(pat), CanonExpr::Tuple(arm_val)],
                    });
                }
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_match".to_string(),
                    args,
                }));
            }
            Stmt::Abort(msg) => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_abort".to_string(),
                    args: vec![CanonExpr::Str(
                        msg.clone().unwrap_or_else(|| "abort".to_string()),
                    )],
                }));
            }
            Stmt::Leak(args) => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_leak".to_string(),
                    args: args.iter().map(|a| lower_syntax_expr(&a.value.node)).collect(),
                }));
            }
            Stmt::Deliver { party, msg } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_deliver".to_string(),
                    args: vec![
                        CanonExpr::Str(format!("$party${party}")),
                        lower_syntax_expr(&msg.node),
                    ],
                }));
            }
            Stmt::Loop { body } => {
                let body_stmts = lower_syntax_stmts(body);
                out.push(CanonStmt::While {
                    cond: CanonExpr::Bool(true),
                    expected_iters: None,
                    body: body_stmts,
                });
            }
            Stmt::Break(val) => {
                let args = val
                    .as_ref()
                    .map(|e| vec![lower_syntax_expr(&e.node)])
                    .unwrap_or_default();
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_break".to_string(),
                    args,
                }));
            }
            Stmt::Continue => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_continue".to_string(),
                    args: Vec::new(),
                }));
            }
            Stmt::Print(args) => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_print".to_string(),
                    args: args.iter().map(|e| lower_syntax_expr(&e.node)).collect(),
                }));
            }
            Stmt::Log(args) => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_log".to_string(),
                    args: args.iter().map(|e| lower_syntax_expr(&e.node)).collect(),
                }));
            }
            Stmt::StepRound { round } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_step_round".to_string(),
                    args: vec![lower_syntax_expr(&round.node)],
                }));
            }
            Stmt::Time { expr, .. } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_time".to_string(),
                    args: vec![lower_syntax_expr(&expr.node)],
                }));
            }
            Stmt::BigO { target, .. } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_bigo".to_string(),
                    args: vec![lower_syntax_expr(&target.node)],
                }));
            }
            Stmt::Plot { args } => {
                out.push(CanonStmt::EffectExpr(CanonExpr::Call {
                    callee: "__stmt_plot".to_string(),
                    args: args.iter().map(|a| lower_syntax_expr(&a.value.node)).collect(),
                }));
            }
        }
    }
    out
}

/// Collect all user-defined `fn` names whose bodies perform sampling (`<-$`), oracle/adversary
/// receives (`<-`), inline sampling, or transitively call another impure function (`AUD-PRV-21`).
///
/// RT3-1-4: Stores ALL bodies for every homonymous function across modules, schemes, algebras,
/// and `impl` blocks (both unqualified and module-qualified names) and propagates impurity
/// conservatively across the union so a pure `fn f` in one module can NEVER mask an impure
/// `fn f` in another module.
pub fn collect_impure_fns(decls: &[&Spanned<TopDecl>]) -> BTreeSet<String> {
    let mut fn_bodies: BTreeMap<String, Vec<&[Spanned<Stmt>]>> = BTreeMap::new();
    fn gather<'a>(
        decls: &[&'a Spanned<TopDecl>],
        prefix: Option<&str>,
        out: &mut BTreeMap<String, Vec<&'a [Spanned<Stmt>]>>,
    ) {
        for d in decls {
            match &d.node {
                TopDecl::Fn { name, body, .. } => {
                    out.entry(name.clone()).or_default().push(body.as_slice());
                    if let Some(p) = prefix {
                        out.entry(format!("{p}.{name}"))
                            .or_default()
                            .push(body.as_slice());
                    }
                }
                TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                    let next_prefix = match prefix {
                        Some(p) => format!("{p}.{name}"),
                        None => name.clone(),
                    };
                    let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                    gather(&refs, Some(&next_prefix), out);
                }
                TopDecl::Impl { body, .. } | TopDecl::Algebra { body, .. } => {
                    let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                    gather(&refs, prefix, out);
                }
                _ => {}
            }
        }
    }
    gather(decls, None, &mut fn_bodies);

    fn expr_is_directly_impure(e: &Expr) -> bool {
        match e {
            Expr::InlineSample(_) => true,
            Expr::Unary { expr, .. } | Expr::Card(expr) | Expr::Prob(expr) => {
                expr_is_directly_impure(&expr.node)
            }
            Expr::Binary { lhs, rhs, .. } => {
                expr_is_directly_impure(&lhs.node) || expr_is_directly_impure(&rhs.node)
            }
            Expr::Call { callee, args, .. } => {
                expr_is_directly_impure(&callee.node)
                    || args.iter().any(|a| expr_is_directly_impure(&a.value.node))
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                xs.iter().any(|x| expr_is_directly_impure(&x.node))
            }
            Expr::Map(entries) => entries
                .iter()
                .any(|(k, v)| expr_is_directly_impure(&k.node) || expr_is_directly_impure(&v.node)),
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                expr_is_directly_impure(&elem.node)
                    || expr_is_directly_impure(&iter.node)
                    || filter
                        .as_ref()
                        .is_some_and(|f| expr_is_directly_impure(&f.node))
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                expr_is_directly_impure(&cond.node)
                    || expr_is_directly_impure(&then_expr.node)
                    || expr_is_directly_impure(&else_expr.node)
            }
            Expr::Field { base, .. } => expr_is_directly_impure(&base.node),
            Expr::Index { base, index } => {
                expr_is_directly_impure(&base.node) || expr_is_directly_impure(&index.node)
            }
            Expr::Slice { base, start, end } => {
                expr_is_directly_impure(&base.node)
                    || start
                        .as_ref()
                        .is_some_and(|s| expr_is_directly_impure(&s.node))
                    || end
                        .as_ref()
                        .is_some_and(|en| expr_is_directly_impure(&en.node))
            }
            Expr::Range { start, end, .. } => {
                expr_is_directly_impure(&start.node) || expr_is_directly_impure(&end.node)
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(ex) => expr_is_directly_impure(&ex.node),
                LambdaBody::Block(stmts) => stmts_are_directly_impure(stmts),
            },
            _ => false,
        }
    }

    fn stmts_are_directly_impure(stmts: &[Spanned<Stmt>]) -> bool {
        for s in stmts {
            match &s.node {
                Stmt::Sample { .. } | Stmt::Recv { .. } | Stmt::Leak(_) | Stmt::Abort(_) => {
                    return true;
                }
                Stmt::Assign { value, .. }
                | Stmt::Output(value)
                | Stmt::Yield(value)
                | Stmt::Expr(value)
                | Stmt::Verify { cond: value, .. }
                | Stmt::Assert { cond: value, .. }
                | Stmt::Send { msg: value, .. }
                | Stmt::Deliver { msg: value, .. } => {
                    if expr_is_directly_impure(&value.node) {
                        return true;
                    }
                }
                Stmt::Return(Some(e)) => {
                    if expr_is_directly_impure(&e.node) {
                        return true;
                    }
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    if expr_is_directly_impure(&cond.node)
                        || stmts_are_directly_impure(then_branch)
                        || else_branch.as_deref().is_some_and(stmts_are_directly_impure)
                    {
                        return true;
                    }
                }
                Stmt::For { iter, body, .. } => {
                    if expr_is_directly_impure(&iter.node) || stmts_are_directly_impure(body) {
                        return true;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    if expr_is_directly_impure(&cond.node) || stmts_are_directly_impure(body) {
                        return true;
                    }
                }
                Stmt::Loop { body } => {
                    if stmts_are_directly_impure(body) {
                        return true;
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    if expr_is_directly_impure(&scrutinee.node)
                        || arms.iter().any(|(_, b)| stmts_are_directly_impure(b))
                    {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn collect_dotted_callees_expr(e: &Expr, out: &mut BTreeSet<String>) {
        match e {
            Expr::Call { callee, args, .. } => {
                if let Expr::Field { base, field } = &callee.node {
                    out.insert(field.clone());
                    if is_simple_path_expr(&base.node) {
                        out.insert(format!("{}.{field}", expr_flat_name(&base.node)));
                    }
                }
                collect_dotted_callees_expr(&callee.node, out);
                for a in args {
                    collect_dotted_callees_expr(&a.value.node, out);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::InlineSample(expr)
            | Expr::Card(expr)
            | Expr::Prob(expr) => collect_dotted_callees_expr(&expr.node, out),
            Expr::Binary { lhs, rhs, .. } => {
                collect_dotted_callees_expr(&lhs.node, out);
                collect_dotted_callees_expr(&rhs.node, out);
            }
            Expr::Field { base, .. } => collect_dotted_callees_expr(&base.node, out),
            Expr::Index { base, index } => {
                collect_dotted_callees_expr(&base.node, out);
                collect_dotted_callees_expr(&index.node, out);
            }
            Expr::Slice { base, start, end } => {
                collect_dotted_callees_expr(&base.node, out);
                if let Some(s) = start {
                    collect_dotted_callees_expr(&s.node, out);
                }
                if let Some(en) = end {
                    collect_dotted_callees_expr(&en.node, out);
                }
            }
            Expr::Range { start, end, .. } => {
                collect_dotted_callees_expr(&start.node, out);
                collect_dotted_callees_expr(&end.node, out);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    collect_dotted_callees_expr(&x.node, out);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    collect_dotted_callees_expr(&k.node, out);
                    collect_dotted_callees_expr(&v.node, out);
                }
            }
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                collect_dotted_callees_expr(&elem.node, out);
                collect_dotted_callees_expr(&iter.node, out);
                if let Some(f) = filter {
                    collect_dotted_callees_expr(&f.node, out);
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                collect_dotted_callees_expr(&cond.node, out);
                collect_dotted_callees_expr(&then_expr.node, out);
                collect_dotted_callees_expr(&else_expr.node, out);
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(ex) => collect_dotted_callees_expr(&ex.node, out),
                LambdaBody::Block(stmts) => collect_dotted_callees_stmts(stmts, out),
            },
            _ => {}
        }
    }

    fn collect_dotted_callees_stmts(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
        for s in stmts {
            match &s.node {
                Stmt::Assign { value, .. }
                | Stmt::Output(value)
                | Stmt::Yield(value)
                | Stmt::Expr(value)
                | Stmt::Verify { cond: value, .. }
                | Stmt::Assert { cond: value, .. }
                | Stmt::Send { msg: value, .. }
                | Stmt::Deliver { msg: value, .. } => {
                    collect_dotted_callees_expr(&value.node, out);
                }
                Stmt::Sample { dist, .. } => collect_dotted_callees_expr(&dist.node, out),
                Stmt::Recv { source, .. } => collect_dotted_callees_expr(&source.node, out),
                Stmt::Return(Some(e)) => collect_dotted_callees_expr(&e.node, out),
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    collect_dotted_callees_expr(&cond.node, out);
                    collect_dotted_callees_stmts(then_branch, out);
                    if let Some(eb) = else_branch {
                        collect_dotted_callees_stmts(eb, out);
                    }
                }
                Stmt::For { iter, body, .. } => {
                    collect_dotted_callees_expr(&iter.node, out);
                    collect_dotted_callees_stmts(body, out);
                }
                Stmt::While { cond, body, .. } => {
                    collect_dotted_callees_expr(&cond.node, out);
                    collect_dotted_callees_stmts(body, out);
                }
                Stmt::Loop { body } => collect_dotted_callees_stmts(body, out),
                Stmt::Match { scrutinee, arms } => {
                    collect_dotted_callees_expr(&scrutinee.node, out);
                    for (_, ab) in arms {
                        collect_dotted_callees_stmts(ab, out);
                    }
                }
                _ => {}
            }
        }
    }

    let mut impure = BTreeSet::new();
    for (name, bodies) in &fn_bodies {
        if bodies.iter().any(|body| stmts_are_directly_impure(body)) {
            impure.insert(name.clone());
        }
    }
    // Transitive fixpoint: any fn calling an impure fn (across the union of all
    // homonymous bodies, including module-qualified calls) is also impure.
    loop {
        let mut added = false;
        for (name, bodies) in &fn_bodies {
            if impure.contains(name) {
                continue;
            }
            let mut refs = BTreeSet::new();
            for body in bodies {
                collect_syntax_stmts_all_idents(body, &mut refs);
                collect_dotted_callees_stmts(body, &mut refs);
            }
            if refs.iter().any(|id| impure.contains(id)) {
                impure.insert(name.clone());
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    impure
}

/// File/module-level declaration context used during game lowering (`RT-GW1-6`, `RT-GW1-7`):
/// - `user_defined_fns`: exact + lowercased names of all user-declared `fn`/`sbox` definitions so
///   shadowing builtin cryptographic operator names (`gmul`, `gexp`, `xor`, `e`, `pairing`, `h`,
///   `ro`, `ro_hash`, `chop`, `md_chop`, `ntt`, `intt`, etc.) NEVER lowers to builtin crypto ops.
/// - `declared_group_algebras`: when `Some(set)`, `App("field.<gen>", [Var(alg)])` is treated as
///   a group generator ONLY when `set.contains(alg)` and `!non_group_vars.contains(alg)`.
/// - `non_group_consts`: file/module-level `const` bindings whose declared type is not a group
///   element type, seeded into `non_group_vars`.
#[derive(Debug, Clone, Default)]
pub struct FileLowerContext {
    pub user_defined_fns: BTreeSet<String>,
    pub declared_group_algebras: Option<BTreeSet<String>>,
    pub non_group_consts: BTreeSet<String>,
}

impl FileLowerContext {
    pub fn is_user_defined_fn(&self, callee: &str) -> bool {
        self.user_defined_fns.contains(callee)
            || self.user_defined_fns.contains(&callee.to_ascii_lowercase())
    }

    pub fn is_group_algebra(&self, ident: &str) -> bool {
        if let Some(algebras) = &self.declared_group_algebras {
            algebras.contains(ident)
        } else {
            // Standalone unit-test lowering without file-level declarations: only accept
            // an unbound uppercase algebra identifier (e.g. `G.g`, `H.g`), never lowercase
            // local/struct variables like `b.g`.
            ident.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        }
    }
}

fn is_group_algebra_kind_str(s: &str) -> bool {
    let low = s.to_ascii_lowercase();
    low.contains("group")
        || low.contains("curve")
        || low.contains("pairing")
        || low.contains("bilinear")
        || low.contains("primeorder")
}

fn is_non_group_algebra_kind_str(s: &str) -> bool {
    let low = s.to_ascii_lowercase();
    (low.contains("ring")
        || low.contains("field")
        || low.contains("poly")
        || low.contains("lattice")
        || low.contains("zmod"))
        && !is_group_algebra_kind_str(&low)
}

fn is_group_algebra_type_expr(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path
            .last()
            .is_some_and(|seg| is_group_algebra_kind_str(seg)),
        _ => false,
    }
}

/// Collect file/module-level user function names, declared group algebras, and non-group constants
/// for sound game lowering (`RT-GW1-6`, `RT-GW1-7`).
pub fn collect_file_lower_context(decls: &[&Spanned<TopDecl>]) -> FileLowerContext {
    let mut user_defined_fns = BTreeSet::new();
    let mut declared_group_algebras = BTreeSet::new();
    let mut non_group_consts = BTreeSet::new();

    fn walk(
        decls: &[&Spanned<TopDecl>],
        user_fns: &mut BTreeSet<String>,
        group_algebras: &mut BTreeSet<String>,
        non_group_consts: &mut BTreeSet<String>,
    ) {
        for d in decls {
            match &d.node {
                TopDecl::Fn { name, .. } | TopDecl::SBox { name, .. } => {
                    user_fns.insert(name.clone());
                    user_fns.insert(name.to_ascii_lowercase());
                }
                TopDecl::Algebra {
                    name,
                    bounds,
                    alias,
                    body,
                    ..
                } => {
                    let alias_is_group = alias.as_ref().is_some_and(is_group_algebra_type_expr);
                    let bounds_is_group = bounds.iter().any(|b| is_group_algebra_kind_str(b));
                    let bounds_is_non_group =
                        !bounds.is_empty() && bounds.iter().all(|b| is_non_group_algebra_kind_str(b));
                    let alias_is_non_group = match alias {
                        Some(TypeExpr::Named { path, .. }) => path
                            .last()
                            .is_some_and(|s| is_non_group_algebra_kind_str(s)),
                        _ => false,
                    };
                    if alias_is_group
                        || bounds_is_group
                        || (!bounds_is_non_group && !alias_is_non_group)
                    {
                        group_algebras.insert(name.clone());
                    }
                    let refs: Vec<&Spanned<TopDecl>> = body.iter().collect();
                    walk(&refs, user_fns, group_algebras, non_group_consts);
                }
                TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                    for p in params {
                        if p.ty.as_ref().is_some_and(is_group_algebra_type_expr) {
                            group_algebras.insert(p.name.clone());
                        }
                    }
                    let refs: Vec<&Spanned<TopDecl>> = body.iter().collect();
                    walk(&refs, user_fns, group_algebras, non_group_consts);
                }
                TopDecl::Impl { body, .. } => {
                    let refs: Vec<&Spanned<TopDecl>> = body.iter().collect();
                    walk(&refs, user_fns, group_algebras, non_group_consts);
                }
                TopDecl::Assumption { params, .. } => {
                    for p in params {
                        let is_alg_param = p.ty.as_ref().is_some_and(is_group_algebra_type_expr)
                            || (p.ty.is_none()
                                && p.name
                                    .chars()
                                    .next()
                                    .is_some_and(|c| c.is_ascii_uppercase()));
                        if is_alg_param {
                            group_algebras.insert(p.name.clone());
                        }
                    }
                }
                TopDecl::Const { name, ty, .. } => {
                    if !ty.as_ref().is_some_and(is_group_elem_type_expr) {
                        non_group_consts.insert(name.clone());
                    }
                }
                _ => {}
            }
        }
    }

    walk(
        decls,
        &mut user_defined_fns,
        &mut declared_group_algebras,
        &mut non_group_consts,
    );

    FileLowerContext {
        user_defined_fns,
        declared_group_algebras: Some(declared_group_algebras),
        non_group_consts,
    }
}

// ============================================================================
// 4. ProofFrog-Style Idempotent Canonicalization Passes
// ============================================================================

/// Returns `true` if `expr` is side-effect-free (no adversary, oracle, randomized, or stateful calls).
/// Spec 15 F2: Any call whose receiver is a game parameter (`A.guess`, `A.first`, `A.second`, `A(...)`),
/// any dotted method call on an object/adversary/oracle (except pure field projections `field.*` and
/// deterministic math/byte namespaces), or any oracle/randomized call is EFFECTFUL.
fn is_pure_expr_with_params(expr: &CanonExpr, effect_params: &BTreeSet<String>) -> bool {
    match expr {
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => true,
        CanonExpr::Unary { expr, .. } => is_pure_expr_with_params(expr, effect_params),
        CanonExpr::Binary { lhs, rhs, .. } => {
            is_pure_expr_with_params(lhs, effect_params)
                && is_pure_expr_with_params(rhs, effect_params)
        }
        CanonExpr::Tuple(xs) => xs
            .iter()
            .all(|x| is_pure_expr_with_params(x, effect_params)),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            is_pure_expr_with_params(cond, effect_params)
                && is_pure_expr_with_params(then_expr, effect_params)
                && is_pure_expr_with_params(else_expr, effect_params)
        }
        CanonExpr::Lambda { .. } => true,
        CanonExpr::Call { callee, args } => {
            if effect_params.contains(callee) {
                return false;
            }
            if let Some((recv, _method)) = callee.split_once('.') {
                if effect_params.contains(recv) {
                    return false;
                }
                // `Expr::Field { base, field }` lowers to `Call { callee: "field.<f>", args: [base] }`.
                // Known pure namespaces remain pure; all other object/adversary/oracle method calls
                // (e.g. `A.guess`, `A.first`, `A.second`, `O.query`, `RO.eval`, `Adv.run`) are EFFECTFUL.
                let pure_namespace = matches!(
                    recv,
                    "field" | "math" | "Bytes" | "Bits" | "Utf8" | "Int" | "ZMod" | "Curve"
                );
                if !pure_namespace {
                    return false;
                }
            }
            let low = callee.to_ascii_lowercase();
            let effectful = low.starts_with("oracle")
                || low.starts_with("ro.")
                || low.starts_with("__on_")
                || low.starts_with("__stmt_")
                || low.starts_with("__loop_mut")
                || low.starts_with("adv_")
                || low == "adv"
                || low.contains("reprogram")
                || low.contains("query")
                || low.contains("send")
                || low.contains("deliver")
                || low.contains("abort")
                || low.contains("sample_inline")
                || low.contains("write")
                || low.contains("put")
                || low.contains("update")
                || low == "tbl_upd"
                || low == "field_upd"
                || low.contains("recv")
                || low.contains("random")
                || low.contains("rand_")
                || low == "rand";
            !effectful
                && args
                    .iter()
                    .all(|a| is_pure_expr_with_params(a, effect_params))
        }
    }
}

/// Normalize expressions: double negation, boolean identities, commutative operand sorting
/// (ONLY on pure sub-expressions so effectful calls are never reordered!), and constant `IfExpr` folding.
pub fn normalize_canon_expr(expr: &CanonExpr) -> CanonExpr {
    let empty = BTreeSet::new();
    normalize_canon_expr_with_params(expr, &empty)
}

fn normalize_canon_expr_with_params(
    expr: &CanonExpr,
    effect_params: &BTreeSet<String>,
) -> CanonExpr {
    match expr {
        CanonExpr::Unary { op, expr: inner } => {
            let e = normalize_canon_expr_with_params(inner, effect_params);
            match (*op, e) {
                (CanonUnaryOp::Not, CanonExpr::Bool(b)) => CanonExpr::Bool(!b),
                (
                    CanonUnaryOp::Not,
                    CanonExpr::Unary {
                        op: CanonUnaryOp::Not,
                        expr: inner2,
                    },
                ) => *inner2,
                (
                    CanonUnaryOp::Not,
                    CanonExpr::Binary {
                        op: CanonBinOp::Eq,
                        lhs,
                        rhs,
                    },
                ) => normalize_canon_expr_with_params(
                    &CanonExpr::Binary {
                        op: CanonBinOp::Ne,
                        lhs,
                        rhs,
                    },
                    effect_params,
                ),
                (
                    CanonUnaryOp::Not,
                    CanonExpr::Binary {
                        op: CanonBinOp::Ne,
                        lhs,
                        rhs,
                    },
                ) => normalize_canon_expr_with_params(
                    &CanonExpr::Binary {
                        op: CanonBinOp::Eq,
                        lhs,
                        rhs,
                    },
                    effect_params,
                ),
                (
                    CanonUnaryOp::Neg,
                    CanonExpr::Unary {
                        op: CanonUnaryOp::Neg,
                        expr: inner2,
                    },
                ) => *inner2,
                (
                    CanonUnaryOp::BitNot,
                    CanonExpr::Unary {
                        op: CanonUnaryOp::BitNot,
                        expr: inner2,
                    },
                ) => *inner2,
                (op2, e2) => CanonExpr::Unary {
                    op: op2,
                    expr: Box::new(e2),
                },
            }
        }
        CanonExpr::Binary { op, lhs, rhs } => {
            let mut l = normalize_canon_expr_with_params(lhs, effect_params);
            let mut r = normalize_canon_expr_with_params(rhs, effect_params);
            if op.is_commutative()
                && is_pure_expr_with_params(&l, effect_params)
                && is_pure_expr_with_params(&r, effect_params)
                && l > r
            {
                std::mem::swap(&mut l, &mut r);
            }
            CanonExpr::Binary {
                op: *op,
                lhs: Box::new(l),
                rhs: Box::new(r),
            }
        }
        CanonExpr::Call { callee, args } => CanonExpr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| normalize_canon_expr_with_params(a, effect_params))
                .collect(),
        },
        CanonExpr::Tuple(xs) => CanonExpr::Tuple(
            xs.iter()
                .map(|x| normalize_canon_expr_with_params(x, effect_params))
                .collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let c = normalize_canon_expr_with_params(cond, effect_params);
            let t = normalize_canon_expr_with_params(then_expr, effect_params);
            let e = normalize_canon_expr_with_params(else_expr, effect_params);
            match c {
                CanonExpr::Bool(true) => t,
                CanonExpr::Bool(false) => e,
                CanonExpr::Unary {
                    op: CanonUnaryOp::Not,
                    expr: inner_c,
                } => CanonExpr::IfExpr {
                    cond: inner_c,
                    then_expr: Box::new(e),
                    else_expr: Box::new(t),
                },
                other => {
                    if t == e && is_pure_expr_with_params(&other, effect_params) {
                        t
                    } else {
                        CanonExpr::IfExpr {
                            cond: Box::new(other),
                            then_expr: Box::new(t),
                            else_expr: Box::new(e),
                        }
                    }
                }
            }
        }
        CanonExpr::Lambda { params, body } => CanonExpr::Lambda {
            params: params.clone(),
            body: Box::new(normalize_canon_expr_with_params(body, effect_params)),
        },
        atom => atom.clone(),
    }
}

/// Branch normalization pass over statements.
fn normalize_branches(stmts: &[CanonStmt], effect_params: &BTreeSet<String>) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => out.push(CanonStmt::Assign {
                var: var.clone(),
                rhs: normalize_canon_expr_with_params(rhs, effect_params),
            }),
            CanonStmt::Sample { var, dist } => out.push(CanonStmt::Sample {
                var: var.clone(),
                dist: normalize_canon_expr_with_params(dist, effect_params),
            }),
            CanonStmt::Recv { var, source } => out.push(CanonStmt::Recv {
                var: var.clone(),
                source: normalize_canon_expr_with_params(source, effect_params),
            }),
            CanonStmt::Return(e) => {
                out.push(CanonStmt::Return(
                    e.as_ref()
                        .map(|ex| normalize_canon_expr_with_params(ex, effect_params)),
                ));
            }
            CanonStmt::Verify { cond, abort_msg } => out.push(CanonStmt::Verify {
                cond: normalize_canon_expr_with_params(cond, effect_params),
                abort_msg: abort_msg.clone(),
            }),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = normalize_canon_expr_with_params(cond, effect_params);
                let tb = normalize_branches(then_branch, effect_params);
                let eb = normalize_branches(else_branch, effect_params);
                match c {
                    CanonExpr::Bool(true) => out.extend(tb),
                    CanonExpr::Bool(false) => out.extend(eb),
                    CanonExpr::Unary {
                        op: CanonUnaryOp::Not,
                        expr: inner_c,
                    } if !eb.is_empty() => {
                        out.push(CanonStmt::If {
                            cond: *inner_c,
                            then_branch: eb,
                            else_branch: tb,
                        });
                    }
                    other => {
                        if tb == eb && is_pure_expr_with_params(&other, effect_params) {
                            out.extend(tb);
                        } else if tb.is_empty()
                            && eb.is_empty()
                            && is_pure_expr_with_params(&other, effect_params)
                        {
                            // Dead pure empty branch eliminated
                        } else {
                            out.push(CanonStmt::If {
                                cond: other,
                                then_branch: tb,
                                else_branch: eb,
                            });
                        }
                    }
                }
            }
            CanonStmt::For { var, iter, body } => out.push(CanonStmt::For {
                var: var.clone(),
                iter: normalize_canon_expr_with_params(iter, effect_params),
                body: normalize_branches(body, effect_params),
            }),
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => out.push(CanonStmt::While {
                cond: normalize_canon_expr_with_params(cond, effect_params),
                expected_iters: expected_iters
                    .as_ref()
                    .map(|ex| normalize_canon_expr_with_params(ex, effect_params)),
                body: normalize_branches(body, effect_params),
            }),
            CanonStmt::Send { to, msg } => out.push(CanonStmt::Send {
                to: to.clone(),
                msg: normalize_canon_expr_with_params(msg, effect_params),
            }),
            CanonStmt::EffectExpr(e) => {
                let ne = normalize_canon_expr_with_params(e, effect_params);
                if !is_pure_expr_with_params(&ne, effect_params) {
                    out.push(CanonStmt::EffectExpr(ne));
                }
            }
        }
    }
    out
}

fn collect_canon_expr_vars(expr: &CanonExpr, out: &mut BTreeSet<String>) {
    match expr {
        CanonExpr::Var(v) => {
            out.insert(v.clone());
        }
        CanonExpr::Unary { expr, .. } => collect_canon_expr_vars(expr, out),
        CanonExpr::Binary { lhs, rhs, .. } => {
            collect_canon_expr_vars(lhs, out);
            collect_canon_expr_vars(rhs, out);
        }
        CanonExpr::Call { callee, args } => {
            // RT4-W1-02: Track local closure / function-alias callees (and dotted receiver roots)
            // so `eliminate_dead_assigns` NEVER deletes live local closures like `f = |u| sk`.
            if !callee.is_empty() && !callee.starts_with("__") {
                out.insert(callee.clone());
                if let Some((root, _)) = callee.split_once('.') {
                    if !root.is_empty() {
                        out.insert(root.to_string());
                    }
                }
            }
            for a in args {
                collect_canon_expr_vars(a, out);
            }
        }
        CanonExpr::Tuple(args) => {
            for a in args {
                collect_canon_expr_vars(a, out);
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_canon_expr_vars(cond, out);
            collect_canon_expr_vars(then_expr, out);
            collect_canon_expr_vars(else_expr, out);
        }
        CanonExpr::Lambda { params, body } => {
            let mut inner = BTreeSet::new();
            collect_canon_expr_vars(body, &mut inner);
            for p in params {
                inner.remove(p);
            }
            out.extend(inner);
        }
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) => {}
    }
}

/// Backward liveness pass eliminating dead pure local assignments (`x = pure_rhs` where `x` is
/// never read afterwards). Effectful calls (`Assign` with effectful RHS or `Recv`) are NEVER eliminated!
fn eliminate_dead_assigns(
    stmts: &[CanonStmt],
    live_out: &BTreeSet<String>,
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    let mut live = live_out.clone();
    let mut rev_out = Vec::with_capacity(stmts.len());

    for s in stmts.iter().rev() {
        match s {
            CanonStmt::Assign { var, rhs } => {
                if !live.contains(var) && is_pure_expr_with_params(rhs, effect_params) {
                    // Dead pure local assignment eliminated!
                    continue;
                }
                live.remove(var);
                collect_canon_expr_vars(rhs, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::Sample { var, dist } => {
                live.remove(var);
                collect_canon_expr_vars(dist, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::Recv { var, source } => {
                // Effectful call (`<-`): NEVER dead-code-eliminated!
                live.remove(var);
                collect_canon_expr_vars(source, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::Return(e) => {
                live.clear();
                if let Some(ex) = e {
                    collect_canon_expr_vars(ex, &mut live);
                }
                rev_out.push(s.clone());
            }
            CanonStmt::Verify { cond, .. } => {
                collect_canon_expr_vars(cond, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::Send { msg, .. } => {
                collect_canon_expr_vars(msg, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::EffectExpr(e) => {
                collect_canon_expr_vars(e, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let tb = eliminate_dead_assigns(then_branch, &live, effect_params);
                let eb = eliminate_dead_assigns(else_branch, &live, effect_params);
                let mut live_t = live.clone();
                collect_stmt_list_reads(&tb, &mut live_t);
                let mut live_e = live.clone();
                collect_stmt_list_reads(&eb, &mut live_e);
                live = live_t.union(&live_e).cloned().collect();
                collect_canon_expr_vars(cond, &mut live);
                rev_out.push(CanonStmt::If {
                    cond: cond.clone(),
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            CanonStmt::For { var, iter, body } => {
                let mut body_live = live.clone();
                collect_stmt_list_reads(body, &mut body_live);
                let nb = eliminate_dead_assigns(body, &body_live, effect_params);
                collect_stmt_list_reads(&nb, &mut live);
                live.remove(var);
                collect_canon_expr_vars(iter, &mut live);
                rev_out.push(CanonStmt::For {
                    var: var.clone(),
                    iter: iter.clone(),
                    body: nb,
                });
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let mut body_live = live.clone();
                collect_canon_expr_vars(cond, &mut body_live);
                collect_stmt_list_reads(body, &mut body_live);
                let nb = eliminate_dead_assigns(body, &body_live, effect_params);
                collect_stmt_list_reads(&nb, &mut live);
                collect_canon_expr_vars(cond, &mut live);
                if let Some(ei) = expected_iters {
                    collect_canon_expr_vars(ei, &mut live);
                }
                rev_out.push(CanonStmt::While {
                    cond: cond.clone(),
                    expected_iters: expected_iters.clone(),
                    body: nb,
                });
            }
        }
    }

    rev_out.reverse();
    rev_out
}

fn collect_stmt_list_reads(stmts: &[CanonStmt], live: &mut BTreeSet<String>) {
    for s in stmts.iter().rev() {
        match s {
            CanonStmt::Assign { var, rhs } => {
                live.remove(var);
                collect_canon_expr_vars(rhs, live);
            }
            CanonStmt::Sample { var, dist } => {
                live.remove(var);
                collect_canon_expr_vars(dist, live);
            }
            CanonStmt::Recv { var, source } => {
                live.remove(var);
                collect_canon_expr_vars(source, live);
            }
            CanonStmt::Return(e) => {
                if let Some(ex) = e {
                    collect_canon_expr_vars(ex, live);
                }
            }
            CanonStmt::Verify { cond, .. } => collect_canon_expr_vars(cond, live),
            CanonStmt::Send { msg, .. } => collect_canon_expr_vars(msg, live),
            CanonStmt::EffectExpr(e) => collect_canon_expr_vars(e, live),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_stmt_list_reads(then_branch, live);
                collect_stmt_list_reads(else_branch, live);
                collect_canon_expr_vars(cond, live);
            }
            CanonStmt::For { var, iter, body } => {
                collect_stmt_list_reads(body, live);
                live.remove(var);
                collect_canon_expr_vars(iter, live);
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                collect_stmt_list_reads(body, live);
                collect_canon_expr_vars(cond, live);
                if let Some(ei) = expected_iters {
                    collect_canon_expr_vars(ei, live);
                }
            }
        }
    }
}

/// Collect all free variables of a statement block (variables read before any local binding).
fn collect_free_vars_stmts(stmts: &[CanonStmt], bound: &BTreeSet<String>, free: &mut BTreeSet<String>) {
    let mut local_bound = bound.clone();
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => {
                collect_free_vars_expr(rhs, &local_bound, free);
                local_bound.insert(var.clone());
            }
            CanonStmt::Sample { var, dist } => {
                collect_free_vars_expr(dist, &local_bound, free);
                local_bound.insert(var.clone());
            }
            CanonStmt::Recv { var, source } => {
                collect_free_vars_expr(source, &local_bound, free);
                local_bound.insert(var.clone());
            }
            CanonStmt::Return(e) => {
                if let Some(ex) = e {
                    collect_free_vars_expr(ex, &local_bound, free);
                }
            }
            CanonStmt::Verify { cond, .. } => collect_free_vars_expr(cond, &local_bound, free),
            CanonStmt::Send { msg, .. } => collect_free_vars_expr(msg, &local_bound, free),
            CanonStmt::EffectExpr(e) => collect_free_vars_expr(e, &local_bound, free),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_free_vars_expr(cond, &local_bound, free);
                collect_free_vars_stmts(then_branch, &local_bound, free);
                collect_free_vars_stmts(else_branch, &local_bound, free);
            }
            CanonStmt::For { var, iter, body } => {
                collect_free_vars_expr(iter, &local_bound, free);
                let mut inner = local_bound.clone();
                inner.insert(var.clone());
                collect_free_vars_stmts(body, &inner, free);
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                collect_free_vars_expr(cond, &local_bound, free);
                if let Some(ei) = expected_iters {
                    collect_free_vars_expr(ei, &local_bound, free);
                }
                collect_free_vars_stmts(body, &local_bound, free);
            }
        }
    }
}

fn collect_free_vars_expr(expr: &CanonExpr, bound: &BTreeSet<String>, free: &mut BTreeSet<String>) {
    match expr {
        CanonExpr::Var(v) => {
            if !bound.contains(v) {
                free.insert(v.clone());
            }
        }
        CanonExpr::Unary { expr, .. } => collect_free_vars_expr(expr, bound, free),
        CanonExpr::Binary { lhs, rhs, .. } => {
            collect_free_vars_expr(lhs, bound, free);
            collect_free_vars_expr(rhs, bound, free);
        }
        CanonExpr::Call { callee, args } => {
            if !callee.is_empty() && !callee.starts_with("__") {
                if !bound.contains(callee) {
                    free.insert(callee.clone());
                }
                if let Some((root, _)) = callee.split_once('.') {
                    if !root.is_empty() && !bound.contains(root) {
                        free.insert(root.to_string());
                    }
                }
            }
            for a in args {
                collect_free_vars_expr(a, bound, free);
            }
        }
        CanonExpr::Tuple(args) => {
            for a in args {
                collect_free_vars_expr(a, bound, free);
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_free_vars_expr(cond, bound, free);
            collect_free_vars_expr(then_expr, bound, free);
            collect_free_vars_expr(else_expr, bound, free);
        }
        CanonExpr::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                inner.insert(p.clone());
            }
            collect_free_vars_expr(body, &inner, free);
        }
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) => {}
    }
}

struct AlphaState {
    next_id: usize,
    forbidden: BTreeSet<String>,
}

impl AlphaState {
    fn fresh(&mut self) -> String {
        loop {
            let cand = format!("_v{}", self.next_id);
            self.next_id += 1;
            if !self.forbidden.contains(&cand) {
                return cand;
            }
        }
    }
}

fn alpha_rename_expr(
    expr: &CanonExpr,
    env: &BTreeMap<String, String>,
    st: &mut AlphaState,
) -> CanonExpr {
    match expr {
        CanonExpr::Var(v) => CanonExpr::Var(env.get(v).cloned().unwrap_or_else(|| v.clone())),
        CanonExpr::Unary { op, expr } => CanonExpr::Unary {
            op: *op,
            expr: Box::new(alpha_rename_expr(expr, env, st)),
        },
        CanonExpr::Binary { op, lhs, rhs } => CanonExpr::Binary {
            op: *op,
            lhs: Box::new(alpha_rename_expr(lhs, env, st)),
            rhs: Box::new(alpha_rename_expr(rhs, env, st)),
        },
        CanonExpr::Call { callee, args } => {
            let new_callee = if let Some(target_var) = callee.strip_prefix("__arm_assign_") {
                // RT4-W1-03: Keep `__arm_assign_<var>` synchronized with alpha-renaming so
                // `stmts_mutates_var` still sees the `match`-arm write to the renamed variable!
                if let Some(renamed) = env.get(target_var) {
                    format!("__arm_assign_{renamed}")
                } else {
                    callee.clone()
                }
            } else if let Some(renamed) = env.get(callee) {
                renamed.clone()
            } else if let Some((root, rest)) = callee.split_once('.') {
                if let Some(renamed_root) = env.get(root) {
                    format!("{renamed_root}.{rest}")
                } else {
                    callee.clone()
                }
            } else {
                callee.clone()
            };
            CanonExpr::Call {
                callee: new_callee,
                args: args.iter().map(|a| alpha_rename_expr(a, env, st)).collect(),
            }
        }
        CanonExpr::Tuple(xs) => {
            CanonExpr::Tuple(xs.iter().map(|x| alpha_rename_expr(x, env, st)).collect())
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(alpha_rename_expr(cond, env, st)),
            then_expr: Box::new(alpha_rename_expr(then_expr, env, st)),
            else_expr: Box::new(alpha_rename_expr(else_expr, env, st)),
        },
        CanonExpr::Lambda { params, body } => {
            let mut inner_env = env.clone();
            let mut new_params = Vec::with_capacity(params.len());
            for p in params {
                let fresh = st.fresh();
                inner_env.insert(p.clone(), fresh.clone());
                new_params.push(fresh);
            }
            CanonExpr::Lambda {
                params: new_params,
                body: Box::new(alpha_rename_expr(body, &inner_env, st)),
            }
        }
        atom => atom.clone(),
    }
}

/// Capture-avoiding alpha-renaming of all local binders in a statement block.
/// Free variables are preserved unchanged and never captured by fresh `_v{k}` binders.
fn alpha_rename_stmts(
    stmts: &[CanonStmt],
    env: &mut BTreeMap<String, String>,
    st: &mut AlphaState,
) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => {
                let nrhs = alpha_rename_expr(rhs, env, st);
                let fresh = st.fresh();
                env.insert(var.clone(), fresh.clone());
                out.push(CanonStmt::Assign {
                    var: fresh,
                    rhs: nrhs,
                });
            }
            CanonStmt::Sample { var, dist } => {
                let ndist = alpha_rename_expr(dist, env, st);
                let fresh = st.fresh();
                env.insert(var.clone(), fresh.clone());
                out.push(CanonStmt::Sample {
                    var: fresh,
                    dist: ndist,
                });
            }
            CanonStmt::Recv { var, source } => {
                let nsrc = alpha_rename_expr(source, env, st);
                let fresh = st.fresh();
                env.insert(var.clone(), fresh.clone());
                out.push(CanonStmt::Recv {
                    var: fresh,
                    source: nsrc,
                });
            }
            CanonStmt::Return(e) => {
                out.push(CanonStmt::Return(
                    e.as_ref().map(|ex| alpha_rename_expr(ex, env, st)),
                ));
            }
            CanonStmt::Verify { cond, abort_msg } => {
                out.push(CanonStmt::Verify {
                    cond: alpha_rename_expr(cond, env, st),
                    abort_msg: abort_msg.clone(),
                });
            }
            CanonStmt::Send { to, msg } => {
                out.push(CanonStmt::Send {
                    to: to.clone(),
                    msg: alpha_rename_expr(msg, env, st),
                });
            }
            CanonStmt::EffectExpr(e) => {
                out.push(CanonStmt::EffectExpr(alpha_rename_expr(e, env, st)));
            }
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let nc = alpha_rename_expr(cond, env, st);
                let mut t_env = env.clone();
                let tb = alpha_rename_stmts(then_branch, &mut t_env, st);
                let mut e_env = env.clone();
                let eb = alpha_rename_stmts(else_branch, &mut e_env, st);
                out.push(CanonStmt::If {
                    cond: nc,
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            CanonStmt::For { var, iter, body } => {
                let ni = alpha_rename_expr(iter, env, st);
                let mut loop_env = env.clone();
                let fresh = st.fresh();
                loop_env.insert(var.clone(), fresh.clone());
                let nb = alpha_rename_stmts(body, &mut loop_env, st);
                out.push(CanonStmt::For {
                    var: fresh,
                    iter: ni,
                    body: nb,
                });
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let nc = alpha_rename_expr(cond, env, st);
                let nei = expected_iters
                    .as_ref()
                    .map(|ex| alpha_rename_expr(ex, env, st));
                let mut loop_env = env.clone();
                let nb = alpha_rename_stmts(body, &mut loop_env, st);
                out.push(CanonStmt::While {
                    cond: nc,
                    expected_iters: nei,
                    body: nb,
                });
            }
        }
    }
    out
}

fn alpha_rename_block(stmts: &[CanonStmt]) -> Vec<CanonStmt> {
    let mut free = BTreeSet::new();
    collect_free_vars_stmts(stmts, &BTreeSet::new(), &mut free);
    let mut st = AlphaState {
        next_id: 0,
        forbidden: free,
    };
    let mut env = BTreeMap::new();
    alpha_rename_stmts(stmts, &mut env, &mut st)
}

/// Structural sort key for a commutable pure statement (`Sample` or pure `Assign`), ignoring binder name.
/// Effectful calls (`Recv` or `Assign` with effectful RHS) return `None` and NEVER commute!
fn commutable_stmt_key<'a>(
    stmt: &'a CanonStmt,
    effect_params: &BTreeSet<String>,
) -> Option<(u8, &'a CanonExpr, &'a str)> {
    match stmt {
        CanonStmt::Sample { var, dist } if is_pure_expr_with_params(dist, effect_params) => {
            Some((0, dist, var.as_str()))
        }
        CanonStmt::Assign { var, rhs } if is_pure_expr_with_params(rhs, effect_params) => {
            Some((1, rhs, var.as_str()))
        }
        _ => None,
    }
}

fn stmt_reads(stmt: &CanonStmt) -> BTreeSet<String> {
    let mut reads = BTreeSet::new();
    match stmt {
        CanonStmt::Assign { rhs, .. } => collect_canon_expr_vars(rhs, &mut reads),
        CanonStmt::Sample { dist, .. } => collect_canon_expr_vars(dist, &mut reads),
        CanonStmt::Recv { source, .. } => collect_canon_expr_vars(source, &mut reads),
        _ => {}
    }
    reads
}

fn can_commute_adjacent(a: &CanonStmt, b: &CanonStmt, effect_params: &BTreeSet<String>) -> bool {
    let (Some((_, _, wa)), Some((_, _, wb))) = (
        commutable_stmt_key(a, effect_params),
        commutable_stmt_key(b, effect_params),
    ) else {
        return false;
    };
    if wa == wb {
        return false;
    }
    let ra = stmt_reads(a);
    let rb = stmt_reads(b);
    !rb.contains(wa) && !ra.contains(wb)
}

/// Independent-statement commuting pass: insertion-sorts adjacent independent pure
/// `Sample` / `Assign` statements by `(kind, rhs_expr)` while preserving all data dependencies
/// and NEVER reordering any effectful statement.
fn commute_independent_stmts(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    let mut out: Vec<CanonStmt> = stmts
        .iter()
        .map(|s| match s {
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => CanonStmt::If {
                cond: cond.clone(),
                then_branch: commute_independent_stmts(then_branch, effect_params),
                else_branch: commute_independent_stmts(else_branch, effect_params),
            },
            CanonStmt::For { var, iter, body } => CanonStmt::For {
                var: var.clone(),
                iter: iter.clone(),
                body: commute_independent_stmts(body, effect_params),
            },
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => CanonStmt::While {
                cond: cond.clone(),
                expected_iters: expected_iters.clone(),
                body: commute_independent_stmts(body, effect_params),
            },
            other => other.clone(),
        })
        .collect();

    for i in 1..out.len() {
        let mut j = i;
        while j > 0 && can_commute_adjacent(&out[j - 1], &out[j], effect_params) {
            let (Some((k1, e1, _)), Some((k2, e2, _))) = (
                commutable_stmt_key(&out[j - 1], effect_params),
                commutable_stmt_key(&out[j], effect_params),
            ) else {
                break;
            };
            if (k2, e2) < (k1, e1) {
                out.swap(j - 1, j);
                j -= 1;
            } else {
                break;
            }
        }
    }
    out
}

/// Fixed-point ProofFrog-style canonicalizer over `CanonStmt` lists.
/// Guaranteed idempotent: `canonicalize_canon_stmts(&canonicalize_canon_stmts(s)) == canonicalize_canon_stmts(s)`.
pub fn canonicalize_canon_stmts(stmts: &[CanonStmt]) -> Vec<CanonStmt> {
    let empty = BTreeSet::new();
    canonicalize_canon_stmts_with_params(stmts, &empty)
}

/// R3-PRV-04: Preserve variable reassignments inside `if`, `for`, and `while` blocks
/// before dead-assignment elimination and alpha-renaming:
/// - For `If { cond, then_branch, else_branch }` followed by `rest` when either branch
///   assigns/samples/recvs a variable live in `rest` (or previously defined): thread `rest`
///   into both branches so branch mutations reach the continuation (`ite(b, sk, 0)`).
/// - For `For`/`While` mutating a variable live in `rest` (or previously defined): append a
///   trailing `Return(mutated)` inside the loop body AND emit an effectful post-loop state
///   barrier `__loop_mut` rebinding each mutated variable so `rest` never reads the stale
///   pre-loop value!
fn collect_stmts_assigned_vars(stmts: &[CanonStmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            CanonStmt::Assign { var, .. }
            | CanonStmt::Sample { var, .. }
            | CanonStmt::Recv { var, .. } => {
                out.insert(var.clone());
            }
            CanonStmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_stmts_assigned_vars(then_branch, out);
                collect_stmts_assigned_vars(else_branch, out);
            }
            CanonStmt::For { body, .. } | CanonStmt::While { body, .. } => {
                collect_stmts_assigned_vars(body, out);
            }
            _ => {}
        }
    }
}

/// True if every control-flow path through `stmts` terminates in an explicit `Return`.
fn branch_definitely_returns(stmts: &[CanonStmt]) -> bool {
    for s in stmts {
        match s {
            CanonStmt::Return(_) => return true,
            CanonStmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if branch_definitely_returns(then_branch)
                    && branch_definitely_returns(else_branch)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// True if any control-flow path through `stmts` executes an explicit `Return`.
fn branch_may_return(stmts: &[CanonStmt]) -> bool {
    stmts.iter().any(|s| match s {
        CanonStmt::Return(_) => true,
        CanonStmt::If {
            then_branch,
            else_branch,
            ..
        } => branch_may_return(then_branch) || branch_may_return(else_branch),
        _ => false,
    })
}

fn preserve_branch_and_loop_mutations(
    stmts: &[CanonStmt],
    outer_defined: &BTreeSet<String>,
    depth: usize,
) -> Vec<CanonStmt> {
    let mut defined = outer_defined.clone();
    let mut out = Vec::with_capacity(stmts.len());
    let mut idx = 0usize;
    while idx < stmts.len() {
        match &stmts[idx] {
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let mut assigned = BTreeSet::new();
                collect_stmts_assigned_vars(then_branch, &mut assigned);
                collect_stmts_assigned_vars(else_branch, &mut assigned);
                let rest = &stmts[idx + 1..];
                let mut rest_reads = BTreeSet::new();
                collect_stmt_list_reads(rest, &mut rest_reads);
                let mutates_live = assigned
                    .iter()
                    .any(|v| rest_reads.contains(v) || defined.contains(v));
                // W1-P2-23: Always thread `rest` into fall-through branches whenever either
                // branch can return early OR mutates a live variable, so `if c: return 0; return 1`
                // NEVER collapses with `if c: dead = 1 else: return 0; return 1`!
                let has_early_return =
                    branch_may_return(then_branch) || branch_may_return(else_branch);
                if !rest.is_empty() && (mutates_live || has_early_return) {
                    if depth >= 16 {
                        // RT3-W1-04: Never silently drop live branch mutations at the nesting
                        // depth cutoff — emit an opaque un-equatable sentinel preserving all
                        // sub-expressions from both branches and `rest`.
                        let mut opaque_args = vec![cond.clone()];
                        for s in then_branch.iter().chain(else_branch.iter()).chain(rest.iter()) {
                            opaque_args.push(CanonExpr::Var(format!("{s:?}")));
                        }
                        out.push(CanonStmt::Return(Some(CanonExpr::Call {
                            callee: format!("$branch_depth_cutoff_{depth}$"),
                            args: opaque_args,
                        })));
                        return out;
                    }
                    let mut tb = then_branch.clone();
                    if !branch_definitely_returns(&tb) {
                        tb.extend_from_slice(rest);
                    }
                    let mut eb = else_branch.clone();
                    if !branch_definitely_returns(&eb) {
                        eb.extend_from_slice(rest);
                    }
                    let tb = preserve_branch_and_loop_mutations(&tb, &defined, depth + 1);
                    let eb = preserve_branch_and_loop_mutations(&eb, &defined, depth + 1);
                    out.push(CanonStmt::If {
                        cond: cond.clone(),
                        then_branch: tb,
                        else_branch: eb,
                    });
                    return out;
                }
                let tb = preserve_branch_and_loop_mutations(then_branch, &defined, depth + 1);
                let eb = preserve_branch_and_loop_mutations(else_branch, &defined, depth + 1);
                out.push(CanonStmt::If {
                    cond: cond.clone(),
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            CanonStmt::For { var, iter, body } => {
                let mut assigned = BTreeSet::new();
                collect_stmts_assigned_vars(body, &mut assigned);
                assigned.remove(var);
                let rest = &stmts[idx + 1..];
                let mut rest_reads = BTreeSet::new();
                collect_stmt_list_reads(rest, &mut rest_reads);
                let mut mutated: Vec<String> = assigned
                    .into_iter()
                    .filter(|v| rest_reads.contains(v) || defined.contains(v))
                    .collect();
                let already_has_barriers = !mutated.is_empty()
                    && rest.len() >= mutated.len()
                    && mutated.iter().all(|mv| {
                        rest[..mutated.len()].iter().any(|s| {
                            matches!(
                                s,
                                CanonStmt::Assign {
                                    var,
                                    rhs: CanonExpr::Call { callee, args }
                                } if callee == "__loop_mut"
                                    && (var == mv
                                        || matches!(args.first(), Some(CanonExpr::Var(a)) if a == mv))
                            )
                        })
                    });
                let mut loop_def = defined.clone();
                loop_def.insert(var.clone());
                let mut raw_body = body.clone();
                if !mutated.is_empty() && !branch_definitely_returns(&raw_body) {
                    let ret_expr = if mutated.len() == 1 {
                        CanonExpr::Var(mutated[0].clone())
                    } else {
                        CanonExpr::Tuple(mutated.iter().cloned().map(CanonExpr::Var).collect())
                    };
                    raw_body.push(CanonStmt::Return(Some(ret_expr)));
                }
                let nb = preserve_branch_and_loop_mutations(&raw_body, &loop_def, depth + 1);
                out.push(CanonStmt::For {
                    var: var.clone(),
                    iter: iter.clone(),
                    body: nb,
                });
                if !already_has_barriers {
                    for mv in &mutated {
                        out.push(CanonStmt::Assign {
                            var: mv.clone(),
                            rhs: CanonExpr::Call {
                                callee: "__loop_mut".to_string(),
                                args: vec![CanonExpr::Var(mv.clone()), iter.clone()],
                            },
                        });
                    }
                }
                let _ = &mut mutated;
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let mut assigned = BTreeSet::new();
                collect_stmts_assigned_vars(body, &mut assigned);
                let rest = &stmts[idx + 1..];
                let mut rest_reads = BTreeSet::new();
                collect_stmt_list_reads(rest, &mut rest_reads);
                let mutated: Vec<String> = assigned
                    .into_iter()
                    .filter(|v| rest_reads.contains(v) || defined.contains(v))
                    .collect();
                let already_has_barriers = !mutated.is_empty()
                    && rest.len() >= mutated.len()
                    && mutated.iter().all(|mv| {
                        rest[..mutated.len()].iter().any(|s| {
                            matches!(
                                s,
                                CanonStmt::Assign {
                                    var,
                                    rhs: CanonExpr::Call { callee, args }
                                } if callee == "__loop_mut"
                                    && (var == mv
                                        || matches!(args.first(), Some(CanonExpr::Var(a)) if a == mv))
                            )
                        })
                    });
                let mut raw_body = body.clone();
                if !mutated.is_empty() && !branch_definitely_returns(&raw_body) {
                    let ret_expr = if mutated.len() == 1 {
                        CanonExpr::Var(mutated[0].clone())
                    } else {
                        CanonExpr::Tuple(mutated.iter().cloned().map(CanonExpr::Var).collect())
                    };
                    raw_body.push(CanonStmt::Return(Some(ret_expr)));
                }
                let nb = preserve_branch_and_loop_mutations(&raw_body, &defined, depth + 1);
                out.push(CanonStmt::While {
                    cond: cond.clone(),
                    expected_iters: expected_iters.clone(),
                    body: nb,
                });
                if !already_has_barriers {
                    for mv in &mutated {
                        out.push(CanonStmt::Assign {
                            var: mv.clone(),
                            rhs: CanonExpr::Call {
                                callee: "__loop_mut".to_string(),
                                args: vec![CanonExpr::Var(mv.clone()), cond.clone()],
                            },
                        });
                    }
                }
            }
            other => {
                match other {
                    CanonStmt::Assign { var, .. }
                    | CanonStmt::Sample { var, .. }
                    | CanonStmt::Recv { var, .. } => {
                        defined.insert(var.clone());
                    }
                    _ => {}
                }
                out.push(other.clone());
            }
        }
        idx += 1;
    }
    out
}

/// AUD-PRV-21: Lift every nested call to an impure/effectful function (such as a user `fn`
/// containing `<-$` sampling, e.g. `coin_bit() - coin_bit()`) into its own fresh sequential
/// assignment so distinct calls NEVER collapse via algebraic self-cancellation (`a - a == 0`).
fn lift_impure_calls_in_expr(
    expr: &CanonExpr,
    effect_params: &BTreeSet<String>,
    lifted: &mut Vec<CanonStmt>,
    counter: &mut usize,
) -> CanonExpr {
    match expr {
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {
            expr.clone()
        }
        CanonExpr::Unary { op, expr: inner } => CanonExpr::Unary {
            op: *op,
            expr: Box::new(lift_impure_calls_in_expr(
                inner,
                effect_params,
                lifted,
                counter,
            )),
        },
        CanonExpr::Binary { op, lhs, rhs } => {
            let l = lift_impure_calls_in_expr(lhs, effect_params, lifted, counter);
            let r = lift_impure_calls_in_expr(rhs, effect_params, lifted, counter);
            CanonExpr::Binary {
                op: *op,
                lhs: Box::new(l),
                rhs: Box::new(r),
            }
        }
        CanonExpr::Tuple(xs) => CanonExpr::Tuple(
            xs.iter()
                .map(|x| lift_impure_calls_in_expr(x, effect_params, lifted, counter))
                .collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(lift_impure_calls_in_expr(
                cond,
                effect_params,
                lifted,
                counter,
            )),
            // RT3-W1-05: Tag every impure call site inside lazy `IfExpr` branches with a unique
            // call-site identifier so two independent calls (`coin() - coin()`) NEVER collapse
            // to the same atom and cancel via `rw_mod_sub_self` / `rw_xor_self`.
            then_expr: Box::new(tag_impure_calls_in_lazy_expr(
                then_expr,
                effect_params,
                counter,
            )),
            else_expr: Box::new(tag_impure_calls_in_lazy_expr(
                else_expr,
                effect_params,
                counter,
            )),
        },
        CanonExpr::Lambda { params, body } => CanonExpr::Lambda {
            params: params.clone(),
            body: Box::new(tag_impure_calls_in_lazy_expr(body, effect_params, counter)),
        },
        CanonExpr::Call { callee, args } => {
            let new_args: Vec<CanonExpr> = args
                .iter()
                .map(|a| lift_impure_calls_in_expr(a, effect_params, lifted, counter))
                .collect();
            let rebuilt = CanonExpr::Call {
                callee: callee.clone(),
                args: new_args,
            };
            if !is_pure_expr_with_params(&rebuilt, effect_params) {
                let tmp = format!("__eff_{}", *counter);
                *counter += 1;
                lifted.push(CanonStmt::Assign {
                    var: tmp.clone(),
                    rhs: rebuilt,
                });
                CanonExpr::Var(tmp)
            } else {
                rebuilt
            }
        }
    }
}

fn tag_impure_calls_in_lazy_expr(
    expr: &CanonExpr,
    effect_params: &BTreeSet<String>,
    counter: &mut usize,
) -> CanonExpr {
    match expr {
        CanonExpr::Unary { op, expr } => CanonExpr::Unary {
            op: *op,
            expr: Box::new(tag_impure_calls_in_lazy_expr(expr, effect_params, counter)),
        },
        CanonExpr::Binary { op, lhs, rhs } => CanonExpr::Binary {
            op: *op,
            lhs: Box::new(tag_impure_calls_in_lazy_expr(lhs, effect_params, counter)),
            rhs: Box::new(tag_impure_calls_in_lazy_expr(rhs, effect_params, counter)),
        },
        CanonExpr::Tuple(xs) => CanonExpr::Tuple(
            xs.iter()
                .map(|x| tag_impure_calls_in_lazy_expr(x, effect_params, counter))
                .collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(tag_impure_calls_in_lazy_expr(cond, effect_params, counter)),
            then_expr: Box::new(tag_impure_calls_in_lazy_expr(
                then_expr,
                effect_params,
                counter,
            )),
            else_expr: Box::new(tag_impure_calls_in_lazy_expr(
                else_expr,
                effect_params,
                counter,
            )),
        },
        CanonExpr::Lambda { params, body } => CanonExpr::Lambda {
            params: params.clone(),
            body: Box::new(tag_impure_calls_in_lazy_expr(body, effect_params, counter)),
        },
        CanonExpr::Call { callee, args } => {
            let new_args: Vec<CanonExpr> = args
                .iter()
                .map(|a| tag_impure_calls_in_lazy_expr(a, effect_params, counter))
                .collect();
            let rebuilt = CanonExpr::Call {
                callee: callee.clone(),
                args: new_args,
            };
            if !is_pure_expr_with_params(&rebuilt, effect_params) {
                let id = *counter;
                *counter += 1;
                let base = callee.split_once("$eff_").map(|(b, _)| b).unwrap_or(callee.as_str());
                CanonExpr::Call {
                    callee: format!("{base}$eff_{id}"),
                    args: match rebuilt {
                        CanonExpr::Call { args, .. } => args,
                        _ => unreachable!(),
                    },
                }
            } else {
                rebuilt
            }
        }
        _ => expr.clone(),
    }
}

fn lift_impure_calls_in_stmts(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
    counter: &mut usize,
) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let mut lifted = Vec::new();
        let rebuilt = match s {
            CanonStmt::Assign { var, rhs } => {
                // If RHS is itself a single top-level impure call, keep it directly as the
                // assignment's RHS (only lift impure arguments) so we don't duplicate bindings.
                let new_rhs = match rhs {
                    CanonExpr::Call { callee, args }
                        if !is_pure_expr_with_params(rhs, effect_params) =>
                    {
                        let new_args = args
                            .iter()
                            .map(|a| lift_impure_calls_in_expr(a, effect_params, &mut lifted, counter))
                            .collect();
                        CanonExpr::Call {
                            callee: callee.clone(),
                            args: new_args,
                        }
                    }
                    _ => lift_impure_calls_in_expr(rhs, effect_params, &mut lifted, counter),
                };
                CanonStmt::Assign {
                    var: var.clone(),
                    rhs: new_rhs,
                }
            }
            CanonStmt::Return(e) => CanonStmt::Return(
                e.as_ref()
                    .map(|ex| lift_impure_calls_in_expr(ex, effect_params, &mut lifted, counter)),
            ),
            CanonStmt::Verify { cond, abort_msg } => CanonStmt::Verify {
                cond: lift_impure_calls_in_expr(cond, effect_params, &mut lifted, counter),
                abort_msg: abort_msg.clone(),
            },
            CanonStmt::Send { to, msg } => CanonStmt::Send {
                to: to.clone(),
                msg: lift_impure_calls_in_expr(msg, effect_params, &mut lifted, counter),
            },
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => CanonStmt::If {
                cond: lift_impure_calls_in_expr(cond, effect_params, &mut lifted, counter),
                then_branch: lift_impure_calls_in_stmts(then_branch, effect_params, counter),
                else_branch: lift_impure_calls_in_stmts(else_branch, effect_params, counter),
            },
            CanonStmt::For { var, iter, body } => CanonStmt::For {
                var: var.clone(),
                iter: lift_impure_calls_in_expr(iter, effect_params, &mut lifted, counter),
                body: lift_impure_calls_in_stmts(body, effect_params, counter),
            },
            CanonStmt::Sample { var, dist } => CanonStmt::Sample {
                var: var.clone(),
                dist: lift_impure_calls_in_expr(dist, effect_params, &mut lifted, counter),
            },
            CanonStmt::Recv { var, source } => {
                let new_src = match source {
                    CanonExpr::Call { callee, args } => CanonExpr::Call {
                        callee: callee.clone(),
                        args: args
                            .iter()
                            .map(|a| lift_impure_calls_in_expr(a, effect_params, &mut lifted, counter))
                            .collect(),
                    },
                    _ => lift_impure_calls_in_expr(source, effect_params, &mut lifted, counter),
                };
                CanonStmt::Recv {
                    var: var.clone(),
                    source: new_src,
                }
            }
            CanonStmt::EffectExpr(e) => {
                let new_e = match e {
                    CanonExpr::Call { callee, args }
                        if !is_pure_expr_with_params(e, effect_params) =>
                    {
                        CanonExpr::Call {
                            callee: callee.clone(),
                            args: args
                                .iter()
                                .map(|a| {
                                    lift_impure_calls_in_expr(a, effect_params, &mut lifted, counter)
                                })
                                .collect(),
                        }
                    }
                    _ => lift_impure_calls_in_expr(e, effect_params, &mut lifted, counter),
                };
                CanonStmt::EffectExpr(new_e)
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => CanonStmt::While {
                cond: tag_impure_calls_in_lazy_expr(cond, effect_params, counter),
                expected_iters: expected_iters.clone(),
                body: lift_impure_calls_in_stmts(body, effect_params, counter),
            },
        };
        out.extend(lifted);
        out.push(rebuilt);
    }
    out
}

pub fn canonicalize_canon_stmts_with_params(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    let mut cur = preserve_branch_and_loop_mutations(stmts, &BTreeSet::new(), 0);
    let empty_live = BTreeSet::new();
    for _ in 0..32 {
        let prev = cur.clone();
        cur = normalize_branches(&cur, effect_params);
        let mut lift_counter = 0usize;
        cur = lift_impure_calls_in_stmts(&cur, effect_params, &mut lift_counter);
        cur = eliminate_dead_assigns(&cur, &empty_live, effect_params);
        cur = alpha_rename_block(&cur);
        cur = commute_independent_stmts(&cur, effect_params);
        cur = alpha_rename_block(&cur);
        cur = normalize_branches(&cur, effect_params);
        if cur == prev {
            break;
        }
    }
    cur
}

/// Canonicalize a `.oven` `game` statement slice directly.
pub fn canonicalize_game_stmts(stmts: &[Spanned<Stmt>]) -> Vec<CanonStmt> {
    let lowered = lower_syntax_stmts(stmts);
    canonicalize_canon_stmts(&lowered)
}

pub fn canonicalize_game_stmts_with_params(
    stmts: &[Spanned<Stmt>],
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    let lowered = lower_syntax_stmts(stmts);
    canonicalize_canon_stmts_with_params(&lowered, effect_params)
}

/// Canonicalize and lower a named `.oven` `game` declaration into `CanonGame`.
pub fn canonicalize_game_decl(name: &str, stmts: &[Spanned<Stmt>]) -> CanonGame {
    let cstmts = canonicalize_game_stmts(stmts);
    let crypto_expr = lower_canon_stmts_to_crypto_expr(&cstmts);
    let serialized = serde_json::to_string(&cstmts).unwrap_or_default();
    let digest = blake3::hash(serialized.as_bytes()).to_hex().to_string();
    CanonGame {
        name: name.to_string(),
        stmts: cstmts,
        crypto_expr,
        digest,
    }
}

// ============================================================================
// 5. Semantic Lowering into Deep `CryptoExpr` + Lean 4 `StatePkg`/`PRHL`
// ============================================================================

/// Lower a `CanonExpr` into a deep-embedded `DeepCryptoExpr`.
pub fn lower_canon_expr_to_crypto_expr(expr: &CanonExpr) -> DeepCryptoExpr {
    let empty_set = BTreeSet::new();
    let default_ctx = FileLowerContext::default();
    lower_canon_expr_to_crypto_expr_env(
        expr,
        &BTreeMap::new(),
        &empty_set,
        &empty_set,
        &default_ctx,
    )
}

fn lower_canon_expr_to_crypto_expr_env(
    expr: &CanonExpr,
    var_types: &BTreeMap<String, String>,
    group_vars: &BTreeSet<String>,
    non_group_vars: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> DeepCryptoExpr {
    match expr {
        CanonExpr::Int(0) => DeepCryptoExpr::Const(DeepCryptoConst::Zero),
        CanonExpr::Int(1) => DeepCryptoExpr::Const(DeepCryptoConst::One),
        // W1-P2-22: Never truncate `i128` via `as u64`! Values outside `0..=u64::MAX` (or
        // negative values whose magnitude exceeds `u64::MAX`) emit lossless `$bigint$<n>`.
        CanonExpr::Int(n) if *n > 1 && *n <= u64::MAX as i128 => {
            DeepCryptoExpr::Const(DeepCryptoConst::Nat(*n as u64))
        }
        CanonExpr::Int(n) if *n < 0 && n.unsigned_abs() <= u64::MAX as u128 => {
            let mag = if *n == -1 {
                DeepCryptoExpr::Const(DeepCryptoConst::One)
            } else {
                DeepCryptoExpr::Const(DeepCryptoConst::Nat(n.unsigned_abs() as u64))
            };
            DeepCryptoExpr::UnOp(DeepCryptoUnOp::Neg, Box::new(mag))
        }
        CanonExpr::Int(n) => DeepCryptoExpr::Const(DeepCryptoConst::Sym(format!("$bigint${n}"))),
        CanonExpr::Bool(true) => DeepCryptoExpr::Const(DeepCryptoConst::Sym("$bool$true".to_string())),
        CanonExpr::Bool(false) => DeepCryptoExpr::Const(DeepCryptoConst::Sym("$bool$false".to_string())),
        CanonExpr::Str(s) => DeepCryptoExpr::Const(DeepCryptoConst::Sym(s.clone())),
        CanonExpr::Var(v) => {
            let mapped = var_types.get(v).cloned().unwrap_or_else(|| v.clone());
            DeepCryptoExpr::Var(mapped)
        }
        CanonExpr::Unary { op, expr } => {
            let inner = lower_canon_expr_to_crypto_expr_env(
                expr,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            match op {
                CanonUnaryOp::Neg => DeepCryptoExpr::UnOp(DeepCryptoUnOp::Neg, Box::new(inner)),
                CanonUnaryOp::BitNot => {
                    DeepCryptoExpr::UnOp(DeepCryptoUnOp::BvNot, Box::new(inner))
                }
                // RT3-W1-07: Never conflate logical boolean `not` with bitwise `~` (`BvNot`).
                CanonUnaryOp::Not => DeepCryptoExpr::App("bool_not".to_string(), vec![inner]),
            }
        }
        CanonExpr::Binary { op, lhs, rhs } => {
            let l = lower_canon_expr_to_crypto_expr_env(
                lhs,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let r = lower_canon_expr_to_crypto_expr_env(
                rhs,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let cop = match op {
                CanonBinOp::Xor => Some(DeepCryptoBinOp::Xor),
                CanonBinOp::BitAnd => Some(DeepCryptoBinOp::BvAnd),
                CanonBinOp::BitOr => Some(DeepCryptoBinOp::BvOr),
                // RT3-W1-07: Keep logical boolean `and`/`or` distinct from bitwise `&`/`|`.
                CanonBinOp::And | CanonBinOp::Or => None,
                CanonBinOp::Add => Some(DeepCryptoBinOp::ModAdd),
                CanonBinOp::Sub => Some(DeepCryptoBinOp::ModSub),
                CanonBinOp::Mul => {
                    if is_group_crypto_expr_with_vars(&l, group_vars, non_group_vars, file_ctx)
                        || is_group_crypto_expr_with_vars(&r, group_vars, non_group_vars, file_ctx)
                    {
                        Some(DeepCryptoBinOp::Gmul)
                    } else {
                        Some(DeepCryptoBinOp::ModMul)
                    }
                }
                CanonBinOp::Pow => {
                    // G12 (RT-GW1-3, RT-GW1-6): Fail-closed positive group typing! Emit `Gexp` ONLY
                    // when the base is positively known to be a group element (generator,
                    // group expression, or tracked group-typed local/param). Every scalar,
                    // ModInt, integer, struct field, or unknown base lowers to opaque `op_Pow`.
                    if is_group_crypto_expr_with_vars(&l, group_vars, non_group_vars, file_ctx) {
                        Some(DeepCryptoBinOp::Gexp)
                    } else {
                        None
                    }
                }
                CanonBinOp::RotL => Some(DeepCryptoBinOp::Rotl),
                CanonBinOp::RotR => Some(DeepCryptoBinOp::Rotr),
                CanonBinOp::Shl => Some(DeepCryptoBinOp::BvShl),
                CanonBinOp::Shr => Some(DeepCryptoBinOp::BvShr),
                _ => None,
            };
            if let Some(bop) = cop {
                DeepCryptoExpr::BinOp(bop, Box::new(l), Box::new(r))
            } else {
                DeepCryptoExpr::App(format!("op_{op:?}"), vec![l, r])
            }
        }
        CanonExpr::Call { callee, args } => {
            let lowered: Vec<DeepCryptoExpr> = args
                .iter()
                .map(|a| {
                    lower_canon_expr_to_crypto_expr_env(
                        a,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                })
                .collect();
            // RT-GW1-7: Never dispatch a call to a builtin cryptographic operator OR emit a
            // native `CryptoLang` grammar head (`(gmul ...)`, `(xor ...)`, `(aead_enc ...)`, ...)
            // when a user-defined `fn`/`sbox` in scope shadows that name!
            if file_ctx.is_user_defined_fn(callee) {
                let app_name = if collides_with_builtin_crypto_head(callee, lowered.len()) {
                    format!("user_fn.{callee}")
                } else {
                    callee.clone()
                };
                return DeepCryptoExpr::App(app_name, lowered);
            }
            let low = callee.to_ascii_lowercase();
            if lowered.len() == 2 {
                match low.as_str() {
                    "xor" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::Xor,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    "gmul" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::Gmul,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    "gexp" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::Gexp,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    "e" | "pairing" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::Pairing,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    "h" | "ro" => {
                        return DeepCryptoExpr::BinOp(
                            DeepCryptoBinOp::RoQuery,
                            Box::new(lowered[0].clone()),
                            Box::new(lowered[1].clone()),
                        );
                    }
                    _ => {}
                }
            }
            if lowered.len() == 1 {
                match low.as_str() {
                    "h" | "ro_hash" => {
                        return DeepCryptoExpr::UnOp(
                            DeepCryptoUnOp::RoHash,
                            Box::new(lowered[0].clone()),
                        );
                    }
                    "chop" | "md_chop" => {
                        return DeepCryptoExpr::UnOp(
                            DeepCryptoUnOp::MdChop,
                            Box::new(lowered[0].clone()),
                        );
                    }
                    "ntt" => {
                        return DeepCryptoExpr::UnOp(
                            DeepCryptoUnOp::Ntt,
                            Box::new(lowered[0].clone()),
                        );
                    }
                    "intt" => {
                        return DeepCryptoExpr::UnOp(
                            DeepCryptoUnOp::Intt,
                            Box::new(lowered[0].clone()),
                        );
                    }
                    _ => {}
                }
            }
            DeepCryptoExpr::App(callee.clone(), lowered)
        }
        CanonExpr::Tuple(xs) => {
            // R2-UX-01: Lower N-tuples (N >= 2) directly into right-nested `pair` matching
            // `to_sexp()` and `sexp_to_deep_crypto_expr`, so `ExprPath` indices align 1-to-1
            // on 3+-tuple `by reduce` endpoint rewrites!
            let lowered: Vec<DeepCryptoExpr> = xs
                .iter()
                .map(|x| {
                    lower_canon_expr_to_crypto_expr_env(
                        x,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                })
                .collect();
            if lowered.len() >= 2 {
                let mut iter = lowered.into_iter().rev();
                let mut acc = iter.next().unwrap();
                for el in iter {
                    acc = DeepCryptoExpr::App("pair".to_string(), vec![el, acc]);
                }
                acc
            } else if lowered.len() == 1 {
                lowered.into_iter().next().unwrap()
            } else {
                DeepCryptoExpr::App("tuple".to_string(), Vec::new())
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => DeepCryptoExpr::App(
            "ite".to_string(),
            vec![
                lower_canon_expr_to_crypto_expr_env(
                    cond,
                    var_types,
                    group_vars,
                    non_group_vars,
                    file_ctx,
                ),
                lower_canon_expr_to_crypto_expr_env(
                    then_expr,
                    var_types,
                    group_vars,
                    non_group_vars,
                    file_ctx,
                ),
                lower_canon_expr_to_crypto_expr_env(
                    else_expr,
                    var_types,
                    group_vars,
                    non_group_vars,
                    file_ctx,
                ),
            ],
        ),
        CanonExpr::Lambda { params, body } => {
            let mut inner_env = var_types.clone();
            let mut inner_group_vars = group_vars.clone();
            let mut inner_non_group_vars = non_group_vars.clone();
            for p in params {
                inner_env.remove(p);
                inner_group_vars.remove(p);
                inner_non_group_vars.insert(p.clone());
            }
            let mut args: Vec<DeepCryptoExpr> =
                params.iter().map(|p| DeepCryptoExpr::Var(p.clone())).collect();
            args.push(lower_canon_expr_to_crypto_expr_env(
                body,
                &inner_env,
                &inner_group_vars,
                &inner_non_group_vars,
                file_ctx,
            ));
            DeepCryptoExpr::App("lambda".to_string(), args)
        }
    }
}

/// Lower a canonicalized statement sequence directly into a nested deep `CryptoExpr` AST.
/// Pure `Assign` bindings that inline cleanly into a `Sample` body are substituted when
/// matching Lean `CryptoExpr` canonical rule patterns (e.g., `k <-$ BitVec; c = k ^ m; return c`
/// -> `.sample "k" "BitVec" (.binOp .xor (.var "k") (.var "m"))`), while effectful bindings
/// (`Recv` or effectful `Assign`) emit opaque `effect_bind` frames that are NEVER CSE'd,
/// reordered, or dead-code-eliminated.
pub fn lower_canon_stmts_to_crypto_expr(stmts: &[CanonStmt]) -> DeepCryptoExpr {
    let empty = BTreeSet::new();
    let types = BTreeMap::new();
    let default_ctx = FileLowerContext::default();
    lower_canon_stmts_rec(stmts, &empty, &types, &empty, &empty, &default_ctx)
}

pub fn lower_canon_stmts_to_crypto_expr_with_params(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
) -> DeepCryptoExpr {
    let types = BTreeMap::new();
    let empty = BTreeSet::new();
    let default_ctx = FileLowerContext::default();
    lower_canon_stmts_rec(stmts, effect_params, &types, &empty, &empty, &default_ctx)
}

fn collect_expr_arm_assigns(expr: &CanonExpr, out: &mut BTreeSet<String>) {
    match expr {
        CanonExpr::Call { callee, args } => {
            if let Some(var) = callee.strip_prefix("__arm_assign_") {
                if !var.is_empty() {
                    out.insert(var.to_string());
                }
            }
            for a in args {
                collect_expr_arm_assigns(a, out);
            }
        }
        CanonExpr::Unary { expr, .. } => collect_expr_arm_assigns(expr, out),
        CanonExpr::Binary { lhs, rhs, .. } => {
            collect_expr_arm_assigns(lhs, out);
            collect_expr_arm_assigns(rhs, out);
        }
        CanonExpr::Tuple(xs) => {
            for x in xs {
                collect_expr_arm_assigns(x, out);
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_arm_assigns(cond, out);
            collect_expr_arm_assigns(then_expr, out);
            collect_expr_arm_assigns(else_expr, out);
        }
        CanonExpr::Lambda { body, .. } => collect_expr_arm_assigns(body, out),
        _ => {}
    }
}

fn stmts_mutates_var(stmts: &[CanonStmt], target: &str) -> bool {
    let mut assigned = BTreeSet::new();
    collect_stmts_assigned_vars(stmts, &mut assigned);
    for s in stmts {
        if let CanonStmt::EffectExpr(e) = s {
            // Conservatively treat any `__stmt_match` in `rest` as potentially mutating `target`
            // (covers direct assignments, nested `if`/`for`/`while`/`sample` inside match arms).
            if matches!(e, CanonExpr::Call { callee, .. } if callee == "__stmt_match") {
                return true;
            }
            collect_expr_arm_assigns(e, &mut assigned);
        }
    }
    assigned.contains(target)
}

fn expr_calls_var(e: &DeepCryptoExpr, var: &str) -> bool {
    match e {
        DeepCryptoExpr::Var(_) | DeepCryptoExpr::Const(_) => false,
        DeepCryptoExpr::UnOp(_, inner) => expr_calls_var(inner, var),
        DeepCryptoExpr::BinOp(_, l, r) => expr_calls_var(l, var) || expr_calls_var(r, var),
        DeepCryptoExpr::LetBind(y, r, b) => {
            expr_calls_var(r, var) || (y != var && expr_calls_var(b, var))
        }
        DeepCryptoExpr::Sample(y, _, b) => y != var && expr_calls_var(b, var),
        DeepCryptoExpr::App(f, args) => {
            if f == var || f.split_once('.').is_some_and(|(root, _)| root == var) {
                return true;
            }
            if f == "effect_bind" && args.len() == 3 {
                if let DeepCryptoExpr::Var(y) = &args[0] {
                    return expr_calls_var(&args[1], var)
                        || (y != var && expr_calls_var(&args[2], var));
                }
            }
            args.iter().any(|a| expr_calls_var(a, var))
        }
    }
}

fn is_group_sample_dist(dist: &CanonExpr) -> bool {
    match dist {
        CanonExpr::Var(s) => matches!(s.as_str(), "G" | "G1" | "G2" | "GT" | "Group" | "GroupElem"),
        CanonExpr::Call { callee, args } => {
            let low = callee.to_ascii_lowercase();
            matches!(
                low.as_str(),
                "field.elem" | "field.element" | "field.point" | "field.g1" | "field.g2" | "field.gt"
            ) && args.len() == 1
        }
        _ => false,
    }
}

fn lower_canon_stmts_rec(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
    var_types: &BTreeMap<String, String>,
    group_vars: &BTreeSet<String>,
    non_group_vars: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> DeepCryptoExpr {
    let Some((first, rest)) = stmts.split_first() else {
        // W1-P2-23: Fall-through without explicit `return` must NEVER collapse to `Zero` (`return 0`).
        return DeepCryptoExpr::Var("$fallthrough$".to_string());
    };
    match first {
        CanonStmt::Return(e) => e
            .as_ref()
            .map(|x| {
                lower_canon_expr_to_crypto_expr_env(
                    x,
                    var_types,
                    group_vars,
                    non_group_vars,
                    file_ctx,
                )
            })
            .unwrap_or_else(|| DeepCryptoExpr::Var("$unit$".to_string())),
        CanonStmt::Assign { var, rhs } => {
            let r = lower_canon_expr_to_crypto_expr_env(
                rhs,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let mut rest_env = var_types.clone();
            rest_env.remove(var);
            // G12 (RT-GW1-3, RT-GW1-6): Forward domain propagation across assignments so group-typed
            // bindings (`h = g^a`, `pk = G.g ^ sk`, `c2 = m * g^r`) propagate positive group
            // typing into `rest`, while non-group bindings (`x = 2 % 17`, `h = 2 % 17`,
            // `b = Box { g: Z(17)(2) }`) explicitly shadow any default generator/algebra name
            // and stay non-group.
            let mut rest_group_vars = group_vars.clone();
            let mut rest_non_group_vars = non_group_vars.clone();
            if is_group_crypto_expr_with_vars(&r, group_vars, non_group_vars, file_ctx) {
                rest_group_vars.insert(var.clone());
                rest_non_group_vars.remove(var);
            } else {
                rest_group_vars.remove(var);
                rest_non_group_vars.insert(var.clone());
            }
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                &rest_env,
                &rest_group_vars,
                &rest_non_group_vars,
                file_ctx,
            );
            if !is_pure_expr_with_params(rhs, effect_params)
                || stmts_mutates_var(rest, var)
                || matches!(rhs, CanonExpr::Lambda { .. })
                || expr_calls_var(&b, var)
            {
                // Spec 15 F2 + RT4-W1-02 + RT4-W1-03: Effectful calls, assignments mutated later
                // (including inside `match` arms via `__arm_assign_<var>`), and local closures or
                // callable bindings MUST NEVER be silently dropped/inlined via `subst_var`!
                return DeepCryptoExpr::App(
                    "effect_bind".to_string(),
                    vec![DeepCryptoExpr::Var(var.clone()), r, b],
                );
            }
            // Inline single-use (or small bounded-use) pure local assignments so OTP/DDH/ElGamal
            // expressions lower directly to the canonical `CryptoExpr` form.
            let uses = count_var_uses(&b, var);
            if uses <= 1 || (uses <= 4 && deep_expr_size(&r) <= 8) {
                b.subst_var(var, &r)
            } else {
                DeepCryptoExpr::LetBind(var.clone(), Box::new(r), Box::new(b))
            }
        }
        CanonStmt::Recv { var, source } => {
            let r = lower_canon_expr_to_crypto_expr_env(
                source,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let mut rest_env = var_types.clone();
            rest_env.remove(var);
            let mut rest_group_vars = group_vars.clone();
            let mut rest_non_group_vars = non_group_vars.clone();
            rest_group_vars.remove(var);
            rest_non_group_vars.insert(var.clone());
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                &rest_env,
                &rest_group_vars,
                &rest_non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App(
                "effect_bind".to_string(),
                vec![DeepCryptoExpr::Var(var.clone()), r, b],
            )
        }
        CanonStmt::Sample { var, dist } => {
            let dist_name = normalize_canon_dist(dist);
            let tagged_var = if let Some(domain) =
                proofoven_rewrite::parse_dist_token(&dist_name)
            {
                proofoven_rewrite::tag_var_name(var, domain)
            } else {
                var.clone()
            };
            let mut rest_env = var_types.clone();
            rest_env.insert(var.clone(), tagged_var.clone());
            let mut rest_group_vars = group_vars.clone();
            let mut rest_non_group_vars = non_group_vars.clone();
            if is_group_sample_dist(dist) {
                rest_group_vars.insert(tagged_var.clone());
                rest_non_group_vars.remove(&tagged_var);
                rest_group_vars.insert(var.clone());
                rest_non_group_vars.remove(var);
            } else {
                rest_group_vars.remove(&tagged_var);
                rest_non_group_vars.insert(tagged_var.clone());
                rest_group_vars.remove(var);
                rest_non_group_vars.insert(var.clone());
            }
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                &rest_env,
                &rest_group_vars,
                &rest_non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::Sample(tagged_var, dist_name, Box::new(b))
        }
        CanonStmt::Verify { cond, .. } => {
            let c = lower_canon_expr_to_crypto_expr_env(
                cond,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App("verify".to_string(), vec![c, b])
        }
        CanonStmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = lower_canon_expr_to_crypto_expr_env(
                cond,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            // W1-P2-23: Thread `rest` into any branch that does not definitely return so early
            // returns skip `rest` while fall-through branches execute `rest`.
            if !rest.is_empty()
                && (branch_may_return(then_branch) || branch_may_return(else_branch))
            {
                let t = if branch_definitely_returns(then_branch) {
                    lower_canon_stmts_rec(
                        then_branch,
                        effect_params,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                } else {
                    let mut tb = then_branch.clone();
                    tb.extend_from_slice(rest);
                    lower_canon_stmts_rec(
                        &tb,
                        effect_params,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                };
                let e = if branch_definitely_returns(else_branch) {
                    lower_canon_stmts_rec(
                        else_branch,
                        effect_params,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                } else {
                    let mut eb = else_branch.clone();
                    eb.extend_from_slice(rest);
                    lower_canon_stmts_rec(
                        &eb,
                        effect_params,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                };
                return DeepCryptoExpr::App("ite".to_string(), vec![c, t, e]);
            }
            let t = lower_canon_stmts_rec(
                then_branch,
                effect_params,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let e = lower_canon_stmts_rec(
                else_branch,
                effect_params,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let branch_expr = DeepCryptoExpr::App("ite".to_string(), vec![c, t, e]);
            if rest.is_empty() {
                branch_expr
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        branch_expr,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
        }
        CanonStmt::For { var, iter, body } => {
            let it = lower_canon_expr_to_crypto_expr_env(
                iter,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let mut body_env = var_types.clone();
            body_env.remove(var);
            let mut body_group_vars = group_vars.clone();
            let mut body_non_group_vars = non_group_vars.clone();
            body_group_vars.remove(var);
            body_non_group_vars.insert(var.clone());
            let bd = lower_canon_stmts_rec(
                body,
                effect_params,
                &body_env,
                &body_group_vars,
                &body_non_group_vars,
                file_ctx,
            );
            let loop_expr = DeepCryptoExpr::App(
                "for".to_string(),
                vec![DeepCryptoExpr::Var(var.clone()), it, bd],
            );
            if rest.is_empty() {
                loop_expr
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        loop_expr,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
        }
        CanonStmt::While { cond, body, .. } => {
            let c = lower_canon_expr_to_crypto_expr_env(
                cond,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let bd = lower_canon_stmts_rec(
                body,
                effect_params,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let loop_expr = DeepCryptoExpr::App("while".to_string(), vec![c, bd]);
            if rest.is_empty() {
                loop_expr
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        loop_expr,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
        }
        CanonStmt::Send { to, msg } => {
            let m = lower_canon_expr_to_crypto_expr_env(
                msg,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let send_expr = DeepCryptoExpr::App(
                "send".to_string(),
                vec![DeepCryptoExpr::Const(DeepCryptoConst::Sym(to.clone())), m],
            );
            if rest.is_empty() {
                send_expr
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        send_expr,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
        }
        CanonStmt::EffectExpr(e) => {
            let ex = lower_canon_expr_to_crypto_expr_env(
                e,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            if rest.is_empty() {
                ex
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        ex,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
        }
    }
}

fn is_group_crypto_expr_with_vars(
    e: &DeepCryptoExpr,
    group_vars: &BTreeSet<String>,
    non_group_vars: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> bool {
    match e {
        DeepCryptoExpr::BinOp(
            DeepCryptoBinOp::Gexp | DeepCryptoBinOp::Gmul | DeepCryptoBinOp::Pairing,
            _,
            _,
        )
        | DeepCryptoExpr::UnOp(DeepCryptoUnOp::GrpInv, _)
        | DeepCryptoExpr::Const(DeepCryptoConst::Id) => true,
        DeepCryptoExpr::Var(v) => {
            if non_group_vars.contains(v) {
                return false;
            }
            if group_vars.contains(v) || v.contains("$grp$") {
                return true;
            }
            if let Some((base, field)) = v.split_once('.') {
                return matches!(
                    field,
                    "g" | "h" | "g1" | "g2" | "gen" | "generator" | "id" | "identity"
                ) && !non_group_vars.contains(base)
                    && file_ctx.is_group_algebra(base);
            }
            matches!(v.as_str(), "g" | "h" | "g1" | "g2")
        }
        DeepCryptoExpr::App(f, args) => match f.as_str() {
            // RT-GW1-6: Never classify arbitrary struct fields (`b.g` where `struct Box { g: Z(17) }`)
            // as group generators! Only classify `field.<gen>` when the base is a declared group
            // algebra identifier (not a local/struct variable in `non_group_vars`).
            "field.g"
            | "field.h"
            | "field.g1"
            | "field.g2"
            | "field.gen"
            | "field.generator"
            | "field.id"
            | "field.identity" => {
                if args.len() != 1 {
                    return false;
                }
                matches!(
                    &args[0],
                    DeepCryptoExpr::Var(base)
                        if !non_group_vars.contains(base) && file_ctx.is_group_algebra(base)
                )
            }
            "pedersen_commit"
            | "elgamal_dec"
            | "elgamal_rerand"
            | "paillier_rerand"
            | "gm_rerand"
            | "agm_rep"
            | "agm_pair_check" => !file_ctx.is_user_defined_fn(f),
            _ => false,
        },
        _ => false,
    }
}

fn deep_expr_size(e: &DeepCryptoExpr) -> usize {
    match e {
        DeepCryptoExpr::Var(_) | DeepCryptoExpr::Const(_) => 1,
        DeepCryptoExpr::UnOp(_, inner) => 1 + deep_expr_size(inner),
        DeepCryptoExpr::BinOp(_, l, r) => 1 + deep_expr_size(l) + deep_expr_size(r),
        DeepCryptoExpr::LetBind(_, r, b) => 1 + deep_expr_size(r) + deep_expr_size(b),
        DeepCryptoExpr::Sample(_, _, b) => 1 + deep_expr_size(b),
        DeepCryptoExpr::App(_, args) => 1 + args.iter().map(deep_expr_size).sum::<usize>(),
    }
}

fn count_var_uses(e: &DeepCryptoExpr, var: &str) -> usize {
    match e {
        DeepCryptoExpr::Var(y) => usize::from(y == var),
        DeepCryptoExpr::Const(_) => 0,
        DeepCryptoExpr::UnOp(_, inner) => count_var_uses(inner, var),
        DeepCryptoExpr::BinOp(_, l, r) => count_var_uses(l, var) + count_var_uses(r, var),
        DeepCryptoExpr::LetBind(y, r, b) => {
            count_var_uses(r, var) + if y == var { 0 } else { count_var_uses(b, var) }
        }
        DeepCryptoExpr::Sample(y, _, b) => {
            if y == var {
                0
            } else {
                count_var_uses(b, var)
            }
        }
        DeepCryptoExpr::App(f, args) => {
            if f == "effect_bind" && args.len() == 3 {
                if let DeepCryptoExpr::Var(y) = &args[0] {
                    return count_var_uses(&args[1], var)
                        + if y == var {
                            0
                        } else {
                            count_var_uses(&args[2], var)
                        };
                }
            }
            args.iter().map(|a| count_var_uses(a, var)).sum()
        }
    }
}

fn canon_int_lit(e: &CanonExpr) -> Option<u64> {
    match e {
        CanonExpr::Int(n) if *n > 0 => u64::try_from(*n).ok(),
        _ => None,
    }
}

fn canon_expr_dist_arg(e: &CanonExpr) -> String {
    match e {
        CanonExpr::Int(n) => n.to_string(),
        CanonExpr::Bool(b) => b.to_string(),
        CanonExpr::Str(s) => sanitize_sexp_atom(s),
        CanonExpr::Var(v) => sanitize_sexp_atom(v),
        CanonExpr::Unary { op: CanonUnaryOp::Neg, expr } => {
            format!("neg_{}", canon_expr_dist_arg(expr))
        }
        CanonExpr::Call { callee, args } => {
            if args.is_empty() {
                sanitize_sexp_atom(callee)
            } else {
                let parts: Vec<String> = args.iter().map(canon_expr_dist_arg).collect();
                format!("{}_{}", sanitize_sexp_atom(callee), parts.join("_"))
            }
        }
        other => sanitize_sexp_atom(&format!("{other:?}")),
    }
}

fn canon_signed_int_lit(e: &CanonExpr) -> Option<i128> {
    match e {
        CanonExpr::Int(n) => Some(*n),
        CanonExpr::Unary {
            op: CanonUnaryOp::Neg,
            expr,
        } => canon_signed_int_lit(expr).and_then(|v| v.checked_neg()),
        _ => None,
    }
}

fn normalize_canon_dist(dist: &CanonExpr) -> String {
    match dist {
        CanonExpr::Var(s) if s == "Z_q" || s == "ZMod" => "$zq$q".to_string(),
        CanonExpr::Var(s) => normalize_sample_dist(s),
        CanonExpr::Call { callee, args } => {
            let low = callee.to_ascii_lowercase();
            if low == "uniform" {
                if let Some(a0) = args.first() {
                    if let CanonExpr::Call {
                        callee: rc,
                        args: rargs,
                    } = a0
                    {
                        if (rc == "range" || rc == "range_inc") && rargs.len() == 2 {
                            // AUD-PRV-7: Preserve range bounds and reject empty ranges (`uniform(5..2)`).
                            if let (Some(lo), Some(hi)) = (
                                canon_signed_int_lit(&rargs[0]),
                                canon_signed_int_lit(&rargs[1]),
                            ) {
                                let empty = if rc == "range_inc" { lo > hi } else { lo >= hi };
                                if empty {
                                    return format!("$dist$empty$uniform${rc}${lo}${hi}");
                                }
                            }
                            return format!(
                                "$dist$uniform${rc}${}${}",
                                canon_expr_dist_arg(&rargs[0]),
                                canon_expr_dist_arg(&rargs[1])
                            );
                        }
                    }
                    return normalize_canon_dist(a0);
                }
                return "BitVec".to_string();
            }
            if matches!(low.as_str(), "bits" | "bitvec" | "bits_dom") {
                if let Some(n) = args.first().and_then(canon_int_lit) {
                    format!("$bits${n}")
                } else if let Some(CanonExpr::Var(sym)) = args.first() {
                    format!("$bits$sym${sym}")
                } else {
                    "BitVec".to_string()
                }
            } else if matches!(low.as_str(), "z" | "zmod" | "zq" | "z_q" | "zq_dom") {
                if let Some(q) = args.first().and_then(canon_int_lit) {
                    format!("$zq${q}")
                } else if let Some(CanonExpr::Var(sym)) = args.first() {
                    format!("$zq$sym${sym}")
                } else {
                    "ZMod".to_string()
                }
            } else if matches!(low.as_str(), "zqstar" | "zq_star" | "zqstar_dom") {
                if let Some(q) = args.first().and_then(canon_int_lit) {
                    format!("$zqstar${q}")
                } else if let Some(CanonExpr::Var(sym)) = args.first() {
                    format!("$zqstar$sym${sym}")
                } else {
                    "ZqStar".to_string()
                }
            } else if !args.is_empty() {
                // AUD-PRV-7: Preserve distribution parameters (bernoulli(p), cbd(eta), discrete_gauss(sigma), etc.).
                let rendered: Vec<String> = args.iter().map(canon_expr_dist_arg).collect();
                format!("$dist${}${}", sanitize_sexp_atom(callee), rendered.join("$"))
            } else {
                callee.clone()
            }
        }
        other => format!("$dist${}", canon_expr_dist_arg(other)),
    }
}

/// Lower a `.oven` `game` statement slice directly to `DeepCryptoExpr` after canonicalization.
pub fn lower_game_to_crypto_expr(stmts: &[Spanned<Stmt>]) -> DeepCryptoExpr {
    let canon = canonicalize_game_stmts(stmts);
    lower_canon_stmts_to_crypto_expr(&canon)
}

/// Lower a `.oven` `game` declaration directly into a Lean 4 `StatePkg` + `CryptoExpr` + `PRHL`
/// obligation snippet compatible with `ProofOven.Kernel.StatePkg`, `PRHL`, and `CryptoExpr`.
pub fn lower_game_to_lean_state_pkg(name: &str, stmts: &[Spanned<Stmt>]) -> String {
    let game = canonicalize_game_decl(name, stmts);
    let slug = sanitize_lean_id(name);
    let expr_lean = game.crypto_expr.to_lean();
    format!(
        "def expr_{slug} : CryptoExpr :=\n  {expr_lean}\n\n\
         def pkg_{slug} : StatePkg EmptyIface DecisionIface where\n  \
           State   := CryptoExpr\n  \
           init    := expr_{slug}\n  \
           handler := fun _ _ => .get (fun s => .ret (s == expr_{slug}))\n\n\
         def dist_{slug} : FinSPMF CryptoExpr := FinSPMF.pure expr_{slug}\n\n\
         theorem prhl_refl_{slug} : Coupling Eq dist_{slug} dist_{slug} :=\n  \
           prhl_refl dist_{slug}\n"
    )
}

/// Emit a Lean 4 `PRHL` / `CryptoExpr` equivalence obligation between two lowered `.oven` games.
pub fn lower_adjacent_games_to_lean_prhl(
    lhs_name: &str,
    lhs_stmts: &[Spanned<Stmt>],
    rhs_name: &str,
    rhs_stmts: &[Spanned<Stmt>],
) -> String {
    let lhs_slug = sanitize_lean_id(lhs_name);
    let rhs_slug = sanitize_lean_id(rhs_name);
    let mut out = String::new();
    out.push_str(&lower_game_to_lean_state_pkg(lhs_name, lhs_stmts));
    out.push('\n');
    out.push_str(&lower_game_to_lean_state_pkg(rhs_name, rhs_stmts));
    let eq_res = check_adjacent_games_equiv(lhs_stmts, rhs_stmts);
    if matches!(eq_res, GameEquivResult::CanonIdentical { .. }) {
        out.push_str(&format!(
            "\ntheorem canon_eq_{lhs_slug}_{rhs_slug} : expr_{lhs_slug} = expr_{rhs_slug} := rfl\n\
             theorem prhl_eq_{lhs_slug}_{rhs_slug} : Coupling Eq dist_{lhs_slug} dist_{rhs_slug} :=\n  \
               by rw [dist_{lhs_slug}, dist_{rhs_slug}, canon_eq_{lhs_slug}_{rhs_slug}]; exact prhl_refl _\n"
        ));
    }
    out
}

fn sanitize_lean_id(raw: &str) -> String {
    let mut out: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert_str(0, "g_");
    }
    out.to_ascii_lowercase()
}

/// Result of direct semantic equivalence checking between two adjacent `.oven` game ASTs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GameEquivResult {
    /// Games are identical after ProofFrog-style AST canonicalization (zero rewrite steps needed).
    CanonIdentical {
        lhs_expr: DeepCryptoExpr,
        rhs_expr: DeepCryptoExpr,
    },
    /// Games lowered to `CryptoExpr` and proved equivalent by `proofoven-rewrite` with a verified trace.
    RewriteProved {
        lhs_expr: DeepCryptoExpr,
        rhs_expr: DeepCryptoExpr,
        trace: RewriteProofTrace,
    },
    /// Games could not be proved equivalent.
    NotEquivalent {
        lhs_expr: DeepCryptoExpr,
        rhs_expr: DeepCryptoExpr,
        reason: String,
        /// Present when the failure is a fail-closed unchecked gap (unknown
        /// width/modulus or a residual lowering/parse gap), not a proven mismatch.
        unchecked_reason: Option<String>,
    },
}

/// Normalize binder names inside `Sample` nodes to match `CryptoExpr.lean` rule templates
/// (`k` for BitVec/ZMod OTP/add masking, `r` for `gexp` blinding) when comparing via e-graph.
/// Preserves any `$t$...` type tag suffix on `var` (`R3-PRV-06`).
fn normalize_sample_binders_for_rewrite(expr: &DeepCryptoExpr) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Sample(var, dist, body) => {
            let nb = normalize_sample_binders_for_rewrite(body);
            // RT-W1-2: Only normalize to `"r"` when `var` is actually free in a `Gexp` body;
            // dead samples (`!nb.has_free_var(var)`) must normalize to `"k"` to match
            // `rw_dead_sample_elim` / `rw_dead_sample_elim_zq` in `CryptoExpr.lean`.
            let base_target = match (&nb, dist.as_str()) {
                (DeepCryptoExpr::BinOp(DeepCryptoBinOp::Gexp, _, _), _) if nb.has_free_var(var) => {
                    "r"
                }
                _ => "k",
            };
            let suffix = var.rfind("$t$").map(|i| &var[i..]).unwrap_or("");
            let target_var = format!("{base_target}{suffix}");
            if *var == target_var || nb.has_any_var(&target_var) || nb.has_any_var(base_target) {
                DeepCryptoExpr::Sample(var.clone(), dist.clone(), Box::new(nb))
            } else {
                let renamed = nb.subst_var(var, &DeepCryptoExpr::Var(target_var.clone()));
                DeepCryptoExpr::Sample(target_var, dist.clone(), Box::new(renamed))
            }
        }
        DeepCryptoExpr::UnOp(op, e) => {
            DeepCryptoExpr::UnOp(*op, Box::new(normalize_sample_binders_for_rewrite(e)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => DeepCryptoExpr::BinOp(
            *op,
            Box::new(normalize_sample_binders_for_rewrite(l)),
            Box::new(normalize_sample_binders_for_rewrite(r)),
        ),
        DeepCryptoExpr::LetBind(x, r, b) => DeepCryptoExpr::LetBind(
            x.clone(),
            Box::new(normalize_sample_binders_for_rewrite(r)),
            Box::new(normalize_sample_binders_for_rewrite(b)),
        ),
        DeepCryptoExpr::App(f, args) => DeepCryptoExpr::App(
            f.clone(),
            args.iter()
                .map(normalize_sample_binders_for_rewrite)
                .collect(),
        ),
        atom => atom.clone(),
    }
}

/// KI-01: renumber generated binders canonically on both sides of an equivalence check.
///
/// `alpha_rename_stmts` numbers every binder, pure assignments included, before
/// `lower_canon_stmts_rec` inlines the pure assignments, so two alpha-equivalent games can keep
/// different generated names (an `effect_bind` binder `_v9` on one side, `_v8` on the other)
/// and egg then compares them as different symbols. This renames every generated (`_v…`)
/// binder of `Sample`, `LetBind` and `effect_bind` to `_c<n>` in pre-order, keeping its `$t$…`
/// type tag. New names are fresh against every identifier on both sides, so a renaming can
/// never capture a free variable: the result is alpha-equivalent to the input.
/// KI-02 Part 2: Canonicalize independent-sample order modulo commuting past unused effects
/// (`effect_bind`, `LetBind`) and deterministic first-use ordering in the body.
/// Sound because a sample `x <-$ D` with `x ∉ fv(e)` commutes with `effect_bind(y, e, ...)`
/// and with any other independent sample.
fn float_independent_samples_outward(expr: &DeepCryptoExpr) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Sample(x, d, b) => {
            let b2 = float_independent_samples_outward(b);
            DeepCryptoExpr::Sample(x.clone(), d.clone(), Box::new(b2))
        }
        DeepCryptoExpr::LetBind(y, rhs, body) => {
            let rhs2 = float_independent_samples_outward(rhs);
            let body2 = float_independent_samples_outward(body);
            let mut floated = Vec::new();
            let mut cur = body2;
            while let DeepCryptoExpr::Sample(x, d, inner) = cur {
                if x != *y && !rhs2.has_free_var(&x) {
                    floated.push((x, d));
                    cur = *inner;
                } else {
                    cur = DeepCryptoExpr::Sample(x, d, inner);
                    break;
                }
            }
            let mut acc = DeepCryptoExpr::LetBind(y.clone(), Box::new(rhs2), Box::new(cur));
            for (x, d) in floated.into_iter().rev() {
                acc = DeepCryptoExpr::Sample(x, d, Box::new(acc));
            }
            acc
        }
        DeepCryptoExpr::App(f, args) if f == "effect_bind" && args.len() == 3 => {
            let rhs2 = float_independent_samples_outward(&args[1]);
            let body2 = float_independent_samples_outward(&args[2]);
            if let DeepCryptoExpr::Var(y) = &args[0] {
                let mut floated = Vec::new();
                let mut cur = body2;
                while let DeepCryptoExpr::Sample(x, d, inner) = cur {
                    if x != *y && !rhs2.has_free_var(&x) {
                        floated.push((x, d));
                        cur = *inner;
                    } else {
                        cur = DeepCryptoExpr::Sample(x, d, inner);
                        break;
                    }
                }
                let mut acc = DeepCryptoExpr::App(
                    f.clone(),
                    vec![args[0].clone(), rhs2, cur],
                );
                for (x, d) in floated.into_iter().rev() {
                    acc = DeepCryptoExpr::Sample(x, d, Box::new(acc));
                }
                return acc;
            }
            DeepCryptoExpr::App(f.clone(), vec![args[0].clone(), rhs2, body2])
        }
        DeepCryptoExpr::UnOp(op, e) => {
            DeepCryptoExpr::UnOp(*op, Box::new(float_independent_samples_outward(e)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => DeepCryptoExpr::BinOp(
            *op,
            Box::new(float_independent_samples_outward(l)),
            Box::new(float_independent_samples_outward(r)),
        ),
        DeepCryptoExpr::App(f, args) => DeepCryptoExpr::App(
            f.clone(),
            args.iter()
                .map(float_independent_samples_outward)
                .collect(),
        ),
        atom => atom.clone(),
    }
}

fn record_first_uses(
    expr: &DeepCryptoExpr,
    pos: &mut usize,
    first_use: &mut BTreeMap<String, usize>,
) {
    match expr {
        DeepCryptoExpr::Var(v) => {
            first_use.entry(v.clone()).or_insert(*pos);
            *pos += 1;
        }
        DeepCryptoExpr::Const(_) => {
            *pos += 1;
        }
        DeepCryptoExpr::UnOp(_, e) => record_first_uses(e, pos, first_use),
        DeepCryptoExpr::BinOp(_, l, r) => {
            record_first_uses(l, pos, first_use);
            record_first_uses(r, pos, first_use);
        }
        DeepCryptoExpr::LetBind(x, r, b) => {
            record_first_uses(r, pos, first_use);
            let saved = first_use.remove(x);
            record_first_uses(b, pos, first_use);
            if let Some(prev) = saved {
                first_use.insert(x.clone(), prev);
            } else {
                first_use.remove(x);
            }
        }
        DeepCryptoExpr::Sample(x, _, b) => {
            let saved = first_use.remove(x);
            record_first_uses(b, pos, first_use);
            if let Some(prev) = saved {
                first_use.insert(x.clone(), prev);
            } else {
                first_use.remove(x);
            }
        }
        DeepCryptoExpr::App(f, args) if f == "effect_bind" && args.len() == 3 => {
            record_first_uses(&args[1], pos, first_use);
            if let DeepCryptoExpr::Var(x) = &args[0] {
                let saved = first_use.remove(x);
                record_first_uses(&args[2], pos, first_use);
                if let Some(prev) = saved {
                    first_use.insert(x.clone(), prev);
                } else {
                    first_use.remove(x);
                }
            } else {
                record_first_uses(&args[2], pos, first_use);
            }
        }
        DeepCryptoExpr::App(_, args) => {
            for a in args {
                record_first_uses(a, pos, first_use);
            }
        }
    }
}

fn canonicalize_independent_sample_order(expr: &DeepCryptoExpr) -> DeepCryptoExpr {
    let floated = float_independent_samples_outward(expr);
    let mut samples: Vec<(String, String)> = Vec::new();
    let mut cur = floated;
    let mut seen_names = BTreeSet::new();
    while let DeepCryptoExpr::Sample(x, d, inner) = cur {
        // Stop peeling on shadowed duplicate binder names so scoping stays exact.
        if !seen_names.insert(x.clone()) {
            cur = DeepCryptoExpr::Sample(x, d, inner);
            break;
        }
        samples.push((x, d));
        cur = *inner;
    }
    if samples.len() >= 2 {
        let mut pos = 0usize;
        let mut first_use = BTreeMap::new();
        record_first_uses(&cur, &mut pos, &mut first_use);
        samples.sort_by(|(x1, d1), (x2, d2)| {
            let p1 = first_use.get(x1).copied().unwrap_or(usize::MAX);
            let p2 = first_use.get(x2).copied().unwrap_or(usize::MAX);
            p1.cmp(&p2).then_with(|| d1.cmp(d2))
        });
    }
    let mut acc = cur;
    for (x, d) in samples.into_iter().rev() {
        acc = DeepCryptoExpr::Sample(x, d, Box::new(acc));
    }
    acc
}

fn canonical_binder_pair(e1: &DeepCryptoExpr, e2: &DeepCryptoExpr) -> (DeepCryptoExpr, DeepCryptoExpr) {
    let e1 = canonicalize_independent_sample_order(e1);
    let e2 = canonicalize_independent_sample_order(e2);
    let mut used = BTreeSet::new();
    collect_expr_names(&e1, &mut used);
    collect_expr_names(&e2, &mut used);
    let mut n1 = 0usize;
    let mut n2 = 0usize;
    (
        canonical_binders_rec(&e1, &mut n1, &used),
        canonical_binders_rec(&e2, &mut n2, &used),
    )
}

fn collect_expr_names(expr: &DeepCryptoExpr, out: &mut BTreeSet<String>) {
    match expr {
        DeepCryptoExpr::Var(v) => {
            out.insert(v.clone());
        }
        DeepCryptoExpr::Const(_) => {}
        DeepCryptoExpr::UnOp(_, e) => collect_expr_names(e, out),
        DeepCryptoExpr::BinOp(_, l, r) => {
            collect_expr_names(l, out);
            collect_expr_names(r, out);
        }
        DeepCryptoExpr::LetBind(x, r, b) => {
            out.insert(x.clone());
            collect_expr_names(r, out);
            collect_expr_names(b, out);
        }
        DeepCryptoExpr::Sample(x, _, b) => {
            out.insert(x.clone());
            collect_expr_names(b, out);
        }
        DeepCryptoExpr::App(_, args) => {
            for a in args {
                collect_expr_names(a, out);
            }
        }
    }
}

fn is_generated_binder(name: &str) -> bool {
    let base = name.split('$').next().unwrap_or(name);
    base.len() > 2 && base.starts_with("_v") && base[2..].bytes().all(|b| b.is_ascii_digit())
}

fn fresh_canonical_binder(old: &str, counter: &mut usize, used: &BTreeSet<String>) -> String {
    let suffix = old.rfind("$t$").map(|i| &old[i..]).unwrap_or("");
    loop {
        let cand = format!("_c{}{}", *counter, suffix);
        *counter += 1;
        if !used.contains(&cand) {
            return cand;
        }
    }
}

fn canonical_binders_rec(
    expr: &DeepCryptoExpr,
    counter: &mut usize,
    used: &BTreeSet<String>,
) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Var(_) | DeepCryptoExpr::Const(_) => expr.clone(),
        DeepCryptoExpr::UnOp(op, e) => {
            DeepCryptoExpr::UnOp(*op, Box::new(canonical_binders_rec(e, counter, used)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => {
            let l2 = canonical_binders_rec(l, counter, used);
            let r2 = canonical_binders_rec(r, counter, used);
            DeepCryptoExpr::BinOp(*op, Box::new(l2), Box::new(r2))
        }
        DeepCryptoExpr::Sample(x, d, b) => {
            if is_generated_binder(x) {
                let nx = fresh_canonical_binder(x, counter, used);
                let b2 = b.subst_var(x, &DeepCryptoExpr::Var(nx.clone()));
                DeepCryptoExpr::Sample(nx, d.clone(), Box::new(canonical_binders_rec(&b2, counter, used)))
            } else {
                DeepCryptoExpr::Sample(x.clone(), d.clone(), Box::new(canonical_binders_rec(b, counter, used)))
            }
        }
        DeepCryptoExpr::LetBind(x, r, b) => {
            let r2 = canonical_binders_rec(r, counter, used);
            if is_generated_binder(x) {
                let nx = fresh_canonical_binder(x, counter, used);
                let b2 = b.subst_var(x, &DeepCryptoExpr::Var(nx.clone()));
                DeepCryptoExpr::LetBind(nx, Box::new(r2), Box::new(canonical_binders_rec(&b2, counter, used)))
            } else {
                DeepCryptoExpr::LetBind(x.clone(), Box::new(r2), Box::new(canonical_binders_rec(b, counter, used)))
            }
        }
        DeepCryptoExpr::App(f, args) => {
            if f == "effect_bind" && args.len() == 3 {
                if let DeepCryptoExpr::Var(x) = &args[0] {
                    let rhs = canonical_binders_rec(&args[1], counter, used);
                    if is_generated_binder(x) {
                        let nx = fresh_canonical_binder(x, counter, used);
                        let body = args[2].subst_var(x, &DeepCryptoExpr::Var(nx.clone()));
                        return DeepCryptoExpr::App(
                            f.clone(),
                            vec![DeepCryptoExpr::Var(nx), rhs, canonical_binders_rec(&body, counter, used)],
                        );
                    }
                    return DeepCryptoExpr::App(
                        f.clone(),
                        vec![args[0].clone(), rhs, canonical_binders_rec(&args[2], counter, used)],
                    );
                }
            }
            DeepCryptoExpr::App(
                f.clone(),
                args.iter().map(|a| canonical_binders_rec(a, counter, used)).collect(),
            )
        }
    }
}

/// Automatically check semantic equivalence of two adjacent `.oven` game ASTs by:
/// 1. Canonicalizing both game ASTs (alpha-renaming, dead pure assign elim, independent commuting, branch norm).
/// 2. Checking structural equality of canonicalized games / lowered `DeepCryptoExpr`s.
/// 3. Lowering to `CryptoLang` S-exprs and running `proofoven_rewrite::prove_equiv` + `replay_trace`.
fn expr_has_unknown_domain(expr: &DeepCryptoExpr) -> bool {
    let mut bound = BTreeSet::new();
    expr_has_unknown_domain_rec(expr, &mut bound)
}

fn expr_has_unknown_domain_rec(expr: &DeepCryptoExpr, bound: &mut BTreeSet<String>) -> bool {
    match expr {
        DeepCryptoExpr::Var(name) => {
            !bound.contains(name)
                && proofoven_rewrite::parse_var_type_tag(name).is_none()
                && proofoven_rewrite::parse_typed_literal(name).is_none()
                && proofoven_rewrite::parse_dist_token(name).is_none()
        }
        DeepCryptoExpr::Const(_) => false,
        DeepCryptoExpr::UnOp(_, e) => expr_has_unknown_domain_rec(e, bound),
        DeepCryptoExpr::BinOp(_, l, r) => {
            expr_has_unknown_domain_rec(l, bound) || expr_has_unknown_domain_rec(r, bound)
        }
        DeepCryptoExpr::LetBind(x, r, b) => {
            if expr_has_unknown_domain_rec(r, bound) {
                return true;
            }
            let inserted = bound.insert(x.clone());
            let res = expr_has_unknown_domain_rec(b, bound);
            if inserted {
                bound.remove(x);
            }
            res
        }
        DeepCryptoExpr::Sample(x, dist, b) => {
            if proofoven_rewrite::parse_dist_token(dist).is_none() {
                return true;
            }
            let inserted = bound.insert(x.clone());
            let res = expr_has_unknown_domain_rec(b, bound);
            if inserted {
                bound.remove(x);
            }
            res
        }
        DeepCryptoExpr::App(f, args) => {
            if f == "effect_bind" && args.len() == 3 {
                if expr_has_unknown_domain_rec(&args[1], bound) {
                    return true;
                }
                if let DeepCryptoExpr::Var(binder) = &args[0] {
                    let inserted = bound.insert(binder.clone());
                    let res = expr_has_unknown_domain_rec(&args[2], bound);
                    if inserted {
                        bound.remove(binder);
                    }
                    return res;
                }
                return expr_has_unknown_domain_rec(&args[2], bound);
            }
            args.iter().any(|a| expr_has_unknown_domain_rec(a, bound))
        }
    }
}

fn classify_unchecked_reason(
    e1: &DeepCryptoExpr,
    e2: &DeepCryptoExpr,
    reason: &str,
) -> Option<String> {
    let lower = reason.to_ascii_lowercase();
    if lower.contains("failed to parse")
        || lower.contains("could not parse")
        || lower.contains("malformed opaque")
    {
        return Some(format!(
            "lowered game expression could not be parsed by CryptoLang ({reason}); treat as an unchecked lowering gap"
        ));
    }
    if expr_has_unknown_domain(e1) || expr_has_unknown_domain(e2) {
        return Some(format!(
            "a width or modulus is unknown/untyped, so the rewrite side condition cannot be checked ({reason})"
        ));
    }
    None
}

pub fn check_adjacent_games_equiv(
    g1: &[Spanned<Stmt>],
    g2: &[Spanned<Stmt>],
) -> GameEquivResult {
    check_adjacent_games_equiv_with_params(g1, &[], g2, &[])
}

/// Parameter-aware semantic equivalence checker (Spec 15 F2): treats all calls targeting
/// game parameters (`A.guess`, `A.first`, `A.second`, `A(...)`), oracle calls, and `<-` calls
/// as opaque side-effectful operations that are never CSE-merged, reordered, or dead-eliminated.
pub fn check_adjacent_games_equiv_with_params(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    g2: &[Spanned<Stmt>],
    p2: &[String],
) -> GameEquivResult {
    let empty_types = BTreeMap::new();
    check_adjacent_games_equiv_with_context(g1, p1, &empty_types, g2, p2, &empty_types)
}

/// Align matching outer `Sample` binder names across `(e1, e2)` when `e1` and `e2`
/// have the same outer sampling distribution sequence (preventing `normalize_sample_binders_for_rewrite`
/// from picking `(k, r)` on `g^(a+b)` vs `(_c0, k)` on `g^a * g^b`).
fn rename_bound_sample_var(expr: &DeepCryptoExpr, old: &str, new_name: &str) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Sample(v, d, b) if v == old => DeepCryptoExpr::Sample(
            new_name.to_string(),
            d.clone(),
            Box::new(b.subst_var(old, &DeepCryptoExpr::Var(new_name.to_string()))),
        ),
        DeepCryptoExpr::Sample(v, d, b) => DeepCryptoExpr::Sample(
            v.clone(),
            d.clone(),
            Box::new(rename_bound_sample_var(b, old, new_name)),
        ),
        other => other.clone(),
    }
}

fn align_outer_sample_binders(e1: &DeepCryptoExpr, e2: &DeepCryptoExpr) -> DeepCryptoExpr {
    match (e1, e2) {
        (
            DeepCryptoExpr::Sample(v1, d1, b1),
            DeepCryptoExpr::Sample(v2, d2, b2),
        ) if d1 == d2 => {
            if v1 == v2 {
                DeepCryptoExpr::Sample(
                    v2.clone(),
                    d2.clone(),
                    Box::new(align_outer_sample_binders(b1, b2)),
                )
            } else if !b2.has_any_var(v1) {
                let renamed_b2 = b2.subst_var(v2, &DeepCryptoExpr::Var(v1.clone()));
                DeepCryptoExpr::Sample(
                    v1.clone(),
                    d2.clone(),
                    Box::new(align_outer_sample_binders(b1, &renamed_b2)),
                )
            } else if !b2.has_free_var(v1) {
                let tmp = format!("__align_{v1}");
                if !b2.has_any_var(&tmp) {
                    let b2_renamed_bound = rename_bound_sample_var(b2, v1, &tmp);
                    if !b2_renamed_bound.has_any_var(v1) {
                        let b2_swapped =
                            b2_renamed_bound.subst_var(v2, &DeepCryptoExpr::Var(v1.clone()));
                        return DeepCryptoExpr::Sample(
                            v1.clone(),
                            d2.clone(),
                            Box::new(align_outer_sample_binders(b1, &b2_swapped)),
                        );
                    }
                }
                DeepCryptoExpr::Sample(
                    v2.clone(),
                    d2.clone(),
                    Box::new(align_outer_sample_binders(b1, b2)),
                )
            } else {
                DeepCryptoExpr::Sample(
                    v2.clone(),
                    d2.clone(),
                    Box::new(align_outer_sample_binders(b1, b2)),
                )
            }
        }
        _ => e2.clone(),
    }
}

/// Full context-aware equivalence checker carrying both effectful parameter/impure-fn names
/// (`AUD-PRV-21`) and declared game parameter type tags (`DEEP-KRN-12`, e.g. `m: Bits(256)`).
pub fn check_adjacent_games_equiv_with_context(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    t1: &BTreeMap<String, String>,
    g2: &[Spanned<Stmt>],
    p2: &[String],
    t2: &BTreeMap<String, String>,
) -> GameEquivResult {
    let empty_groups = BTreeSet::new();
    check_adjacent_games_equiv_with_group_context(
        g1,
        p1,
        t1,
        &empty_groups,
        g2,
        p2,
        t2,
        &empty_groups,
    )
}

/// Full context-aware equivalence checker additionally carrying positively group-typed game
/// parameters (`G12`, e.g. `pk: G.Elem`, `h: GroupElem`).
#[allow(clippy::too_many_arguments)]
pub fn check_adjacent_games_equiv_with_group_context(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    t1: &BTreeMap<String, String>,
    grp1: &BTreeSet<String>,
    g2: &[Spanned<Stmt>],
    p2: &[String],
    t2: &BTreeMap<String, String>,
    grp2: &BTreeSet<String>,
) -> GameEquivResult {
    let non_grp1: BTreeSet<String> = p1
        .iter()
        .filter(|p| !grp1.contains(*p))
        .cloned()
        .collect();
    let non_grp2: BTreeSet<String> = p2
        .iter()
        .filter(|p| !grp2.contains(*p))
        .cloned()
        .collect();
    let default_ctx = FileLowerContext::default();
    check_adjacent_games_equiv_with_file_context(
        g1,
        p1,
        t1,
        grp1,
        &non_grp1,
        g2,
        p2,
        t2,
        grp2,
        &non_grp2,
        &default_ctx,
    )
}

/// Full file-aware equivalence checker carrying effectful params/impure-fns, parameter type tags,
/// positive group params, explicit non-group params (`RT-GW1-6`), and file-level user function /
/// declared group algebra context (`RT-GW1-6`, `RT-GW1-7`).
#[allow(clippy::too_many_arguments)]
pub fn check_adjacent_games_equiv_with_file_context(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    t1: &BTreeMap<String, String>,
    grp1: &BTreeSet<String>,
    non_grp1: &BTreeSet<String>,
    g2: &[Spanned<Stmt>],
    p2: &[String],
    t2: &BTreeMap<String, String>,
    grp2: &BTreeSet<String>,
    non_grp2: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> GameEquivResult {
    let eff1: BTreeSet<String> = p1.iter().cloned().collect();
    let eff2: BTreeSet<String> = p2.iter().cloned().collect();
    let c1 = canonicalize_game_stmts_with_params(g1, &eff1);
    let c2 = canonicalize_game_stmts_with_params(g2, &eff2);
    let mut ng1 = non_grp1.clone();
    ng1.extend(file_ctx.non_group_consts.iter().cloned());
    for p in p1 {
        if !grp1.contains(p) {
            ng1.insert(p.clone());
        }
    }
    let mut ng2 = non_grp2.clone();
    ng2.extend(file_ctx.non_group_consts.iter().cloned());
    for p in p2 {
        if !grp2.contains(p) {
            ng2.insert(p.clone());
        }
    }
    let raw1 = lower_canon_stmts_rec(&c1, &eff1, t1, grp1, &ng1, file_ctx);
    let raw2 = lower_canon_stmts_rec(&c2, &eff2, t2, grp2, &ng2, file_ctx);
    let (cb1, cb2) = canonical_binder_pair(&raw1, &raw2);
    let e1 = normalize_sample_binders_for_rewrite(&cb1);
    let e2_raw = normalize_sample_binders_for_rewrite(&cb2);
    let e2 = align_outer_sample_binders(&e1, &e2_raw);

    // AUD-PRV-7: Never equate games containing an empty/invalid sampling distribution (`uniform(5..2)`).
    if expr_has_invalid_empty_dist(&e1) || expr_has_invalid_empty_dist(&e2) {
        return GameEquivResult::NotEquivalent {
            lhs_expr: e1,
            rhs_expr: e2,
            reason: "game contains an empty or invalid sampling distribution".to_string(),
            unchecked_reason: Some("empty or invalid sampling distribution".to_string()),
        };
    }

    if e1 == e2 {
        return GameEquivResult::CanonIdentical {
            lhs_expr: e1,
            rhs_expr: e2,
        };
    }

    let s1 = e1.to_sexp();
    let s2 = e2.to_sexp();
    match proofoven_rewrite::prove_equiv(&s1, &s2, EggBudget::default()) {
        EquivOutcome::Proved(trace) => match proofoven_rewrite::replay_trace(&trace) {
            Ok(()) => GameEquivResult::RewriteProved {
                lhs_expr: e1,
                rhs_expr: e2,
                trace,
            },
            Err(err) => {
                let reason = format!("rewrite trace replay failed: {err}");
                let unchecked_reason = classify_unchecked_reason(&e1, &e2, &reason);
                GameEquivResult::NotEquivalent {
                    lhs_expr: e1,
                    rhs_expr: e2,
                    reason,
                    unchecked_reason,
                }
            }
        },
        other => {
            // Congruence fallback: when both games share identical leading `(sample v d ...)`
            // binders (e.g., ElGamal `(g^a)^b` vs `g^(a*b)` under `a <-$ Z_q; b <-$ Z_q`),
            // strip matching outer `Sample` frames, prove the inner body equivalent, and wrap
            // every step back in the stripped `Sample` context.
            if let Some(trace) = try_prove_under_matching_samples(&e1, &e2) {
                return GameEquivResult::RewriteProved {
                    lhs_expr: e1,
                    rhs_expr: e2,
                    trace,
                };
            }
            let reason = match other {
                EquivOutcome::NotEquivalent { reason } => reason,
                EquivOutcome::BudgetExhausted { reason, .. } => {
                    format!("rewrite budget exhausted: {reason}")
                }
                EquivOutcome::SideConditionRejected { code, reason, .. } => {
                    format!("side-condition rejected ({code}): {reason}")
                }
                EquivOutcome::Proved(_) => unreachable!(),
            };
            let unchecked_reason = classify_unchecked_reason(&e1, &e2, &reason);
            GameEquivResult::NotEquivalent {
                lhs_expr: e1,
                rhs_expr: e2,
                reason,
                unchecked_reason,
            }
        }
    }
}

fn expr_has_invalid_empty_dist(expr: &DeepCryptoExpr) -> bool {
    match expr {
        DeepCryptoExpr::Sample(_, dist, body) => {
            dist.starts_with("$dist$empty$") || expr_has_invalid_empty_dist(body)
        }
        DeepCryptoExpr::UnOp(_, e) => expr_has_invalid_empty_dist(e),
        DeepCryptoExpr::BinOp(_, l, r) => {
            expr_has_invalid_empty_dist(l) || expr_has_invalid_empty_dist(r)
        }
        DeepCryptoExpr::LetBind(_, r, b) => {
            expr_has_invalid_empty_dist(r) || expr_has_invalid_empty_dist(b)
        }
        DeepCryptoExpr::App(_, args) => args.iter().any(expr_has_invalid_empty_dist),
        _ => false,
    }
}

fn try_prove_under_matching_samples(
    e1: &DeepCryptoExpr,
    e2: &DeepCryptoExpr,
) -> Option<RewriteProofTrace> {
    let mut frames: Vec<(&str, &str)> = Vec::new();
    let mut cur1 = e1;
    let mut cur2 = e2;
    while let (
        DeepCryptoExpr::Sample(v1, d1, b1),
        DeepCryptoExpr::Sample(v2, d2, b2),
    ) = (cur1, cur2)
    {
        if v1 == v2 && d1 == d2 {
            frames.push((v1.as_str(), d1.as_str()));
            cur1 = b1;
            cur2 = b2;
        } else {
            break;
        }
    }
    if frames.is_empty() {
        return None;
    }
    let s1 = cur1.to_sexp();
    let s2 = cur2.to_sexp();
    let EquivOutcome::Proved(inner_trace) =
        proofoven_rewrite::prove_equiv(&s1, &s2, EggBudget::default())
    else {
        return None;
    };
    if proofoven_rewrite::replay_trace(&inner_trace).is_err() {
        return None;
    }

    let wrap = |sexp: &str| -> String {
        let mut out = sexp.to_string();
        for &(v, d) in frames.iter().rev() {
            let dist_tok = match d {
                "BitVec" | "Bits" | "U" => "U",
                "ZMod" | "Z_q" | "Zq" => "Zq",
                other => other,
            };
            out = format!("(sample {} {dist_tok} {out})", sanitize_sexp_atom(v));
        }
        out
    };

    let wrapped_steps: Vec<RewriteStep> = inner_trace
        .steps
        .into_iter()
        .map(|st| RewriteStep {
            rule_id: st.rule_id,
            direction: st.direction,
            before: wrap(&st.before),
            after: wrap(&st.after),
        })
        .collect();

    Some(RewriteProofTrace {
        lhs: e1.to_sexp(),
        rhs: e2.to_sexp(),
        steps: wrapped_steps,
        used_rules: inner_trace.used_rules,
        replayed_valid: true,
        reversed: inner_trace.reversed,
    })
}

/// Extract all top-level and proof-local `game` bodies by name from a slice of `TopDecl`s.
pub fn collect_game_bodies<'a>(decls: &[&'a Spanned<TopDecl>]) -> BTreeMap<String, &'a [Spanned<Stmt>]> {
    let mut map = BTreeMap::new();
    for d in decls {
        if let TopDecl::Game { name, body, .. } = &d.node {
            map.insert(name.clone(), body.as_slice());
        }
    }
    map
}

// ============================================================================
// 5a. PRF-13 — Resolved Games & `game H2 = H1 with:` Patch Application
// ============================================================================

/// A game declaration whose transitive `base` inheritance and `with:` patches
/// have already been applied to produce concrete AST statements and parameters.
#[derive(Debug, Clone, Default)]
pub struct ResolvedGame {
    pub params: Vec<String>,
    pub body: Vec<Spanned<Stmt>>,
    /// Declared game parameter type tags (e.g. `m: Bits(256)` -> `m$t$b$256`, `DEEP-KRN-12`).
    pub param_types: BTreeMap<String, String>,
    /// Declared game parameters positively typed as group elements (`G.Elem`, `GroupElem`, `PrimeOrderGroup`).
    pub group_params: BTreeSet<String>,
    /// Declared game parameters NOT positively typed as group elements (e.g. `g: Int`, `b: Box`, untyped `g`),
    /// seeded into `non_group_vars` during lowering (`RT-GW1-6`).
    pub non_group_params: BTreeSet<String>,
    /// Validation errors detected while resolving `with:` inheritance/patches (`R3-PRV-09`).
    pub patch_errors: Vec<String>,
}

fn is_group_elem_type_expr(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => {
            let last = path.last().map(|s| s.to_ascii_lowercase()).unwrap_or_default();
            let qualified_elem = path.len() >= 2
                && matches!(
                    last.as_str(),
                    "elem" | "element" | "point" | "groupelem" | "g1" | "g2" | "gt"
                );
            qualified_elem
                || matches!(
                    last.as_str(),
                    "groupelem"
                        | "groupelement"
                        | "primeordergroup"
                        | "group"
                        | "curvepoint"
                        | "g1"
                        | "g2"
                        | "gt"
                )
        }
        _ => false,
    }
}

/// Extract parameter names positively typed as group elements (e.g. `pk: G.Elem`, `h: GroupElem`).
pub fn extract_param_group_vars(params: &[Param]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in params {
        if p.ty.as_ref().is_some_and(is_group_elem_type_expr) {
            out.insert(p.name.clone());
        }
    }
    out
}

/// Extract EVERY parameter name whose type is NOT explicitly a group element type (`RT-GW1-6`):
/// includes `Int`, `Nat`, `Bool`, `Bytes`, `Bits(...)`, `Z(...)`, `Z_q`, `String`, struct types,
/// and untyped parameters so none of them can fall through to hardcoded generator names (`g`, `h`, ...).
pub fn extract_param_non_group_vars(params: &[Param]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in params {
        if !p.ty.as_ref().is_some_and(is_group_elem_type_expr) {
            out.insert(p.name.clone());
        }
    }
    out
}

/// Extract typed variable names (`m$t$b$256`, `x$t$z$17`, `y$t$s$5`) from declared game params.
pub fn extract_param_types(params: &[Param]) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for p in params {
        let Some(ty) = &p.ty else { continue };
        let dist_tok = match ty {
            TypeExpr::Bits(Some(w_expr)) => match &w_expr.node {
                Expr::Int(n) if *n > 0 => Some(format!("$bits${n}")),
                Expr::Ident(sym) => Some(format!("$bits$sym${sym}")),
                _ => None,
            },
            TypeExpr::Named { path, args } => {
                let last = path.last().map(|s| s.to_ascii_lowercase()).unwrap_or_default();
                let arg_tok = args.first().and_then(|a| match a {
                    TypeArg::Expr(e) => match &e.node {
                        Expr::Int(n) if *n > 0 => Some(n.to_string()),
                        Expr::Ident(sym) => Some(format!("sym${sym}")),
                        _ => None,
                    },
                    TypeArg::Type(TypeExpr::Named { path: tp, .. }) => {
                        tp.last().map(|s| format!("sym${s}"))
                    }
                    _ => None,
                });
                match (last.as_str(), arg_tok) {
                    ("bits" | "bitvec", Some(a)) => Some(format!("$bits${a}")),
                    ("z" | "zmod" | "zq" | "z_q", Some(a)) => Some(format!("$zq${a}")),
                    ("z_q" | "scalar", None) => Some("$zq$q".to_string()),
                    ("zqstar" | "zq_star", Some(a)) => Some(format!("$zqstar${a}")),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(tok) = dist_tok {
            if let Some(dom) = proofoven_rewrite::parse_dist_token(&tok) {
                out.insert(
                    p.name.clone(),
                    proofoven_rewrite::tag_var_name(&p.name, dom),
                );
            }
        }
    }
    out
}

/// Structural AST expression equality ignoring source spans.
pub fn expr_eq_ignore_span(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::BigInt(x), Expr::BigInt(y)) => x == y,
        (Expr::Float(x), Expr::Float(y)) => x.to_bits() == y.to_bits(),
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Str(x), Expr::Str(y)) => x == y,
        (Expr::Bits { raw: x, .. }, Expr::Bits { raw: y, .. }) => x == y,
        (Expr::HexBytes(x), Expr::HexBytes(y)) => x == y,
        (Expr::Ident(x), Expr::Ident(y)) => x == y,
        (
            Expr::Unary { op: o1, expr: e1 },
            Expr::Unary { op: o2, expr: e2 },
        ) => o1 == o2 && expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            o1 == o2
                && expr_eq_ignore_span(&l1.node, &l2.node)
                && expr_eq_ignore_span(&r1.node, &r2.node)
        }
        (
            Expr::Call {
                callee: c1,
                args: a1,
                ..
            },
            Expr::Call {
                callee: c2,
                args: a2,
                ..
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| x.name == y.name && expr_eq_ignore_span(&x.value.node, &y.value.node))
        }
        (
            Expr::Field {
                base: b1,
                field: f1,
            },
            Expr::Field {
                base: b2,
                field: f2,
            },
        ) => f1 == f2 && expr_eq_ignore_span(&b1.node, &b2.node),
        (
            Expr::Index {
                base: b1,
                index: i1,
            },
            Expr::Index {
                base: b2,
                index: i2,
            },
        ) => expr_eq_ignore_span(&b1.node, &b2.node) && expr_eq_ignore_span(&i1.node, &i2.node),
        (Expr::Tuple(x), Expr::Tuple(y))
        | (Expr::List(x), Expr::List(y))
        | (Expr::Set(x), Expr::Set(y)) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y.iter())
                    .all(|(ex, ey)| expr_eq_ignore_span(&ex.node, &ey.node))
        }
        (
            Expr::Range {
                start: s1,
                end: e1,
                inclusive: i1,
            },
            Expr::Range {
                start: s2,
                end: e2,
                inclusive: i2,
            },
        ) => {
            i1 == i2
                && expr_eq_ignore_span(&s1.node, &s2.node)
                && expr_eq_ignore_span(&e1.node, &e2.node)
        }
        (
            Expr::IfExpr {
                cond: c1,
                then_expr: t1,
                else_expr: e1,
            },
            Expr::IfExpr {
                cond: c2,
                then_expr: t2,
                else_expr: e2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && expr_eq_ignore_span(&t1.node, &t2.node)
                && expr_eq_ignore_span(&e1.node, &e2.node)
        }
        (Expr::InlineSample(x), Expr::InlineSample(y))
        | (Expr::Card(x), Expr::Card(y))
        | (Expr::Prob(x), Expr::Prob(y)) => expr_eq_ignore_span(&x.node, &y.node),
        (
            Expr::Realizes {
                proto: p1,
                func: f1,
            },
            Expr::Realizes {
                proto: p2,
                func: f2,
            },
        ) => expr_eq_ignore_span(&p1.node, &p2.node) && expr_eq_ignore_span(&f1.node, &f2.node),
        _ => false,
    }
}

/// Structurally replace every subexpression matching `target` (ignoring spans) with `replacement`.
pub fn replace_expr_in_expr(
    expr: &Spanned<Expr>,
    target: &Expr,
    replacement: &Spanned<Expr>,
) -> Spanned<Expr> {
    if expr_eq_ignore_span(&expr.node, target) {
        return Spanned::new(replacement.node.clone(), expr.span);
    }
    let node = match &expr.node {
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(replace_expr_in_expr(inner, target, replacement)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(replace_expr_in_expr(lhs, target, replacement)),
            rhs: Box::new(replace_expr_in_expr(rhs, target, replacement)),
        },
        Expr::Call {
            callee,
            using,
            args,
        } => Expr::Call {
            callee: Box::new(replace_expr_in_expr(callee, target, replacement)),
            using: using
                .iter()
                .map(|(k, v)| (k.clone(), replace_expr_in_expr(v, target, replacement)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: replace_expr_in_expr(&a.value, target, replacement),
                })
                .collect(),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(replace_expr_in_expr(base, target, replacement)),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(replace_expr_in_expr(base, target, replacement)),
            index: Box::new(replace_expr_in_expr(index, target, replacement)),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(replace_expr_in_expr(base, target, replacement)),
            start: start
                .as_ref()
                .map(|s| Box::new(replace_expr_in_expr(s, target, replacement))),
            end: end
                .as_ref()
                .map(|e| Box::new(replace_expr_in_expr(e, target, replacement))),
        },
        Expr::Range {
            start,
            end,
            inclusive,
        } => Expr::Range {
            start: Box::new(replace_expr_in_expr(start, target, replacement)),
            end: Box::new(replace_expr_in_expr(end, target, replacement)),
            inclusive: *inclusive,
        },
        Expr::Tuple(xs) => Expr::Tuple(
            xs.iter()
                .map(|x| replace_expr_in_expr(x, target, replacement))
                .collect(),
        ),
        Expr::List(xs) => Expr::List(
            xs.iter()
                .map(|x| replace_expr_in_expr(x, target, replacement))
                .collect(),
        ),
        Expr::Set(xs) => Expr::Set(
            xs.iter()
                .map(|x| replace_expr_in_expr(x, target, replacement))
                .collect(),
        ),
        Expr::Map(entries) => Expr::Map(
            entries
                .iter()
                .map(|(k, v)| {
                    (
                        replace_expr_in_expr(k, target, replacement),
                        replace_expr_in_expr(v, target, replacement),
                    )
                })
                .collect(),
        ),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(replace_expr_in_expr(cond, target, replacement)),
            then_expr: Box::new(replace_expr_in_expr(then_expr, target, replacement)),
            else_expr: Box::new(replace_expr_in_expr(else_expr, target, replacement)),
        },
        Expr::InlineSample(inner) => {
            Expr::InlineSample(Box::new(replace_expr_in_expr(inner, target, replacement)))
        }
        Expr::Card(inner) => Expr::Card(Box::new(replace_expr_in_expr(inner, target, replacement))),
        Expr::Prob(inner) => Expr::Prob(Box::new(replace_expr_in_expr(inner, target, replacement))),
        Expr::Lambda { params, body } => {
            let new_body = match body {
                LambdaBody::Expr(e) => {
                    LambdaBody::Expr(Box::new(replace_expr_in_expr(e, target, replacement)))
                }
                LambdaBody::Block(bs) => {
                    LambdaBody::Block(replace_expr_in_stmts(bs, target, replacement))
                }
            };
            Expr::Lambda {
                params: params.clone(),
                body: new_body,
            }
        }
        other => other.clone(),
    };
    Spanned::new(node, expr.span)
}

/// Structurally replace expressions matching `target` throughout a statement slice.
pub fn replace_expr_in_stmts(
    stmts: &[Spanned<Stmt>],
    target: &Expr,
    replacement: &Spanned<Expr>,
) -> Vec<Spanned<Stmt>> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let new_node = match &s.node {
            Stmt::Assign { pattern, ty, value } => Stmt::Assign {
                pattern: pattern.clone(),
                ty: ty.clone(),
                value: replace_expr_in_expr(value, target, replacement),
            },
            Stmt::Sample { pattern, dist } => Stmt::Sample {
                pattern: pattern.clone(),
                dist: replace_expr_in_expr(dist, target, replacement),
            },
            Stmt::Recv {
                pattern,
                source,
                from_recv,
            } => Stmt::Recv {
                pattern: pattern.clone(),
                source: replace_expr_in_expr(source, target, replacement),
                from_recv: *from_recv,
            },
            Stmt::Return(e) => {
                Stmt::Return(e.as_ref().map(|ex| replace_expr_in_expr(ex, target, replacement)))
            }
            Stmt::Output(e) => Stmt::Output(replace_expr_in_expr(e, target, replacement)),
            Stmt::Yield(e) => Stmt::Yield(replace_expr_in_expr(e, target, replacement)),
            Stmt::Expr(e) => Stmt::Expr(replace_expr_in_expr(e, target, replacement)),
            Stmt::Verify { cond, abort_msg } => Stmt::Verify {
                cond: replace_expr_in_expr(cond, target, replacement),
                abort_msg: abort_msg.clone(),
            },
            Stmt::Assert { cond, msg } => Stmt::Assert {
                cond: replace_expr_in_expr(cond, target, replacement),
                msg: msg.clone(),
            },
            Stmt::Send { msg, to } => Stmt::Send {
                msg: replace_expr_in_expr(msg, target, replacement),
                to: to.clone(),
            },
            Stmt::Deliver { party, msg } => Stmt::Deliver {
                party: party.clone(),
                msg: replace_expr_in_expr(msg, target, replacement),
            },
            Stmt::Leak(args) => Stmt::Leak(
                args.iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: replace_expr_in_expr(&a.value, target, replacement),
                    })
                    .collect(),
            ),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => Stmt::If {
                cond: replace_expr_in_expr(cond, target, replacement),
                then_branch: replace_expr_in_stmts(then_branch, target, replacement),
                else_branch: else_branch
                    .as_ref()
                    .map(|eb| replace_expr_in_stmts(eb, target, replacement)),
            },
            Stmt::For { var, iter, body } => Stmt::For {
                var: var.clone(),
                iter: replace_expr_in_expr(iter, target, replacement),
                body: replace_expr_in_stmts(body, target, replacement),
            },
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => Stmt::While {
                cond: replace_expr_in_expr(cond, target, replacement),
                expected_iters: expected_iters
                    .as_ref()
                    .map(|ei| replace_expr_in_expr(ei, target, replacement)),
                body: replace_expr_in_stmts(body, target, replacement),
            },
            Stmt::Loop { body } => Stmt::Loop {
                body: replace_expr_in_stmts(body, target, replacement),
            },
            Stmt::Match { scrutinee, arms } => Stmt::Match {
                scrutinee: replace_expr_in_expr(scrutinee, target, replacement),
                arms: arms
                    .iter()
                    .map(|(pat, ab)| (pat.clone(), replace_expr_in_stmts(ab, target, replacement)))
                    .collect(),
            },
            other => other.clone(),
        };
        out.push(Spanned::new(new_node, s.span));
    }
    out
}

fn stmt_binding_ident(stmt: &Stmt) -> Option<&str> {
    match stmt {
        Stmt::Assign {
            pattern: Pattern::Ident(v),
            ..
        }
        | Stmt::Sample {
            pattern: Pattern::Ident(v),
            ..
        }
        | Stmt::Recv {
            pattern: Pattern::Ident(v),
            ..
        } => Some(v.as_str()),
        _ => None,
    }
}

fn insert_stmt_preserving_return(stmts: &mut Vec<Spanned<Stmt>>, new_stmt: Spanned<Stmt>) {
    if matches!(new_stmt.node, Stmt::Return(_)) {
        if matches!(stmts.last().map(|s| &s.node), Some(Stmt::Return(_))) {
            *stmts.last_mut().unwrap() = new_stmt;
        } else {
            stmts.push(new_stmt);
        }
        return;
    }
    // R3-PRV-09: If the patch rebinds an existing variable (`k = 0:128` patching `k <-$ Bits(128)`),
    // replace that statement IN PLACE at its original position rather than appending dead code!
    if let Some(target_var) = stmt_binding_ident(&new_stmt.node) {
        if let Some(pos) = stmts
            .iter()
            .position(|s| stmt_binding_ident(&s.node) == Some(target_var))
        {
            stmts[pos] = new_stmt;
            return;
        }
    }
    if matches!(stmts.last().map(|s| &s.node), Some(Stmt::Return(_))) {
        let idx = stmts.len() - 1;
        stmts.insert(idx, new_stmt);
    } else {
        stmts.push(new_stmt);
    }
}

fn stmts_eq_ignore_span(a: &[Spanned<Stmt>], b: &[Spanned<Stmt>]) -> bool {
    lower_syntax_stmts(a) == lower_syntax_stmts(b)
}

/// Apply `GamePatch` entries and any extra body statements on top of `base_stmts` (Spec 14 PRF-13),
/// collecting validation errors for unmatched `replace` targets (`R3-PRV-09`).
pub fn apply_game_patches_checked(
    base_stmts: &[Spanned<Stmt>],
    patches: &[Spanned<GamePatch>],
    extra_body: &[Spanned<Stmt>],
) -> (Vec<Spanned<Stmt>>, Vec<String>) {
    let mut stmts = base_stmts.to_vec();
    let mut errors = Vec::new();
    for patch in patches {
        match &patch.node {
            GamePatch::Replace {
                target,
                replacement,
            } => {
                let next = replace_expr_in_stmts(&stmts, &target.node, replacement);
                if stmts_eq_ignore_span(&stmts, &next)
                    && !expr_eq_ignore_span(&target.node, &replacement.node)
                {
                    errors.push(format!(
                        "game patch `replace` target did not match any expression in base game"
                    ));
                }
                stmts = next;
            }
            GamePatch::Stmt(s) => {
                insert_stmt_preserving_return(&mut stmts, Spanned::new(s.clone(), patch.span));
            }
            GamePatch::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => {
                let marker = Spanned::new(
                    Stmt::Expr(Spanned::new(
                        Expr::Call {
                            callee: Box::new(Spanned::new(
                                Expr::Ident(format!("__on_{trigger}")),
                                patch.span,
                            )),
                            using: Vec::new(),
                            args: args
                                .iter()
                                .map(|a| CallArg {
                                    name: None,
                                    value: a.clone(),
                                })
                                .collect(),
                        },
                        patch.span,
                    )),
                    patch.span,
                );
                insert_stmt_preserving_return(&mut stmts, marker);
                if let Some(g) = guard {
                    insert_stmt_preserving_return(
                        &mut stmts,
                        Spanned::new(
                            Stmt::If {
                                cond: g.clone(),
                                then_branch: body.clone(),
                                else_branch: None,
                            },
                            patch.span,
                        ),
                    );
                } else {
                    for bs in body {
                        insert_stmt_preserving_return(&mut stmts, bs.clone());
                    }
                }
            }
        }
    }
    for s in extra_body {
        stmts.push(s.clone());
    }
    (stmts, errors)
}

/// Apply `GamePatch` entries and any extra body statements on top of `base_stmts` (Spec 14 PRF-13).
pub fn apply_game_patches(
    base_stmts: &[Spanned<Stmt>],
    patches: &[Spanned<GamePatch>],
    extra_body: &[Spanned<Stmt>],
) -> Vec<Spanned<Stmt>> {
    apply_game_patches_checked(base_stmts, patches, extra_body).0
}

fn extract_base_game_name(base: &Expr) -> Option<String> {
    match base {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Call { callee, .. } => match &callee.node {
            Expr::Ident(s) => Some(s.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Resolve all `TopDecl::Game` declarations transitively, applying `base` inheritance and
/// `with:` patches (`Replace`, `Stmt`, `OnHandler`) cleanly before lowering (Spec 14 PRF-13).
/// Rejects unknown base games, cyclic inheritance, and unmatched `replace` targets (`R3-PRV-09`).
pub fn collect_resolved_games(decls: &[&Spanned<TopDecl>]) -> BTreeMap<String, ResolvedGame> {
    struct RawGame<'a> {
        params: Vec<String>,
        param_types: BTreeMap<String, String>,
        group_params: BTreeSet<String>,
        non_group_params: BTreeSet<String>,
        base: Option<&'a Spanned<Expr>>,
        patches: &'a [Spanned<GamePatch>],
        body: &'a [Spanned<Stmt>],
    }

    let mut raw: BTreeMap<String, RawGame<'_>> = BTreeMap::new();
    for d in decls {
        if let TopDecl::Game {
            name,
            params,
            base,
            patches,
            body,
            ..
        } = &d.node
        {
            raw.insert(
                name.clone(),
                RawGame {
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    param_types: extract_param_types(params),
                    group_params: extract_param_group_vars(params),
                    non_group_params: extract_param_non_group_vars(params),
                    base: base.as_ref(),
                    patches: patches.as_slice(),
                    body: body.as_slice(),
                },
            );
        }
    }

    fn resolve_rec(
        name: &str,
        raw: &BTreeMap<String, RawGame<'_>>,
        cache: &mut BTreeMap<String, ResolvedGame>,
        visiting: &mut BTreeSet<String>,
    ) -> ResolvedGame {
        if let Some(existing) = cache.get(name) {
            return existing.clone();
        }
        let Some(rg) = raw.get(name) else {
            return ResolvedGame::default();
        };
        if !visiting.insert(name.to_string()) {
            return ResolvedGame {
                params: rg.params.clone(),
                body: rg.body.to_vec(),
                param_types: rg.param_types.clone(),
                group_params: rg.group_params.clone(),
                non_group_params: rg.non_group_params.clone(),
                patch_errors: vec![format!("cyclic game inheritance involving '{name}'")],
            };
        }
        let mut errors = Vec::new();
        let (base_params, base_types, base_groups, base_non_groups, base_stmts) =
            if let Some(base_expr) = rg.base {
                if let Some(bn) = extract_base_game_name(&base_expr.node) {
                    if raw.contains_key(&bn) {
                        let res = resolve_rec(&bn, raw, cache, visiting);
                        errors.extend(res.patch_errors);
                        (
                            res.params,
                            res.param_types,
                            res.group_params,
                            res.non_group_params,
                            res.body,
                        )
                    } else {
                        errors.push(format!(
                            "game '{name}' inherits from unknown base game '{bn}'"
                        ));
                        (
                            Vec::new(),
                            BTreeMap::new(),
                            BTreeSet::new(),
                            BTreeSet::new(),
                            Vec::new(),
                        )
                    }
                } else {
                    errors.push(format!(
                        "game '{name}' has invalid base game expression"
                    ));
                    (
                        Vec::new(),
                        BTreeMap::new(),
                        BTreeSet::new(),
                        BTreeSet::new(),
                        Vec::new(),
                    )
                }
            } else {
                (
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeSet::new(),
                    BTreeSet::new(),
                    Vec::new(),
                )
            };
        visiting.remove(name);

        let params = if rg.params.is_empty() {
            base_params
        } else {
            rg.params.clone()
        };
        let mut param_types = base_types;
        for (k, v) in &rg.param_types {
            param_types.insert(k.clone(), v.clone());
        }
        let mut group_params = base_groups;
        let mut non_group_params = base_non_groups;
        for g in &rg.group_params {
            group_params.insert(g.clone());
            non_group_params.remove(g);
        }
        for ng in &rg.non_group_params {
            non_group_params.insert(ng.clone());
            group_params.remove(ng);
        }
        let (body, patch_errs) = apply_game_patches_checked(&base_stmts, rg.patches, rg.body);
        errors.extend(patch_errs);
        let resolved = ResolvedGame {
            params,
            body,
            param_types,
            group_params,
            non_group_params,
            patch_errors: errors,
        };
        cache.insert(name.to_string(), resolved.clone());
        resolved
    }

    let mut cache = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    let names: Vec<String> = raw.keys().cloned().collect();
    for name in names {
        resolve_rec(&name, &raw, &mut cache, &mut visiting);
    }
    cache
}

/// Resolve a proof-local `ProofItem::Game` (`game H2 = H1 with: ...`) against already-resolved games.
pub fn resolve_local_game(
    base: Option<&Spanned<Expr>>,
    patches: &[Spanned<GamePatch>],
    body: &[Spanned<Stmt>],
    known_games: &BTreeMap<String, ResolvedGame>,
) -> ResolvedGame {
    let mut errors = Vec::new();
    let (params, param_types, group_params, non_group_params, base_stmts) = if let Some(b) = base {
        if let Some(bn) = extract_base_game_name(&b.node) {
            if let Some(g) = known_games.get(&bn) {
                errors.extend(g.patch_errors.clone());
                (
                    g.params.clone(),
                    g.param_types.clone(),
                    g.group_params.clone(),
                    g.non_group_params.clone(),
                    g.body.clone(),
                )
            } else {
                errors.push(format!("local game inherits from unknown base game '{bn}'"));
                (
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeSet::new(),
                    BTreeSet::new(),
                    Vec::new(),
                )
            }
        } else {
            errors.push("local game has invalid base game expression".to_string());
            (
                Vec::new(),
                BTreeMap::new(),
                BTreeSet::new(),
                BTreeSet::new(),
                Vec::new(),
            )
        }
    } else {
        (
            Vec::new(),
            BTreeMap::new(),
            BTreeSet::new(),
            BTreeSet::new(),
            Vec::new(),
        )
    };
    let (resolved_body, patch_errs) = apply_game_patches_checked(&base_stmts, patches, body);
    errors.extend(patch_errs);
    ResolvedGame {
        params,
        body: resolved_body,
        param_types,
        group_params,
        non_group_params,
        patch_errors: errors,
    }
}

// ============================================================================
// 5b. Verifiable `reduction` Blocks & Two-Endpoint Game Equivalence
// ============================================================================

fn sp_expr(node: Expr) -> Spanned<Expr> {
    Spanned::new(node, Span::default())
}

fn sp_stmt(node: Stmt) -> Spanned<Stmt> {
    Spanned::new(node, Span::default())
}

fn ident_expr(s: &str) -> Spanned<Expr> {
    sp_expr(Expr::Ident(s.to_string()))
}

fn bin_expr(op: BinOp, lhs: Spanned<Expr>, rhs: Spanned<Expr>) -> Spanned<Expr> {
    sp_expr(Expr::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    })
}

fn call_expr(callee: &str, args: Vec<Spanned<Expr>>) -> Spanned<Expr> {
    sp_expr(Expr::Call {
        callee: Box::new(ident_expr(callee)),
        using: Vec::new(),
        args: args
            .into_iter()
            .map(|value| CallArg { name: None, value })
            .collect(),
    })
}

/// Built-in canonical `(Real, Ideal)` game pairs for standard cryptographic assumptions
/// (`DDH`, `PRF`, `DLOG`). User-defined `assumption <Name>: game Real: ... game Ideal: ...`
/// declarations override these built-ins.
pub fn builtin_assumption_games(
    assump_base: &str,
) -> Option<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)> {
    builtin_assumption_game_variants(assump_base)
        .into_iter()
        .next()
}

fn builtin_assumption_game_variants(
    assump_base: &str,
) -> Vec<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)> {
    let base = assump_base
        .split('(')
        .next()
        .unwrap_or(assump_base)
        .trim()
        .to_ascii_uppercase();
    match base.as_str() {
        "DDH" => {
            // Variant 1: Multiplicative group notation: (g^a, g^b, g^(a * b)) vs (g^a, g^b, g^c)
            let real_mul = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("a".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("b".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(sp_expr(Expr::Tuple(vec![
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("a")),
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("b")),
                    bin_expr(
                        BinOp::Pow,
                        ident_expr("g"),
                        bin_expr(BinOp::Mul, ident_expr("a"), ident_expr("b")),
                    ),
                ]))))),
            ];
            let ideal_mul = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("a".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("b".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("c".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(sp_expr(Expr::Tuple(vec![
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("a")),
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("b")),
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("c")),
                ]))))),
            ];
            // Variant 2: Additive group notation: (a * G, b * G, (a * b) * G) vs (a * G, b * G, c * G)
            let real_add = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("a".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("b".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(sp_expr(Expr::Tuple(vec![
                    bin_expr(BinOp::Mul, ident_expr("a"), ident_expr("G")),
                    bin_expr(BinOp::Mul, ident_expr("b"), ident_expr("G")),
                    bin_expr(
                        BinOp::Mul,
                        bin_expr(BinOp::Mul, ident_expr("a"), ident_expr("b")),
                        ident_expr("G"),
                    ),
                ]))))),
            ];
            let ideal_add = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("a".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("b".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("c".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(sp_expr(Expr::Tuple(vec![
                    bin_expr(BinOp::Mul, ident_expr("a"), ident_expr("G")),
                    bin_expr(BinOp::Mul, ident_expr("b"), ident_expr("G")),
                    bin_expr(BinOp::Mul, ident_expr("c"), ident_expr("G")),
                ]))))),
            ];
            vec![(real_mul, ideal_mul), (real_add, ideal_add)]
        }
        "PRF" => {
            let bits_lambda = call_expr("Bits", vec![ident_expr("lambda")]);
            let real = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("k".to_string()),
                    dist: bits_lambda.clone(),
                }),
                sp_stmt(Stmt::Assign {
                    pattern: Pattern::Ident("y".to_string()),
                    ty: None,
                    value: call_expr("F", vec![ident_expr("k"), ident_expr("x")]),
                }),
                sp_stmt(Stmt::Return(Some(ident_expr("y")))),
            ];
            let ideal = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("y".to_string()),
                    dist: bits_lambda,
                }),
                sp_stmt(Stmt::Return(Some(ident_expr("y")))),
            ];
            vec![(real, ideal)]
        }
        "DLOG" => {
            let real_mul = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("x".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(bin_expr(
                    BinOp::Pow,
                    ident_expr("g"),
                    ident_expr("x"),
                )))),
            ];
            let ideal_mul = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("y".to_string()),
                    dist: ident_expr("G"),
                }),
                sp_stmt(Stmt::Return(Some(ident_expr("y")))),
            ];
            let real_add = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("x".to_string()),
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(bin_expr(
                    BinOp::Mul,
                    ident_expr("x"),
                    ident_expr("G"),
                )))),
            ];
            vec![(real_mul, ideal_mul.clone()), (real_add, ideal_mul)]
        }
        _ => Vec::new(),
    }
}

/// Extract user-defined `(Real, Ideal)` game bodies from `TopDecl::Assumption { games, .. }`.
pub fn extract_assumption_games(
    games: &[Spanned<TopDecl>],
) -> Option<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)> {
    let mut real_body: Option<Vec<Spanned<Stmt>>> = None;
    let mut ideal_body: Option<Vec<Spanned<Stmt>>> = None;
    let mut ordered: Vec<Vec<Spanned<Stmt>>> = Vec::new();
    for g in games {
        if let TopDecl::Game { name, body, .. } = &g.node {
            let low = name.to_ascii_lowercase();
            if low == "real" || low.starts_with("real_") || low == "left" || low == "g0" {
                real_body = Some(body.clone());
            } else if low == "ideal" || low.starts_with("ideal_") || low == "right" || low == "g1" {
                ideal_body = Some(body.clone());
            }
            ordered.push(body.clone());
        }
    }
    match (real_body, ideal_body) {
        (Some(r), Some(i)) => Some((r, i)),
        _ if ordered.len() >= 2 => Some((ordered[0].clone(), ordered[1].clone())),
        _ => None,
    }
}

/// Collect all variable identifiers appearing in a statement slice (bound or free)
/// to guarantee collision-free fresh `__ch_` names during assumption inlining.
fn collect_syntax_stmts_all_idents(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_syntax_pattern_idents(pattern, out);
                collect_syntax_expr_idents(&value.node, out);
            }
            Stmt::Sample { pattern, dist } => {
                collect_syntax_pattern_idents(pattern, out);
                collect_syntax_expr_idents(&dist.node, out);
            }
            Stmt::Recv { pattern, source, .. } => {
                collect_syntax_pattern_idents(pattern, out);
                collect_syntax_expr_idents(&source.node, out);
            }
            Stmt::Return(Some(e))
            | Stmt::Output(e)
            | Stmt::Yield(e)
            | Stmt::Expr(e)
            | Stmt::Verify { cond: e, .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Send { msg: e, .. }
            | Stmt::Deliver { msg: e, .. } => collect_syntax_expr_idents(&e.node, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_syntax_expr_idents(&cond.node, out);
                collect_syntax_stmts_all_idents(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_syntax_stmts_all_idents(eb, out);
                }
            }
            Stmt::For { var, iter, body } => {
                collect_syntax_pattern_idents(var, out);
                collect_syntax_expr_idents(&iter.node, out);
                collect_syntax_stmts_all_idents(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_syntax_expr_idents(&cond.node, out);
                collect_syntax_stmts_all_idents(body, out);
            }
            Stmt::Loop { body } => collect_syntax_stmts_all_idents(body, out),
            Stmt::Match { scrutinee, arms } => {
                collect_syntax_expr_idents(&scrutinee.node, out);
                for (pat, ab) in arms {
                    collect_syntax_pattern_idents(pat, out);
                    collect_syntax_stmts_all_idents(ab, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_syntax_pattern_idents(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s) => {
            out.insert(s.clone());
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_syntax_pattern_idents(p, out);
            }
        }
        Pattern::Index { base, index } => {
            out.insert(base.clone());
            collect_syntax_expr_idents(&index.node, out);
        }
        Pattern::Field { base, .. } => {
            out.insert(base.clone());
        }
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

fn collect_syntax_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            collect_syntax_expr_idents(&expr.node, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_syntax_expr_idents(&lhs.node, out);
            collect_syntax_expr_idents(&rhs.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_syntax_expr_idents(&callee.node, out);
            for a in args {
                collect_syntax_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_syntax_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_syntax_expr_idents(&base.node, out);
            collect_syntax_expr_idents(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_syntax_expr_idents(&x.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_syntax_expr_idents(&cond.node, out);
            collect_syntax_expr_idents(&then_expr.node, out);
            collect_syntax_expr_idents(&else_expr.node, out);
        }
        Expr::Lambda { params, body } => {
            for p in params {
                out.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => collect_syntax_expr_idents(&e.node, out),
                LambdaBody::Block(bs) => collect_syntax_stmts_all_idents(bs, out),
            }
        }
        _ => {}
    }
}

fn rename_syntax_pattern(
    pat: &Pattern,
    env: &mut BTreeMap<String, String>,
    forbidden: &mut BTreeSet<String>,
) -> Pattern {
    match pat {
        Pattern::Ident(s) => {
            let fresh = fresh_ch_name(s, forbidden);
            env.insert(s.clone(), fresh.clone());
            Pattern::Ident(fresh)
        }
        Pattern::Tuple(ps) => Pattern::Tuple(
            ps.iter()
                .map(|p| rename_syntax_pattern(p, env, forbidden))
                .collect(),
        ),
        Pattern::Constructor { name, args } => Pattern::Constructor {
            name: name.clone(),
            args: args
                .iter()
                .map(|p| rename_syntax_pattern(p, env, forbidden))
                .collect(),
        },
        other => other.clone(),
    }
}

fn fresh_ch_name(orig: &str, forbidden: &mut BTreeSet<String>) -> String {
    let base = format!("__ch_{orig}");
    if !forbidden.contains(&base) {
        forbidden.insert(base.clone());
        return base;
    }
    let mut idx = 1usize;
    loop {
        let cand = format!("__ch_{orig}_{idx}");
        if !forbidden.contains(&cand) {
            forbidden.insert(cand.clone());
            return cand;
        }
        idx += 1;
    }
}

fn subst_syntax_expr(expr: &Spanned<Expr>, subst: &BTreeMap<String, Spanned<Expr>>) -> Spanned<Expr> {
    if subst.is_empty() {
        return expr.clone();
    }
    let node = match &expr.node {
        Expr::Ident(name) => {
            if let Some(repl) = subst.get(name) {
                return repl.clone();
            }
            Expr::Ident(name.clone())
        }
        Expr::Field { base, field } => {
            // Support tuple projection `ch.0`, `ch.1`, `ch.2` when `ch` is substituted with a tuple.
            if let Expr::Ident(bname) = &base.node {
                if let Some(Spanned {
                    node: Expr::Tuple(elems),
                    ..
                }) = subst.get(bname)
                {
                    if let Ok(idx) = field.parse::<usize>() {
                        if let Some(el) = elems.get(idx) {
                            return el.clone();
                        }
                    }
                }
            }
            Expr::Field {
                base: Box::new(subst_syntax_expr(base, subst)),
                field: field.clone(),
            }
        }
        Expr::Index { base, index } => {
            if let (Expr::Ident(bname), Expr::Int(idx)) = (&base.node, &index.node) {
                if *idx >= 0 {
                    if let Some(Spanned {
                        node: Expr::Tuple(elems),
                        ..
                    }) = subst.get(bname)
                    {
                        if let Some(el) = elems.get(*idx as usize) {
                            return el.clone();
                        }
                    }
                }
            }
            Expr::Index {
                base: Box::new(subst_syntax_expr(base, subst)),
                index: Box::new(subst_syntax_expr(index, subst)),
            }
        }
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(subst_syntax_expr(inner, subst)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(subst_syntax_expr(lhs, subst)),
            rhs: Box::new(subst_syntax_expr(rhs, subst)),
        },
        Expr::Call { callee, using, args } => Expr::Call {
            callee: Box::new(subst_syntax_expr(callee, subst)),
            using: using
                .iter()
                .map(|(k, v)| (k.clone(), subst_syntax_expr(v, subst)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_syntax_expr(&a.value, subst),
                })
                .collect(),
        },
        Expr::Tuple(xs) => Expr::Tuple(xs.iter().map(|x| subst_syntax_expr(x, subst)).collect()),
        Expr::List(xs) => Expr::List(xs.iter().map(|x| subst_syntax_expr(x, subst)).collect()),
        Expr::Set(xs) => Expr::Set(xs.iter().map(|x| subst_syntax_expr(x, subst)).collect()),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(subst_syntax_expr(cond, subst)),
            then_expr: Box::new(subst_syntax_expr(then_expr, subst)),
            else_expr: Box::new(subst_syntax_expr(else_expr, subst)),
        },
        Expr::InlineSample(inner) => Expr::InlineSample(Box::new(subst_syntax_expr(inner, subst))),
        Expr::Lambda { params, body } => {
            let mut inner_subst = subst.clone();
            for p in params {
                inner_subst.remove(&p.name);
            }
            let new_body = match body {
                LambdaBody::Expr(e) => LambdaBody::Expr(Box::new(subst_syntax_expr(e, &inner_subst))),
                LambdaBody::Block(bs) => {
                    let mut s = inner_subst;
                    LambdaBody::Block(subst_syntax_stmts(bs, &mut s))
                }
            };
            Expr::Lambda {
                params: params.clone(),
                body: new_body,
            }
        }
        other => other.clone(),
    };
    Spanned::new(node, expr.span)
}

fn remove_pattern_from_subst(pat: &Pattern, subst: &mut BTreeMap<String, Spanned<Expr>>) {
    let mut idents = BTreeSet::new();
    collect_syntax_pattern_idents(pat, &mut idents);
    for id in idents {
        subst.remove(&id);
    }
}

fn subst_syntax_stmts(
    stmts: &[Spanned<Stmt>],
    subst: &mut BTreeMap<String, Spanned<Expr>>,
) -> Vec<Spanned<Stmt>> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let new_node = match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                let new_val = subst_syntax_expr(value, subst);
                remove_pattern_from_subst(pattern, subst);
                Stmt::Assign {
                    pattern: pattern.clone(),
                    ty: ty.clone(),
                    value: new_val,
                }
            }
            Stmt::Sample { pattern, dist } => {
                let new_dist = subst_syntax_expr(dist, subst);
                remove_pattern_from_subst(pattern, subst);
                Stmt::Sample {
                    pattern: pattern.clone(),
                    dist: new_dist,
                }
            }
            Stmt::Return(e) => Stmt::Return(e.as_ref().map(|ex| subst_syntax_expr(ex, subst))),
            Stmt::Output(e) => Stmt::Output(subst_syntax_expr(e, subst)),
            Stmt::Yield(e) => Stmt::Yield(subst_syntax_expr(e, subst)),
            Stmt::Expr(e) => Stmt::Expr(subst_syntax_expr(e, subst)),
            Stmt::Verify { cond, abort_msg } => Stmt::Verify {
                cond: subst_syntax_expr(cond, subst),
                abort_msg: abort_msg.clone(),
            },
            Stmt::Assert { cond, msg } => Stmt::Assert {
                cond: subst_syntax_expr(cond, subst),
                msg: msg.clone(),
            },
            Stmt::Send { msg, to } => Stmt::Send {
                msg: subst_syntax_expr(msg, subst),
                to: to.clone(),
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let nc = subst_syntax_expr(cond, subst);
                let mut t_sub = subst.clone();
                let tb = subst_syntax_stmts(then_branch, &mut t_sub);
                let eb = else_branch.as_ref().map(|b| {
                    let mut e_sub = subst.clone();
                    subst_syntax_stmts(b, &mut e_sub)
                });
                Stmt::If {
                    cond: nc,
                    then_branch: tb,
                    else_branch: eb,
                }
            }
            Stmt::For { var, iter, body } => {
                let ni = subst_syntax_expr(iter, subst);
                let mut l_sub = subst.clone();
                remove_pattern_from_subst(var, &mut l_sub);
                let nb = subst_syntax_stmts(body, &mut l_sub);
                Stmt::For {
                    var: var.clone(),
                    iter: ni,
                    body: nb,
                }
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let nc = subst_syntax_expr(cond, subst);
                let nei = expected_iters.as_ref().map(|e| subst_syntax_expr(e, subst));
                let mut l_sub = subst.clone();
                let nb = subst_syntax_stmts(body, &mut l_sub);
                Stmt::While {
                    cond: nc,
                    expected_iters: nei,
                    body: nb,
                }
            }
            other => other.clone(),
        };
        out.push(Spanned::new(new_node, s.span));
    }
    out
}

fn alpha_rename_assump_stmts(
    stmts: &[Spanned<Stmt>],
    forbidden: &mut BTreeSet<String>,
) -> Vec<Spanned<Stmt>> {
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let subst_map: BTreeMap<String, Spanned<Expr>> = env
            .iter()
            .map(|(k, v)| (k.clone(), ident_expr(v)))
            .collect();
        let new_node = match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                let nv = subst_syntax_expr(value, &subst_map);
                let np = rename_syntax_pattern(pattern, &mut env, forbidden);
                Stmt::Assign {
                    pattern: np,
                    ty: ty.clone(),
                    value: nv,
                }
            }
            Stmt::Sample { pattern, dist } => {
                let nd = subst_syntax_expr(dist, &subst_map);
                let np = rename_syntax_pattern(pattern, &mut env, forbidden);
                Stmt::Sample {
                    pattern: np,
                    dist: nd,
                }
            }
            Stmt::Return(e) => Stmt::Return(e.as_ref().map(|ex| subst_syntax_expr(ex, &subst_map))),
            Stmt::Output(e) => Stmt::Output(subst_syntax_expr(e, &subst_map)),
            Stmt::Yield(e) => Stmt::Yield(subst_syntax_expr(e, &subst_map)),
            Stmt::Expr(e) => Stmt::Expr(subst_syntax_expr(e, &subst_map)),
            Stmt::Verify { cond, abort_msg } => Stmt::Verify {
                cond: subst_syntax_expr(cond, &subst_map),
                abort_msg: abort_msg.clone(),
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let nc = subst_syntax_expr(cond, &subst_map);
                let mut t_sub = subst_map.clone();
                let tb = subst_syntax_stmts(then_branch, &mut t_sub);
                let eb = else_branch.as_ref().map(|b| {
                    let mut e_sub = subst_map.clone();
                    subst_syntax_stmts(b, &mut e_sub)
                });
                Stmt::If {
                    cond: nc,
                    then_branch: tb,
                    else_branch: eb,
                }
            }
            other => other.clone(),
        };
        out.push(Spanned::new(new_node, s.span));
    }
    out
}

fn is_param_called_in_stmts(stmts: &[Spanned<Stmt>], param: &str) -> bool {
    stmts.iter().any(|s| match &s.node {
        Stmt::Assign { value, .. }
        | Stmt::Sample { dist: value, .. }
        | Stmt::Return(Some(value))
        | Stmt::Output(value)
        | Stmt::Yield(value)
        | Stmt::Expr(value)
        | Stmt::Verify { cond: value, .. }
        | Stmt::Assert { cond: value, .. }
        | Stmt::Send { msg: value, .. } => is_param_called_in_expr(&value.node, param),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            is_param_called_in_expr(&cond.node, param)
                || is_param_called_in_stmts(then_branch, param)
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| is_param_called_in_stmts(eb, param))
        }
        Stmt::For { iter, body, .. } => {
            is_param_called_in_expr(&iter.node, param) || is_param_called_in_stmts(body, param)
        }
        Stmt::While { cond, body, .. } => {
            is_param_called_in_expr(&cond.node, param) || is_param_called_in_stmts(body, param)
        }
        Stmt::Loop { body } => is_param_called_in_stmts(body, param),
        _ => false,
    })
}

fn is_param_called_in_expr(expr: &Expr, param: &str) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            if matches!(&callee.node, Expr::Ident(c) if c == param) {
                return true;
            }
            is_param_called_in_expr(&callee.node, param)
                || args.iter().any(|a| is_param_called_in_expr(&a.value.node, param))
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            is_param_called_in_expr(&expr.node, param)
        }
        Expr::Binary { lhs, rhs, .. } => {
            is_param_called_in_expr(&lhs.node, param) || is_param_called_in_expr(&rhs.node, param)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| is_param_called_in_expr(&x.node, param))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            is_param_called_in_expr(&cond.node, param)
                || is_param_called_in_expr(&then_expr.node, param)
                || is_param_called_in_expr(&else_expr.node, param)
        }
        _ => false,
    }
}

fn split_assump_prefix_and_return(stmts: &[Spanned<Stmt>]) -> (Vec<Spanned<Stmt>>, Spanned<Expr>) {
    let mut prefix = Vec::new();
    let mut ret_expr = sp_expr(Expr::Int(0));
    for (idx, s) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match &s.node {
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) if is_last => {
                ret_expr = e.clone();
            }
            Stmt::Expr(e) if is_last => {
                ret_expr = e.clone();
            }
            _ => prefix.push(s.clone()),
        }
    }
    (prefix, ret_expr)
}

#[derive(Clone)]
enum OracleReplacement {
    /// Replace `f(arg)` with `template[query_var := arg]`.
    Template {
        query_var: String,
        template: Spanned<Expr>,
    },
    /// Replace each `f(arg)` with a fresh local sample `__ch_o_i <-$ dist` lifted before the stmt.
    FreshSample { dist: Spanned<Expr> },
    /// Replace `f(arg)` with `R(arg)`.
    RandomFn(String),
}

fn rewrite_oracle_calls_in_expr(
    expr: &Spanned<Expr>,
    oracle_param: &str,
    repl: &OracleReplacement,
    lifted_samples: &mut Vec<Spanned<Stmt>>,
    forbidden: &mut BTreeSet<String>,
) -> Spanned<Expr> {
    let node = match &expr.node {
        Expr::Call { callee, using, args } => {
            let new_args: Vec<CallArg> = args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: rewrite_oracle_calls_in_expr(
                        &a.value,
                        oracle_param,
                        repl,
                        lifted_samples,
                        forbidden,
                    ),
                })
                .collect();
            if matches!(&callee.node, Expr::Ident(c) if c == oracle_param) {
                let first_arg = new_args
                    .first()
                    .map(|a| a.value.clone())
                    .unwrap_or_else(|| ident_expr("x"));
                return match repl {
                    OracleReplacement::Template {
                        query_var,
                        template,
                    } => {
                        let mut m = BTreeMap::new();
                        m.insert(query_var.clone(), first_arg);
                        subst_syntax_expr(template, &m)
                    }
                    OracleReplacement::FreshSample { dist } => {
                        let fresh = fresh_ch_name("o", forbidden);
                        lifted_samples.push(sp_stmt(Stmt::Sample {
                            pattern: Pattern::Ident(fresh.clone()),
                            dist: dist.clone(),
                        }));
                        ident_expr(&fresh)
                    }
                    OracleReplacement::RandomFn(rname) => {
                        let arg_exprs = new_args.into_iter().map(|a| a.value).collect();
                        call_expr(rname, arg_exprs)
                    }
                };
            }
            Expr::Call {
                callee: Box::new(rewrite_oracle_calls_in_expr(
                    callee,
                    oracle_param,
                    repl,
                    lifted_samples,
                    forbidden,
                )),
                using: using.clone(),
                args: new_args,
            }
        }
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_oracle_calls_in_expr(
                inner,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
            )),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_oracle_calls_in_expr(
                lhs,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
            )),
            rhs: Box::new(rewrite_oracle_calls_in_expr(
                rhs,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
            )),
        },
        Expr::Tuple(xs) => Expr::Tuple(
            xs.iter()
                .map(|x| {
                    rewrite_oracle_calls_in_expr(x, oracle_param, repl, lifted_samples, forbidden)
                })
                .collect(),
        ),
        Expr::List(xs) => Expr::List(
            xs.iter()
                .map(|x| {
                    rewrite_oracle_calls_in_expr(x, oracle_param, repl, lifted_samples, forbidden)
                })
                .collect(),
        ),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(rewrite_oracle_calls_in_expr(
                cond,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
            )),
            then_expr: Box::new(rewrite_oracle_calls_in_expr(
                then_expr,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
            )),
            else_expr: Box::new(rewrite_oracle_calls_in_expr(
                else_expr,
                oracle_param,
                repl,
                lifted_samples,
                forbidden,
            )),
        },
        other => other.clone(),
    };
    Spanned::new(node, expr.span)
}

fn rewrite_oracle_calls_in_stmts(
    stmts: &[Spanned<Stmt>],
    oracle_param: &str,
    repl: &OracleReplacement,
    forbidden: &mut BTreeSet<String>,
) -> Vec<Spanned<Stmt>> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let mut lifted = Vec::new();
        let new_node = match &s.node {
            Stmt::Assign { pattern, ty, value } => Stmt::Assign {
                pattern: pattern.clone(),
                ty: ty.clone(),
                value: rewrite_oracle_calls_in_expr(
                    value,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                ),
            },
            Stmt::Sample { pattern, dist } => Stmt::Sample {
                pattern: pattern.clone(),
                dist: rewrite_oracle_calls_in_expr(
                    dist,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                ),
            },
            Stmt::Return(e) => Stmt::Return(e.as_ref().map(|ex| {
                rewrite_oracle_calls_in_expr(ex, oracle_param, repl, &mut lifted, forbidden)
            })),
            Stmt::Output(e) => Stmt::Output(rewrite_oracle_calls_in_expr(
                e,
                oracle_param,
                repl,
                &mut lifted,
                forbidden,
            )),
            Stmt::Yield(e) => Stmt::Yield(rewrite_oracle_calls_in_expr(
                e,
                oracle_param,
                repl,
                &mut lifted,
                forbidden,
            )),
            Stmt::Expr(e) => Stmt::Expr(rewrite_oracle_calls_in_expr(
                e,
                oracle_param,
                repl,
                &mut lifted,
                forbidden,
            )),
            Stmt::Verify { cond, abort_msg } => Stmt::Verify {
                cond: rewrite_oracle_calls_in_expr(
                    cond,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                ),
                abort_msg: abort_msg.clone(),
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => Stmt::If {
                cond: rewrite_oracle_calls_in_expr(
                    cond,
                    oracle_param,
                    repl,
                    &mut lifted,
                    forbidden,
                ),
                then_branch: rewrite_oracle_calls_in_stmts(
                    then_branch,
                    oracle_param,
                    repl,
                    forbidden,
                ),
                else_branch: else_branch.as_ref().map(|eb| {
                    rewrite_oracle_calls_in_stmts(eb, oracle_param, repl, forbidden)
                }),
            },
            other => other.clone(),
        };
        out.extend(lifted);
        out.push(Spanned::new(new_node, s.span));
    }
    out
}

/// Capture-avoiding alpha-renaming and inlining of an assumption game (`assump_stmts`)
/// into a `reduction` body (`red_params`, `red_body`).
///
/// Supports both:
/// - Challenge-value parameter passing (`reduction Red(ch) for DDH(G): (pk, c1, z) = ch; ...`)
/// - Functional-oracle parameter passing (`reduction Red(f) for PRF: y = f(r); ...`)
pub fn inline_assumption_into_reduction(
    assump_stmts: &[Spanned<Stmt>],
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
) -> Vec<Spanned<Stmt>> {
    inline_assumption_into_reduction_variants(assump_stmts, red_params, red_body)
        .into_iter()
        .next()
        .unwrap_or_else(|| red_body.to_vec())
}

/// Check whether `expr` is a concrete constant literal (no variables/calls).
fn is_concrete_const_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => true,
        Expr::Unary { expr: inner, .. } => is_concrete_const_expr(&inner.node),
        Expr::Tuple(xs) | Expr::List(xs) => xs.iter().all(|x| is_concrete_const_expr(&x.node)),
        _ => false,
    }
}

/// Collect all call-argument lists to `oracle_param` inside `stmts`, tracking whether
/// any call occurs inside a loop (`For`/`While`/`Loop`).
fn collect_oracle_call_args_expr(
    expr: &Expr,
    oracle_param: &str,
    in_loop: bool,
    saw_loop_call: &mut bool,
    out: &mut Vec<Vec<CanonExpr>>,
    all_const: &mut bool,
) {
    match expr {
        Expr::Call { callee, args, .. } => {
            for a in args {
                collect_oracle_call_args_expr(
                    &a.value.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
            if matches!(&callee.node, Expr::Ident(id) if id == oracle_param) {
                if in_loop {
                    *saw_loop_call = true;
                }
                if !args.iter().all(|a| is_concrete_const_expr(&a.value.node)) {
                    *all_const = false;
                }
                out.push(args.iter().map(|a| lower_syntax_expr(&a.value.node)).collect());
            } else {
                collect_oracle_call_args_expr(
                    &callee.node,
                    oracle_param,
                    in_loop,
                    saw_loop_call,
                    out,
                    all_const,
                );
            }
        }
        Expr::Unary { expr: inner, .. } => {
            collect_oracle_call_args_expr(&inner.node, oracle_param, in_loop, saw_loop_call, out, all_const);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_oracle_call_args_expr(&lhs.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            collect_oracle_call_args_expr(&rhs.node, oracle_param, in_loop, saw_loop_call, out, all_const);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_oracle_call_args_expr(&x.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_oracle_call_args_expr(&cond.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            collect_oracle_call_args_expr(&then_expr.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            collect_oracle_call_args_expr(&else_expr.node, oracle_param, in_loop, saw_loop_call, out, all_const);
        }
        Expr::Field { base, .. } => {
            collect_oracle_call_args_expr(&base.node, oracle_param, in_loop, saw_loop_call, out, all_const);
        }
        Expr::Index { base, index } => {
            collect_oracle_call_args_expr(&base.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            collect_oracle_call_args_expr(&index.node, oracle_param, in_loop, saw_loop_call, out, all_const);
        }
        _ => {}
    }
}

fn collect_oracle_call_args_stmts(
    stmts: &[Spanned<Stmt>],
    oracle_param: &str,
    in_loop: bool,
    saw_loop_call: &mut bool,
    out: &mut Vec<Vec<CanonExpr>>,
    all_const: &mut bool,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. }
            | Stmt::Output(value)
            | Stmt::Yield(value)
            | Stmt::Expr(value) => {
                collect_oracle_call_args_expr(&value.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            }
            Stmt::Sample { dist, .. } => {
                collect_oracle_call_args_expr(&dist.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            }
            Stmt::Recv { source, .. } => {
                collect_oracle_call_args_expr(&source.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            }
            Stmt::Return(Some(e)) => {
                collect_oracle_call_args_expr(&e.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_oracle_call_args_expr(&cond.node, oracle_param, in_loop, saw_loop_call, out, all_const);
            }
            Stmt::If { cond, then_branch, else_branch } => {
                collect_oracle_call_args_expr(&cond.node, oracle_param, in_loop, saw_loop_call, out, all_const);
                collect_oracle_call_args_stmts(then_branch, oracle_param, in_loop, saw_loop_call, out, all_const);
                if let Some(eb) = else_branch {
                    collect_oracle_call_args_stmts(eb, oracle_param, in_loop, saw_loop_call, out, all_const);
                }
            }
            Stmt::For { iter, body, .. } => {
                collect_oracle_call_args_expr(&iter.node, oracle_param, in_loop, saw_loop_call, out, all_const);
                collect_oracle_call_args_stmts(body, oracle_param, true, saw_loop_call, out, all_const);
            }
            Stmt::While { cond, body, .. } => {
                collect_oracle_call_args_expr(&cond.node, oracle_param, true, saw_loop_call, out, all_const);
                collect_oracle_call_args_stmts(body, oracle_param, true, saw_loop_call, out, all_const);
            }
            Stmt::Loop { body } => {
                collect_oracle_call_args_stmts(body, oracle_param, true, saw_loop_call, out, all_const);
            }
            Stmt::Match { scrutinee, arms } => {
                collect_oracle_call_args_expr(&scrutinee.node, oracle_param, in_loop, saw_loop_call, out, all_const);
                for (_, body) in arms {
                    collect_oracle_call_args_stmts(body, oracle_param, in_loop, saw_loop_call, out, all_const);
                }
            }
            _ => {}
        }
    }
}

/// Returns `true` iff replacing every call to `oracle_param` with an independent fresh sample
/// is sound (`R3-PRV-01`): no call inside a loop, and either at most one call total OR all
/// calls pass provably pairwise-distinct concrete constant arguments!
fn oracle_calls_provably_distinct(stmts: &[Spanned<Stmt>], oracle_param: &str) -> bool {
    let mut saw_loop = false;
    let mut calls = Vec::new();
    let mut all_const = true;
    collect_oracle_call_args_stmts(
        stmts,
        oracle_param,
        false,
        &mut saw_loop,
        &mut calls,
        &mut all_const,
    );
    if saw_loop {
        return false;
    }
    if calls.len() <= 1 {
        return true;
    }
    if !all_const {
        return false;
    }
    let unique: BTreeSet<Vec<CanonExpr>> = calls.iter().cloned().collect();
    unique.len() == calls.len()
}

fn inline_assumption_into_reduction_variants(
    assump_stmts: &[Spanned<Stmt>],
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
) -> Vec<Vec<Spanned<Stmt>>> {
    let mut forbidden = BTreeSet::new();
    collect_syntax_stmts_all_idents(red_body, &mut forbidden);
    for p in red_params {
        forbidden.insert(p.name.clone());
    }

    let renamed_assump = alpha_rename_assump_stmts(assump_stmts, &mut forbidden);
    let (prefix_stmts, ret_expr) = split_assump_prefix_and_return(&renamed_assump);

    let first_param = red_params.first().map(|p| p.name.as_str()).unwrap_or("ch");

    // Mode 1: Functional-oracle parameter passing (e.g., `reduction Red_PRF_CPA(f) for PRF:` calling `f(x)`).
    if is_param_called_in_stmts(red_body, first_param) {
        // Collapse local pure assignments in `prefix_stmts` into `ret_expr` so `k <-$ Bits; y = F(k, x); return y`
        // yields setup `[__ch_k <-$ Bits]` and oracle template `F(__ch_k, x)`.
        let mut setup_stmts = Vec::new();
        let mut local_assigns: BTreeMap<String, Spanned<Expr>> = BTreeMap::new();
        for s in &prefix_stmts {
            match &s.node {
                Stmt::Assign {
                    pattern: Pattern::Ident(v),
                    value,
                    ..
                } => {
                    let expanded = subst_syntax_expr(value, &local_assigns);
                    local_assigns.insert(v.clone(), expanded);
                }
                _ => setup_stmts.push(s.clone()),
            }
        }
        let template = subst_syntax_expr(&ret_expr, &local_assigns);

        // Case 1a: Pure fresh sample oracle (`y <-$ Dist; return y`)
        // R3-PRV-01: ONLY emit `FreshSample` if oracle call arguments are provably pairwise
        // distinct constants (or a single non-loop call); otherwise emit ONLY stateful `RandomFn`!
        if setup_stmts.len() == 1 {
            if let (
                Stmt::Sample {
                    pattern: Pattern::Ident(sv),
                    dist,
                },
                Expr::Ident(rv),
            ) = (&setup_stmts[0].node, &template.node)
            {
                if sv == rv {
                    let mut variants = Vec::new();
                    if oracle_calls_provably_distinct(red_body, first_param) {
                        let mut f1 = forbidden.clone();
                        variants.push(rewrite_oracle_calls_in_stmts(
                            red_body,
                            first_param,
                            &OracleReplacement::FreshSample { dist: dist.clone() },
                            &mut f1,
                        ));
                    }
                    let mut f2 = forbidden.clone();
                    variants.push(rewrite_oracle_calls_in_stmts(
                        red_body,
                        first_param,
                        &OracleReplacement::RandomFn("R".to_string()),
                        &mut f2,
                    ));
                    return variants;
                }
            }
        }

        // Case 1b: Keyed oracle template (e.g. `F(__ch_k, x)` or `R(x)`) — find free query variable.
        let mut bound_in_setup = BTreeSet::new();
        for s in &setup_stmts {
            match &s.node {
                Stmt::Sample { pattern, .. } | Stmt::Assign { pattern, .. } => {
                    collect_syntax_pattern_idents(pattern, &mut bound_in_setup);
                }
                _ => {}
            }
        }
        let mut template_idents = BTreeSet::new();
        collect_syntax_expr_idents(&template.node, &mut template_idents);
        // Pick query variable: prefer `"x"`, else first free argument ident not bound in setup & not callee.
        let callee_name = match &template.node {
            Expr::Call { callee, .. } => match &callee.node {
                Expr::Ident(c) => Some(c.clone()),
                _ => None,
            },
            _ => None,
        };
        let query_var = if template_idents.contains("x") && !bound_in_setup.contains("x") {
            "x".to_string()
        } else {
            template_idents
                .into_iter()
                .find(|id| {
                    !bound_in_setup.contains(id)
                        && callee_name.as_deref() != Some(id.as_str())
                        && id != "g"
                        && id != "G"
                })
                .unwrap_or_else(|| "x".to_string())
        };

        let mut f1 = forbidden.clone();
        let mut out = setup_stmts;
        out.extend(rewrite_oracle_calls_in_stmts(
            red_body,
            first_param,
            &OracleReplacement::Template {
                query_var,
                template,
            },
            &mut f1,
        ));
        return vec![out];
    }

    // Mode 2: Challenge-value parameter passing (`reduction Red(ch) for DDH(G):`).
    let mut out = prefix_stmts;
    let mut subst: BTreeMap<String, Spanned<Expr>> = BTreeMap::new();

    // Support both single challenge tuple param `Red(ch)` and unpacked multi-param `Red(pk, c1, z)`.
    if red_params.len() > 1 {
        if let Expr::Tuple(elems) = &ret_expr.node {
            if elems.len() == red_params.len() {
                for (p, el) in red_params.iter().zip(elems.iter()) {
                    subst.insert(p.name.clone(), el.clone());
                }
            } else {
                subst.insert(first_param.to_string(), ret_expr.clone());
            }
        } else {
            subst.insert(first_param.to_string(), ret_expr.clone());
        }
    } else {
        subst.insert(first_param.to_string(), ret_expr.clone());
    }

    for s in red_body {
        // Direct tuple destructuring `(pk, c1, z) = ch` -> bind `pk -> e1`, `c1 -> e2`, `z -> e3` directly!
        if let Stmt::Assign {
            pattern: Pattern::Tuple(pats),
            value,
            ..
        } = &s.node
        {
            let expanded_rhs = subst_syntax_expr(value, &subst);
            if let Expr::Tuple(elems) = &expanded_rhs.node {
                if pats.len() == elems.len()
                    && pats
                        .iter()
                        .all(|p| matches!(p, Pattern::Ident(_) | Pattern::Wildcard))
                {
                    for (pat, el) in pats.iter().zip(elems.iter()) {
                        if let Pattern::Ident(name) = pat {
                            subst.insert(name.clone(), el.clone());
                        }
                    }
                    continue;
                }
            }
        }

        // Simple alias `t = ch` -> bind `t -> ret_expr` directly.
        if let Stmt::Assign {
            pattern: Pattern::Ident(name),
            value: Spanned {
                node: Expr::Ident(rhs_id),
                ..
            },
            ..
        } = &s.node
        {
            if rhs_id == first_param {
                if let Some(repl) = subst.get(first_param).cloned() {
                    subst.insert(name.clone(), repl);
                    continue;
                }
            }
        }

        let mut single = subst_syntax_stmts(std::slice::from_ref(s), &mut subst);
        out.append(&mut single);
    }

    vec![out]
}

/// Outcome of two-endpoint reduction verification (`from_game == Red(Assump.Real)` and
/// `Red(Assump.Ideal) == to_game`, or the symmetric reversed orientation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReductionCheckResult {
    Verified {
        real_trace: ReductionEndpointTraceIR,
        ideal_trace: ReductionEndpointTraceIR,
        swapped: bool,
    },
    Mismatch {
        endpoint: &'static str,
        detail: String,
    },
    UnsupportedAssumption {
        assumption: String,
    },
}

fn equiv_result_to_endpoint_trace(res: GameEquivResult) -> Result<ReductionEndpointTraceIR, String> {
    match res {
        GameEquivResult::CanonIdentical { lhs_expr, rhs_expr } => Ok(ReductionEndpointTraceIR {
            lhs: lhs_expr,
            rhs: rhs_expr,
            steps: Vec::new(),
            used_rules: vec!["rw_game_alpha_rename".to_string()],
            replayed_valid: true,
            reversed: false,
        }),
        GameEquivResult::RewriteProved {
            lhs_expr,
            rhs_expr,
            trace,
        } => Ok(ReductionEndpointTraceIR {
            lhs: lhs_expr,
            rhs: rhs_expr,
            steps: trace.steps,
            used_rules: trace.used_rules,
            replayed_valid: trace.replayed_valid,
            reversed: trace.reversed,
        }),
        GameEquivResult::NotEquivalent {
            lhs_expr,
            rhs_expr,
            reason,
            ..
        } => Err(format!(
            "lhs `{}` != rhs `{}` ({reason})",
            lhs_expr.to_sexp(),
            rhs_expr.to_sexp()
        )),
    }
}

/// Verify a `reduction` hop by inlining both `Assump.Real` and `Assump.Ideal` into `red_body`
/// and proving semantic equivalence at both endpoints (`from_game == inst_real` and
/// `inst_ideal == to_game`, or reversed orientation `from_game == inst_ideal` and
/// `inst_real == to_game`).
pub fn check_reduction_hop(
    assump_name: &str,
    user_assump_games: Option<(&[Spanned<Stmt>], &[Spanned<Stmt>])>,
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
    from_game: &[Spanned<Stmt>],
    to_game: &[Spanned<Stmt>],
) -> ReductionCheckResult {
    let empty_params: &[String] = &[];
    let empty_types = BTreeMap::new();
    let empty_impure = BTreeSet::new();
    check_reduction_hop_with_context(
        assump_name,
        user_assump_games,
        red_params,
        red_body,
        from_game,
        empty_params,
        &empty_types,
        to_game,
        empty_params,
        &empty_types,
        &empty_impure,
    )
}

/// Full context-aware reduction hop verifier (`W1-P2-25`): passes module `impure_fns` AND
/// game `params`/`param_types` into all reduction endpoint equivalence checks so impure
/// functions (e.g. `coin() xor coin()`) never self-cancel inside reduction endpoints.
#[allow(clippy::too_many_arguments)]
pub fn check_reduction_hop_with_context(
    assump_name: &str,
    user_assump_games: Option<(&[Spanned<Stmt>], &[Spanned<Stmt>])>,
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
    from_game: &[Spanned<Stmt>],
    from_params: &[String],
    from_types: &BTreeMap<String, String>,
    to_game: &[Spanned<Stmt>],
    to_params: &[String],
    to_types: &BTreeMap<String, String>,
    impure_fns: &BTreeSet<String>,
) -> ReductionCheckResult {
    let empty_groups = BTreeSet::new();
    let from_non_groups: BTreeSet<String> = from_params.iter().cloned().collect();
    let to_non_groups: BTreeSet<String> = to_params.iter().cloned().collect();
    let default_ctx = FileLowerContext::default();
    check_reduction_hop_with_file_context(
        assump_name,
        user_assump_games,
        red_params,
        red_body,
        from_game,
        from_params,
        from_types,
        &empty_groups,
        &from_non_groups,
        to_game,
        to_params,
        to_types,
        &empty_groups,
        &to_non_groups,
        impure_fns,
        &default_ctx,
    )
}

/// Full file-aware reduction hop verifier (`W1-P2-25`, `RT-GW1-6`, `RT-GW1-7`): passes module
/// `impure_fns`, positive/negative group param typing, and file-level `FileLowerContext` into all
/// reduction endpoint equivalence checks.
#[allow(clippy::too_many_arguments)]
pub fn check_reduction_hop_with_file_context(
    assump_name: &str,
    user_assump_games: Option<(&[Spanned<Stmt>], &[Spanned<Stmt>])>,
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
    from_game: &[Spanned<Stmt>],
    from_params: &[String],
    from_types: &BTreeMap<String, String>,
    from_groups: &BTreeSet<String>,
    from_non_groups: &BTreeSet<String>,
    to_game: &[Spanned<Stmt>],
    to_params: &[String],
    to_types: &BTreeMap<String, String>,
    to_groups: &BTreeSet<String>,
    to_non_groups: &BTreeSet<String>,
    impure_fns: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> ReductionCheckResult {
    let mut p_from: Vec<String> = from_params.to_vec();
    p_from.extend(impure_fns.iter().cloned());
    let mut p_to: Vec<String> = to_params.to_vec();
    p_to.extend(impure_fns.iter().cloned());

    let candidates: Vec<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)> =
        if let Some((r, i)) = user_assump_games {
            vec![(r.to_vec(), i.to_vec())]
        } else {
            let built = builtin_assumption_game_variants(assump_name);
            if built.is_empty() {
                return ReductionCheckResult::UnsupportedAssumption {
                    assumption: assump_name.to_string(),
                };
            }
            built
        };

    let mut best_mismatch: Option<(&'static str, String)> = None;

    for (assump_real, assump_ideal) in &candidates {
        let inst_reals = inline_assumption_into_reduction_variants(assump_real, red_params, red_body);
        let inst_ideals =
            inline_assumption_into_reduction_variants(assump_ideal, red_params, red_body);

        // 1. Forward orientation: from_game == inst_real AND inst_ideal == to_game
        let mut fwd_real_ok: Option<ReductionEndpointTraceIR> = None;
        let mut fwd_real_err: Option<String> = None;
        for ir in &inst_reals {
            match equiv_result_to_endpoint_trace(check_adjacent_games_equiv_with_file_context(
                from_game,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                ir,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                file_ctx,
            )) {
                Ok(tr) => {
                    fwd_real_ok = Some(tr);
                    break;
                }
                Err(e) => {
                    if fwd_real_err.is_none() {
                        fwd_real_err = Some(e);
                    }
                }
            }
        }

        let mut fwd_ideal_ok: Option<ReductionEndpointTraceIR> = None;
        let mut fwd_ideal_err: Option<String> = None;
        for ii in &inst_ideals {
            match equiv_result_to_endpoint_trace(check_adjacent_games_equiv_with_file_context(
                ii,
                &p_to,
                to_types,
                to_groups,
                to_non_groups,
                to_game,
                &p_to,
                to_types,
                to_groups,
                to_non_groups,
                file_ctx,
            )) {
                Ok(tr) => {
                    fwd_ideal_ok = Some(tr);
                    break;
                }
                Err(e) => {
                    if fwd_ideal_err.is_none() {
                        fwd_ideal_err = Some(e);
                    }
                }
            }
        }

        if let (Some(real_trace), Some(ideal_trace)) = (fwd_real_ok.clone(), fwd_ideal_ok.clone()) {
            return ReductionCheckResult::Verified {
                real_trace,
                ideal_trace,
                swapped: false,
            };
        }

        // 2. Reversed orientation: from_game == inst_ideal AND inst_real == to_game
        let mut rev_ideal_ok: Option<ReductionEndpointTraceIR> = None;
        let mut rev_ideal_err: Option<String> = None;
        for ii in &inst_ideals {
            match equiv_result_to_endpoint_trace(check_adjacent_games_equiv_with_file_context(
                from_game,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                ii,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                file_ctx,
            )) {
                Ok(tr) => {
                    rev_ideal_ok = Some(tr);
                    break;
                }
                Err(e) => {
                    if rev_ideal_err.is_none() {
                        rev_ideal_err = Some(e);
                    }
                }
            }
        }

        let mut rev_real_ok: Option<ReductionEndpointTraceIR> = None;
        let mut rev_real_err: Option<String> = None;
        for ir in &inst_reals {
            match equiv_result_to_endpoint_trace(check_adjacent_games_equiv_with_file_context(
                ir,
                &p_to,
                to_types,
                to_groups,
                to_non_groups,
                to_game,
                &p_to,
                to_types,
                to_groups,
                to_non_groups,
                file_ctx,
            )) {
                Ok(tr) => {
                    rev_real_ok = Some(tr);
                    break;
                }
                Err(e) => {
                    if rev_real_err.is_none() {
                        rev_real_err = Some(e);
                    }
                }
            }
        }

        if let (Some(real_trace), Some(ideal_trace)) = (rev_real_ok.clone(), rev_ideal_ok.clone()) {
            return ReductionCheckResult::Verified {
                real_trace,
                ideal_trace,
                swapped: true,
            };
        }

        // Track the most informative mismatch (prefer a partial match that pinpoints a single bad endpoint!).
        if fwd_real_ok.is_some() && fwd_ideal_err.is_some() {
            best_mismatch = Some(("ideal", fwd_ideal_err.unwrap()));
        } else if fwd_ideal_ok.is_some() && fwd_real_err.is_some() {
            best_mismatch = Some(("real", fwd_real_err.unwrap()));
        } else if rev_real_ok.is_some() && rev_ideal_err.is_some() {
            best_mismatch = Some(("ideal", rev_ideal_err.unwrap()));
        } else if rev_ideal_ok.is_some() && rev_real_err.is_some() {
            best_mismatch = Some(("real", rev_real_err.unwrap()));
        } else if best_mismatch.is_none() {
            best_mismatch = Some((
                "real",
                fwd_real_err.unwrap_or_else(|| "endpoint expressions differ".to_string()),
            ));
        }
    }

    let (endpoint, detail) =
        best_mismatch.unwrap_or(("real", "reduction endpoints do not match".to_string()));
    ReductionCheckResult::Mismatch { endpoint, detail }
}

// ============================================================================
// 6. Deterministic Randomized Nested AST Generator (Depth up to 25) for Fuzzing
// ============================================================================

/// Tiny deterministic xorshift64* PRNG (wasm32-safe, zero external crates).
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn gen_range(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

/// Generate a deterministic randomized nested `Vec<CanonStmt>` of depth up to `max_depth`
/// for fuzzing canonicalizer idempotence and panic-freedom.
pub fn gen_random_canon_game(seed: u64, max_depth: usize) -> Vec<CanonStmt> {
    let mut rng = SplitMix64(seed.wrapping_add(0x1234_5678_9ABC_DEF0));
    let mut vars = vec!["m".to_string(), "pk".to_string(), "g".to_string()];
    let mut stmts = gen_stmts_rec(&mut rng, max_depth, &mut vars);
    let ret_expr = gen_expr_rec(&mut rng, max_depth.min(4), &vars);
    stmts.push(CanonStmt::Return(Some(ret_expr)));
    stmts
}

fn gen_var_name(rng: &mut SplitMix64) -> String {
    const POOL: &[&str] = &[
        "x", "y", "z", "k", "r", "t", "tmp", "a", "b", "c", "_v0", "_v1", "u", "w",
    ];
    format!("{}{}", POOL[rng.gen_range(POOL.len())], rng.gen_range(5))
}

fn gen_expr_rec(rng: &mut SplitMix64, depth: usize, vars: &[String]) -> CanonExpr {
    if depth == 0 {
        match rng.gen_range(4) {
            0 => CanonExpr::Int(rng.gen_range(16) as i128),
            1 => CanonExpr::Bool(rng.gen_range(2) == 0),
            _ => {
                if vars.is_empty() {
                    CanonExpr::Var("m".to_string())
                } else {
                    CanonExpr::Var(vars[rng.gen_range(vars.len())].clone())
                }
            }
        }
    } else {
        match rng.gen_range(6) {
            0 => {
                let op = match rng.gen_range(3) {
                    0 => CanonUnaryOp::Neg,
                    1 => CanonUnaryOp::BitNot,
                    _ => CanonUnaryOp::Not,
                };
                CanonExpr::Unary {
                    op,
                    expr: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                }
            }
            1 | 2 => {
                const OPS: &[CanonBinOp] = &[
                    CanonBinOp::Add,
                    CanonBinOp::Sub,
                    CanonBinOp::Mul,
                    CanonBinOp::Xor,
                    CanonBinOp::BitAnd,
                    CanonBinOp::BitOr,
                    CanonBinOp::Eq,
                    CanonBinOp::Ne,
                    CanonBinOp::And,
                    CanonBinOp::Or,
                ];
                let op = OPS[rng.gen_range(OPS.len())];
                CanonExpr::Binary {
                    op,
                    lhs: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                    rhs: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                }
            }
            3 => CanonExpr::IfExpr {
                cond: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                then_expr: Box::new(gen_expr_rec(rng, depth - 1, vars)),
                else_expr: Box::new(gen_expr_rec(rng, depth - 1, vars)),
            },
            4 => {
                let arity = 1 + rng.gen_range(2);
                let args = (0..arity)
                    .map(|_| gen_expr_rec(rng, depth - 1, vars))
                    .collect();
                let callee = if rng.gen_range(4) == 0 { "ro.query" } else { "f" };
                CanonExpr::Call {
                    callee: callee.to_string(),
                    args,
                }
            }
            _ => {
                let p = gen_var_name(rng);
                let mut inner_vars = vars.to_vec();
                inner_vars.push(p.clone());
                CanonExpr::Lambda {
                    params: vec![p],
                    body: Box::new(gen_expr_rec(rng, depth - 1, &inner_vars)),
                }
            }
        }
    }
}

fn gen_stmts_rec(rng: &mut SplitMix64, depth: usize, vars: &mut Vec<String>) -> Vec<CanonStmt> {
    let count = 1 + rng.gen_range(if depth > 4 { 3 } else { 4 });
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let choice = if depth == 0 {
            rng.gen_range(3)
        } else {
            rng.gen_range(6)
        };
        match choice {
            0 => {
                let v = gen_var_name(rng);
                let rhs = gen_expr_rec(rng, depth.min(3), vars);
                vars.push(v.clone());
                out.push(CanonStmt::Assign { var: v, rhs });
            }
            1 => {
                let v = gen_var_name(rng);
                let dist = if rng.gen_range(2) == 0 {
                    CanonExpr::Var("BitVec".to_string())
                } else {
                    CanonExpr::Var("ZMod".to_string())
                };
                vars.push(v.clone());
                out.push(CanonStmt::Sample { var: v, dist });
            }
            2 => {
                // Dead pure assignment specifically testing dead-code elimination
                let v = format!("dead_{}", rng.gen_range(20));
                let rhs = gen_expr_rec(rng, depth.min(2), vars);
                out.push(CanonStmt::Assign { var: v, rhs });
            }
            3 => {
                let cond = match rng.gen_range(4) {
                    0 => CanonExpr::Bool(true),
                    1 => CanonExpr::Bool(false),
                    2 => CanonExpr::Unary {
                        op: CanonUnaryOp::Not,
                        expr: Box::new(gen_expr_rec(rng, depth.min(2), vars)),
                    },
                    _ => gen_expr_rec(rng, depth.min(2), vars),
                };
                let mut tv = vars.clone();
                let mut ev = vars.clone();
                let tb = gen_stmts_rec(rng, depth - 1, &mut tv);
                let eb = if rng.gen_range(4) == 0 {
                    tb.clone() // identical branch collapse test
                } else {
                    gen_stmts_rec(rng, depth - 1, &mut ev)
                };
                out.push(CanonStmt::If {
                    cond,
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            4 => {
                let lv = gen_var_name(rng);
                let iter = CanonExpr::Var("R".to_string());
                let mut bv = vars.clone();
                bv.push(lv.clone());
                let body = gen_stmts_rec(rng, depth - 1, &mut bv);
                out.push(CanonStmt::For {
                    var: lv,
                    iter,
                    body,
                });
            }
            _ => {
                let cond = gen_expr_rec(rng, depth.min(2), vars);
                out.push(CanonStmt::Verify {
                    cond,
                    abort_msg: None,
                });
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fuzz_1200_nested_asts_up_to_depth_25_idempotent_zero_panics() {
        for i in 0..1_200u64 {
            let depth = ((i as usize) % 25) + 1;
            let raw = gen_random_canon_game(i.wrapping_mul(31) ^ 0xCAFE_BABE, depth);
            let c1 = canonicalize_canon_stmts(&raw);
            let c2 = canonicalize_canon_stmts(&c1);
            assert_eq!(
                c1, c2,
                "canonicalizer failed idempotence on seed={i}, depth={depth}"
            );
            // Also ensure lowering to DeepCryptoExpr and Lean syntax never panics.
            let ce = lower_canon_stmts_to_crypto_expr(&c1);
            let _lean = ce.to_lean();
            let _sexp = ce.to_sexp();
        }
    }

    #[test]
    fn canonicalizer_equates_alpha_renamed_dead_assign_commuted_and_branch_norm_games() {
        let src = r#"
game G_Left:
  dead_x = 1 + 2
  a <-$ BitVec
  b <-$ ZMod
  if not false:
    c = a xor m
    return (c, b)
  else:
    return (0, 0)

game G_Right:
  y <-$ ZMod
  x <-$ BitVec
  out = m xor x
  return (out, y)
"#;
        let sf = proofoven_syntax::parse(src).expect("parse games");
        let decls: Vec<&_> = sf.items.iter().collect();
        let games = collect_game_bodies(&decls);
        let res = check_adjacent_games_equiv(games["G_Left"], games["G_Right"]);
        assert!(
            matches!(res, GameEquivResult::CanonIdentical { .. }),
            "expected CanonIdentical after alpha+dead+commute+branch canon, got {res:?}"
        );
    }

    #[test]
    fn direct_otp_game_lowering_proves_equivalent_without_manual_sexpr() {
        let src = r#"
game Real_OTP:
  m <-$ Bits(128)
  k <-$ Bits(128)
  c = k xor m
  return c

game Ideal_OTP:
  r <-$ Bits(128)
  return r
"#;
        let sf = proofoven_syntax::parse(src).expect("parse OTP games");
        let decls: Vec<&_> = sf.items.iter().collect();
        let games = collect_game_bodies(&decls);
        let res = check_adjacent_games_equiv(games["Real_OTP"], games["Ideal_OTP"]);
        assert!(
            matches!(res, GameEquivResult::RewriteProved { .. }),
            "expected RewriteProved on lowered OTP games, got {res:?}"
        );
    }
}
