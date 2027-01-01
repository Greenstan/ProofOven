use serde::{Deserialize, Serialize};

use super::dist_enc::{dist_free_vars, dist_has_free_var, subst_var_in_dist};
use super::sexp::{is_encoded_dist_tag, is_native_grammar_app, lean_str, parse_sexp_tokens, sanitize_sexp_atom, tokenize_sexp};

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
                let dist_tok = if is_encoded_dist_tag(d) {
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
                if args.is_empty() {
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
            DeepCryptoExpr::Sample(y, d, b) => {
                dist_has_free_var(d, x) || (y != x && b.has_free_var(x))
            }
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
            DeepCryptoExpr::Sample(y, d, b) => {
                y == x || dist_has_free_var(d, x) || b.has_any_var(x)
            }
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
            DeepCryptoExpr::Sample(y, d, b) => {
                for v in dist_free_vars(d) {
                    if !bound.contains(&v) {
                        out.insert(v);
                    }
                }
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
            DeepCryptoExpr::Sample(y, d, b) => {
                out.insert(y.clone());
                out.extend(dist_free_vars(d));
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
                let d2 = subst_var_in_dist(d, x, repl);
                let (y2, b2) = Self::subst_binder(y, b, x, repl);
                DeepCryptoExpr::Sample(y2, d2, Box::new(b2))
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

