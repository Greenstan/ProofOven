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

use proofoven_rewrite::{EggBudget, EquivOutcome, RewriteProofTrace};
use proofoven_syntax::{BinOp, Expr, LambdaBody, Pattern, Spanned, Stmt, TopDecl, UnaryOp};
use serde::{Deserialize, Serialize};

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
                format!(
                    "(.sample {} {} {})",
                    lean_str(x),
                    lean_str(d),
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
                let dist_tok = match d.as_str() {
                    "BitVec" | "Bits" | "U" => "U",
                    "ZMod" | "Z_q" | "Zq" => "Zq",
                    other => other,
                };
                format!("(sample {} {} {})", sanitize_sexp_atom(x), dist_tok, b.to_sexp())
            }
            DeepCryptoExpr::App(fn_name, args) => {
                if fn_name == "tuple" && args.len() == 2 {
                    format!("(pair {} {})", args[0].to_sexp(), args[1].to_sexp())
                } else if args.is_empty() {
                    sanitize_sexp_atom(fn_name)
                } else {
                    let inner = args
                        .iter()
                        .map(DeepCryptoExpr::to_sexp)
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("({} {inner})", sanitize_sexp_atom(fn_name))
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
            DeepCryptoExpr::App(_, args) => args.iter().any(|a| a.has_free_var(x)),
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
                if y == x {
                    DeepCryptoExpr::LetBind(y.clone(), Box::new(r2), b.clone())
                } else {
                    DeepCryptoExpr::LetBind(y.clone(), Box::new(r2), Box::new(b.subst_var(x, repl)))
                }
            }
            DeepCryptoExpr::Sample(y, d, b) => {
                if y == x {
                    self.clone()
                } else {
                    DeepCryptoExpr::Sample(y.clone(), d.clone(), Box::new(b.subst_var(x, repl)))
                }
            }
            DeepCryptoExpr::App(f, args) => {
                DeepCryptoExpr::App(f.clone(), args.iter().map(|a| a.subst_var(x, repl)).collect())
            }
        }
    }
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

fn sanitize_sexp_atom(s: &str) -> String {
    let clean: String = s
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if clean.is_empty() {
        "x".to_string()
    } else {
        clean
    }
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
    match d {
        "U" | "Bits" | "BitVec" | "Uniform" => "BitVec".to_string(),
        "Zq" | "Z_q" | "ZMod" | "UniformZq" => "ZMod".to_string(),
        other => other.to_string(),
    }
}

fn expr_to_atom_name(e: &DeepCryptoExpr) -> String {
    match e {
        DeepCryptoExpr::Var(s) => s.clone(),
        DeepCryptoExpr::Const(DeepCryptoConst::Sym(s)) => s.clone(),
        other => other.to_sexp(),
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

    // Unary ops (1 arg)
    if args.len() == 1 {
        let un_op = match head {
            "neg" | "bneg" => Some(DeepCryptoUnOp::Neg),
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
            .unwrap_or_else(|_| CanonExpr::Str(s.clone())),
        Expr::Float(f) => CanonExpr::Str(format!("{f}")),
        Expr::Bool(b) => CanonExpr::Bool(*b),
        Expr::Str(s) => CanonExpr::Str(s.clone()),
        Expr::Bits { raw, .. } => CanonExpr::Str(raw.clone()),
        Expr::HexBytes(bs) => CanonExpr::Str(format!("{bs:?}")),
        Expr::Ident(s) => CanonExpr::Var(s.clone()),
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
            let name = match &callee.node {
                Expr::Ident(s) => s.clone(),
                Expr::Field { base, field } => format!("{}.{field}", expr_flat_name(&base.node)),
                other => expr_flat_name(other),
            };
            CanonExpr::Call {
                callee: name,
                args: args.iter().map(|a| lower_syntax_expr(&a.value.node)).collect(),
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
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            CanonExpr::Tuple(xs.iter().map(|x| lower_syntax_expr(&x.node)).collect())
        }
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
                    cstmts
                        .into_iter()
                        .rev()
                        .find_map(|s| match s {
                            CanonStmt::Return(Some(e)) | CanonStmt::EffectExpr(e) => Some(e),
                            _ => None,
                        })
                        .unwrap_or(CanonExpr::Int(0))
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

fn expr_flat_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", expr_flat_name(&base.node)),
        _ => "fn".to_string(),
    }
}

pub fn lower_syntax_stmts(stmts: &[Spanned<Stmt>]) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                out.push(CanonStmt::Assign {
                    var: pattern_primary_name(pattern),
                    rhs: lower_syntax_expr(&value.node),
                });
            }
            Stmt::Sample { pattern, dist } => {
                out.push(CanonStmt::Sample {
                    var: pattern_primary_name(pattern),
                    dist: lower_syntax_expr(&dist.node),
                });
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
            _ => {}
        }
    }
    out
}

// ============================================================================
// 4. ProofFrog-Style Idempotent Canonicalization Passes
// ============================================================================

/// Returns `true` if `expr` is side-effect-free (no oracle/state mutation calls).
fn is_pure_expr(expr: &CanonExpr) -> bool {
    match expr {
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => true,
        CanonExpr::Unary { expr, .. } => is_pure_expr(expr),
        CanonExpr::Binary { lhs, rhs, .. } => is_pure_expr(lhs) && is_pure_expr(rhs),
        CanonExpr::Tuple(xs) => xs.iter().all(is_pure_expr),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => is_pure_expr(cond) && is_pure_expr(then_expr) && is_pure_expr(else_expr),
        CanonExpr::Lambda { .. } => true,
        CanonExpr::Call { callee, args } => {
            let low = callee.to_ascii_lowercase();
            let effectful = low.starts_with("oracle")
                || low.starts_with("ro.")
                || low.contains("reprogram")
                || low.contains("query")
                || low.contains("send")
                || low.contains("deliver")
                || low.contains("abort")
                || low.contains("sample_inline")
                || low.contains("write")
                || low.contains("put")
                || low.contains("update");
            !effectful && args.iter().all(is_pure_expr)
        }
    }
}

/// Normalize expressions: double negation, boolean identities, commutative operand sorting,
/// and constant `IfExpr` folding.
pub fn normalize_canon_expr(expr: &CanonExpr) -> CanonExpr {
    match expr {
        CanonExpr::Unary { op, expr: inner } => {
            let e = normalize_canon_expr(inner);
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
                ) => normalize_canon_expr(&CanonExpr::Binary {
                    op: CanonBinOp::Ne,
                    lhs,
                    rhs,
                }),
                (
                    CanonUnaryOp::Not,
                    CanonExpr::Binary {
                        op: CanonBinOp::Ne,
                        lhs,
                        rhs,
                    },
                ) => normalize_canon_expr(&CanonExpr::Binary {
                    op: CanonBinOp::Eq,
                    lhs,
                    rhs,
                }),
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
            let mut l = normalize_canon_expr(lhs);
            let mut r = normalize_canon_expr(rhs);
            if op.is_commutative() && l > r {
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
            args: args.iter().map(normalize_canon_expr).collect(),
        },
        CanonExpr::Tuple(xs) => CanonExpr::Tuple(xs.iter().map(normalize_canon_expr).collect()),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let c = normalize_canon_expr(cond);
            let t = normalize_canon_expr(then_expr);
            let e = normalize_canon_expr(else_expr);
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
                    if t == e && is_pure_expr(&other) {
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
            body: Box::new(normalize_canon_expr(body)),
        },
        atom => atom.clone(),
    }
}

/// Branch normalization pass over statements.
fn normalize_branches(stmts: &[CanonStmt]) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => out.push(CanonStmt::Assign {
                var: var.clone(),
                rhs: normalize_canon_expr(rhs),
            }),
            CanonStmt::Sample { var, dist } => out.push(CanonStmt::Sample {
                var: var.clone(),
                dist: normalize_canon_expr(dist),
            }),
            CanonStmt::Return(e) => {
                out.push(CanonStmt::Return(e.as_ref().map(normalize_canon_expr)));
            }
            CanonStmt::Verify { cond, abort_msg } => out.push(CanonStmt::Verify {
                cond: normalize_canon_expr(cond),
                abort_msg: abort_msg.clone(),
            }),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = normalize_canon_expr(cond);
                let tb = normalize_branches(then_branch);
                let eb = normalize_branches(else_branch);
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
                        if tb == eb && is_pure_expr(&other) {
                            out.extend(tb);
                        } else if tb.is_empty() && eb.is_empty() && is_pure_expr(&other) {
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
                iter: normalize_canon_expr(iter),
                body: normalize_branches(body),
            }),
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => out.push(CanonStmt::While {
                cond: normalize_canon_expr(cond),
                expected_iters: expected_iters.as_ref().map(normalize_canon_expr),
                body: normalize_branches(body),
            }),
            CanonStmt::Send { to, msg } => out.push(CanonStmt::Send {
                to: to.clone(),
                msg: normalize_canon_expr(msg),
            }),
            CanonStmt::EffectExpr(e) => {
                let ne = normalize_canon_expr(e);
                if !is_pure_expr(&ne) {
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
        CanonExpr::Call { args, .. } | CanonExpr::Tuple(args) => {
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
/// never read afterwards).
fn eliminate_dead_assigns(stmts: &[CanonStmt], live_out: &BTreeSet<String>) -> Vec<CanonStmt> {
    let mut live = live_out.clone();
    let mut rev_out = Vec::with_capacity(stmts.len());

    for s in stmts.iter().rev() {
        match s {
            CanonStmt::Assign { var, rhs } => {
                if !live.contains(var) && is_pure_expr(rhs) {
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
                let tb = eliminate_dead_assigns(then_branch, &live);
                let eb = eliminate_dead_assigns(else_branch, &live);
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
                let nb = eliminate_dead_assigns(body, &body_live);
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
                let nb = eliminate_dead_assigns(body, &body_live);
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
        CanonExpr::Call { args, .. } | CanonExpr::Tuple(args) => {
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
        CanonExpr::Call { callee, args } => CanonExpr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| alpha_rename_expr(a, env, st)).collect(),
        },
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

/// Structural sort key for a commutable pure statement (`Sample` or `Assign`), ignoring binder name.
fn commutable_stmt_key(stmt: &CanonStmt) -> Option<(u8, &CanonExpr, &str)> {
    match stmt {
        CanonStmt::Sample { var, dist } if is_pure_expr(dist) => Some((0, dist, var.as_str())),
        CanonStmt::Assign { var, rhs } if is_pure_expr(rhs) => Some((1, rhs, var.as_str())),
        _ => None,
    }
}

fn stmt_reads(stmt: &CanonStmt) -> BTreeSet<String> {
    let mut reads = BTreeSet::new();
    match stmt {
        CanonStmt::Assign { rhs, .. } => collect_canon_expr_vars(rhs, &mut reads),
        CanonStmt::Sample { dist, .. } => collect_canon_expr_vars(dist, &mut reads),
        _ => {}
    }
    reads
}

fn can_commute_adjacent(a: &CanonStmt, b: &CanonStmt) -> bool {
    let (Some((_, _, wa)), Some((_, _, wb))) = (commutable_stmt_key(a), commutable_stmt_key(b))
    else {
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
/// `Sample` / `Assign` statements by `(kind, rhs_expr)` while preserving all data dependencies.
fn commute_independent_stmts(stmts: &[CanonStmt]) -> Vec<CanonStmt> {
    let mut out: Vec<CanonStmt> = stmts
        .iter()
        .map(|s| match s {
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => CanonStmt::If {
                cond: cond.clone(),
                then_branch: commute_independent_stmts(then_branch),
                else_branch: commute_independent_stmts(else_branch),
            },
            CanonStmt::For { var, iter, body } => CanonStmt::For {
                var: var.clone(),
                iter: iter.clone(),
                body: commute_independent_stmts(body),
            },
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => CanonStmt::While {
                cond: cond.clone(),
                expected_iters: expected_iters.clone(),
                body: commute_independent_stmts(body),
            },
            other => other.clone(),
        })
        .collect();

    for i in 1..out.len() {
        let mut j = i;
        while j > 0 && can_commute_adjacent(&out[j - 1], &out[j]) {
            let (Some((k1, e1, _)), Some((k2, e2, _))) =
                (commutable_stmt_key(&out[j - 1]), commutable_stmt_key(&out[j]))
            else {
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
    let mut cur = stmts.to_vec();
    let empty_live = BTreeSet::new();
    for _ in 0..32 {
        let prev = cur.clone();
        cur = normalize_branches(&cur);
        cur = eliminate_dead_assigns(&cur, &empty_live);
        cur = alpha_rename_block(&cur);
        cur = commute_independent_stmts(&cur);
        cur = alpha_rename_block(&cur);
        cur = normalize_branches(&cur);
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
    match expr {
        CanonExpr::Int(0) => DeepCryptoExpr::Const(DeepCryptoConst::Zero),
        CanonExpr::Int(1) => DeepCryptoExpr::Const(DeepCryptoConst::One),
        CanonExpr::Int(n) if *n > 1 => DeepCryptoExpr::Const(DeepCryptoConst::Nat(*n as u64)),
        CanonExpr::Int(n) => DeepCryptoExpr::UnOp(
            DeepCryptoUnOp::Neg,
            Box::new(DeepCryptoExpr::Const(DeepCryptoConst::Nat(n.unsigned_abs() as u64))),
        ),
        CanonExpr::Bool(true) => DeepCryptoExpr::Const(DeepCryptoConst::One),
        CanonExpr::Bool(false) => DeepCryptoExpr::Const(DeepCryptoConst::Zero),
        CanonExpr::Str(s) => DeepCryptoExpr::Const(DeepCryptoConst::Sym(s.clone())),
        CanonExpr::Var(v) => DeepCryptoExpr::Var(v.clone()),
        CanonExpr::Unary { op, expr } => {
            let inner = lower_canon_expr_to_crypto_expr(expr);
            let cop = match op {
                CanonUnaryOp::Neg => DeepCryptoUnOp::Neg,
                CanonUnaryOp::BitNot | CanonUnaryOp::Not => DeepCryptoUnOp::BvNot,
            };
            DeepCryptoExpr::UnOp(cop, Box::new(inner))
        }
        CanonExpr::Binary { op, lhs, rhs } => {
            let l = lower_canon_expr_to_crypto_expr(lhs);
            let r = lower_canon_expr_to_crypto_expr(rhs);
            let cop = match op {
                CanonBinOp::Xor => Some(DeepCryptoBinOp::Xor),
                CanonBinOp::BitAnd | CanonBinOp::And => Some(DeepCryptoBinOp::BvAnd),
                CanonBinOp::BitOr | CanonBinOp::Or => Some(DeepCryptoBinOp::BvOr),
                CanonBinOp::Add => Some(DeepCryptoBinOp::ModAdd),
                CanonBinOp::Sub => Some(DeepCryptoBinOp::ModSub),
                CanonBinOp::Mul => Some(DeepCryptoBinOp::ModMul),
                CanonBinOp::Pow => Some(DeepCryptoBinOp::Gexp),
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
                .map(lower_canon_expr_to_crypto_expr)
                .collect();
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
        CanonExpr::Tuple(xs) => DeepCryptoExpr::App(
            "tuple".to_string(),
            xs.iter().map(lower_canon_expr_to_crypto_expr).collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => DeepCryptoExpr::App(
            "ite".to_string(),
            vec![
                lower_canon_expr_to_crypto_expr(cond),
                lower_canon_expr_to_crypto_expr(then_expr),
                lower_canon_expr_to_crypto_expr(else_expr),
            ],
        ),
        CanonExpr::Lambda { params, body } => {
            let mut args: Vec<DeepCryptoExpr> =
                params.iter().map(|p| DeepCryptoExpr::Var(p.clone())).collect();
            args.push(lower_canon_expr_to_crypto_expr(body));
            DeepCryptoExpr::App("lambda".to_string(), args)
        }
    }
}

/// Lower a canonicalized statement sequence directly into a nested deep `CryptoExpr` AST.
/// Pure `Assign` bindings that inline cleanly into a `Sample` body are substituted when
/// matching Lean `CryptoExpr` canonical rule patterns (e.g., `k <-$ BitVec; c = k ^ m; return c`
/// -> `.sample "k" "BitVec" (.binOp .xor (.var "k") (.var "m"))`), while general bindings emit
/// `.letBind`.
pub fn lower_canon_stmts_to_crypto_expr(stmts: &[CanonStmt]) -> DeepCryptoExpr {
    lower_canon_stmts_rec(stmts)
}

fn lower_canon_stmts_rec(stmts: &[CanonStmt]) -> DeepCryptoExpr {
    let Some((first, rest)) = stmts.split_first() else {
        return DeepCryptoExpr::Const(DeepCryptoConst::Zero);
    };
    match first {
        CanonStmt::Return(e) => e
            .as_ref()
            .map(lower_canon_expr_to_crypto_expr)
            .unwrap_or(DeepCryptoExpr::Const(DeepCryptoConst::Zero)),
        CanonStmt::Assign { var, rhs } => {
            let r = lower_canon_expr_to_crypto_expr(rhs);
            let b = lower_canon_stmts_rec(rest);
            // Inline single-use pure local assignments right before a return so OTP/DDH/masking
            // expressions lower directly to the canonical `CryptoExpr` form.
            if count_var_uses(&b, var) <= 1 && is_pure_expr(rhs) {
                b.subst_var(var, &r)
            } else {
                DeepCryptoExpr::LetBind(var.clone(), Box::new(r), Box::new(b))
            }
        }
        CanonStmt::Sample { var, dist } => {
            let dist_name = normalize_canon_dist(dist);
            let b = lower_canon_stmts_rec(rest);
            DeepCryptoExpr::Sample(var.clone(), dist_name, Box::new(b))
        }
        CanonStmt::Verify { cond, .. } => {
            let c = lower_canon_expr_to_crypto_expr(cond);
            let b = lower_canon_stmts_rec(rest);
            DeepCryptoExpr::App("verify".to_string(), vec![c, b])
        }
        CanonStmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = lower_canon_expr_to_crypto_expr(cond);
            let t = lower_canon_stmts_rec(then_branch);
            let e = lower_canon_stmts_rec(else_branch);
            let branch_expr = DeepCryptoExpr::App("ite".to_string(), vec![c, t, e]);
            if rest.is_empty() {
                branch_expr
            } else {
                DeepCryptoExpr::App("seq".to_string(), vec![branch_expr, lower_canon_stmts_rec(rest)])
            }
        }
        CanonStmt::For { var, iter, body } => {
            let it = lower_canon_expr_to_crypto_expr(iter);
            let bd = lower_canon_stmts_rec(body);
            let loop_expr =
                DeepCryptoExpr::App("for".to_string(), vec![DeepCryptoExpr::Var(var.clone()), it, bd]);
            if rest.is_empty() {
                loop_expr
            } else {
                DeepCryptoExpr::App("seq".to_string(), vec![loop_expr, lower_canon_stmts_rec(rest)])
            }
        }
        CanonStmt::While { cond, body, .. } => {
            let c = lower_canon_expr_to_crypto_expr(cond);
            let bd = lower_canon_stmts_rec(body);
            let loop_expr = DeepCryptoExpr::App("while".to_string(), vec![c, bd]);
            if rest.is_empty() {
                loop_expr
            } else {
                DeepCryptoExpr::App("seq".to_string(), vec![loop_expr, lower_canon_stmts_rec(rest)])
            }
        }
        CanonStmt::Send { to, msg } => {
            let m = lower_canon_expr_to_crypto_expr(msg);
            let send_expr = DeepCryptoExpr::App(
                "send".to_string(),
                vec![DeepCryptoExpr::Const(DeepCryptoConst::Sym(to.clone())), m],
            );
            if rest.is_empty() {
                send_expr
            } else {
                DeepCryptoExpr::App("seq".to_string(), vec![send_expr, lower_canon_stmts_rec(rest)])
            }
        }
        CanonStmt::EffectExpr(e) => {
            let ex = lower_canon_expr_to_crypto_expr(e);
            if rest.is_empty() {
                ex
            } else {
                DeepCryptoExpr::App("seq".to_string(), vec![ex, lower_canon_stmts_rec(rest)])
            }
        }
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
        DeepCryptoExpr::App(_, args) => args.iter().map(|a| count_var_uses(a, var)).sum(),
    }
}

fn normalize_canon_dist(dist: &CanonExpr) -> String {
    match dist {
        CanonExpr::Var(s) => normalize_sample_dist(s),
        CanonExpr::Call { callee, .. } => {
            let low = callee.to_ascii_lowercase();
            if low == "bits" || low == "bitvec" || low == "uniform" {
                "BitVec".to_string()
            } else if low == "zmod" || low == "zq" || low == "z_q" {
                "ZMod".to_string()
            } else {
                callee.clone()
            }
        }
        _ => "BitVec".to_string(),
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
    },
}

/// Normalize binder names inside `Sample` nodes to match `CryptoExpr.lean` rule templates
/// (`k` for BitVec/ZMod OTP/add masking, `r` for `gexp` blinding) when comparing via e-graph.
fn normalize_sample_binders_for_rewrite(expr: &DeepCryptoExpr) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Sample(var, dist, body) => {
            let nb = normalize_sample_binders_for_rewrite(body);
            let target_var = match (&nb, dist.as_str()) {
                (DeepCryptoExpr::BinOp(DeepCryptoBinOp::Gexp, _, _), _) => "r",
                _ => "k",
            };
            if var == target_var || nb.has_any_var(target_var) {
                DeepCryptoExpr::Sample(var.clone(), dist.clone(), Box::new(nb))
            } else {
                let renamed = nb.subst_var(var, &DeepCryptoExpr::Var(target_var.to_string()));
                DeepCryptoExpr::Sample(target_var.to_string(), dist.clone(), Box::new(renamed))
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

/// Automatically check semantic equivalence of two adjacent `.oven` game ASTs by:
/// 1. Canonicalizing both game ASTs (alpha-renaming, dead pure assign elim, independent commuting, branch norm).
/// 2. Checking structural equality of canonicalized games / lowered `DeepCryptoExpr`s.
/// 3. Lowering to `CryptoLang` S-exprs and running `proofoven_rewrite::prove_equiv` + `replay_trace`.
pub fn check_adjacent_games_equiv(
    g1: &[Spanned<Stmt>],
    g2: &[Spanned<Stmt>],
) -> GameEquivResult {
    let c1 = canonicalize_game_stmts(g1);
    let c2 = canonicalize_game_stmts(g2);
    let e1 = normalize_sample_binders_for_rewrite(&lower_canon_stmts_to_crypto_expr(&c1));
    let e2 = normalize_sample_binders_for_rewrite(&lower_canon_stmts_to_crypto_expr(&c2));

    if c1 == c2 || e1 == e2 {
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
            Err(err) => GameEquivResult::NotEquivalent {
                lhs_expr: e1,
                rhs_expr: e2,
                reason: format!("rewrite trace replay failed: {err}"),
            },
        },
        EquivOutcome::NotEquivalent { reason } => GameEquivResult::NotEquivalent {
            lhs_expr: e1,
            rhs_expr: e2,
            reason,
        },
        EquivOutcome::BudgetExhausted { reason, .. } => GameEquivResult::NotEquivalent {
            lhs_expr: e1,
            rhs_expr: e2,
            reason: format!("rewrite budget exhausted: {reason}"),
        },
        EquivOutcome::SideConditionRejected { code, reason, .. } => GameEquivResult::NotEquivalent {
            lhs_expr: e1,
            rhs_expr: e2,
            reason: format!("side-condition rejected ({code}): {reason}"),
        },
    }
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
  k <-$ BitVec
  c = k xor m
  return c

game Ideal_OTP:
  r <-$ BitVec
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
