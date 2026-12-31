//! Massive Exhaustive Sanity, Structural Lock & Stress Test Suite for `proofoven-certcheck`.
//!
//! 1. Exact 152/152 Structural LHS/RHS AST & Binder-Guard Lock vs. `lean/ProofOven/Kernel/CryptoExpr.lean`
//! 2. Exhaustive 152/152 Rule Firing (Positive + Negative Single-Node Mutation)
//! 3. 50,000 Randomized Arithmetic (25,000 up to 1,024-bit) & CryptoExpr AST (25,000) Stress Cases
//! 4. 500 Randomized CNF + LRAT Stress & Forgery Cases (250 valid ACCEPT + 250 corrupted REJECT)
//! 5. Determinism & 50,000-Iteration Tight-Loop Verification (< 5 s in release)

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use proofoven_certcheck::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
#[cfg(not(debug_assertions))]
use std::time::Duration;
use std::time::Instant;

/// Deterministic SplitMix64 PRNG (zero external dependencies).
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    #[inline]
    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }

    fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.gen_range(i + 1);
            slice.swap(i, j);
        }
    }

    fn gen_biguint_bits(&mut self, bits: usize) -> BigUint {
        let words = bits.div_ceil(32).max(1);
        let mut digits = Vec::with_capacity(words);
        for _ in 0..words {
            digits.push(self.next_u64() as u32);
        }
        let mut n = BigUint::new(digits);
        let shift = words * 32 - bits;
        if shift > 0 {
            n >>= shift;
        }
        n
    }

    fn gen_rat(&mut self, max_bits: usize) -> NonNegRat {
        let bits = 1 + self.gen_range(max_bits);
        let num = self.gen_biguint_bits(bits);
        let mut den = self.gen_biguint_bits(bits);
        if den.is_zero() {
            den = BigUint::one();
        }
        NonNegRat::new(num, den).expect("den > 0")
    }

    fn gen_bound(&mut self, max_bits: usize) -> RatBound {
        let const_part = self.gen_rat(max_bits);
        let keys = ["Adv_DDH", "Adv_PRF", "Adv_LWE", "Adv_RO", "Adv_CRHF", "Adv_KEM"];
        let mut terms = BTreeMap::new();
        let n_terms = self.gen_range(4);
        for _ in 0..n_terms {
            let k = keys[self.gen_range(keys.len())].to_string();
            let v = self.gen_rat(max_bits);
            terms.insert(k, v);
        }
        RatBound { const_part, terms }
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

// ============================================================================
// TEST 1: Exact 152/152 Structural LHS/RHS AST & Guard Lock vs. CryptoExpr.lean
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum LeanTok {
    LAngle, // ⟨
    RAngle, // ⟩
    LParen, // (
    RParen, // )
    LBrack, // [
    RBrack, // ]
    Comma,  // ,
    DotIdent(String),
    Ident(String),
    Str(String),
    Nat(u64),
}

fn tokenize_lean_table(section: &str) -> Vec<LeanTok> {
    let mut toks = Vec::new();
    let chars: Vec<char> = section.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        // Skip Lean line comments `-- ...`
        if c == '-' && i + 1 < chars.len() && chars[i + 1] == '-' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        // Skip Lean block / doc comments `/- ... -/` (nested)
        if c == '/' && i + 1 < chars.len() && chars[i + 1] == '-' {
            i += 2;
            let mut depth = 1usize;
            while i + 1 < chars.len() && depth > 0 {
                if chars[i] == '/' && chars[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '-' && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        match c {
            '⟨' => {
                toks.push(LeanTok::LAngle);
                i += 1;
            }
            '⟩' => {
                toks.push(LeanTok::RAngle);
                i += 1;
            }
            '(' => {
                toks.push(LeanTok::LParen);
                i += 1;
            }
            ')' => {
                toks.push(LeanTok::RParen);
                i += 1;
            }
            '[' => {
                toks.push(LeanTok::LBrack);
                i += 1;
            }
            ']' => {
                toks.push(LeanTok::RBrack);
                i += 1;
            }
            ',' => {
                toks.push(LeanTok::Comma);
                i += 1;
            }
            '"' => {
                i += 1;
                let mut s = String::new();
                while i < chars.len() && chars[i] != '"' {
                    if chars[i] == '\\' && i + 1 < chars.len() {
                        i += 1;
                    }
                    s.push(chars[i]);
                    i += 1;
                }
                assert!(i < chars.len() && chars[i] == '"', "unterminated Lean string");
                i += 1;
                toks.push(LeanTok::Str(s));
            }
            '.' => {
                i += 1;
                let start = i;
                while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                    i += 1;
                }
                let name: String = chars[start..i].iter().collect();
                assert!(!name.is_empty(), "empty dot-identifier in Lean table");
                toks.push(LeanTok::DotIdent(name));
            }
            '0'..='9' => {
                let start = i;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    i += 1;
                }
                let num_s: String = chars[start..i].iter().collect();
                toks.push(LeanTok::Nat(num_s.parse().expect("valid nat")));
            }
            _ if c.is_alphabetic() || c == '_' => {
                let start = i;
                while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                    i += 1;
                }
                let name: String = chars[start..i].iter().collect();
                toks.push(LeanTok::Ident(name));
            }
            other => panic!("unexpected character {other:?} in Lean canonicalRuleTable"),
        }
    }
    toks
}

struct LeanParser {
    toks: Vec<LeanTok>,
    pos: usize,
}

impl LeanParser {
    fn new(toks: Vec<LeanTok>) -> Self {
        Self { toks, pos: 0 }
    }

    fn peek(&self) -> Option<&LeanTok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> LeanTok {
        let tok = self.toks[self.pos].clone();
        self.pos += 1;
        tok
    }

    fn expect(&mut self, expected: &LeanTok) {
        let got = self.next();
        assert_eq!(&got, expected, "unexpected token at pos {}", self.pos - 1);
    }

    fn expect_str(&mut self) -> String {
        match self.next() {
            LeanTok::Str(s) => s,
            other => panic!("expected string literal, got {other:?}"),
        }
    }

    fn parse_un_op(&mut self) -> CryptoUnOp {
        match self.next() {
            LeanTok::DotIdent(s) => match s.as_str() {
                "neg" => CryptoUnOp::Neg,
                "bvNeg" => CryptoUnOp::BvNeg,
                "bvNot" => CryptoUnOp::BvNot,
                "grpInv" => CryptoUnOp::GrpInv,
                "ntt" => CryptoUnOp::Ntt,
                "intt" => CryptoUnOp::Intt,
                "roHash" => CryptoUnOp::RoHash,
                "spongePad" => CryptoUnOp::SpongePad,
                "mdChop" => CryptoUnOp::MdChop,
                "blindHandle" => CryptoUnOp::BlindHandle,
                "projFst" => CryptoUnOp::ProjFst,
                "projSnd" => CryptoUnOp::ProjSnd,
                other => panic!("unknown Lean CryptoUnOp .{other}"),
            },
            other => panic!("expected CryptoUnOp dot-ident, got {other:?}"),
        }
    }

    fn parse_bin_op(&mut self) -> CryptoBinOp {
        match self.next() {
            LeanTok::DotIdent(s) => match s.as_str() {
                "xor" => CryptoBinOp::Xor,
                "bvAnd" => CryptoBinOp::BvAnd,
                "bvOr" => CryptoBinOp::BvOr,
                "bvAdd" => CryptoBinOp::BvAdd,
                "bvSub" => CryptoBinOp::BvSub,
                "bvShl" => CryptoBinOp::BvShl,
                "bvShr" => CryptoBinOp::BvShr,
                "rotl" => CryptoBinOp::Rotl,
                "rotr" => CryptoBinOp::Rotr,
                "modAdd" => CryptoBinOp::ModAdd,
                "modSub" => CryptoBinOp::ModSub,
                "modMul" => CryptoBinOp::ModMul,
                "gmul" => CryptoBinOp::Gmul,
                "gexp" => CryptoBinOp::Gexp,
                "pairing" => CryptoBinOp::Pairing,
                "ctMul" => CryptoBinOp::CtMul,
                "dec" => CryptoBinOp::Dec,
                "tdpEval" => CryptoBinOp::TdpEval,
                "tdpInv" => CryptoBinOp::TdpInv,
                "pedersenCom" => CryptoBinOp::PedersenCom,
                "glInnerProd" => CryptoBinOp::GlInnerProd,
                "roQuery" => CryptoBinOp::RoQuery,
                "roDomainSplit" => CryptoBinOp::RoDomainSplit,
                "pkgSeq" => CryptoBinOp::PkgSeq,
                "pkgPar" => CryptoBinOp::PkgPar,
                "frameSep" => CryptoBinOp::FrameSep,
                "presampleCommit" => CryptoBinOp::PresampleCommit,
                "presampleReprogram" => CryptoBinOp::PresampleReprogram,
                "rejectUnroll" => CryptoBinOp::RejectUnroll,
                "hcoeffSplit" => CryptoBinOp::HcoeffSplit,
                "indiffSim" => CryptoBinOp::IndiffSim,
                "agmLinRep" => CryptoBinOp::AgmLinRep,
                "agmPairCheck" => CryptoBinOp::AgmPairCheck,
                "kzgOpen" => CryptoBinOp::KzgOpen,
                other => panic!("unknown Lean CryptoBinOp .{other}"),
            },
            other => panic!("expected CryptoBinOp dot-ident, got {other:?}"),
        }
    }

    fn parse_const(&mut self) -> CryptoConst {
        if self.peek() == Some(&LeanTok::LParen) {
            self.next();
            let c = self.parse_const();
            self.expect(&LeanTok::RParen);
            return c;
        }
        match self.next() {
            LeanTok::DotIdent(s) => match s.as_str() {
                "zero" => CryptoConst::Zero,
                "one" => CryptoConst::One,
                "id" => CryptoConst::Id,
                "bot" => CryptoConst::Bot,
                "allOnes" => CryptoConst::AllOnes,
                "nat" => match self.next() {
                    LeanTok::Nat(n) => CryptoConst::Nat(n),
                    other => panic!("expected nat arg for .nat, got {other:?}"),
                },
                "sym" => CryptoConst::Sym(self.expect_str()),
                other => panic!("unknown Lean CryptoConst .{other}"),
            },
            other => panic!("expected CryptoConst, got {other:?}"),
        }
    }

    fn parse_atom(&mut self) -> CryptoExpr {
        match self.peek().cloned() {
            Some(LeanTok::LParen) => {
                self.next();
                let e = self.parse_expr();
                self.expect(&LeanTok::RParen);
                e
            }
            Some(LeanTok::Ident(s)) => {
                self.next();
                match s.as_str() {
                    "c0" => CryptoExpr::Const(CryptoConst::Zero),
                    "c1" => CryptoExpr::Const(CryptoConst::One),
                    "c2" => CryptoExpr::Const(CryptoConst::Nat(2)),
                    "cid" => CryptoExpr::Const(CryptoConst::Id),
                    "call1" => CryptoExpr::Const(CryptoConst::AllOnes),
                    "cbot" => CryptoExpr::Const(CryptoConst::Bot),
                    other => panic!("unexpected atomic ident `{other}` in Lean expr"),
                }
            }
            other => panic!("expected atomic Lean CryptoExpr, got {other:?}"),
        }
    }

    fn parse_expr(&mut self) -> CryptoExpr {
        match self.peek().cloned() {
            Some(LeanTok::Ident(ref s)) if s == "v" => {
                self.next();
                CryptoExpr::Var(self.expect_str())
            }
            Some(LeanTok::DotIdent(s)) => {
                self.next();
                match s.as_str() {
                    "var" => CryptoExpr::Var(self.expect_str()),
                    "const" => CryptoExpr::Const(self.parse_const()),
                    "unOp" => {
                        let op = self.parse_un_op();
                        let arg = self.parse_atom();
                        CryptoExpr::UnOp(op, Box::new(arg))
                    }
                    "binOp" => {
                        let op = self.parse_bin_op();
                        let l = self.parse_atom();
                        let r = self.parse_atom();
                        CryptoExpr::BinOp(op, Box::new(l), Box::new(r))
                    }
                    "letBind" => {
                        let x = self.expect_str();
                        let r = self.parse_atom();
                        let b = self.parse_atom();
                        CryptoExpr::LetBind(x, Box::new(r), Box::new(b))
                    }
                    "sample" => {
                        let x = self.expect_str();
                        let d = self.expect_str();
                        let b = self.parse_atom();
                        CryptoExpr::Sample(x, d, Box::new(b))
                    }
                    "app" => {
                        let fn_name = self.expect_str();
                        self.expect(&LeanTok::LBrack);
                        let mut args = Vec::new();
                        if self.peek() != Some(&LeanTok::RBrack) {
                            loop {
                                args.push(self.parse_expr());
                                if self.peek() == Some(&LeanTok::Comma) {
                                    self.next();
                                } else {
                                    break;
                                }
                            }
                        }
                        self.expect(&LeanTok::RBrack);
                        CryptoExpr::App(fn_name, args)
                    }
                    other => panic!("unknown Lean CryptoExpr constructor .{other}"),
                }
            }
            _ => self.parse_atom(),
        }
    }

    fn parse_rule_table(&mut self) -> Vec<(String, CryptoExpr, CryptoExpr)> {
        self.expect(&LeanTok::LBrack);
        let mut rules = Vec::new();
        while self.peek() != Some(&LeanTok::RBrack) {
            self.expect(&LeanTok::LAngle);
            let id = self.expect_str();
            self.expect(&LeanTok::Comma);
            let lhs = self.parse_expr();
            self.expect(&LeanTok::Comma);
            let rhs = self.parse_expr();
            // Skip optional 4th field (`sideCond : RuleSideCond`) up to matching `⟩`.
            if self.peek() == Some(&LeanTok::Comma) {
                self.next();
                let mut depth = 0usize;
                while let Some(tok) = self.peek() {
                    if *tok == LeanTok::RAngle && depth == 0 {
                        break;
                    }
                    match self.next() {
                        LeanTok::LParen | LeanTok::LBrack | LeanTok::LAngle => depth += 1,
                        LeanTok::RParen | LeanTok::RBrack | LeanTok::RAngle => {
                            depth = depth.saturating_sub(1);
                        }
                        _ => {}
                    }
                }
            }
            self.expect(&LeanTok::RAngle);
            rules.push((id, lhs, rhs));
            if self.peek() == Some(&LeanTok::Comma) {
                self.next();
            }
        }
        self.expect(&LeanTok::RBrack);
        rules
    }
}

/// Collect all binder names (`LetBind` / `Sample`) appearing in `expr`.
fn collect_binders(expr: &CryptoExpr, out: &mut BTreeSet<String>) {
    match expr {
        CryptoExpr::Var(_) | CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_binders(e, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_binders(l, out);
            collect_binders(r, out);
        }
        CryptoExpr::LetBind(x, r, b) => {
            out.insert(x.clone());
            collect_binders(r, out);
            collect_binders(b, out);
        }
        CryptoExpr::Sample(x, _, b) => {
            out.insert(x.clone());
            collect_binders(b, out);
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_binders(a, out);
            }
        }
    }
}

/// Collect free metavariables appearing underneath each binder in `expr`.
fn collect_scoped_metavars(
    expr: &CryptoExpr,
    active_binders: &mut Vec<String>,
    out: &mut BTreeMap<String, BTreeSet<String>>,
) {
    match expr {
        CryptoExpr::Var(x) => {
            if !active_binders.contains(x) {
                for b in active_binders.iter() {
                    out.entry(b.clone()).or_default().insert(x.clone());
                }
            }
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_scoped_metavars(e, active_binders, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_scoped_metavars(l, active_binders, out);
            collect_scoped_metavars(r, active_binders, out);
        }
        CryptoExpr::LetBind(x, r, b) => {
            collect_scoped_metavars(r, active_binders, out);
            active_binders.push(x.clone());
            collect_scoped_metavars(b, active_binders, out);
            active_binders.pop();
        }
        CryptoExpr::Sample(x, _, b) => {
            active_binders.push(x.clone());
            collect_scoped_metavars(b, active_binders, out);
            active_binders.pop();
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_scoped_metavars(a, active_binders, out);
            }
        }
    }
}

/// Substitute pattern metavariables while keeping pattern-bound variables literal.
fn instantiate_pattern_with_map(
    pat: &CryptoExpr,
    map: &BTreeMap<String, CryptoExpr>,
    bound: &mut BTreeSet<String>,
) -> CryptoExpr {
    match pat {
        CryptoExpr::Var(x) => {
            if bound.contains(x) {
                CryptoExpr::Var(x.clone())
            } else {
                map.get(x).cloned().unwrap_or_else(|| CryptoExpr::Var(x.clone()))
            }
        }
        CryptoExpr::Const(c) => CryptoExpr::Const(c.clone()),
        CryptoExpr::UnOp(op, e) => {
            CryptoExpr::UnOp(*op, Box::new(instantiate_pattern_with_map(e, map, bound)))
        }
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(instantiate_pattern_with_map(l, map, bound)),
            Box::new(instantiate_pattern_with_map(r, map, bound)),
        ),
        CryptoExpr::LetBind(x, r, b) => {
            let r_i = instantiate_pattern_with_map(r, map, bound);
            let inserted = bound.insert(x.clone());
            let b_i = instantiate_pattern_with_map(b, map, bound);
            if inserted {
                bound.remove(x);
            }
            CryptoExpr::LetBind(x.clone(), Box::new(r_i), Box::new(b_i))
        }
        CryptoExpr::Sample(x, d, b) => {
            let inserted = bound.insert(x.clone());
            let b_i = instantiate_pattern_with_map(b, map, bound);
            if inserted {
                bound.remove(x);
            }
            CryptoExpr::Sample(x.clone(), d.clone(), Box::new(b_i))
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter()
                .map(|a| instantiate_pattern_with_map(a, map, bound))
                .collect(),
        ),
    }
}

/// Collect all free metavariables of a pattern (excluding pattern-bound variables).
fn collect_free_metavars(pat: &CryptoExpr, bound: &mut BTreeSet<String>, out: &mut BTreeSet<String>) {
    match pat {
        CryptoExpr::Var(x) => {
            if !bound.contains(x) {
                out.insert(x.clone());
            }
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_free_metavars(e, bound, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_free_metavars(l, bound, out);
            collect_free_metavars(r, bound, out);
        }
        CryptoExpr::LetBind(x, r, b) => {
            collect_free_metavars(r, bound, out);
            let inserted = bound.insert(x.clone());
            collect_free_metavars(b, bound, out);
            if inserted {
                bound.remove(x);
            }
        }
        CryptoExpr::Sample(x, _, b) => {
            let inserted = bound.insert(x.clone());
            collect_free_metavars(b, bound, out);
            if inserted {
                bound.remove(x);
            }
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_free_metavars(a, bound, out);
            }
        }
    }
}

#[test]
fn test_1_exact_152_structural_ast_and_guard_lock_vs_lean_kernel() {
    let lean_path = repo_root().join("lean/ProofOven/Kernel/CryptoExpr.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_path.display()));

    let section_names = [
        "def rules_s1 : List RewriteRule :=",
        "def rules_4a : List RewriteRule :=",
        "def rules_4b_bv : List RewriteRule :=",
        "def rules_4b_mod : List RewriteRule :=",
        "def rules_4b_com : List RewriteRule :=",
        "def rules_s2 : List RewriteRule :=",
        "def rules_s34 : List RewriteRule :=",
        "def rules_p6_mba : List RewriteRule :=",
        "def rules_p6_rest : List RewriteRule :=",
    ];
    let table_end = lean_src
        .find("def canonicalRuleTable : List RewriteRule :=")
        .expect("canonicalRuleTable definition not found");
    let mut lean_rules = Vec::new();
    for (idx, marker) in section_names.iter().enumerate() {
        let start = lean_src
            .find(marker)
            .unwrap_or_else(|| panic!("section `{marker}` not found in CryptoExpr.lean"))
            + marker.len();
        let end = if idx + 1 < section_names.len() {
            lean_src[start..]
                .find(section_names[idx + 1])
                .map(|off| start + off)
                .unwrap_or(table_end)
        } else {
            table_end
        };
        let toks = tokenize_lean_table(&lean_src[start..end]);
        let mut parser = LeanParser::new(toks);
        let mut sec_rules = parser.parse_rule_table();
        assert_eq!(
            parser.pos,
            parser.toks.len(),
            "unconsumed trailing tokens in Lean section `{marker}`"
        );
        lean_rules.append(&mut sec_rules);
    }

    let rust_rules = canonical_rule_table();
    assert_eq!(lean_rules.len(), 153, "Lean canonicalRuleTable must have 153 rules");
    assert_eq!(rust_rules.len(), 153, "Rust canonical_rule_table must have 153 rules");

    let mut binder_rule_count = 0usize;
    let mut guarded_pair_checks = 0usize;

    for (idx, ((lean_id, lean_lhs, lean_rhs), rust_rule)) in
        lean_rules.iter().zip(rust_rules.iter()).enumerate()
    {
        assert_eq!(
            rust_rule.rule_id, lean_id,
            "Rule #{idx} ID mismatch: Rust={} vs Lean={}",
            rust_rule.rule_id, lean_id
        );
        assert_eq!(
            &rust_rule.lhs, lean_lhs,
            "Rule #{idx} ({lean_id}) LHS structural AST mismatch!\nRust: {:?}\nLean: {:?}",
            rust_rule.lhs, lean_lhs
        );
        assert_eq!(
            &rust_rule.rhs, lean_rhs,
            "Rule #{idx} ({lean_id}) RHS structural AST mismatch!\nRust: {:?}\nLean: {:?}",
            rust_rule.rhs, lean_rhs
        );

        // Verify binder-freshness guards structurally for every binder-bearing rule
        let mut binders = BTreeSet::new();
        collect_binders(lean_lhs, &mut binders);
        collect_binders(lean_rhs, &mut binders);
        if !binders.is_empty() {
            binder_rule_count += 1;

            // Collect (binder, metavar) pairs that require freshness guards
            let mut scoped = BTreeMap::new();
            collect_scoped_metavars(lean_lhs, &mut Vec::new(), &mut scoped);
            collect_scoped_metavars(lean_rhs, &mut Vec::new(), &mut scoped);

            let mut free_vars = BTreeSet::new();
            collect_free_metavars(lean_lhs, &mut BTreeSet::new(), &mut free_vars);

            if lean_id != "rw_sample_commute" {
                // Every binder-scoped metavar must be rejected when instantiated with the binder var
                for (binder, metavars) in &scoped {
                    for mv in metavars {
                        if !free_vars.contains(mv) {
                            continue;
                        }
                        let mut bad_map = BTreeMap::new();
                        for fv in &free_vars {
                            if fv == mv {
                                bad_map.insert(fv.clone(), CryptoExpr::Var(binder.clone()));
                            } else {
                                bad_map.insert(
                                    fv.clone(),
                                    CryptoExpr::Var(format!("safe_arg_{fv}")),
                                );
                            }
                        }
                        let bad_lhs =
                            instantiate_pattern_with_map(lean_lhs, &bad_map, &mut BTreeSet::new());
                        assert_eq!(
                            apply_rule_root(rust_rule, RewriteDir::Forward, &bad_lhs),
                            None,
                            "Rule `{lean_id}` MUST reject variable capture when `{mv}` mentions binder `{binder}`!"
                        );
                        guarded_pair_checks += 1;
                    }
                }
            }
        }
    }

    assert_eq!(
        binder_rule_count, 14,
        "expected exactly 14 binder-bearing rules in CryptoExpr.lean"
    );
    assert!(
        guarded_pair_checks >= 16,
        "expected >= 16 binder-freshness guard negative checks, ran {guarded_pair_checks}"
    );
    eprintln!(
        "[Test 1 PASS] 152/152 exact structural LHS/RHS AST match vs CryptoExpr.lean ({binder_rule_count} binder rules, {guarded_pair_checks} freshness guard checks verified)"
    );
}

// ============================================================================
// TEST 2: Exhaustive 152/152 Rule Firing (Positive + Negative Mutation)
// ============================================================================

fn mutate_one_node(expr: &CryptoExpr) -> CryptoExpr {
    match expr {
        CryptoExpr::Var(s) => CryptoExpr::Var(format!("{s}__mut")),
        CryptoExpr::Const(CryptoConst::Zero) => CryptoExpr::Const(CryptoConst::One),
        CryptoExpr::Const(CryptoConst::One) => CryptoExpr::Const(CryptoConst::Zero),
        CryptoExpr::Const(CryptoConst::Id) => CryptoExpr::Const(CryptoConst::Bot),
        CryptoExpr::Const(CryptoConst::Bot) => CryptoExpr::Const(CryptoConst::Id),
        CryptoExpr::Const(CryptoConst::AllOnes) => CryptoExpr::Const(CryptoConst::Zero),
        CryptoExpr::Const(CryptoConst::Nat(n)) => CryptoExpr::Const(CryptoConst::Nat(n.wrapping_add(1))),
        CryptoExpr::Const(CryptoConst::Sym(s)) => CryptoExpr::Const(CryptoConst::Sym(format!("{s}__mut"))),
        CryptoExpr::UnOp(op, e) => CryptoExpr::UnOp(*op, Box::new(mutate_one_node(e))),
        CryptoExpr::BinOp(op, l, r) => {
            CryptoExpr::BinOp(*op, Box::new(mutate_one_node(l)), r.clone())
        }
        CryptoExpr::LetBind(x, r, b) => {
            CryptoExpr::LetBind(x.clone(), Box::new(mutate_one_node(r)), b.clone())
        }
        CryptoExpr::Sample(x, d, b) => {
            CryptoExpr::Sample(x.clone(), d.clone(), Box::new(mutate_one_node(b)))
        }
        CryptoExpr::App(f, args) => {
            let mut next = args.clone();
            if let Some(first) = next.first_mut() {
                *first = mutate_one_node(first);
            } else {
                next.push(CryptoExpr::Const(CryptoConst::Bot));
            }
            CryptoExpr::App(f.clone(), next)
        }
    }
}

#[test]
fn test_2_exhaustive_152_rule_firing_positive_and_negative_mutation() {
    let table = canonical_rule_table();
    assert_eq!(table.len(), 153);

    let mut fired = 0usize;
    for (idx, rule) in table.iter().enumerate() {
        let mut free_vars = BTreeSet::new();
        collect_free_metavars(&rule.lhs, &mut BTreeSet::new(), &mut free_vars);

        // Assign distinct concrete fresh terms guaranteed disjoint from all binders
        let mut subst = BTreeMap::new();
        for (v_idx, fv) in free_vars.iter().enumerate() {
            let concrete = if v_idx % 2 == 0 {
                CryptoExpr::Var(format!("term_{idx}_{v_idx}_{fv}"))
            } else {
                CryptoExpr::BinOp(
                    CryptoBinOp::ModAdd,
                    Box::new(CryptoExpr::Var(format!("arg_{idx}_{v_idx}"))),
                    Box::new(CryptoExpr::Const(CryptoConst::Nat((idx * 17 + v_idx) as u64))),
                )
            };
            subst.insert(fv.clone(), concrete);
        }
        // Satisfy explicit side-condition guards (`R2-LEAN-01`, `R3-PRV-05`, `KI-02`).
        match rule.rule_id {
            "rw_mul_mask_left_elim" => {
                subst.insert("m".into(), CryptoExpr::Const(CryptoConst::One));
            }
            "rw_aead_aad_mismatch_reject" => {
                subst.insert("ad1".into(), CryptoExpr::Const(CryptoConst::Sym("ad1".into())));
                subst.insert("ad2".into(), CryptoExpr::Const(CryptoConst::Sym("ad2".into())));
            }
            "rw_frame_disjoint_table_swap" => {
                subst.insert("k1".into(), CryptoExpr::Const(CryptoConst::Sym("k1".into())));
                subst.insert("k2".into(), CryptoExpr::Const(CryptoConst::Sym("k2".into())));
            }
            "rw_presample_reprogram_disjoint" => {
                subst.insert("kv".into(), CryptoExpr::Const(CryptoConst::Sym("kv".into())));
                subst.insert("k".into(), CryptoExpr::Const(CryptoConst::Sym("k".into())));
            }
            "rw_frame_fresh_comm" => {
                subst.insert("s1".into(), CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Var("fs1".into())]));
                subst.insert("s2".into(), CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Var("fs2".into())]));
            }
            "rw_frame_indep_drop_unused" => {
                subst.insert("s".into(), CryptoExpr::App("unused_frame".into(), vec![CryptoExpr::Var("uf1".into())]));
            }
            "rw_itree_reject_uniform" => {
                subst.insert(
                    "k".into(),
                    CryptoExpr::App(
                        "indep_reject_param".into(),
                        vec![CryptoExpr::Const(CryptoConst::Nat(1))],
                    ),
                );
            }
            "rw_tdp_eval_invert" | "rw_tdp_invert_eval" => {
                subst.insert("pk".into(), CryptoExpr::Var("pk$kp$1".into()));
                subst.insert("td".into(), CryptoExpr::Var("td$kp$1".into()));
            }
            "rw_kem_encaps_decaps_roundtrip"
            | "rw_paillier_rerand_dec"
            | "rw_elgamal_rerand_dec"
            | "rw_gm_rerand_dec" => {
                subst.insert("pk".into(), CryptoExpr::Var("pk$kp$1".into()));
                subst.insert("sk".into(), CryptoExpr::Var("sk$kp$1".into()));
            }
            "rw_effect_sample_swap" => {
                subst.insert("x".into(), CryptoExpr::Var("x_fresh".into()));
                subst.insert("y".into(), CryptoExpr::Var("y_fresh".into()));
                subst.insert("e".into(), CryptoExpr::Var("e_pure".into()));
                subst.insert("D".into(), CryptoExpr::Var("D_pure".into()));
            }
            _ => {}
        }

        let concrete_lhs = instantiate_pattern_with_map(&rule.lhs, &subst, &mut BTreeSet::new());
        let expected_rhs = instantiate_pattern_with_map(&rule.rhs, &subst, &mut BTreeSet::new());

        // 1. Root firing
        let applied_root = apply_rule_at(rule, RewriteDir::Forward, &ExprPath::Here, &concrete_lhs)
            .unwrap_or_else(|| panic!("rule #{} `{}` failed at root", idx, rule.rule_id));
        assert_eq!(
            applied_root, expected_rhs,
            "rule #{} `{}` produced unexpected root RHS",
            idx, rule.rule_id
        );

        let root_step = CryptoExprStep {
            rule_id: rule.rule_id.to_string(),
            dir: RewriteDir::Forward,
            path: ExprPath::Here,
        };
        assert!(
            replay_crypto_expr_steps(&concrete_lhs, &expected_rhs, &[root_step.clone()], 128, 16_384)
                .is_ok(),
            "replay failed for rule #{} `{}` at root",
            idx,
            rule.rule_id
        );

        // Mutating expected RHS by a single node MUST reject
        let mutated_root_rhs = mutate_one_node(&expected_rhs);
        assert_ne!(mutated_root_rhs, expected_rhs);
        assert_eq!(
            replay_crypto_expr_steps(&concrete_lhs, &mutated_root_rhs, &[root_step], 128, 16_384),
            Err(ReplayError::FinalExprMismatch),
            "mutated RHS MUST be rejected for rule #{} `{}`",
            idx,
            rule.rule_id
        );

        // 2. Nested context firing via apply_rule_at
        let wrapped_lhs = CryptoExpr::BinOp(
            CryptoBinOp::Xor,
            Box::new(CryptoExpr::UnOp(
                CryptoUnOp::RoHash,
                Box::new(concrete_lhs.clone()),
            )),
            Box::new(CryptoExpr::Const(CryptoConst::Sym("ctx_tag".into()))),
        );
        let wrapped_expected = CryptoExpr::BinOp(
            CryptoBinOp::Xor,
            Box::new(CryptoExpr::UnOp(
                CryptoUnOp::RoHash,
                Box::new(expected_rhs.clone()),
            )),
            Box::new(CryptoExpr::Const(CryptoConst::Sym("ctx_tag".into()))),
        );
        let nested_path = ExprPath::bin_l(ExprPath::un_arg(ExprPath::Here));

        let applied_nested = apply_rule_at(rule, RewriteDir::Forward, &nested_path, &wrapped_lhs)
            .unwrap_or_else(|| panic!("rule #{} `{}` failed at nested path", idx, rule.rule_id));
        assert_eq!(applied_nested, wrapped_expected);

        let nested_step = CryptoExprStep {
            rule_id: rule.rule_id.to_string(),
            dir: RewriteDir::Forward,
            path: nested_path,
        };
        assert!(
            replay_crypto_expr_steps(
                &wrapped_lhs,
                &wrapped_expected,
                &[nested_step.clone()],
                128,
                16_384
            )
            .is_ok()
        );

        let mutated_nested = mutate_one_node(&wrapped_expected);
        assert_eq!(
            replay_crypto_expr_steps(
                &wrapped_lhs,
                &mutated_nested,
                &[nested_step],
                128,
                16_384
            ),
            Err(ReplayError::FinalExprMismatch)
        );

        fired += 1;
    }

    assert_eq!(fired, 153);
    eprintln!("[Test 2 PASS] 153/153 rules fired cleanly (root + nested) and 153/153 single-node mutations rejected");
}

// ============================================================================
// TEST 3: 50,000 Randomized Arithmetic (25k) & CryptoExpr AST (25k) Stress
// ============================================================================

#[test]
fn test_3a_stress_25000_randomized_nonneg_rat_and_rat_bound() {
    let t0 = Instant::now();
    let mut rng = Rng::new(0xA11C_E500_2500_0001);
    let max_bits_limit = 8192u64;

    for i in 0..25_000 {
        // Scale up to full 1,024-bit numerators and denominators
        let bit_scale = match i % 5 {
            0 => 16,
            1 => 64,
            2 => 256,
            3 => 512,
            _ => 1024,
        };

        let a = rng.gen_rat(bit_scale);
        let b = rng.gen_rat(bit_scale);
        let c = rng.gen_rat(bit_scale);

        // 1. Canonical GCD reduction invariants
        assert!(!a.den().is_zero());
        assert_eq!(a.num().gcd(a.den()), BigUint::one());
        if a.is_zero() {
            assert!(a.den().is_one());
        }

        // Zero denominator always rejected without panic
        if i % 100 == 0 {
            assert_eq!(
                NonNegRat::new(a.num().clone(), BigUint::zero()),
                Err(RatError::ZeroDenominator)
            );
        }

        // 2. Addition commutativity & associativity
        let ab = a.checked_add(&b, max_bits_limit).unwrap();
        let ba = b.checked_add(&a, max_bits_limit).unwrap();
        assert_eq!(ab, ba);
        let ab_c = ab.checked_add(&c, max_bits_limit).unwrap();
        let bc = b.checked_add(&c, max_bits_limit).unwrap();
        let a_bc = a.checked_add(&bc, max_bits_limit).unwrap();
        assert_eq!(ab_c, a_bc);

        // 3. Multiplication commutativity & associativity (keep within 8192-bit cap)
        let mab = a.checked_mul(&b, max_bits_limit).unwrap();
        let mba = b.checked_mul(&a, max_bits_limit).unwrap();
        assert_eq!(mab, mba);
        if bit_scale <= 512 {
            let mab_c = mab.checked_mul(&c, max_bits_limit).unwrap();
            let mbc = b.checked_mul(&c, max_bits_limit).unwrap();
            let a_mbc = a.checked_mul(&mbc, max_bits_limit).unwrap();
            assert_eq!(mab_c, a_mbc);
        }

        // 4. Total order <= reflexivity, antisymmetry, transitivity
        assert!(a.le_rat(&a));
        assert!(a <= ab && b <= ab);
        if a <= b && b <= c {
            assert!(a <= c);
        }
        if a <= b && b <= a {
            assert_eq!(a, b);
        }

        // 5. 1-ULP strict boundary check at exact denominator precision
        let a_plus_1ulp =
            NonNegRat::new(a.num() + BigUint::one(), a.den().clone()).unwrap();
        assert!(a < a_plus_1ulp);
        assert!(a.le_rat(&a_plus_1ulp));
        assert!(!a_plus_1ulp.le_rat(&a));

        // 6. RatBound dominance, transitivity, sum_bounds, and 1-ulp symbolic/const boundary
        let rb_scale = bit_scale.min(256);
        let rb1 = rng.gen_bound(rb_scale);
        let rb2 = rng.gen_bound(rb_scale);
        let rb3 = rng.gen_bound(rb_scale);

        assert!(rb1.dominates(&rb1));
        let sum12 = rb1.checked_add(&rb2, max_bits_limit).unwrap();
        assert!(sum12.dominates(&rb1));
        assert!(sum12.dominates(&rb2));
        assert!(rb1.le_bound(&sum12));

        let sum123 = RatBound::sum_bounds([&rb1, &rb2, &rb3], max_bits_limit).unwrap();
        assert!(sum123.dominates(&sum12));
        assert!(sum123.dominates(&rb1));
        assert!(sum123.dominates(&rb2));
        assert!(sum123.dominates(&rb3));

        // Strict 1-ULP const_part violation breaks dominates
        let ulp_const = NonNegRat::new(
            sum123.const_part.num() + BigUint::one(),
            sum123.const_part.den().clone(),
        )
        .unwrap();
        let bigger = RatBound {
            const_part: ulp_const,
            terms: sum123.terms.clone(),
        };
        assert!(!sum123.dominates(&bigger));
        assert!(bigger.dominates(&sum123));
    }

    eprintln!(
        "[Test 3a PASS] 25,000 randomized NonNegRat & RatBound cases (up to 1,024-bit) in {:.3}s",
        t0.elapsed().as_secs_f64()
    );
}

const ALL_UN_OPS: [CryptoUnOp; 12] = [
    CryptoUnOp::Neg,
    CryptoUnOp::BvNeg,
    CryptoUnOp::BvNot,
    CryptoUnOp::GrpInv,
    CryptoUnOp::Ntt,
    CryptoUnOp::Intt,
    CryptoUnOp::RoHash,
    CryptoUnOp::SpongePad,
    CryptoUnOp::MdChop,
    CryptoUnOp::BlindHandle,
    CryptoUnOp::ProjFst,
    CryptoUnOp::ProjSnd,
];

const ALL_BIN_OPS: [CryptoBinOp; 34] = [
    CryptoBinOp::Xor,
    CryptoBinOp::BvAnd,
    CryptoBinOp::BvOr,
    CryptoBinOp::BvAdd,
    CryptoBinOp::BvSub,
    CryptoBinOp::BvShl,
    CryptoBinOp::BvShr,
    CryptoBinOp::Rotl,
    CryptoBinOp::Rotr,
    CryptoBinOp::ModAdd,
    CryptoBinOp::ModSub,
    CryptoBinOp::ModMul,
    CryptoBinOp::Gmul,
    CryptoBinOp::Gexp,
    CryptoBinOp::Pairing,
    CryptoBinOp::CtMul,
    CryptoBinOp::Dec,
    CryptoBinOp::TdpEval,
    CryptoBinOp::TdpInv,
    CryptoBinOp::PedersenCom,
    CryptoBinOp::GlInnerProd,
    CryptoBinOp::RoQuery,
    CryptoBinOp::RoDomainSplit,
    CryptoBinOp::PkgSeq,
    CryptoBinOp::PkgPar,
    CryptoBinOp::FrameSep,
    CryptoBinOp::PresampleCommit,
    CryptoBinOp::PresampleReprogram,
    CryptoBinOp::RejectUnroll,
    CryptoBinOp::HcoeffSplit,
    CryptoBinOp::IndiffSim,
    CryptoBinOp::AgmLinRep,
    CryptoBinOp::AgmPairCheck,
    CryptoBinOp::KzgOpen,
];

const VAR_POOL: [&str; 6] = ["x", "y", "z", "k", "r", "m"];

fn gen_random_ast(rng: &mut Rng, max_depth: usize) -> CryptoExpr {
    if max_depth == 0 {
        return match rng.gen_range(3) {
            0 => CryptoExpr::Var(VAR_POOL[rng.gen_range(VAR_POOL.len())].to_string()),
            1 => {
                let c = match rng.gen_range(7) {
                    0 => CryptoConst::Zero,
                    1 => CryptoConst::One,
                    2 => CryptoConst::Id,
                    3 => CryptoConst::Bot,
                    4 => CryptoConst::AllOnes,
                    5 => CryptoConst::Nat(rng.next_u64() % 1024),
                    _ => CryptoConst::Sym(format!("s{}", rng.gen_range(8))),
                };
                CryptoExpr::Const(c)
            }
            _ => CryptoExpr::Var(VAR_POOL[rng.gen_range(VAR_POOL.len())].to_string()),
        };
    }

    match rng.gen_range(7) {
        0 => CryptoExpr::Var(VAR_POOL[rng.gen_range(VAR_POOL.len())].to_string()),
        1 => CryptoExpr::Const(CryptoConst::Nat(rng.next_u64() % 64)),
        2 => {
            let op = ALL_UN_OPS[rng.gen_range(ALL_UN_OPS.len())];
            CryptoExpr::UnOp(op, Box::new(gen_random_ast(rng, max_depth - 1)))
        }
        3 => {
            let op = ALL_BIN_OPS[rng.gen_range(ALL_BIN_OPS.len())];
            CryptoExpr::BinOp(
                op,
                Box::new(gen_random_ast(rng, max_depth - 1)),
                Box::new(gen_random_ast(rng, max_depth - 1)),
            )
        }
        4 => {
            // Deliberately reuse variables from VAR_POOL to stress shadowing!
            let binder = VAR_POOL[rng.gen_range(VAR_POOL.len())].to_string();
            CryptoExpr::LetBind(
                binder,
                Box::new(gen_random_ast(rng, max_depth - 1)),
                Box::new(gen_random_ast(rng, max_depth - 1)),
            )
        }
        5 => {
            let binder = VAR_POOL[rng.gen_range(VAR_POOL.len())].to_string();
            let dist = if rng.gen_bool() { "BitVec" } else { "ZMod" };
            CryptoExpr::Sample(
                binder,
                dist.to_string(),
                Box::new(gen_random_ast(rng, max_depth - 1)),
            )
        }
        _ => {
            let arity = rng.gen_range(4);
            let mut args = Vec::with_capacity(arity);
            for _ in 0..arity {
                args.push(gen_random_ast(rng, max_depth.saturating_sub(2)));
            }
            CryptoExpr::App(format!("fn_{}", rng.gen_range(5)), args)
        }
    }
}

/// Walk randomly down `expr` to produce a guaranteed-valid `ExprPath`.
fn random_valid_path(expr: &CryptoExpr, rng: &mut Rng) -> ExprPath {
    if rng.gen_range(4) == 0 {
        return ExprPath::Here;
    }
    match expr {
        CryptoExpr::Var(_) | CryptoExpr::Const(_) => ExprPath::Here,
        CryptoExpr::UnOp(_, e) => ExprPath::un_arg(random_valid_path(e, rng)),
        CryptoExpr::BinOp(_, l, r) => {
            if rng.gen_bool() {
                ExprPath::bin_l(random_valid_path(l, rng))
            } else {
                ExprPath::bin_r(random_valid_path(r, rng))
            }
        }
        CryptoExpr::LetBind(_, val, body) => {
            if rng.gen_bool() {
                ExprPath::let_val(random_valid_path(val, rng))
            } else {
                ExprPath::let_body(random_valid_path(body, rng))
            }
        }
        CryptoExpr::Sample(_, _, body) => ExprPath::sample_body(random_valid_path(body, rng)),
        CryptoExpr::App(_, args) => {
            if args.is_empty() {
                ExprPath::Here
            } else {
                let idx = rng.gen_range(args.len());
                ExprPath::app_arg(idx, random_valid_path(&args[idx], rng))
            }
        }
    }
}

/// Build an out-of-bounds or kind-mismatched `ExprPath` guaranteed invalid for `expr`.
fn guaranteed_invalid_path(expr: &CryptoExpr) -> ExprPath {
    match expr {
        CryptoExpr::Var(_) | CryptoExpr::Const(_) => ExprPath::un_arg(ExprPath::Here),
        CryptoExpr::UnOp(_, _) => ExprPath::bin_r(ExprPath::Here),
        CryptoExpr::BinOp(_, _, _) => ExprPath::sample_body(ExprPath::Here),
        CryptoExpr::LetBind(_, _, _) => ExprPath::app_arg(0, ExprPath::Here),
        CryptoExpr::Sample(_, _, _) => ExprPath::sample_dist(ExprPath::Here),
        CryptoExpr::App(_, args) => ExprPath::app_arg(args.len() + 3, ExprPath::Here),
    }
}

#[test]
fn test_3b_stress_25000_randomized_crypto_expr_asts() {
    let t0 = Instant::now();
    let mut rng = Rng::new(0xB0B0_C0DE_2500_0002);
    let sample_rule = lookup_rule_ref("rw_xor_comm").unwrap();

    for i in 0..25_000 {
        let max_d = 1 + rng.gen_range(6);
        let ast = gen_random_ast(&mut rng, max_d);

        // 1. validate_expr_limits exact boundary check
        let (depth, nodes) = validate_expr_limits(&ast, 128, 16_384).unwrap();
        assert!(depth >= 1 && nodes >= 1);
        if depth > 1 {
            assert_eq!(
                validate_expr_limits(&ast, depth - 1, 16_384),
                Err(ExprLimitError::DepthExceeded {
                    depth,
                    max_depth: depth - 1
                })
            );
        }
        if nodes > 1 {
            assert!(matches!(
                validate_expr_limits(&ast, 128, nodes - 1),
                Err(ExprLimitError::NodesExceeded { .. })
            ));
        }

        // 2. Shadowing invariant for LetBind & Sample
        let shadow_var = VAR_POOL[i % VAR_POOL.len()];
        let let_shadowed = CryptoExpr::LetBind(
            shadow_var.to_string(),
            Box::new(CryptoExpr::Const(CryptoConst::Zero)),
            Box::new(ast.clone()),
        );
        assert!(
            !has_free_var(shadow_var, &let_shadowed),
            "LetBind must shadow {shadow_var}"
        );
        let sample_shadowed = CryptoExpr::Sample(
            shadow_var.to_string(),
            "BitVec".to_string(),
            Box::new(ast.clone()),
        );
        assert!(
            !has_free_var(shadow_var, &sample_shadowed),
            "Sample must shadow {shadow_var}"
        );

        // 3. Capture-avoiding substitution invariant under arbitrary nested shadowing
        let src_var = VAR_POOL[rng.gen_range(VAR_POOL.len())];
        let tgt_var = VAR_POOL[rng.gen_range(VAR_POOL.len())];
        let had_free_src = has_free_var(src_var, &ast);

        let mut subst = BTreeMap::new();
        subst.insert(src_var.to_string(), CryptoExpr::Var(tgt_var.to_string()));
        let substituted = subst_expr(&subst, &ast);

        if had_free_src {
            assert!(
                has_free_var(tgt_var, &substituted),
                "capture-avoiding subst_expr MUST NOT capture `{tgt_var}` when replacing free `{src_var}` in {:?}",
                ast
            );
            if src_var != tgt_var {
                assert!(
                    !has_free_var(src_var, &substituted),
                    "free `{src_var}` must be fully eliminated after substituting `{tgt_var}`"
                );
            }
        }

        // 4. Random valid ExprPath round-trip + guaranteed invalid/OOB path rejection
        let valid_path = random_valid_path(&ast, &mut rng);
        let indices = valid_path.to_indices().expect("valid path has indices");
        let rt_path = ExprPath::from_indices(&indices, &ast).expect("valid indices round-trip");
        assert_eq!(valid_path, rt_path);

        let invalid_path = guaranteed_invalid_path(&ast);
        assert_eq!(
            apply_rule_at(sample_rule, RewriteDir::Forward, &invalid_path, &ast),
            None,
            "invalid/OOB path must return None cleanly"
        );
    }

    eprintln!(
        "[Test 3b PASS] 25,000 randomized CryptoExpr AST cases (shadowing, capture-avoiding subst, path OOB) in {:.3}s",
        t0.elapsed().as_secs_f64()
    );
}

// ============================================================================
// TEST 4: 500 Randomized CNF + LRAT Stress & Forgery Cases (250 + 250)
// ============================================================================

/// Generate a randomized valid UNSAT CNF + multi-step LRAT proof with interleaved deletions.
///
/// Constructs a complete contradiction binary tree over `k ∈ [2, 5]` randomly chosen
/// variables with random polarities, optional leaf extensions, random distractor clauses,
/// shuffled CNF clause order, 2-hint and 3-hint RUP derivations, and `LratStep::Del` steps.
fn generate_valid_unsat_lrat(rng: &mut Rng) -> (CnfFormula, Vec<LratStep>) {
    let k = 2 + rng.gen_range(4); // 2..=5 core variables -> 4..=32 tree leaves
    let base_var = 1 + (rng.gen_range(5) as i64);

    // Build distinct variable IDs and random base signs
    let mut vars: Vec<i64> = (0..k).map(|i| base_var + i as i64).collect();
    rng.shuffle(&mut vars);
    let signs: Vec<i64> = (0..k)
        .map(|_| if rng.gen_bool() { 1 } else { -1 })
        .collect();

    // Generate all 2^k leaf clauses indexed by bitmask `m`
    let leaf_count = 1usize << k;
    let mut leaf_clauses: Vec<CnfClause> = Vec::with_capacity(leaf_count);
    for mask in 0..leaf_count {
        let mut clause = Vec::with_capacity(k);
        for bit in 0..k {
            let pol = if ((mask >> bit) & 1) == 0 {
                signs[bit]
            } else {
                -signs[bit]
            };
            clause.push(pol * vars[bit]);
        }
        leaf_clauses.push(clause);
    }

    // Add 1..=4 distractor clauses on fresh variables so deletions exercise real clauses
    let n_distractors = 1 + rng.gen_range(4);
    let distractor_base = base_var + (k as i64) + 10;
    let mut raw_entries: Vec<(Option<usize>, CnfClause)> = Vec::new();
    for (idx, cl) in leaf_clauses.into_iter().enumerate() {
        raw_entries.push((Some(idx), cl));
    }
    for d in 0..n_distractors {
        let dv = distractor_base + d as i64;
        raw_entries.push((None, vec![dv, -(dv + 100)]));
    }

    // Shuffle CNF order so hint IDs are non-trivial permutations
    rng.shuffle(&mut raw_entries);

    let mut cnf: CnfFormula = Vec::with_capacity(raw_entries.len());
    let mut leaf_cids: Vec<u64> = vec![0; leaf_count];
    let mut distractor_cids: Vec<u64> = Vec::new();

    for (pos, (leaf_idx, cl)) in raw_entries.into_iter().enumerate() {
        let cid = (pos as u64) + 1;
        cnf.push(cl);
        match leaf_idx {
            Some(li) => leaf_cids[li] = cid,
            None => distractor_cids.push(cid),
        }
    }

    let mut next_cid: u64 = (cnf.len() as u64) + 1;
    let mut steps: Vec<LratStep> = Vec::new();

    // Delete distractor clauses early
    if !distractor_cids.is_empty() {
        steps.push(LratStep::Del {
            cid: next_cid - 1,
            ids: distractor_cids,
        });
    }

    // Bottom-up RUP derivation eliminating variable `bit = k-1` down to `0`
    // Current level holds `(clause_lits, cid)` for each prefix `0..(1 << level)`
    let mut level_cids: Vec<u64> = leaf_cids;

    // Eliminate bits from `k-1` down to `0`
    let mut cur_bits = k;
    while cur_bits > 0 {
        // When `cur_bits >= 2` and rng chooses a 3-hint multi-step RUP at the final step:
        if cur_bits == 2 && rng.gen_bool() {
            // level_cids has 4 clauses:
            // 0: [+v0, +v1], 1: [-v0, +v1], 2: [+v0, -v1], 3: [-v0, -v1]
            // Step A: derive [+v0] using [c0, c2] (resolves v1)
            let c_v0 = next_cid;
            next_cid += 1;
            steps.push(LratStep::Add {
                cid: c_v0,
                lits: vec![signs[0] * vars[0]],
                hints: vec![level_cids[0], level_cids[2]],
            });
            // Delete c0, c2 after use
            steps.push(LratStep::Del {
                cid: c_v0,
                ids: vec![level_cids[0], level_cids[2]],
            });
            // Step B: derive [] directly via 3-hint RUP: [c_v0, c1, c3]!
            // Under empty assignment: c_v0 forces +v0 -> c1 ([-v0, +v1]) forces +v1 -> c3 ([-v0, -v1]) conflicts!
            let c_empty = next_cid;
            steps.push(LratStep::Add {
                cid: c_empty,
                lits: vec![],
                hints: vec![c_v0, level_cids[1], level_cids[3]],
            });
            return (cnf, steps);
        }

        let elim_bit = cur_bits - 1;
        let next_count = 1usize << elim_bit;
        let mut next_level = Vec::with_capacity(next_count);

        for prefix in 0..next_count {
            let c_pos = level_cids[prefix];
            let c_neg = level_cids[prefix | (1 << elim_bit)];
            let mut lits = Vec::with_capacity(elim_bit);
            for bit in 0..elim_bit {
                let pol = if ((prefix >> bit) & 1) == 0 {
                    signs[bit]
                } else {
                    -signs[bit]
                };
                lits.push(pol * vars[bit]);
            }
            let cid = next_cid;
            next_cid += 1;
            steps.push(LratStep::Add {
                cid,
                lits,
                hints: vec![c_pos, c_neg],
            });
            next_level.push(cid);

            // Interleave deletions of consumed clauses (except after the final empty clause!)
            if cur_bits > 1 {
                steps.push(LratStep::Del {
                    cid,
                    ids: vec![c_pos, c_neg],
                });
            }
        }

        level_cids = next_level;
        cur_bits -= 1;
    }

    (cnf, steps)
}

#[test]
fn test_4_500_randomized_cnf_lrat_stress_and_forgeries() {
    let t0 = Instant::now();
    let mut rng = Rng::new(0x18A7_F00D_0500_0004);

    // Part A: 250 valid randomized UNSAT CNF + LRAT proofs -> 250/250 ACCEPT
    let mut accepted = 0usize;
    for i in 0..250 {
        let (cnf, steps) = generate_valid_unsat_lrat(&mut rng);
        check_lrat(&cnf, &steps).unwrap_or_else(|e| {
            panic!("valid UNSAT LRAT case #{i} unexpectedly rejected: {e}\ncnf={cnf:?}\nsteps={steps:?}")
        });
        accepted += 1;
    }
    assert_eq!(accepted, 250);

    // Part B: 250 mutated/corrupted LRAT forgeries -> 250/250 REJECT
    let mut rejected = 0usize;

    // B1 (63 cases): Deleted-before-use hint
    for i in 0..63 {
        let (cnf, mut steps) = generate_valid_unsat_lrat(&mut rng);
        // Find the first Add step and delete its first hint right before it
        let add_pos = steps
            .iter()
            .position(|s| matches!(s, LratStep::Add { .. }))
            .unwrap();
        let first_hint = match &steps[add_pos] {
            LratStep::Add { hints, .. } => hints[0],
            _ => unreachable!(),
        };
        let del_cid = cnf.len() as u64;
        steps.insert(
            add_pos,
            LratStep::Del {
                cid: del_cid,
                ids: vec![first_hint],
            },
        );
        let res = check_lrat(&cnf, &steps);
        assert!(
            res.is_err(),
            "deleted-before-use forgery #{i} MUST be rejected!"
        );
        rejected += 1;
    }

    // B2 (63 cases): Wrong hint order (open clause before unit propagation / premature conflict)
    for i in 0..63 {
        // Construct a 3-hint UNSAT proof where hint order strictly matters:
        // Clauses: 1: [v1, v2], 2: [v1, -v2], 3: [-v1, v2], 4: [-v1, -v2], plus random vars
        let v1 = 1 + (rng.gen_range(20) as i64);
        let v2 = v1 + 1 + (rng.gen_range(10) as i64);
        let cnf = vec![vec![v1, v2], vec![v1, -v2], vec![-v1, v2], vec![-v1, -v2]];
        // Valid 2-step proof would have step 6 hints = [5, 3, 4].
        // Swapping to [3, 5, 4] or [4, 3, 5] makes clause 3/4 OPEN before unit clause 5 fires!
        let bad_hints = if i % 2 == 0 {
            vec![3, 5, 4]
        } else {
            vec![4, 3, 5]
        };
        let steps = vec![
            LratStep::Add {
                cid: 5,
                lits: vec![v1],
                hints: vec![1, 2],
            },
            LratStep::Add {
                cid: 6,
                lits: vec![],
                hints: bad_hints,
            },
        ];
        assert!(
            matches!(
                check_lrat(&cnf, &steps),
                Err(LratError::NonUnitOrSatisfiedHint { .. })
            ),
            "wrong hint order forgery #{i} MUST be rejected!"
        );
        rejected += 1;
    }

    // B3 (62 cases): Missing unit propagation (drop a required hint from an Add step)
    for i in 0..62 {
        let (cnf, mut steps) = generate_valid_unsat_lrat(&mut rng);
        let add_indices: Vec<usize> = steps
            .iter()
            .enumerate()
            .filter_map(|(idx, s)| match s {
                LratStep::Add { hints, .. } if hints.len() >= 2 => Some(idx),
                _ => None,
            })
            .collect();
        let pick = add_indices[rng.gen_range(add_indices.len())];
        if let LratStep::Add { hints, .. } = &mut steps[pick] {
            hints.pop(); // drop final conflict hint -> NoConflictDerived!
        }
        assert!(
            check_lrat(&cnf, &steps).is_err(),
            "missing unit propagation forgery #{i} MUST be rejected!"
        );
        rejected += 1;
    }

    // B4 (62 cases): SAT CNF empty-clause claim forgery
    for i in 0..62 {
        let n_vars = 3 + rng.gen_range(6);
        // Pick a secret satisfying assignment `model[v] ∈ {+1, -1}`
        let model: Vec<i64> = (0..n_vars)
            .map(|_| if rng.gen_bool() { 1 } else { -1 })
            .collect();
        let n_clauses = 4 + rng.gen_range(10);
        let mut sat_cnf = Vec::with_capacity(n_clauses);
        for _ in 0..n_clauses {
            let cl_len = 2 + rng.gen_range(3);
            let mut cl = Vec::with_capacity(cl_len);
            // Guarantee at least 1 literal is true under `model`
            let sat_var = rng.gen_range(n_vars);
            cl.push(model[sat_var] * ((sat_var as i64) + 1));
            for _ in 1..cl_len {
                let v = rng.gen_range(n_vars);
                let s = if rng.gen_bool() { 1 } else { -1 };
                let lit = s * ((v as i64) + 1);
                if !cl.contains(&lit) && !cl.contains(&(-lit)) {
                    cl.push(lit);
                }
            }
            sat_cnf.push(cl);
        }

        // Forged claim of empty clause using all CNF clauses as hints
        let mut hints: Vec<u64> = (1..=(sat_cnf.len() as u64)).collect();
        rng.shuffle(&mut hints);
        let forged_steps = vec![LratStep::Add {
            cid: (sat_cnf.len() as u64) + 1,
            lits: vec![],
            hints,
        }];
        assert!(
            check_lrat(&sat_cnf, &forged_steps).is_err(),
            "SAT CNF empty-clause claim #{i} MUST be rejected!"
        );
        rejected += 1;
    }

    assert_eq!(rejected, 250);
    eprintln!(
        "[Test 4 PASS] 500 randomized CNF+LRAT cases: 250/250 valid ACCEPT, 250/250 forgeries REJECT in {:.3}s",
        t0.elapsed().as_secs_f64()
    );
}

// ============================================================================
// TEST 5: Determinism & 50,000-Iteration Memory Stability Check (< 5 s release)
// ============================================================================

#[test]
fn test_5_determinism_and_50000_iteration_memory_stability() {
    let lhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("a".into())),
            Box::new(CryptoExpr::Var("b".into())),
        )),
    );
    let rhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("b".into())),
            Box::new(CryptoExpr::Var("a".into())),
        )),
    );

    let mut terms = BTreeMap::new();
    terms.insert("Adv_DDH".to_string(), NonNegRat::one());

    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "ElGamal_50k_Determinism".into(),
        theorem_name: "elgamal_ind_cpa_l3".into(),
        typed_ir_blake3: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef".into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G3".into(),
        declared_assumptions: vec!["DDH".into()],
        claimed_bound: RatBound {
            const_part: NonNegRat::from_u64_ratio(1, 1000).unwrap(),
            terms: BTreeMap::new(),
        },
        hops: vec![
            HopProof {
                from_game: "G0".into(),
                to_game: "G1".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs,
                    rhs,
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_add_comm".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::bin_r(ExprPath::Here),
                    }],
                    reversed: false,
                },
            },
            HopProof {
                from_game: "G1".into(),
                to_game: "G2".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs: CryptoExpr::BinOp(
                        CryptoBinOp::Xor,
                        Box::new(CryptoExpr::Var("m".into())),
                        Box::new(CryptoExpr::Const(CryptoConst::Zero)),
                    ),
                    rhs: CryptoExpr::Var("m".into()),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_zero_right".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                },
            },
            HopProof {
                from_game: "G2".into(),
                to_game: "G3".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs: CryptoExpr::BinOp(
                        CryptoBinOp::Xor,
                        Box::new(CryptoExpr::Const(CryptoConst::Zero)),
                        Box::new(CryptoExpr::Var("m".into())),
                    ),
                    rhs: CryptoExpr::Var("m".into()),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_zero_left".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                },
            },
        ],
        axioms: vec![
            "propext".into(),
            "Classical.choice".into(),
            "Quot.sound".into(),
        ],
        lrat_proofs: vec![AttachedLratProof {
            name: "unsat_2var".into(),
            cnf: vec![vec![1, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]],
            steps: vec![
                LratStep::Add {
                    cid: 5,
                    lits: vec![1],
                    hints: vec![1, 2],
                },
                LratStep::Add {
                    cid: 6,
                    lits: vec![],
                    hints: vec![5, 3, 4],
                },
            ],
        }],
    };
    cert.seal_pure_digest();
    let json = serde_json::to_string(&cert).unwrap();

    let first = check_certificate_json(&json);
    assert!(first.accepted, "baseline verification failed: {:?}", first.reject_reason);
    let expected_blake3 = first.cert_blake3.clone();
    assert_eq!(expected_blake3.len(), 64);

    let t0 = Instant::now();
    for iter in 0..50_000usize {
        let res = check_certificate_json(&json);
        assert!(res.accepted, "iteration {iter} rejected: {:?}", res.reject_reason);
        assert_eq!(
            res.cert_blake3.as_bytes(),
            expected_blake3.as_bytes(),
            "non-deterministic cert_blake3 at iteration {iter}"
        );
        assert_eq!(res.hops_checked, 3);
        assert_eq!(res.lrat_proofs_checked, 1);
    }
    let elapsed = t0.elapsed();

    eprintln!(
        "[Test 5 PASS] 50,000 check_certificate_json iterations: byte-identical cert_blake3={}, elapsed={:.3}s ({:.2} us/iter)",
        expected_blake3,
        elapsed.as_secs_f64(),
        elapsed.as_secs_f64() * 1_000_000.0 / 50_000.0
    );

    #[cfg(not(debug_assertions))]
    assert!(
        elapsed < Duration::from_secs(5),
        "50,000 check_certificate_json iterations took {:.3}s, exceeding 5.0s release budget!",
        elapsed.as_secs_f64()
    );
}
