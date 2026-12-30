use crate::crypto_expr::{find_rewrite_path, sexp_to_deep_crypto_expr, RewriteDir};
use blake3::Hasher;
use proofoven_ir::{TheoremItem, TypedIr};
use proofoven_prover::{
    HopStatus, HopVerification, ProverReport, ReductionEndpointTraceIR, TheoremProofReport,
};
use proofoven_syntax::Level;
use std::collections::{BTreeMap, BTreeSet};

/// Sanitize an arbitrary label or theorem name into a valid Lean 4 identifier.
pub fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut prev_underscore = false;

    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
            prev_underscore = false;
        } else if !prev_underscore && !out.is_empty() {
            out.push('_');
            prev_underscore = true;
        }
    }

    while out.ends_with('_') {
        out.pop();
    }

    if out.is_empty() {
        return "proof".to_string();
    }

    if out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert_str(0, "m_");
    }

    if is_lean_keyword(&out) {
        out.insert_str(0, "po_");
    }

    out
}

/// Convert a sanitized identifier into a PascalCase Lean namespace segment.
pub fn sanitize_module_name(raw: &str) -> String {
    let mut out = String::new();
    for part in sanitize_ident(raw).split('_').filter(|p| !p.is_empty()) {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            out.extend(chars);
        }
    }
    if out.is_empty() {
        "ProofModule".to_string()
    } else if out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("M{out}")
    } else {
        out
    }
}

/// Derive a deterministic Lean module name for a `(TypedIr, ProverReport)` pair.
pub fn derive_module_name(ir: &TypedIr, report: &ProverReport) -> String {
    if let Some(first) = report.theorems.first() {
        format!("ProofOven.Cert.{}", sanitize_module_name(&first.theorem_name))
    } else if let Some(first) = ir.proto_items.first() {
        format!("ProofOven.Cert.{}", sanitize_module_name(&first.name))
    } else {
        let prefix = &effective_protocol_digest(ir, None)[..8.min(effective_protocol_digest(ir, None).len())];
        format!("ProofOven.Cert.Module{}", sanitize_module_name(prefix))
    }
}

fn is_lean_keyword(s: &str) -> bool {
    matches!(
        s,
        "def"
            | "theorem"
            | "lemma"
            | "import"
            | "namespace"
            | "end"
            | "section"
            | "if"
            | "then"
            | "else"
            | "match"
            | "with"
            | "fun"
            | "let"
            | "in"
            | "do"
            | "by"
            | "where"
            | "structure"
            | "inductive"
            | "class"
            | "instance"
            | "open"
            | "export"
            | "private"
            | "protected"
            | "noncomputable"
            | "abbrev"
            | "axiom"
            | "constant"
            | "variable"
            | "universe"
            | "example"
            | "have"
            | "show"
            | "calc"
            | "forall"
            | "exists"
            | "true"
            | "false"
            | "Type"
            | "Prop"
            | "Sort"
            | "return"
            | "for"
            | "while"
            | "mut"
            | "try"
            | "catch"
            | "finally"
            | "throw"
            | "sorry"
            | "admit"
            | "partial"
            | "unsafe"
            | "mutual"
            | "deriving"
            | "extends"
    )
}

/// Escape a Rust string into a valid Lean 4 double-quoted string literal.
pub fn lean_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn lean_string_list(items: &[String]) -> String {
    if items.is_empty() {
        "[]".to_string()
    } else {
        let inner = items
            .iter()
            .map(|s| lean_string(s))
            .collect::<Vec<_>>()
            .join(", ");
        format!("[{inner}]")
    }
}

fn format_rigor_level(level: Level) -> &'static str {
    match level {
        Level::L0 => ".L0",
        Level::L1 => ".L1",
        Level::L2 => ".L2",
        Level::L3 => ".L3",
    }
}

fn effective_protocol_digest(ir: &TypedIr, thm: Option<&TheoremProofReport>) -> String {
    if let Some(t) = thm {
        if !t.protocol_blake3.trim().is_empty() {
            return t.protocol_blake3.clone();
        }
    }
    if !ir.blake3_digest.trim().is_empty() {
        return ir.blake3_digest.clone();
    }
    let mut hasher = Hasher::new();
    hasher.update(ir.ast.source.as_bytes());
    hasher.finalize().to_hex().to_string()
}

fn classify_claim(thm: &TheoremProofReport, item: Option<&TheoremItem>) -> &'static str {
    let mut hay = String::new();
    if let Some(i) = item {
        if let Some(c) = &i.claim {
            hay.push_str(&c.to_ascii_lowercase());
            hay.push(' ');
        }
    }
    hay.push_str(&thm.theorem_name.to_ascii_lowercase());

    if hay.contains("realizes") || hay.contains("uc_") || hay.contains("uc-") || hay.starts_with("uc") {
        ".ucRealizes"
    } else if hay.contains("sim_secure") || hay.contains("simsecure") || hay.contains("sim ") {
        ".simSecure"
    } else if hay.contains("cryptanal")
        || hay.contains("lrat")
        || hay.contains("differential")
        || hay.contains("linear_bias")
    {
        ".cryptanalyticBound"
    } else {
        ".gameIndist"
    }
}

/// Symbolic `CostExpr String` representation matching `ProofOven.Kernel.CostExpr`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum CostNode {
    Const(u64),
    Var(String),
    Add(Box<CostNode>, Box<CostNode>),
    Mul(Box<CostNode>, Box<CostNode>),
    Pow(Box<CostNode>, Box<CostNode>),
    Log2(Box<CostNode>),
    Sqrt(Box<CostNode>),
    Max(Box<CostNode>, Box<CostNode>),
}

impl CostNode {
    fn to_lean(&self) -> String {
        match self {
            CostNode::Const(n) => format!("(.const {n})"),
            CostNode::Var(v) => format!("(.var {})", lean_string(v)),
            CostNode::Add(a, b) => format!("(.add {} {})", a.to_lean(), b.to_lean()),
            CostNode::Mul(a, b) => format!("(.mul {} {})", a.to_lean(), b.to_lean()),
            CostNode::Pow(a, b) => format!("(.pow {} {})", a.to_lean(), b.to_lean()),
            CostNode::Log2(a) => format!("(.log2 {})", a.to_lean()),
            CostNode::Sqrt(a) => format!("(.sqrt {})", a.to_lean()),
            CostNode::Max(a, b) => format!("(.max {} {})", a.to_lean(), b.to_lean()),
        }
    }

    fn parse_opt(input: &str) -> Option<Self> {
        let s = input.trim();
        if s.is_empty() {
            return None;
        }
        let s = strip_outer_parens(s);

        // Split on top-level '+'
        if let Some((l, r)) = split_top_level(s, '+') {
            return Some(CostNode::Add(
                Box::new(Self::parse_opt(l)?),
                Box::new(Self::parse_opt(r)?),
            ));
        }

        // Split on top-level '*'
        if let Some((l, r)) = split_top_level(s, '*') {
            return Some(CostNode::Mul(
                Box::new(Self::parse_opt(l)?),
                Box::new(Self::parse_opt(r)?),
            ));
        }

        // Split on top-level '^' (right-associative handled by leftmost top-level split)
        if let Some((l, r)) = split_top_level_first(s, '^') {
            return Some(CostNode::Pow(
                Box::new(Self::parse_opt(l)?),
                Box::new(Self::parse_opt(r)?),
            ));
        }

        // Function calls: log2(...), sqrt(...), max(a, b)
        if let Some(inner) = strip_call(s, "log2") {
            return Some(CostNode::Log2(Box::new(Self::parse_opt(inner)?)));
        }
        if let Some(inner) = strip_call(s, "sqrt") {
            return Some(CostNode::Sqrt(Box::new(Self::parse_opt(inner)?)));
        }
        if let Some(inner) = strip_call(s, "max") {
            if let Some((a, b)) = split_top_level(inner, ',') {
                return Some(CostNode::Max(
                    Box::new(Self::parse_opt(a)?),
                    Box::new(Self::parse_opt(b)?),
                ));
            }
        }

        if let Ok(n) = s.parse::<u64>() {
            return Some(CostNode::Const(n));
        }

        if is_sym_ident(s) {
            return Some(CostNode::Var(s.to_string()));
        }

        None
    }

    fn parse_or_var(input: &str) -> Self {
        let s = input.trim();
        if s.is_empty() {
            CostNode::Const(1)
        } else {
            Self::parse_opt(s).unwrap_or_else(|| CostNode::Var(s.to_string()))
        }
    }
}

/// Symbolic `BoundAST String` representation matching `ProofOven.Kernel.BoundAST`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum BoundNode {
    Zero,
    ConstRat(u64, u64),
    Var(String),
    Adv(String),
    Negl(String),
    Add(Box<BoundNode>, Box<BoundNode>),
    Mul(CostNode, Box<BoundNode>),
    DivPow2(CostNode, CostNode),
    Max(Box<BoundNode>, Box<BoundNode>),
}

impl BoundNode {
    fn to_lean(&self) -> String {
        match self {
            BoundNode::Zero => ".zero".to_string(),
            BoundNode::ConstRat(num, den) => format!("(.constRat {num} {})", (*den).max(1)),
            BoundNode::Var(v) => format!("(.var {})", lean_string(v)),
            BoundNode::Adv(a) => format!("(.adv {})", lean_string(a)),
            BoundNode::Negl(v) => format!("(.negl {})", lean_string(v)),
            BoundNode::Add(a, b) => format!("(.add {} {})", a.to_lean(), b.to_lean()),
            BoundNode::Mul(c, b) => format!("(.mul {} {})", c.to_lean(), b.to_lean()),
            BoundNode::DivPow2(n, e) => format!("(.divPow2 {} {})", n.to_lean(), e.to_lean()),
            BoundNode::Max(a, b) => format!("(.max {} {})", a.to_lean(), b.to_lean()),
        }
    }

    fn parse(input: &str) -> Self {
        let s = strip_outer_parens(input.trim());
        if s.is_empty() || s == "0" || s == "0.0" {
            return BoundNode::Zero;
        }

        // Top-level addition
        if let Some((l, r)) = split_top_level(s, '+') {
            return BoundNode::Add(Box::new(Self::parse(l)), Box::new(Self::parse(r)));
        }

        // max(a, b)
        if let Some(inner) = strip_call(s, "max") {
            if let Some((a, b)) = split_top_level(inner, ',') {
                return BoundNode::Max(Box::new(Self::parse(a)), Box::new(Self::parse(b)));
            }
        }

        // Top-level multiplication: CostExpr * BoundAST (or BoundAST * CostExpr)
        if let Some((l, r)) = split_top_level(s, '*') {
            if let Some(cost) = CostNode::parse_opt(l) {
                return BoundNode::Mul(cost, Box::new(Self::parse(r)));
            }
            if let Some(cost) = CostNode::parse_opt(r) {
                return BoundNode::Mul(cost, Box::new(Self::parse(l)));
            }
            return BoundNode::Mul(CostNode::Var(l.trim().to_string()), Box::new(Self::parse(r)));
        }

        // Division: num / 2^exp OR constRat num / den
        if let Some((l, r)) = split_top_level(s, '/') {
            let l_trim = strip_outer_parens(l.trim());
            let r_trim = strip_outer_parens(r.trim());
            if let Some(exp_str) = r_trim.strip_prefix("2^") {
                return BoundNode::DivPow2(
                    CostNode::parse_or_var(l_trim),
                    CostNode::parse_or_var(exp_str),
                );
            }
            if let (Ok(num), Ok(den)) = (l_trim.parse::<u64>(), r_trim.parse::<u64>()) {
                if num == 0 {
                    return BoundNode::Zero;
                }
                if den > 0 {
                    let g = gcd_u64(num, den);
                    return BoundNode::ConstRat(num / g, den / g);
                }
            }
            return BoundNode::Adv(s.to_string());
        }

        // Negative power of two: 2^-k or 2^(-k)
        if let Some(exp_raw) = s.strip_prefix("2^-") {
            let exp_clean = strip_outer_parens(exp_raw.trim());
            return BoundNode::DivPow2(CostNode::Const(1), CostNode::parse_or_var(exp_clean));
        }

        // negl(x)
        if let Some(inner) = strip_call(s, "negl") {
            return BoundNode::Negl(inner.trim().to_string());
        }

        // Decimal literal like "0.25"
        if let Some((int_part, frac_part)) = s.split_once('.') {
            if int_part.chars().all(|c| c.is_ascii_digit())
                && !frac_part.is_empty()
                && frac_part.chars().all(|c| c.is_ascii_digit())
                && frac_part.len() <= 9
            {
                let den = 10u64.pow(frac_part.len() as u32);
                if let (Ok(i), Ok(f)) = (int_part.parse::<u64>(), frac_part.parse::<u64>()) {
                    let num = i.saturating_mul(den).saturating_add(f);
                    if num == 0 {
                        return BoundNode::Zero;
                    }
                    let g = gcd_u64(num, den);
                    return BoundNode::ConstRat(num / g, den / g);
                }
            }
        }

        // Integer literal
        if let Ok(n) = s.parse::<u64>() {
            return if n == 0 {
                BoundNode::Zero
            } else {
                BoundNode::ConstRat(n, 1)
            };
        }

        // Advantage expressions: Adv_DDH, Adv[DDH], Adv(DDH), eps_DDH, ε_DDH
        let lower = s.to_ascii_lowercase();
        if lower.starts_with("adv")
            || lower.starts_with("eps")
            || s.starts_with('ε')
        {
            return BoundNode::Adv(s.to_string());
        }

        BoundNode::Var(s.to_string())
    }
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

/// Exact non-negative rational `num / den` (`den > 0`), matching `ProofOven.Kernel.NonNegRat`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RatVal {
    num: u64,
    den: u64,
}

impl RatVal {
    fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    fn one() -> Self {
        Self { num: 1, den: 1 }
    }

    fn new(num: u64, den: u64) -> Self {
        let d = den.max(1);
        if num == 0 {
            return Self::zero();
        }
        let g = gcd_u64(num, d);
        Self {
            num: num / g,
            den: d / g,
        }
    }

    fn add(self, other: Self) -> Self {
        let num = self
            .num
            .saturating_mul(other.den)
            .saturating_add(other.num.saturating_mul(self.den));
        let den = self.den.saturating_mul(other.den).max(1);
        Self::new(num, den)
    }

    fn mul(self, other: Self) -> Self {
        Self::new(
            self.num.saturating_mul(other.num),
            self.den.saturating_mul(other.den).max(1),
        )
    }

    fn is_zero(self) -> bool {
        self.num == 0
    }

    fn to_lean(self) -> String {
        if self.num == 0 {
            "NonNegRat.zero".to_string()
        } else if self.den == 1 {
            format!("(NonNegRat.ofNat {})", self.num)
        } else {
            format!("(NonNegRat.mkPos {} {})", self.num, self.den)
        }
    }

    fn parse_exact(raw: &str) -> Option<Self> {
        let s = strip_outer_parens(raw.trim());
        if s.is_empty() {
            return None;
        }
        if let Ok(n) = s.parse::<u64>() {
            return Some(Self::new(n, 1));
        }
        if let Some((l, r)) = split_top_level(s, '/') {
            let l_num = strip_outer_parens(l.trim()).parse::<u64>().ok()?;
            let r_den = strip_outer_parens(r.trim()).parse::<u64>().ok()?;
            if r_den > 0 {
                return Some(Self::new(l_num, r_den));
            }
        }
        if let Some((int_part, frac_part)) = s.split_once('.') {
            if int_part.chars().all(|c| c.is_ascii_digit())
                && !frac_part.is_empty()
                && frac_part.chars().all(|c| c.is_ascii_digit())
                && frac_part.len() <= 9
            {
                let den = 10u64.pow(frac_part.len() as u32);
                let i = int_part.parse::<u64>().ok()?;
                let f = frac_part.parse::<u64>().ok()?;
                let num = i.saturating_mul(den).saturating_add(f);
                return Some(Self::new(num, den));
            }
        }
        None
    }
}

/// Exact rational + symbolic linear advantage accumulator matching `ProofOven.Kernel.RatBound`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct RatBoundRepr {
    const_part: RatVal,
    sym_terms: BTreeMap<String, RatVal>,
}

impl RatBoundRepr {
    fn zero() -> Self {
        Self {
            const_part: RatVal::zero(),
            sym_terms: BTreeMap::new(),
        }
    }

    fn add_const(&mut self, r: RatVal) {
        if !r.is_zero() {
            self.const_part = self.const_part.add(r);
        }
    }

    fn add_term(&mut self, key: String, coeff: RatVal) {
        if coeff.is_zero() || key.is_empty() {
            return;
        }
        self.sym_terms
            .entry(key)
            .and_modify(|existing| *existing = existing.add(coeff))
            .or_insert(coeff);
    }

    fn add_assign(&mut self, other: &Self) {
        self.add_const(other.const_part);
        for (k, &v) in &other.sym_terms {
            self.add_term(k.clone(), v);
        }
    }

    fn scale(&self, factor: RatVal) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        let mut out = Self::zero();
        out.const_part = self.const_part.mul(factor);
        for (k, &v) in &self.sym_terms {
            out.add_term(k.clone(), v.mul(factor));
        }
        out
    }

    fn mul_sym_factor(&self, sym_factor: &str) -> Self {
        let mut out = Self::zero();
        let norm_f = canonicalize_sym_key(sym_factor);
        if !self.const_part.is_zero() {
            out.add_term(norm_f.clone(), self.const_part);
        }
        for (k, &v) in &self.sym_terms {
            let mut parts: Vec<String> = split_mul_factors(k);
            parts.extend(split_mul_factors(&norm_f));
            parts.sort();
            out.add_term(parts.join(" * "), v);
        }
        out
    }

    fn parse(input: &str) -> Self {
        let s = strip_outer_parens(input.trim());
        if s.is_empty() || s == "0" || s == "0.0" {
            return Self::zero();
        }

        // Top-level sum: split recursively so order is canonical.
        if let Some((l, r)) = split_top_level(s, '+') {
            let mut acc = Self::parse(l);
            acc.add_assign(&Self::parse(r));
            return acc;
        }

        // Exact rational constant (integer, fraction `a/b`, decimal `0.25`)
        if let Some(r) = RatVal::parse_exact(s) {
            let mut out = Self::zero();
            out.add_const(r);
            return out;
        }

        // Top-level product: extract numeric/rational coefficients and distribute over sums.
        if let Some((l, r)) = split_top_level(s, '*') {
            let l_clean = strip_outer_parens(l.trim());
            let r_clean = strip_outer_parens(r.trim());
            if let Some(c) = RatVal::parse_exact(l_clean) {
                return Self::parse(r_clean).scale(c);
            }
            if let Some(c) = RatVal::parse_exact(r_clean) {
                return Self::parse(l_clean).scale(c);
            }
            if split_top_level(l_clean, '+').is_some() {
                return Self::parse(l_clean).mul_sym_factor(r_clean);
            }
            if split_top_level(r_clean, '+').is_some() {
                return Self::parse(r_clean).mul_sym_factor(l_clean);
            }
            // Both sides are symbolic factors (possibly containing nested numeric factors).
            let mut coeff = RatVal::one();
            let mut sym_factors = Vec::new();
            collect_product_factors(s, &mut coeff, &mut sym_factors);
            sym_factors.sort();
            let mut out = Self::zero();
            if sym_factors.is_empty() {
                out.add_const(coeff);
            } else {
                out.add_term(sym_factors.join(" * "), coeff);
            }
            return out;
        }

        // Division by positive constant integer: `(expr) / d` -> `(1/d) * expr`
        if let Some((l, r)) = split_top_level(s, '/') {
            let l_clean = strip_outer_parens(l.trim());
            let r_clean = strip_outer_parens(r.trim());
            if let Ok(den) = r_clean.parse::<u64>() {
                if den > 0 {
                    return Self::parse(l_clean).scale(RatVal::new(1, den));
                }
            }
        }

        let mut out = Self::zero();
        out.add_term(canonicalize_sym_key(s), RatVal::one());
        out
    }

    fn to_lean(&self) -> String {
        if self.const_part.is_zero() && self.sym_terms.is_empty() {
            return "RatBound.zero".to_string();
        }
        let terms_str = if self.sym_terms.is_empty() {
            "[]".to_string()
        } else {
            let inner = self
                .sym_terms
                .iter()
                .map(|(k, v)| format!("({}, {})", lean_string(k), v.to_lean()))
                .collect::<Vec<_>>()
                .join(", ");
            format!("[{inner}]")
        };
        format!(
            "{{ constPart := {}, symTerms := {} }}",
            self.const_part.to_lean(),
            terms_str
        )
    }
}

fn canonicalize_sym_key(raw: &str) -> String {
    let s = strip_outer_parens(raw.trim());
    let collapsed: String = s.split_whitespace().collect::<Vec<_>>().join(" ");
    collapsed
        .replace(" * ", "*")
        .replace('*', " * ")
        .replace(" / ", "/")
        .replace('/', " / ")
        .replace(" ^ ", "^")
        .replace(" ^", "^")
        .replace("^ ", "^")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

fn split_mul_factors(s: &str) -> Vec<String> {
    let clean = strip_outer_parens(s.trim());
    if let Some((l, r)) = split_top_level(clean, '*') {
        let mut out = split_mul_factors(l);
        out.extend(split_mul_factors(r));
        out
    } else {
        vec![canonicalize_sym_key(clean)]
    }
}

fn collect_product_factors(s: &str, coeff: &mut RatVal, syms: &mut Vec<String>) {
    let clean = strip_outer_parens(s.trim());
    if let Some((l, r)) = split_top_level(clean, '*') {
        collect_product_factors(l, coeff, syms);
        collect_product_factors(r, coeff, syms);
    } else if let Some(c) = RatVal::parse_exact(clean) {
        *coeff = coeff.mul(c);
    } else if !clean.is_empty() {
        syms.push(canonicalize_sym_key(clean));
    }
}

fn is_sym_ident(s: &str) -> bool {
    !s.is_empty()
        && s.chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_')
        && s.chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if !(t.starts_with('(') && t.ends_with(')')) {
            return t;
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (idx, ch) in t.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && idx + ch.len_utf8() < t.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            s = &t[1..t.len() - 1];
        } else {
            return t;
        }
    }
}

fn strip_call<'a>(s: &'a str, name: &str) -> Option<&'a str> {
    let t = s.trim();
    if t.len() <= name.len() + 2 {
        return None;
    }
    let prefix = &t.get(..name.len())?;
    if !prefix.eq_ignore_ascii_case(name) {
        return None;
    }
    let rest = t[name.len()..].trim_start();
    if rest.starts_with('(') && rest.ends_with(')') {
        let inner = &rest[1..rest.len() - 1];
        // Ensure outer parens match each other
        let mut depth = 0usize;
        for ch in rest[..rest.len() - 1].chars() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return None;
                    }
                }
                _ => {}
            }
        }
        if depth == 1 {
            return Some(inner);
        }
    }
    None
}

fn split_top_level(s: &str, op: char) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let mut bracket = 0usize;
    let mut last_match = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            c if c == op && depth == 0 && bracket == 0 => {
                // Skip unary leading '+' or invalid empty sides
                if idx > 0 && idx + c.len_utf8() < s.len() {
                    last_match = Some((idx, c.len_utf8()));
                }
            }
            _ => {}
        }
    }
    let (idx, len) = last_match?;
    Some((&s[..idx], &s[idx + len..]))
}

fn split_top_level_first(s: &str, op: char) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let mut bracket = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            c if c == op && depth == 0 && bracket == 0 => {
                if idx > 0 && idx + c.len_utf8() < s.len() {
                    return Some((&s[..idx], &s[idx + c.len_utf8()..]));
                }
            }
            _ => {}
        }
    }
    None
}

fn extract_assumption_name(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let strat = hop.strategy.trim();
    if let Some(rest) = strat.split_once(':').map(|(_, r)| r.trim()) {
        if !rest.is_empty() {
            return rest.to_string();
        }
    }
    if let Some(rest) = strat
        .split_once('(')
        .and_then(|(_, r)| r.strip_suffix(')'))
        .map(str::trim)
    {
        if !rest.is_empty() {
            return rest.to_string();
        }
    }
    let loss = hop.loss_expr.trim();
    if !loss.is_empty() && loss != "0" {
        return loss.to_string();
    }
    if let Some(i) = item {
        if let Some(first) = i.assuming.first() {
            return first.clone();
        }
    }
    if !hop.detail.trim().is_empty() {
        return hop.detail.trim().to_string();
    }
    "Assump".to_string()
}

fn extract_leading_factor(loss: &str) -> CostNode {
    let s = loss.trim();
    if s.is_empty() || s == "0" {
        return CostNode::Const(1);
    }
    if let Some((left, _)) = split_top_level(s, '*') {
        return CostNode::parse_or_var(left);
    }
    if let Some(c) = CostNode::parse_opt(s) {
        return c;
    }
    CostNode::Const(1)
}

fn extract_arities(detail: &str) -> Vec<CostNode> {
    let mut out = Vec::new();
    for tok in detail.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        if let Ok(n) = tok.parse::<u64>() {
            if n > 0 {
                out.push(CostNode::Const(n));
            }
        }
    }
    if out.is_empty() {
        out.push(CostNode::Const(2));
    }
    out
}

fn emit_hop_cert(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let from = lean_string(&hop.from_game);
    let to = lean_string(&hop.to_game);
    let detail_text = if hop.detail.trim().is_empty() {
        hop.strategy.as_str()
    } else {
        hop.detail.as_str()
    };
    let detail = lean_string(detail_text);
    let bound = BoundNode::parse(&hop.loss_expr).to_lean();
    let strat_lower = hop.strategy.to_ascii_lowercase();

    // Hybrid lifts wrap their inner hop recursively so `isAdmitFree` checks inside too.
    if strat_lower.contains("hybrid") {
        let count = extract_leading_factor(&hop.loss_expr).to_lean();
        let inner = if hop.status == HopStatus::Admitted
            || hop.status == HopStatus::Failed
            || hop.status == HopStatus::Inconclusive
            || strat_lower.contains("admit")
            || strat_lower.contains("sorry")
        {
            format!("(.admitHop {from} {to} {detail} {bound})")
        } else if let Some(trace) = &hop.proof_trace {
            format!(
                "(.eggEquiv {from} {to} {})",
                lean_string_list(&trace.used_rules)
            )
        } else if detail_text.to_ascii_lowercase().contains("bad") {
            format!("(.badEvent {from} {to} {detail} {bound})")
        } else if detail_text.to_ascii_lowercase().contains("stat") {
            format!("(.statistical {from} {to} {detail} {bound})")
        } else {
            let assump = lean_string(&extract_assumption_name(hop, item));
            format!("(.assumptionReduction {from} {to} {assump} (.const 1))")
        };
        return format!(".hybridLift {from} {to} {count} {inner}");
    }

    // Any admitted, failed, or inconclusive hop MUST map to `.admitHop` so Lean rejects strict L3.
    if hop.status != HopStatus::Verified
        || strat_lower.contains("admit")
        || strat_lower.contains("sorry")
        || strat_lower.contains("todo")
    {
        return format!(".admitHop {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("fork") || strat_lower.contains("rewinding") || strat_lower.contains("special_sound") {
        let arities = extract_arities(detail_text)
            .into_iter()
            .map(|c| c.to_lean())
            .collect::<Vec<_>>()
            .join(", ");
        return format!(".treeForking {from} {to} [{arities}] {bound}");
    }

    if strat_lower.contains("o2h") || strat_lower.contains("qrom") || strat_lower.contains("quantum_ro") {
        return format!(".qromO2h {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("lrat") || strat_lower.contains("cryptanal") {
        let steps = extract_arities(detail_text)
            .first()
            .and_then(|n| match n {
                CostNode::Const(v) => Some(*v),
                _ => None,
            })
            .unwrap_or(0);
        return format!(".cryptanalyticLrat {from} {steps} {detail}");
    }

    if strat_lower.contains("bad")
        || strat_lower.contains("failure")
        || strat_lower.contains("collision")
        || strat_lower.contains("upto")
        || strat_lower.contains("up_to")
    {
        return format!(".badEvent {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("h_coeff") || strat_lower.contains("hcoeff") {
        return format!(".statistical {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("indiff") {
        return format!(".statistical {from} {to} {detail} {bound}");
    }

    if strat_lower == "agm"
        || strat_lower.starts_with("agm_")
        || strat_lower == "ggm"
        || strat_lower.starts_with("ggm_")
    {
        let assump = lean_string(&extract_assumption_name(hop, item));
        let factor = extract_leading_factor(&hop.loss_expr).to_lean();
        return format!(".assumptionReduction {from} {to} {assump} {factor}");
    }

    if strat_lower.contains("stat")
        || strat_lower.contains("tvd")
        || strat_lower.contains("leftover")
        || strat_lower.contains("lhl")
        || strat_lower.contains("entropy")
        || strat_lower.contains("schwartz")
        || strat_lower.contains("birthday")
    {
        return format!(".statistical {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("lean") {
        return format!(".leanEscape {from} {to} {detail}");
    }

    if strat_lower.contains("assumption")
        || strat_lower.contains("reduction")
        || strat_lower.contains("reduce")
        || strat_lower.contains("ddh")
        || strat_lower.contains("cdh")
        || strat_lower.contains("dlog")
        || strat_lower.contains("prf")
        || strat_lower.contains("prp")
        || strat_lower.contains("prg")
        || strat_lower.contains("mlwe")
        || strat_lower.contains("lwe")
        || strat_lower.contains("mlkem")
        || strat_lower.contains("sis")
        || strat_lower.contains("rsa")
        || strat_lower.contains("lpn")
        || strat_lower.contains("fiat")
        || strat_lower.contains("rom")
        || strat_lower.contains("ind_")
        || strat_lower.contains("euf")
    {
        let assump = lean_string(&extract_assumption_name(hop, item));
        let factor = extract_leading_factor(&hop.loss_expr).to_lean();
        return format!(".assumptionReduction {from} {to} {assump} {factor}");
    }

    if let Some(trace) = &hop.proof_trace {
        let rules = if trace.used_rules.is_empty() {
            vec![hop.strategy.clone()]
        } else {
            trace.used_rules.clone()
        };
        return format!(".eggEquiv {from} {to} {}", lean_string_list(&rules));
    }

    // Default verified hop: equivalence rewrite tagged with strategy name.
    format!(
        ".eggEquiv {from} {to} {}",
        lean_string_list(&[hop.strategy.clone()])
    )
}

fn collect_assumptions(thm: &TheoremProofReport, item: Option<&TheoremItem>) -> Vec<String> {
    let mut set = BTreeSet::new();
    if let Some(i) = item {
        for a in &i.assuming {
            let trimmed = a.trim();
            if !trimmed.is_empty() {
                set.insert(trimmed.to_string());
            }
        }
    }
    for hop in &thm.hops {
        let s = hop.strategy.to_ascii_lowercase();
        if s.contains("assumption")
            || s.contains("reduction")
            || s.contains("ddh")
            || s.contains("cdh")
            || s.contains("prf")
            || s.contains("mlwe")
            || s.contains("lwe")
            || s.contains("sis")
            || s.contains("fiat")
        {
            let name = extract_assumption_name(hop, item);
            if !name.is_empty() && name != "0" {
                set.insert(name);
            }
        }
    }
    set.into_iter().collect()
}

fn emit_resource_grade_sanity(ir: &TypedIr, mod_slug: &str, out: &mut String) {
    if ir.proto_items.is_empty() {
        return;
    }

    let mut grades = Vec::new();
    for (idx, proto) in ir.proto_items.iter().take(3).enumerate() {
        let rounds = CostNode::parse_or_var(&proto.rounds_expr);
        let queries = CostNode::Const(if proto.has_verify { 1 } else { 0 });
        let time = CostNode::Add(Box::new(rounds.clone()), Box::new(CostNode::Const(1)));
        let space = CostNode::Const(if proto.stateful { 1 } else { 0 });
        let name = format!("grade_{mod_slug}_{idx}");
        out.push_str(&format!(
            "def {name} : ResourceGrade String := {{\n\
               time    := {}\n\
               rounds  := {}\n\
               queries := {}\n\
               space   := {}\n\
             }}\n\n",
            time.to_lean(),
            rounds.to_lean(),
            queries.to_lean(),
            space.to_lean()
        ));
        grades.push((name, rounds));
    }

    while grades.len() < 3 {
        let idx = grades.len();
        let name = format!("grade_{mod_slug}_{idx}");
        out.push_str(&format!("def {name} : ResourceGrade String := ResourceGrade.zero\n\n"));
        grades.push((name, CostNode::Const(0)));
    }

    let g1 = &grades[0].0;
    let g2 = &grades[1].0;
    let g3 = &grades[2].0;
    let seq_thm = format!("{mod_slug}_resource_grade_seq_assoc");
    out.push_str(&format!(
        "theorem {seq_thm} :\n\
             ResourceGrade.SemEq\n\
               (ResourceGrade.seq (ResourceGrade.seq {g1} {g2}) {g3})\n\
               (ResourceGrade.seq {g1} (ResourceGrade.seq {g2} {g3})) :=\n\
           ResourceGrade.seq_assoc {g1} {g2} {g3}\n\n\
         #print axioms {seq_thm}\n\n"
    ));

    let r1 = format!("rounds_{mod_slug}_0");
    let r2 = format!("rounds_{mod_slug}_1");
    let r3 = format!("rounds_{mod_slug}_2");
    out.push_str(&format!(
        "def {r1} : CostExpr String := {}\n\
def {r2} : CostExpr String := {}\n\
def {r3} : CostExpr String := {}\n\n",
        grades[0].1.to_lean(),
        grades[1].1.to_lean(),
        grades[2].1.to_lean(),
    ));
    let add_thm = format!("{mod_slug}_rounds_add_assoc");
    out.push_str(&format!(
        "theorem {add_thm} :\n\
    CostExpr.SemEq\n\
      (.add (.add {r1} {r2}) {r3})\n\
      (.add {r1} (.add {r2} {r3})) :=\n\
  CostExpr.add_assoc {r1} {r2} {r3}\n\n\
#print axioms {add_thm}\n\n"
    ));
}

fn emit_rat_bound(loss_expr: &str) -> String {
    RatBoundRepr::parse(loss_expr).to_lean()
}

fn non_empty_detail<'a>(hop: &'a HopVerification, fallback: &'a str) -> &'a str {
    let d = hop.detail.trim();
    if !d.is_empty() {
        return d;
    }
    let s = hop.strategy.trim();
    if !s.is_empty() {
        return s;
    }
    fallback
}

fn infer_stat_method(hop: &HopVerification) -> String {
    let hay = format!(
        "{} {}",
        hop.strategy.to_ascii_lowercase(),
        hop.detail.to_ascii_lowercase()
    );
    if hay.contains("leftover") || hay.contains("lhl") || hay.contains("entropy") {
        ".leftoverHashLemma".to_string()
    } else if hay.contains("schwartz") || hay.contains("zippel") {
        ".schwartzZippel".to_string()
    } else if hay.contains("birthday") {
        ".birthdayBound".to_string()
    } else if hay.contains("lagrange") || hay.contains("interp") || hay.contains("shamir") {
        ".lagrangeInterp".to_string()
    } else if hay.contains("smear")
        || hay.contains("flood")
        || hay.contains("renyi")
        || hay.contains("drown")
    {
        ".smearing".to_string()
    } else if hay.contains("tvd")
        || hay.contains("total_variation")
        || hay.contains("total variation")
        || hay.contains("stat")
    {
        ".totalVariation".to_string()
    } else {
        let name = non_empty_detail(hop, "statistical");
        format!("(.custom {})", lean_string(name))
    }
}

fn infer_advantage_factor(loss_expr: &str) -> RatVal {
    let s = strip_outer_parens(loss_expr.trim());
    if let Some((left, _)) = split_top_level(s, '*') {
        if let Some(r) = RatVal::parse_exact(left) {
            if !r.is_zero() {
                return r;
            }
        }
    }
    if let Some(r) = RatVal::parse_exact(s) {
        if !r.is_zero() {
            return r;
        }
    }
    RatVal::one()
}

fn infer_o2h_variant(hop: &HopVerification) -> &'static str {
    let hay = format!(
        "{} {}",
        hop.strategy.to_ascii_lowercase(),
        hop.detail.to_ascii_lowercase()
    );
    if hay.contains("semi") {
        ".semiClassicalO2h"
    } else if hay.contains("double") || hay.contains("two_sided") {
        ".doubleSidedO2h"
    } else if hay.contains("measure") || hay.contains("reprogram") {
        ".measureAndReprogram"
    } else {
        ".standardO2h"
    }
}

fn infer_o2h_query_count(hop: &HopVerification) -> u64 {
    for src in [&hop.detail, &hop.strategy] {
        for tok in src.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            if let Ok(n) = tok.parse::<u64>() {
                if n > 0 {
                    return n;
                }
            }
        }
    }
    1
}

fn emit_bad_event_evidence(hop: &HopVerification) -> String {
    let flag = lean_string(non_empty_detail(hop, "bad_event"));
    let bound = emit_rat_bound(&hop.loss_expr);
    let low = hop.detail.to_ascii_lowercase().replace(' ', "");
    let identical_outside = !(low.contains("identicaloutside=false")
        || low.contains("identical_outside=false")
        || low.contains("diff_outside"));
    format!(
        ".badEvent {{ badFlag := {flag}, identicalOutside := {identical_outside}, prBadBound := {bound} }}"
    )
}

fn extract_bracket_kv(detail: &str, prefix: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let Some(start) = detail.find(prefix) else {
        return map;
    };
    let rest = &detail[start + prefix.len()..];
    let inner = rest.strip_suffix(']').unwrap_or(rest);
    for seg in inner.split(';') {
        if let Some((k, v)) = seg.split_once('=') {
            map.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        }
    }
    map
}

fn emit_hcoeff_evidence(hop: &HopVerification) -> String {
    let kv = extract_bracket_kv(&hop.detail, "h_coeff[");
    let total = emit_rat_bound(&hop.loss_expr);
    let bad_str = kv
        .get("bad")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| hop.loss_expr.clone());
    let ratio_str = kv
        .get("ratio")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| "0".to_string());
    let model_str = kv
        .get("model")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| non_empty_detail(hop, "h_coeff_transcript").to_string());
    let bad_rat = emit_rat_bound(&bad_str);
    let ratio_rat = emit_rat_bound(&ratio_str);
    format!(
        ".hCoeff {{ badTranscriptBound := {bad_rat}, goodRatioDeficit := {ratio_rat}, totalBound := {total}, transcriptModel := {} }}",
        lean_string(&model_str)
    )
}

fn emit_indiff_evidence(hop: &HopVerification) -> String {
    let kv = extract_bracket_kv(&hop.detail, "indiff[");
    let sim = kv
        .get("sim")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| "Sim".to_string());
    let query_budget = kv
        .get("q")
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(1);
    let capacity_bits = kv
        .get("c")
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(256);
    let bound = emit_rat_bound(&hop.loss_expr);
    format!(
        ".indiff {{ simulatorName := {}, queryBudget := {query_budget}, capacityBits := {capacity_bits}, indiffBound := {bound} }}",
        lean_string(&sim)
    )
}

fn emit_agm_evidence(hop: &HopVerification) -> String {
    let kv = extract_bracket_kv(&hop.detail, "agm[");
    let bits = kv
        .get("bits")
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(256);
    let deg = kv
        .get("deg")
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(1);
    let inputs = kv
        .get("inputs")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(1);
    let scheme = kv
        .get("scheme")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| non_empty_detail(hop, "agm_scheme").to_string());
    let bound = emit_rat_bound(&hop.loss_expr);
    format!(
        ".agm {{ groupOrderBits := {bits}, polyDegree := {deg}, numGroupInputs := {inputs}, extractionBound := {bound}, schemeTag := {} }}",
        lean_string(&scheme)
    )
}

fn emit_statistical_evidence(hop: &HopVerification) -> String {
    let method = infer_stat_method(hop);
    let dist = emit_rat_bound(&hop.loss_expr);
    let detail = lean_string(non_empty_detail(hop, "statistical"));
    format!(".statistical {{ method := {method}, distanceMax := {dist}, detail := {detail} }}")
}

fn emit_opt_reduction_endpoint_trace(opt: Option<&ReductionEndpointTraceIR>) -> String {
    let Some(trace) = opt else {
        return "none".to_string();
    };
    let (lhs_lean, rhs_lean) = if trace.reversed {
        (trace.rhs.to_lean(), trace.lhs.to_lean())
    } else {
        (trace.lhs.to_lean(), trace.rhs.to_lean())
    };
    let steps = trace
        .steps
        .iter()
        .map(|st| {
            let dir = RewriteDir::from_str(&st.direction);
            let before_expr = sexp_to_deep_crypto_expr(&st.before);
            let after_expr = sexp_to_deep_crypto_expr(&st.after);
            let path = find_rewrite_path(&st.rule_id, dir, &before_expr, &after_expr)
                .unwrap_or_default();
            let path_lit = format!(
                "[{}]",
                path.iter()
                    .map(|p| p.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            format!(
                "{{ ruleId := {}, dir := {}, path := {path_lit}, before := {}, after := {} }}",
                lean_string(&st.rule_id),
                dir.to_lean(),
                before_expr.to_lean(),
                after_expr.to_lean()
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("some {{ lhs := {lhs_lean}, rhs := {rhs_lean}, steps := [{steps}] }}")
}

fn emit_reduction_evidence(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let assump_raw = extract_assumption_name(hop, item);
    let assump = lean_string(&assump_raw);
    let adv_name = lean_string(&format!("B_{}", sanitize_ident(&assump_raw)));
    let factor = infer_advantage_factor(&hop.loss_expr).to_lean();
    let loss_term = emit_rat_bound(&hop.loss_expr);
    let real_tr = emit_opt_reduction_endpoint_trace(hop.reduction_real_trace.as_ref());
    let ideal_tr = emit_opt_reduction_endpoint_trace(hop.reduction_ideal_trace.as_ref());
    format!(
        ".assumptionReduction {{ assumptionName := {assump}, adversaryName := {adv_name}, advantageFactor := {factor}, reductionLossTerm := {loss_term}, realEndpointTrace := {real_tr}, idealEndpointTrace := {ideal_tr} }}"
    )
}

fn emit_qrom_o2h_evidence(hop: &HopVerification) -> String {
    let variant = infer_o2h_variant(hop);
    let query_count = infer_o2h_query_count(hop);
    let extract_bound = emit_rat_bound(&hop.loss_expr);
    let detail = lean_string(non_empty_detail(hop, "qrom_o2h"));
    format!(
        ".qromO2h {{ variant := {variant}, queryCount := {query_count}, extractBound := {extract_bound}, detail := {detail} }}"
    )
}

fn emit_hop_evidence(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let detail_text = non_empty_detail(hop, "hop");
    let detail = lean_string(detail_text);
    let strat_lower = hop.strategy.to_ascii_lowercase();

    if strat_lower.contains("hybrid") {
        let count_expr = lean_string(&extract_leading_factor_str(&hop.loss_expr));
        let inner = if hop.status != HopStatus::Verified
            || strat_lower.contains("admit")
            || strat_lower.contains("sorry")
        {
            format!("(.admitHop {detail})")
        } else if let Some(trace) = &hop.proof_trace {
            emit_rewrite_trace_evidence(trace, &hop.strategy)
        } else if detail_text.to_ascii_lowercase().contains("bad") {
            format!("({})", emit_bad_event_evidence(hop))
        } else if detail_text.to_ascii_lowercase().contains("stat") {
            format!("({})", emit_statistical_evidence(hop))
        } else if detail_text.to_ascii_lowercase().contains("o2h")
            || detail_text.to_ascii_lowercase().contains("qrom")
        {
            format!("({})", emit_qrom_o2h_evidence(hop))
        } else {
            format!("({})", emit_reduction_evidence(hop, item))
        };
        return format!(".hybridLift {count_expr} {inner}");
    }

    if hop.status != HopStatus::Verified
        || strat_lower.contains("admit")
        || strat_lower.contains("sorry")
        || strat_lower.contains("todo")
    {
        return format!(".admitHop {detail}");
    }

    if strat_lower.contains("fork")
        || strat_lower.contains("rewinding")
        || strat_lower.contains("special_sound")
    {
        let arities = extract_arities(detail_text)
            .into_iter()
            .filter_map(|c| match c {
                CostNode::Const(n) if n > 0 => Some(n.to_string()),
                _ => None,
            })
            .collect::<Vec<_>>();
        let arities_lit = if arities.is_empty() {
            "[2]".to_string()
        } else {
            format!("[{}]", arities.join(", "))
        };
        return format!(".treeForking {arities_lit}");
    }

    if strat_lower.contains("h_coeff") || strat_lower.contains("hcoeff") {
        return emit_hcoeff_evidence(hop);
    }

    if strat_lower.contains("indiff") {
        return emit_indiff_evidence(hop);
    }

    if strat_lower == "agm"
        || strat_lower.starts_with("agm_")
        || strat_lower == "ggm"
        || strat_lower.starts_with("ggm_")
    {
        return emit_agm_evidence(hop);
    }

    if strat_lower.contains("o2h")
        || strat_lower.contains("qrom")
        || strat_lower.contains("quantum_ro")
    {
        return emit_qrom_o2h_evidence(hop);
    }

    if strat_lower.contains("bad")
        || strat_lower.contains("failure")
        || strat_lower.contains("collision")
        || strat_lower.contains("upto")
        || strat_lower.contains("up_to")
    {
        return emit_bad_event_evidence(hop);
    }

    if strat_lower.contains("stat")
        || strat_lower.contains("tvd")
        || strat_lower.contains("leftover")
        || strat_lower.contains("lhl")
        || strat_lower.contains("entropy")
        || strat_lower.contains("schwartz")
        || strat_lower.contains("birthday")
    {
        return emit_statistical_evidence(hop);
    }

    if strat_lower.contains("lean") {
        return format!(".leanWitness {detail}");
    }

    if strat_lower.contains("assumption")
        || strat_lower.contains("reduction")
        || strat_lower.contains("reduce")
        || strat_lower.contains("ddh")
        || strat_lower.contains("cdh")
        || strat_lower.contains("dlog")
        || strat_lower.contains("prf")
        || strat_lower.contains("prp")
        || strat_lower.contains("prg")
        || strat_lower.contains("mlwe")
        || strat_lower.contains("lwe")
        || strat_lower.contains("mlkem")
        || strat_lower.contains("sis")
        || strat_lower.contains("rsa")
        || strat_lower.contains("lpn")
        || strat_lower.contains("fiat")
        || strat_lower.contains("rom")
        || strat_lower.contains("ind_")
        || strat_lower.contains("euf")
    {
        return emit_reduction_evidence(hop, item);
    }

    if let Some(trace) = &hop.proof_trace {
        return emit_rewrite_trace_evidence(trace, &hop.strategy);
    }

    let label = if hop.strategy.trim().is_empty() {
        "equiv".to_string()
    } else {
        hop.strategy.clone()
    };
    format!(".equivStrategy {}", lean_string_list(&[label]))
}

fn emit_rewrite_trace_evidence(
    trace: &proofoven_rewrite::RewriteProofTrace,
    fallback_strategy: &str,
) -> String {
    if !trace.steps.is_empty() {
        let lhs_expr = sexp_to_deep_crypto_expr(&trace.lhs);
        let rhs_expr = sexp_to_deep_crypto_expr(&trace.rhs);
        let steps = trace
            .steps
            .iter()
            .map(|st| {
                let dir = RewriteDir::from_str(&st.direction);
                let before_expr = sexp_to_deep_crypto_expr(&st.before);
                let after_expr = sexp_to_deep_crypto_expr(&st.after);
                let path = find_rewrite_path(&st.rule_id, dir, &before_expr, &after_expr)
                    .unwrap_or_default();
                let path_lit = format!(
                    "[{}]",
                    path.iter()
                        .map(|p| p.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                format!(
                    "{{ ruleId := {}, dir := {}, path := {path_lit}, before := {}, after := {} }}",
                    lean_string(&st.rule_id),
                    dir.to_lean(),
                    before_expr.to_lean(),
                    after_expr.to_lean()
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        if trace.reversed {
            format!(
                "(.cryptoExprEquiv {} {} [{steps}] true)",
                lhs_expr.to_lean(),
                rhs_expr.to_lean()
            )
        } else {
            format!(
                "(.cryptoExprEquiv {} {} [{steps}])",
                lhs_expr.to_lean(),
                rhs_expr.to_lean()
            )
        }
    } else if trace.lhs == trace.rhs && !trace.lhs.trim().is_empty() {
        let expr = sexp_to_deep_crypto_expr(&trace.lhs);
        let e_lean = expr.to_lean();
        format!("(.cryptoExprEquiv {e_lean} {e_lean} [])")
    } else {
        let labels = if trace.used_rules.is_empty() {
            vec![fallback_strategy.to_string()]
        } else {
            trace.used_rules.clone()
        };
        format!("(.equivStrategy {})", lean_string_list(&labels))
    }
}

fn extract_leading_factor_str(loss: &str) -> String {
    let s = loss.trim();
    if s.is_empty() || s == "0" {
        return "1".to_string();
    }
    if let Some((left, _)) = split_top_level(s, '*') {
        let l = left.trim();
        if !l.is_empty() {
            return l.to_string();
        }
    }
    "1".to_string()
}

fn emit_hop_proof(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let from = lean_string(&hop.from_game);
    let to = lean_string(&hop.to_game);
    let loss = RatBoundRepr::parse(&hop.loss_expr).to_lean();
    let evidence = emit_hop_evidence(hop, item);
    format!(
        "{{ fromGame := {from}, toGame := {to}, loss := {loss}, evidence := {evidence} }}"
    )
}

fn emit_inline_axiom_audit(qualified_thms: &[String], out: &mut String) {
    if qualified_thms.is_empty() {
        return;
    }
    let names = qualified_thms
        .iter()
        .map(|n| format!("`{n}"))
        .collect::<Vec<_>>()
        .join(", ");
    out.push_str(&format!(
        "open Lean Elab Command in\n\
#eval show CommandElabM Unit from do\n\
  let env ← getEnv\n\
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n\
  let thms : List Name := [{names}]\n\
  for thm in thms do\n\
    if !env.contains thm then\n\
      throwError \"E_LEAN_AXIOM_AUDIT_FAIL: missing theorem {{thm}}\"\n\
    let axioms := ((CollectAxioms.collect thm).run env).run {{}} |>.2.axioms\n\
    for ax in axioms do\n\
      if !allowed.contains ax then\n\
        throwError \"E_LEAN_AXIOM_AUDIT_FAIL: forbidden axiom {{ax}} used by {{thm}}\"\n\n"
    ));
}

/// Emit a complete, compiling Lean 4.16.0 `ProofCertificateV1` + mechanized `HopProof` module
/// importing `ProofOven.Kernel`, checking `checkHopChain`, exact `RatBound` dominance via
/// `hop_chain_bound_sound`, and compile-time Lean 4 axiom hygiene (`StrictClassical`).
pub fn emit_lean_certificate(ir: &TypedIr, report: &ProverReport) -> String {
    let module_ns = derive_module_name(ir, report);
    let mod_slug = sanitize_ident(
        module_ns
            .rsplit('.')
            .next()
            .unwrap_or("module"),
    )
    .to_ascii_lowercase();

    let mut out = String::new();
    out.push_str("/-\n");
    out.push_str(&format!("  Generated by proofoven-lean-bridge ({module_ns})\n"));
    out.push_str("  Target kernel: ProofOven.Kernel + HopProof (Lean 4.16.0, zero sorry)\n");
    out.push_str("-/\n\n");
    out.push_str("import Lean\n");
    out.push_str("import ProofOven.Kernel\n\n");
    out.push_str("open ProofOven.Kernel\n\n");
    out.push_str(&format!("namespace {module_ns}\n\n"));

    let rigor = format_rigor_level(ir.level);
    let mut audit_thms: Vec<String> = Vec::new();

    if report.theorems.is_empty() {
        let digest = effective_protocol_digest(ir, None);
        let cert_name = format!("cert_{mod_slug}");
        let hops_name = format!("hops_{mod_slug}");
        let claimed_name = format!("claimed_{mod_slug}");
        out.push_str(&format!(
            "def {cert_name} : ProofCertificateV1 String := {{\n\
               schemaVersion       := 1\n\
               protocolBlake3      := {}\n\
               scenarioId          := {}\n\
               rigorLevel          := {rigor}\n\
               targetClaim         := .gameIndist\n\
               declaredAssumptions := []\n\
               hops                := []\n\
               finalBoundAst       := .zero\n\
               axiomPolicy         := .strictClassical\n\
             }}\n\n\
             def {hops_name} : List HopProof := []\n\
             def {claimed_name} : RatBound := RatBound.zero\n\n",
            lean_string(&digest),
            lean_string(&mod_slug),
        ));
        // R3-BRG-05: Refuse to vacuously certify 0-theorem files (L0-L3) in Lean 4.
        out.push_str(
            "open Lean Elab Command in\n\
#eval show CommandElabM Unit from\n\
  throwError \"E_LEAN_NO_THEOREMS: cannot certify a file with 0 theorems in Lean 4 (fail closed)\"\n\n",
        );
    } else {
        let mut used_names: BTreeMap<String, usize> = BTreeMap::new();
        for thm in &report.theorems {
            let base = sanitize_ident(&thm.theorem_name).to_ascii_lowercase();
            let count = used_names.entry(base.clone()).or_insert(0);
            *count += 1;
            let slug = if *count == 1 {
                base
            } else {
                format!("{base}_{count}")
            };

            let item = ir.theorem_items.iter().find(|t| t.name == thm.theorem_name);
            let digest = effective_protocol_digest(ir, Some(thm));
            let claim = classify_claim(thm, item);
            let assumptions = collect_assumptions(thm, item);
            let mut hop_exprs: Vec<String> = thm
                .hops
                .iter()
                .map(|h| emit_hop_cert(h, item))
                .collect();
            // Group hops by proof case (`case_name`) so multi-case simulation theorems
            // (`honest`, `corrupt(L)`, `corrupt(S)`) verify each independent game chain
            // for continuity and exact advantage dominance against `claimed`.
            let mut case_groups: Vec<(String, Vec<String>)> = Vec::new();
            for h in &thm.hops {
                let cname = h.case_name.clone();
                let hp = emit_hop_proof(h, item);
                if let Some((_, list)) = case_groups.iter_mut().find(|(k, _)| k == &cname) {
                    list.push(hp);
                } else {
                    case_groups.push((cname, vec![hp]));
                }
            }
            if case_groups.is_empty() {
                case_groups.push(("default".to_string(), Vec::new()));
            }

            // Synthesize any unlogged admits reflected only in `admit_count`.
            let logged_admits = thm
                .hops
                .iter()
                .filter(|h| h.status == HopStatus::Admitted)
                .count();
            if thm.admit_count > logged_admits {
                for extra in 0..(thm.admit_count - logged_admits) {
                    hop_exprs.push(format!(
                        ".admitHop \"G_open_{extra}\" \"G_target_{extra}\" \"unlogged admit\" .zero"
                    ));
                    case_groups[0].1.push(format!(
                        "{{ fromGame := \"G_open_{extra}\", toGame := \"G_target_{extra}\", loss := RatBound.zero, evidence := .admitHop \"unlogged admit\" }}"
                    ));
                }
            }

            let format_list = |items: &[String]| -> String {
                if items.is_empty() {
                    "[]".to_string()
                } else {
                    let mut s = String::from("[\n");
                    for (idx, h) in items.iter().enumerate() {
                        s.push_str("    ");
                        s.push_str(h);
                        if idx + 1 < items.len() {
                            s.push(',');
                        }
                        s.push('\n');
                    }
                    s.push_str("  ]");
                    s
                }
            };

            let hops_block = format_list(&hop_exprs);
            let final_bound = BoundNode::parse(&thm.claimed_bound).to_lean();
            let claimed_rat = RatBoundRepr::parse(&thm.claimed_bound).to_lean();
            let cert_name = format!("cert_{slug}");
            let claimed_name = format!("claimed_{slug}");

            out.push_str(&format!(
                "def {cert_name} : ProofCertificateV1 String := {{\n\
                   schemaVersion       := 1\n\
                   protocolBlake3      := {}\n\
                   scenarioId          := {}\n\
                   rigorLevel          := {rigor}\n\
                   targetClaim         := {claim}\n\
                   declaredAssumptions := {}\n\
                   hops                := {hops_block}\n\
                   finalBoundAst       := {final_bound}\n\
                   axiomPolicy         := .strictClassical\n\
                 }}\n\n\
                 def {claimed_name} : RatBound := {claimed_rat}\n\n",
                lean_string(&digest),
                lean_string(&thm.theorem_name),
                lean_string_list(&assumptions),
            ));

            let multi_case = case_groups.len() > 1;
            let mut case_defs: Vec<(String, String)> = Vec::new();
            for (ci, (_cname, hp_list)) in case_groups.iter().enumerate() {
                let hname = if multi_case {
                    format!("hops_{slug}_case_{ci}")
                } else {
                    format!("hops_{slug}")
                };
                let suffix = if multi_case {
                    format!("{slug}_case_{ci}")
                } else {
                    slug.clone()
                };
                let block = format_list(hp_list);
                out.push_str(&format!("def {hname} : List HopProof := {block}\n\n"));
                case_defs.push((hname, suffix));
            }

            // At L3, verify BOTH strict admit-free certificate AND mechanized HopProof chain(s) +
            // exact rational/symbolic advantage-sum bound `sumHopLosses ≤ claimed` for each case.
            if ir.level == Level::L3 {
                let thm_name = format!("{slug}_cert_valid");
                out.push_str(&format!(
                    "theorem {thm_name} : {cert_name}.isStrictL3Valid = true := by decide\n\
                     #print axioms {thm_name}\n\n"
                ));
                audit_thms.push(format!("{module_ns}.{thm_name}"));
                for (hname, suffix) in &case_defs {
                    let chain_thm = format!("{suffix}_hop_chain_valid");
                    let bound_thm = format!("{suffix}_bound_sound");
                    out.push_str(&format!(
                        "theorem {chain_thm} : checkCryptoExprHopChain {hname} {claimed_name} = true := by decide\n\
                         theorem {bound_thm} : sumHopLosses {hname} ≤ {claimed_name} := by\n\
                           have h := {chain_thm}\n\
                           unfold checkCryptoExprHopChain at h\n\
                           simp only [Bool.and_eq_true] at h\n\
                           exact hop_chain_bound_sound {hname} {claimed_name} h.1\n\n\
                         #print axioms {chain_thm}\n\
                         #print axioms {bound_thm}\n\n"
                    ));
                    audit_thms.push(format!("{module_ns}.{chain_thm}"));
                    audit_thms.push(format!("{module_ns}.{bound_thm}"));
                }
            } else {
                // R3-BRG-05: Never vacuously certify L0-L2 admitted, burnt, or underbaked theorems
                // via `schemaVersion = 1 := by rfl`!
                let has_admit_or_fail = thm.admit_count > 0
                    || !thm.bound_algebra_valid
                    || matches!(
                        thm.verdict,
                        proofoven_ir::OvenVerdict::Burnt
                            | proofoven_ir::OvenVerdict::Underbaked
                            | proofoven_ir::OvenVerdict::ParBaked
                    )
                    || thm.hops.iter().any(|h| h.status != HopStatus::Verified);
                if has_admit_or_fail {
                    out.push_str(&format!(
                        "open Lean Elab Command in\n\
#eval show CommandElabM Unit from\n\
  throwError \"E_LEAN_UNVERIFIED_THEOREM: theorem {} (level {:?}) has open admits, failed hops, or invalid bound (fail closed)\"\n\n",
                        thm.theorem_name, ir.level
                    ));
                } else {
                    let thm_name = format!("{slug}_schema_valid");
                    out.push_str(&format!(
                        "theorem {thm_name} : {cert_name}.schemaVersion = 1 := by rfl\n\n\
                         #print axioms {thm_name}\n\n"
                    ));
                }
            }
        }
    }

    emit_resource_grade_sanity(ir, &mod_slug, &mut out);
    if ir.level == Level::L3 {
        if !ir.proto_items.is_empty() {
            audit_thms.push(format!("{module_ns}.{mod_slug}_resource_grade_seq_assoc"));
            audit_thms.push(format!("{module_ns}.{mod_slug}_rounds_add_assoc"));
        }
        emit_inline_axiom_audit(&audit_thms, &mut out);
    }
    out.push_str(&format!("end {module_ns}\n"));
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum LratStep {
    Add {
        id: u64,
        lits: Vec<i64>,
        hints: Vec<u64>,
    },
    Del {
        id: u64,
        deleted_ids: Vec<u64>,
    },
}

fn lrat_err(msg: impl Into<String>) -> String {
    format!("E_LEAN_LRAT_INVALID: {}", msg.into())
}

fn parse_lrat_steps(lrat_text: &str) -> Result<Vec<LratStep>, String> {
    let mut steps = Vec::new();

    for (line_idx, raw_line) in lrat_text.lines().enumerate() {
        let line_no = line_idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if tokens.len() < 2 {
            return Err(lrat_err(format!("line {line_no}: truncated LRAT step")));
        }

        let id: u64 = tokens[0]
            .parse()
            .map_err(|_| lrat_err(format!("line {line_no}: invalid clause ID '{}'", tokens[0])))?;
        if id == 0 {
            return Err(lrat_err(format!("line {line_no}: clause ID cannot be 0")));
        }

        if tokens[1] == "d" {
            if *tokens.last().unwrap_or(&"") != "0" {
                return Err(lrat_err(format!(
                    "line {line_no}: deletion step missing terminating 0"
                )));
            }
            let mut deleted_ids = Vec::new();
            for tok in &tokens[2..tokens.len() - 1] {
                let del_id: u64 = tok.parse().map_err(|_| {
                    lrat_err(format!("line {line_no}: invalid deleted clause ID '{tok}'"))
                })?;
                if del_id == 0 {
                    return Err(lrat_err(format!(
                        "line {line_no}: deleted clause ID cannot be 0"
                    )));
                }
                deleted_ids.push(del_id);
            }
            steps.push(LratStep::Del { id, deleted_ids });
        } else {
            let mut idx = 1usize;
            let mut lits = Vec::new();
            let mut found_lit_end = false;
            while idx < tokens.len() {
                let tok = tokens[idx];
                idx += 1;
                if tok == "0" {
                    found_lit_end = true;
                    break;
                }
                let lit: i64 = tok.parse().map_err(|_| {
                    lrat_err(format!("line {line_no}: invalid literal '{tok}'"))
                })?;
                lits.push(lit);
            }
            if !found_lit_end {
                return Err(lrat_err(format!(
                    "line {line_no}: addition step missing literal-list terminator 0"
                )));
            }

            let mut hints = Vec::new();
            let mut found_hint_end = false;
            while idx < tokens.len() {
                let tok = tokens[idx];
                idx += 1;
                if tok == "0" {
                    found_hint_end = true;
                    break;
                }
                let hint: u64 = tok.parse().map_err(|_| {
                    lrat_err(format!("line {line_no}: invalid hint clause ID '{tok}'"))
                })?;
                hints.push(hint);
            }
            if !found_hint_end {
                return Err(lrat_err(format!(
                    "line {line_no}: addition step missing hint-list terminator 0"
                )));
            }
            if idx != tokens.len() {
                return Err(lrat_err(format!(
                    "line {line_no}: unexpected trailing tokens after hint terminator"
                )));
            }

            steps.push(LratStep::Add { id, lits, hints });
        }
    }

    if steps.is_empty() {
        return Err(lrat_err("empty LRAT proof payload"));
    }

    Ok(steps)
}

fn check_rup_step(db: &BTreeMap<u64, Vec<i64>>, clause: &[i64], hints: &[u64]) -> Result<(), String> {
    if hints.is_empty() {
        return Err("addition step has empty hint list".to_string());
    }

    let mut assign: BTreeSet<i64> = clause.iter().map(|&l| -l).collect();

    for (pos, &hint_id) in hints.iter().enumerate() {
        let hint_clause = db
            .get(&hint_id)
            .ok_or_else(|| format!("hint references unknown or deleted clause ID {hint_id}"))?;

        let mut satisfied = false;
        let mut unassigned = Vec::new();
        for &lit in hint_clause {
            if assign.contains(&lit) {
                satisfied = true;
                break;
            }
            if !assign.contains(&-lit) {
                unassigned.push(lit);
            }
        }

        if satisfied {
            return Err(format!(
                "hint clause ID {hint_id} is already satisfied under current RUP assignment"
            ));
        }

        match unassigned.as_slice() {
            [] => {
                if pos + 1 != hints.len() {
                    return Err(format!(
                        "conflict reached early at hint ID {hint_id} with trailing hints"
                    ));
                }
                return Ok(());
            }
            [unit] => {
                assign.insert(*unit);
            }
            _ => {
                return Err(format!(
                    "hint clause ID {hint_id} is not unit ({} unassigned literals)",
                    unassigned.len()
                ));
            }
        }
    }

    Err("RUP hints did not derive a conflict".to_string())
}

fn validate_lrat_steps(cnf_clauses: &[Vec<i64>], steps: &[LratStep]) -> Result<(), String> {
    if cnf_clauses.is_empty() {
        return Err(
            "E_LEAN_LRAT_NO_CNF: L3 LRAT verification requires a concrete CNF formula".to_string(),
        );
    }

    let mut db: BTreeMap<u64, Vec<i64>> = BTreeMap::new();
    let mut last_id = cnf_clauses.len() as u64;

    for (idx, clause) in cnf_clauses.iter().enumerate() {
        for &lit in clause {
            if lit == 0 {
                return Err(lrat_err(format!("CNF clause {} contains literal 0", idx + 1)));
            }
        }
        db.insert((idx + 1) as u64, clause.clone());
    }

    let mut derived_empty = false;

    for (step_idx, step) in steps.iter().enumerate() {
        match step {
            LratStep::Add { id, lits, hints } => {
                if *id <= last_id {
                    return Err(lrat_err(format!(
                        "step {}: clause ID {id} is not strictly greater than previous ID {last_id}",
                        step_idx + 1
                    )));
                }
                if derived_empty {
                    return Err(lrat_err(format!(
                        "step {}: unexpected addition after empty clause derivation",
                        step_idx + 1
                    )));
                }
                if let Err(reason) = check_rup_step(&db, lits, hints) {
                    return Err(lrat_err(format!("step {} (clause {id}): {reason}", step_idx + 1)));
                }
                db.insert(*id, lits.clone());
                last_id = *id;
                if lits.is_empty() {
                    derived_empty = true;
                }
            }
            LratStep::Del { id, deleted_ids } => {
                if *id < last_id {
                    return Err(lrat_err(format!(
                        "step {}: deletion step ID {id} precedes last ID {last_id}",
                        step_idx + 1
                    )));
                }
                for &del_id in deleted_ids {
                    if db.remove(&del_id).is_none() {
                        return Err(lrat_err(format!(
                            "step {}: deletion references unknown or already-deleted clause ID {del_id}",
                            step_idx + 1
                        )));
                    }
                }
            }
        }
    }

    if !derived_empty {
        return Err(lrat_err("LRAT proof does not derive the empty clause (UNSAT)"));
    }

    Ok(())
}

fn format_lean_int(v: i64) -> String {
    format!("({v} : Int)")
}

fn format_lean_clause(lits: &[i64]) -> String {
    if lits.is_empty() {
        "[]".to_string()
    } else {
        format!(
            "[{}]",
            lits.iter().map(|&l| format_lean_int(l)).collect::<Vec<_>>().join(", ")
        )
    }
}

fn format_lean_nat_list(ids: &[u64]) -> String {
    if ids.is_empty() {
        "[]".to_string()
    } else {
        format!(
            "[{}]",
            ids.iter().map(|id| id.to_string()).collect::<Vec<_>>().join(", ")
        )
    }
}

/// Validate an LRAT payload against a concrete CNF formula (forbidding empty-CNF fallback with
/// `E_LEAN_LRAT_NO_CNF` and rejecting corrupted hints/clauses with `E_LEAN_LRAT_INVALID`),
/// and emit a Lean 4.16.0 module that kernel-checks `ProofOven.Kernel.Lrat.checkLrat` and
/// derives `ProofOven.Kernel.Lrat.Unsatisfiable cnfFormula` via `checkLrat_sound`.
pub fn emit_lrat_check_lean(
    module_name: &str,
    cnf_clauses: &[Vec<i64>],
    lrat_text: &str,
) -> Result<String, String> {
    if cnf_clauses.is_empty() {
        return Err(
            "E_LEAN_LRAT_NO_CNF: L3 LRAT verification requires a concrete CNF formula".to_string(),
        );
    }

    let steps = parse_lrat_steps(lrat_text)?;
    validate_lrat_steps(cnf_clauses, &steps)?;

    let ns = format!("ProofOven.Cert.{}", sanitize_module_name(module_name));
    let slug = sanitize_ident(module_name).to_ascii_lowercase();
    let digest = blake3::hash(lrat_text.as_bytes()).to_hex().to_string();

    let mut out = String::new();
    out.push_str("import Lean\n");
    out.push_str("import ProofOven.Kernel\n\n");
    out.push_str("open ProofOven.Kernel\n");
    out.push_str("open ProofOven.Kernel.Lrat\n\n");
    out.push_str(&format!("namespace {ns}\n\n"));

    let cnf_literals = cnf_clauses
        .iter()
        .map(|c| format_lean_clause(c))
        .collect::<Vec<_>>()
        .join(",\n  ");
    out.push_str(&format!(
        "def cnfFormula : CnfFormula := [\n  {cnf_literals}\n]\n\n"
    ));

    let step_literals = steps
        .iter()
        .map(|s| match s {
            LratStep::Add { id, lits, hints } => format!(
                ".add {id} {} {}",
                format_lean_clause(lits),
                format_lean_nat_list(hints)
            ),
            LratStep::Del { id, deleted_ids } => {
                format!(".del {id} {}", format_lean_nat_list(deleted_ids))
            }
        })
        .collect::<Vec<_>>()
        .join(",\n  ");

    out.push_str(&format!(
        "def lratSteps : List LratStep := [\n  {step_literals}\n]\n\n"
    ));

    out.push_str(&format!(
        "def cert_{slug} : ProofCertificateV1 String := {{\n\
           schemaVersion       := 1\n\
           protocolBlake3      := {}\n\
           scenarioId          := {}\n\
           rigorLevel          := .L3\n\
           targetClaim         := .cryptanalyticBound\n\
           declaredAssumptions := []\n\
           hops                := [.cryptanalyticLrat {} {} {}]\n\
           finalBoundAst       := .zero\n\
           axiomPolicy         := .strictClassical\n\
         }}\n\n",
        lean_string(&digest),
        lean_string(module_name),
        lean_string(module_name),
        steps.len(),
        lean_string(&digest),
    ));

    let valid_thm = format!("{slug}_lrat_valid");
    let unsat_thm = format!("{slug}_unsat");
    out.push_str(&format!(
        "theorem {valid_thm} :\n\
           ProofOven.Kernel.Lrat.checkLrat cnfFormula lratSteps = true ∧\n\
           cert_{slug}.isStrictL3Valid = true := by decide\n\n\
         theorem {unsat_thm} : ProofOven.Kernel.Lrat.Unsatisfiable cnfFormula :=\n\
           ProofOven.Kernel.Lrat.checkLrat_sound cnfFormula lratSteps {valid_thm}.1\n\n\
         #print axioms {valid_thm}\n\
         #print axioms {unsat_thm}\n\n"
    ));

    emit_inline_axiom_audit(
        &[format!("{ns}.{valid_thm}"), format!("{ns}.{unsat_thm}")],
        &mut out,
    );

    out.push_str(&format!("end {ns}\n"));
    Ok(out)
}
