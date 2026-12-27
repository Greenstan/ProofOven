use blake3::Hasher;
use proofoven_ir::{TheoremItem, TypedIr};
use proofoven_prover::{HopStatus, HopVerification, ProverReport, TheoremProofReport};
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

/// Emit a complete, compiling Lean 4.16.0 `ProofCertificateV1` module importing `ProofOven.Kernel`.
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
    out.push_str("  Target kernel: ProofOven.Kernel (Lean 4.16.0, zero sorry)\n");
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel\n\n");
    out.push_str("open ProofOven.Kernel\n\n");
    out.push_str(&format!("namespace {module_ns}\n\n"));

    let rigor = format_rigor_level(ir.level);

    if report.theorems.is_empty() {
        let digest = effective_protocol_digest(ir, None);
        let cert_name = format!("cert_{mod_slug}");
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
             }}\n\n",
            lean_string(&digest),
            lean_string(&mod_slug),
        ));
        if ir.level == Level::L3 {
            let thm = format!("{mod_slug}_cert_valid");
            out.push_str(&format!(
                "theorem {thm} : {cert_name}.isStrictL3Valid = true := by decide\n\n\
                 #print axioms {thm}\n\n"
            ));
        } else {
            let thm = format!("{mod_slug}_schema_valid");
            out.push_str(&format!(
                "theorem {thm} : {cert_name}.schemaVersion = 1 := by rfl\n\n\
                 #print axioms {thm}\n\n"
            ));
        }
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
                }
            }

            let hops_block = if hop_exprs.is_empty() {
                "[]".to_string()
            } else {
                let mut s = String::from("[\n");
                for (idx, h) in hop_exprs.iter().enumerate() {
                    s.push_str("    ");
                    s.push_str(h);
                    if idx + 1 < hop_exprs.len() {
                        s.push(',');
                    }
                    s.push('\n');
                }
                s.push_str("  ]");
                s
            };

            let final_bound = BoundNode::parse(&thm.claimed_bound).to_lean();
            let cert_name = format!("cert_{slug}");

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
                 }}\n\n",
                lean_string(&digest),
                lean_string(&thm.theorem_name),
                lean_string_list(&assumptions),
            ));

            // Always assert `isStrictL3Valid = true` at L3 so Lean's kernel rejects any `admitHop`.
            if ir.level == Level::L3 {
                let thm_name = format!("{slug}_cert_valid");
                out.push_str(&format!(
                    "theorem {thm_name} : {cert_name}.isStrictL3Valid = true := by decide\n\n\
                     #print axioms {thm_name}\n\n"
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

    emit_resource_grade_sanity(ir, &mod_slug, &mut out);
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
    let has_cnf = !cnf_clauses.is_empty();
    let mut db: BTreeMap<u64, Vec<i64>> = BTreeMap::new();
    let mut deleted: BTreeSet<u64> = BTreeSet::new();
    let mut last_id = if has_cnf { cnf_clauses.len() as u64 } else { 0 };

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
                if has_cnf {
                    if let Err(reason) = check_rup_step(&db, lits, hints) {
                        return Err(lrat_err(format!("step {} (clause {id}): {reason}", step_idx + 1)));
                    }
                    db.insert(*id, lits.clone());
                } else {
                    if hints.is_empty() {
                        return Err(lrat_err(format!(
                            "step {} (clause {id}): addition step has empty hint list",
                            step_idx + 1
                        )));
                    }
                    for &hint_id in hints {
                        if hint_id == 0 || hint_id >= *id || deleted.contains(&hint_id) {
                            return Err(lrat_err(format!(
                                "step {} (clause {id}): invalid or deleted hint clause ID {hint_id}",
                                step_idx + 1
                            )));
                        }
                    }
                    db.insert(*id, lits.clone());
                }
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
                    if has_cnf {
                        if db.remove(&del_id).is_none() {
                            return Err(lrat_err(format!(
                                "step {}: deletion references unknown or already-deleted clause ID {del_id}",
                                step_idx + 1
                            )));
                        }
                    } else if del_id == 0 || del_id > last_id || deleted.contains(&del_id) {
                        return Err(lrat_err(format!(
                            "step {}: deletion references invalid or already-deleted clause ID {del_id}",
                            step_idx + 1
                        )));
                    } else {
                        db.remove(&del_id);
                    }
                    deleted.insert(del_id);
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

/// Validate an LRAT payload (rejecting corrupted clause/literal/hint IDs with `E_LEAN_LRAT_INVALID`)
/// and emit a self-contained Lean 4.16.0 module that kernel-checks the LRAT certificate.
pub fn emit_lrat_check_lean(
    module_name: &str,
    cnf_clauses: &[Vec<i64>],
    lrat_text: &str,
) -> Result<String, String> {
    let steps = parse_lrat_steps(lrat_text)?;
    validate_lrat_steps(cnf_clauses, &steps)?;

    let ns = format!("ProofOven.Cert.{}", sanitize_module_name(module_name));
    let slug = sanitize_ident(module_name).to_ascii_lowercase();
    let digest = blake3::hash(lrat_text.as_bytes()).to_hex().to_string();

    let mut out = String::new();
    out.push_str("import ProofOven.Kernel\n\n");
    out.push_str("open ProofOven.Kernel\n\n");
    out.push_str(&format!("namespace {ns}\n\n"));

    out.push_str(
        "inductive LratStep where\n\
         | add (cid : Nat) (lits : List Int) (hints : List Nat)\n\
         | del (cid : Nat) (ids : List Nat)\n\
         deriving DecidableEq, Repr\n\n",
    );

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

    if !cnf_clauses.is_empty() {
        let init_db = cnf_clauses
            .iter()
            .enumerate()
            .map(|(i, c)| format!("({}, {})", i + 1, format_lean_clause(c)))
            .collect::<Vec<_>>()
            .join(",\n  ");
        out.push_str(&format!(
            "def initDb : List (Nat × List Int) := [\n  {init_db}\n]\n\n\
inductive ClauseStatus where\n\
  | sat\n\
  | conflict\n\
  | unit (l : Int)\n\
  | openClause\n\
  deriving DecidableEq, Repr\n\n\
def scanClause (assign : List Int) : List Int → Option Int → ClauseStatus\n\
  | [], none => .conflict\n\
  | [], some u => .unit u\n\
  | l :: ls, pending =>\n\
    if assign.contains l then .sat\n\
    else if assign.contains (-l) then scanClause assign ls pending\n\
    else\n\
      match pending with\n\
      | none => scanClause assign ls (some l)\n\
      | some _ => .openClause\n\n\
def propagateHints (db : List (Nat × List Int)) (assign : List Int) : List Nat → Bool\n\
  | [] => false\n\
  | h :: hs =>\n\
    match db.find? (fun entry => entry.1 == h) with\n\
    | none => false\n\
    | some (_, c) =>\n\
      match scanClause assign c none with\n\
      | .conflict => hs.isEmpty\n\
      | .unit u => propagateHints db (u :: assign) hs\n\
      | .sat => false\n\
      | .openClause => false\n\n\
def checkStep (db : List (Nat × List Int)) (lastId : Nat) : LratStep → Option (List (Nat × List Int) × Nat)\n\
  | .add cid lits hints =>\n\
    if cid ≤ lastId then none\n\
    else if !lits.all (fun l => l != 0) then none\n\
    else if !propagateHints db (lits.map (fun l => -l)) hints then none\n\
    else some ((cid, lits) :: db, cid)\n\
  | .del cid ids =>\n\
    if cid < lastId then none\n\
    else if !ids.all (fun id => db.any (fun entry => entry.1 == id)) then none\n\
    else some (db.filter (fun entry => !ids.contains entry.1), lastId)\n\n\
def checkLrat (db : List (Nat × List Int)) (lastId : Nat) : List LratStep → Bool\n\
  | [] => false\n\
  | [s] =>\n\
    (match checkStep db lastId s, s with\n\
    | some _, .add _ [] _ => true\n\
    | _, _ => false)\n\
  | s :: rest =>\n\
    (match checkStep db lastId s with\n\
    | none => false\n\
    | some (db', lastId') => checkLrat db' lastId' rest)\n\n\
theorem {slug}_lrat_valid : checkLrat initDb {} lratSteps = true ∧ cert_{slug}.isStrictL3Valid = true := by decide\n\n\
#print axioms {slug}_lrat_valid\n\n",
            cnf_clauses.len(),
        ));
    } else {
        out.push_str(&format!(
            "def checkStructural (lastId : Nat) (deleted : List Nat) : List LratStep → Bool\n\
  | [] => false\n\
  | [.add cid [] hints] =>\n\
    cid > lastId && !hints.isEmpty && hints.all (fun h => h > 0 && h < cid && !deleted.contains h)\n\
  | [.del _ _] => false\n\
  | .add cid lits hints :: rest =>\n\
    cid > lastId &&\n\
    lits.all (fun l => l != 0) &&\n\
    !hints.isEmpty &&\n\
    hints.all (fun h => h > 0 && h < cid && !deleted.contains h) &&\n\
    checkStructural cid deleted rest\n\
  | .del cid ids :: rest =>\n\
    cid ≥ lastId &&\n\
    ids.all (fun d => d > 0 && d ≤ lastId && !deleted.contains d) &&\n\
    checkStructural lastId (ids ++ deleted) rest\n\n\
theorem {slug}_lrat_valid : checkStructural 0 [] lratSteps = true ∧ cert_{slug}.isStrictL3Valid = true := by decide\n\n\
#print axioms {slug}_lrat_valid\n\n"
        ));
    }

    out.push_str(&format!("end {ns}\n"));
    Ok(out)
}
