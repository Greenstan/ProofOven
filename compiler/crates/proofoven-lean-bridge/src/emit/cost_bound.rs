use super::ident::lean_string;

/// Symbolic `CostExpr String` representation matching `ProofOven.Kernel.CostExpr`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum CostNode {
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
    pub(super) fn to_lean(&self) -> String {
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

    pub(super) fn parse_opt(input: &str) -> Option<Self> {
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

    pub(super) fn parse_or_var(input: &str) -> Self {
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
pub(super) enum BoundNode {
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
    pub(super) fn to_lean(&self) -> String {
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

    pub(super) fn parse(input: &str) -> Self {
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

pub(super) fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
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

pub(super) fn strip_outer_parens(mut s: &str) -> &str {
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

pub(super) fn split_top_level(s: &str, op: char) -> Option<(&str, &str)> {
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
