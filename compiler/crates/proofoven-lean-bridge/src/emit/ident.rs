use blake3::Hasher;
use proofoven_ir::{TheoremItem, TypedIr};
use proofoven_prover::{ProverReport, TheoremProofReport};
use proofoven_syntax::Level;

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

pub(super) fn lean_string_list(items: &[String]) -> String {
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

pub(super) fn format_rigor_level(level: Level) -> &'static str {
    match level {
        Level::L0 => ".L0",
        Level::L1 => ".L1",
        Level::L2 => ".L2",
        Level::L3 => ".L3",
    }
}

pub(super) fn effective_protocol_digest(ir: &TypedIr, thm: Option<&TheoremProofReport>) -> String {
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

pub(super) fn classify_claim(thm: &TheoremProofReport, item: Option<&TheoremItem>) -> &'static str {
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
