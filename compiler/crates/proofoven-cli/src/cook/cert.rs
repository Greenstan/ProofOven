use proofoven_syntax::{SourceFile, TopDecl};

/// Strip Rust line/block comments and string literals before scanning for bare `unsafe`
/// tokens so comments or string data never cause false positives (`DEEP-AUX-06`).
fn strip_comments_and_strings(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut out = String::with_capacity(len);
    while i < len {
        // Line comment `// ...`
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            out.push(' ');
            continue;
        }
        // Block comment `/* ... */`
        if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        // Raw string literal `r#"..."#`
        if bytes[i] == b'r' && i + 1 < len && (bytes[i + 1] == b'#' || bytes[i + 1] == b'"') {
            let mut j = i + 1;
            let mut hashes = 0usize;
            while j < len && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < len && bytes[j] == b'"' {
                j += 1;
                while j < len {
                    if bytes[j] == b'"' {
                        let mut k = 0usize;
                        while k < hashes && j + 1 + k < len && bytes[j + 1 + k] == b'#' {
                            k += 1;
                        }
                        if k == hashes {
                            j += 1 + hashes;
                            break;
                        }
                    }
                    j += 1;
                }
                i = j;
                out.push(' ');
                continue;
            }
        }
        // Character literal: `'\u{...}'`, `'\x..'`, `'\.'`, or `'.'`
        // Checked before `"` so `let q = '"';` cannot start a fake string literal,
        // without swallowing Rust lifetimes like `'a` or `'static`.
        if bytes[i] == b'\'' {
            if i + 1 < len && bytes[i + 1] == b'\\' {
                if i + 3 < len && bytes[i + 2] == b'u' && bytes[i + 3] == b'{' {
                    let mut j = i + 4;
                    while j < len && (bytes[j].is_ascii_hexdigit() || bytes[j] == b'_') {
                        j += 1;
                    }
                    if j > i + 4 && j + 1 < len && bytes[j] == b'}' && bytes[j + 1] == b'\'' {
                        i = j + 2;
                        out.push(' ');
                        continue;
                    }
                } else if i + 5 < len
                    && bytes[i + 2] == b'x'
                    && bytes[i + 3].is_ascii_hexdigit()
                    && bytes[i + 4].is_ascii_hexdigit()
                    && bytes[i + 5] == b'\''
                {
                    i += 6;
                    out.push(' ');
                    continue;
                } else if i + 3 < len && bytes[i + 2].is_ascii() && bytes[i + 3] == b'\'' {
                    i += 4;
                    out.push(' ');
                    continue;
                }
            } else if let Some(ch) = src[i + 1..].chars().next() {
                let next_i = i + 1 + ch.len_utf8();
                if ch != '\'' && ch != '\\' && next_i < len && bytes[next_i] == b'\'' {
                    i = next_i + 1;
                    out.push(' ');
                    continue;
                }
            }
        }
        // Regular string literal `"..."`
        if bytes[i] == b'"' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            out.push(' ');
            continue;
        }
        let Some(ch) = src[i..].chars().next() else {
            break;
        };
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

pub(super) fn has_unsafe_rust_token(src: &str) -> bool {
    let body = src
        .lines()
        .filter(|l| !l.trim_start().starts_with("#![forbid(unsafe_code)]"))
        .collect::<Vec<_>>()
        .join("\n");
    let stripped = strip_comments_and_strings(&body);
    stripped
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| tok == "unsafe")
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

pub(super) fn sanitize_lean_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for (i, ch) in raw.chars().enumerate() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            if i == 0 && ch.is_ascii_digit() {
                out.push('_');
            }
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().all(|c| c == '_') {
        "Module".to_string()
    } else if out.starts_with('_') || is_lean_keyword(&out) {
        format!("po_{out}")
    } else {
        out
    }
}

/// Sanitize arbitrary untrusted text for interpolation into a single-line Lean 4 `--` comment
/// (`R2-SEC-01`). Strips all newlines, CR, Unicode line/paragraph separators, ASCII control
/// characters, and bidi controls, AND breaks every `/-` and `-/` sequence in a single O(n) pass
/// so neither single-line nor block comment breakout is possible.
fn sanitize_lean_comment_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev: Option<char> = None;
    for ch in s.chars() {
        let normalized = match ch {
            '\n' | '\r' | '\u{0085}' | '\u{2028}' | '\u{2029}' => ' ',
            c if (c as u32) < 0x20 || c == '\x7f' => ' ',
            '\u{200E}' | '\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}' => ' ',
            c => c,
        };
        if (prev == Some('/') && normalized == '-') || (prev == Some('-') && normalized == '/') {
            out.push(' ');
        }
        out.push(normalized);
        prev = Some(normalized);
    }
    out
}

fn escape_lean_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c == '\x7f' => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            '\u{0085}'
            | '\u{200E}'
            | '\u{200F}'
            | '\u{2028}'
            | '\u{2029}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2066}'..='\u{2069}' => {
                out.push_str(&format!("\\u{:04x}", ch as u32));
            }
            c => out.push(c),
        }
    }
    out
}

pub(super) fn collect_exported_fn_names(ast: &SourceFile) -> Vec<String> {
    ast.items
        .iter()
        .filter_map(|item| match &item.node {
            TopDecl::Fn { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect()
}

/// Emit a Tier-0 structural digest & provenance `<stem>.cert.lean` module linking `.oven` source,
/// `TypedIR`, and generated `#![forbid(unsafe_code)]` Rust source metadata via `ProofOven.Kernel`.
///
/// NOTE (`DEEP-AUX-06`): This certificate checks structural BLAKE3 digest length and safe-Rust
/// metadata only — it is NOT a proof of full Rust semantic translation equivalence.
pub fn emit_rust_codegen_cert_lean(
    stem: &str,
    source_path: &str,
    oven_blake3: &str,
    ir_blake3: &str,
    rust_blake3: &str,
    forbid_unsafe_code: bool,
    zero_unsafe_tokens: bool,
    exported_fns: &[String],
) -> (String, String) {
    let ns_ident = sanitize_lean_ident(stem);
    let module_name = format!("ProofOven.Cert.RustCodegen.{ns_ident}");
    let fn_list = exported_fns
        .iter()
        .map(|f| format!("\"{}\"", escape_lean_string(f)))
        .collect::<Vec<_>>()
        .join(", ");
    let source_comment = sanitize_lean_comment_line(source_path);
    let oven_blake3_comment = sanitize_lean_comment_line(oven_blake3);
    let ir_blake3_comment = sanitize_lean_comment_line(ir_blake3);
    let rust_blake3_comment = sanitize_lean_comment_line(rust_blake3);
    let src_escaped = escape_lean_string(source_path);
    let oven_blake3_escaped = escape_lean_string(oven_blake3);
    let ir_blake3_escaped = escape_lean_string(ir_blake3);
    let rust_blake3_escaped = escape_lean_string(rust_blake3);
    let forbid_bool = if forbid_unsafe_code { "true" } else { "false" };
    let zero_unsafe_bool = if zero_unsafe_tokens { "true" } else { "false" };

    let fn_count = exported_fns.len();
    let lean = format!(
        r#"-- ProofOven Tier-0 Structural Digest & Provenance Receipt
-- Scope      : Structural BLAKE3 digest & safe-Rust metadata only
--              (NOT a proof of full Rust semantic translation equivalence;
--               contains NO fake ProofCertificateV1 hop).
-- Source     : {source_comment}
-- Oven BLAKE3: {oven_blake3_comment}
-- IR   BLAKE3: {ir_blake3_comment}
-- Rust BLAKE3: {rust_blake3_comment}
import ProofOven.Kernel.Cert

namespace {module_name}

/-- Structural provenance witness binding `.oven` source, `TypedIR`, and generated Rust digests.
    This record does NOT prove behavioral/semantic equivalence between `.oven` and Rust. -/
structure RustCodegenWitness where
  schemaVersion     : Nat := 1
  sourcePath        : String
  ovenSourceBlake3  : String
  typedIrBlake3     : String
  rustSourceBlake3  : String
  forbidUnsafeCode  : Bool
  zeroUnsafeTokens  : Bool
  exportedFunctions : List String
  deriving DecidableEq, Repr

def witness : RustCodegenWitness := {{
  schemaVersion     := 1
  sourcePath        := "{src_escaped}"
  ovenSourceBlake3  := "{oven_blake3_escaped}"
  typedIrBlake3     := "{ir_blake3_escaped}"
  rustSourceBlake3  := "{rust_blake3_escaped}"
  forbidUnsafeCode  := {forbid_bool}
  zeroUnsafeTokens  := {zero_unsafe_bool}
  exportedFunctions := [{fn_list}]
}}

theorem witness_safe_rust :
    witness.forbidUnsafeCode = true ∧ witness.zeroUnsafeTokens = true := by
  exact ⟨rfl, rfl⟩

theorem witness_digests_valid :
    witness.ovenSourceBlake3.length = 64 ∧
    witness.typedIrBlake3.length = 64 ∧
    witness.rustSourceBlake3.length = 64 := by
  decide

theorem witness_exports_preserved :
    witness.exportedFunctions.length = {fn_count} := by
  rfl

#print axioms witness_safe_rust
#print axioms witness_digests_valid
#print axioms witness_exports_preserved

end {module_name}
"#
    );

    (module_name, lean)
}

#[cfg(test)]
mod tests {
    use super::has_unsafe_rust_token;

    #[test]
    fn rev_m10_char_literal_quote_cannot_mask_unsafe() {
        assert!(has_unsafe_rust_token("let q = '\"'; unsafe { do_evil(); }"));
        assert!(has_unsafe_rust_token("let q = b'\"'; unsafe { do_evil(); }"));
        assert!(has_unsafe_rust_token("let c = '\\''; let q = '\"'; unsafe {}"));
        assert!(has_unsafe_rust_token("let c = '\\\\'; unsafe {}"));
        assert!(has_unsafe_rust_token("let c = '\\x22'; unsafe {}"));
        assert!(has_unsafe_rust_token("let c = '\\u{22}'; unsafe {}"));
        assert!(has_unsafe_rust_token("let c = 'λ'; unsafe {}"));
        assert!(has_unsafe_rust_token("fn f<'a>(x: &'a str) { let q = '\"'; unsafe {} }"));
        assert!(has_unsafe_rust_token("'outer: loop { let q = '\"'; unsafe {} }"));
        assert!(!has_unsafe_rust_token("let s: &'static str = \"unsafe\";"));
        assert!(!has_unsafe_rust_token("fn f<'a>(x: &'a str) -> &'a str { x }"));
        assert!(!has_unsafe_rust_token("let s = \"safe \\\"unsafe\\\" string\"; // unsafe\n/* unsafe */"));
        assert!(!has_unsafe_rust_token("let r = r#\"a'b unsafe \"#;"));
    }
}
