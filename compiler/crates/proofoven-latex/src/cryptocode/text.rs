use proofoven_syntax::ast::{Level, Param};

fn escape_latex_char(ch: char, out: &mut String) {
    match ch {
        '\\' => out.push_str(r"\textbackslash{}"),
        '{' => out.push_str(r"\{"),
        '}' => out.push_str(r"\}"),
        '_' => out.push_str(r"\_"),
        '&' => out.push_str(r"\&"),
        '%' => out.push_str(r"\%"),
        '#' => out.push_str(r"\#"),
        '$' => out.push_str(r"\$"),
        '~' => out.push_str(r"\textasciitilde{}"),
        '^' => out.push_str(r"\textasciicircum{}"),
        _ => out.push(ch),
    }
}

/// Escape plain text for safe LaTeX prose/labels outside math mode.
pub fn escape_latex_text(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 8);
    for ch in input.chars() {
        escape_latex_char(ch, &mut out);
    }
    out
}

/// Sanitize a declaration name for use inside a LaTeX `\label{...}` key.
/// Keeps only ASCII alphanumeric characters and `-`, mapping `_` and whitespace to `-`.
pub fn sanitize_latex_label(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for ch in input.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '_' || ch == '-' || ch.is_ascii_whitespace() {
            if !out.ends_with('-') && !out.is_empty() {
                out.push('-');
            }
        }
    }
    while out.ends_with('-') {
        out.pop();
    }
    if out.is_empty() {
        "item".to_string()
    } else {
        out
    }
}

fn escape_math_char(ch: char, allow_matched_brace: bool, out: &mut String) {
    match ch {
        '\\' => out.push_str(r"\textbackslash{}"),
        '%' => out.push_str(r"\%"),
        '#' => out.push_str(r"\#"),
        '&' => out.push_str(r"\&"),
        '$' => out.push_str(r"\$"),
        '~' => out.push_str(r"\textasciitilde{}"),
        '{' if !allow_matched_brace => out.push_str(r"\{"),
        '}' if !allow_matched_brace => out.push_str(r"\}"),
        _ => out.push(ch),
    }
}

fn matched_math_braces(input: &str) -> Vec<bool> {
    let bytes = input.as_bytes();
    let mut matched = vec![false; bytes.len()];
    let mut stack: Vec<usize> = Vec::new();
    let mut in_quotes = false;
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'"' {
            in_quotes = !in_quotes;
            continue;
        }
        if in_quotes {
            continue;
        }
        if b == b'{' {
            stack.push(i);
        } else if b == b'}'
            && let Some(open_idx) = stack.pop()
        {
            matched[open_idx] = true;
            matched[i] = true;
        }
    }
    matched
}

/// Convert keyboard-ASCII ProofOven operators and Greek names inside a formula
/// string into textbook LaTeX math notation, escaping all untrusted LaTeX special
/// characters (`\`, `{`, `}`, `$`, `%`, `#`, `&`, `_`, `~`, `^`) (`R2-SEC-05`).
///
/// Use [`ascii_to_latex_math`] instead when emitting inside an existing `$...$`
/// math-mode span where safe `^`, `_`, and matched `{`/`}` must remain intact.
pub fn ascii_to_latex_text(input: &str) -> String {
    ascii_to_latex_impl(input, false)
}

/// Convert keyboard-ASCII ProofOven operators and Greek names for embedding
/// inside a LaTeX `$...$` math-mode span.
///
/// Preserves safe math syntax (`^`, `_`, and matched `{`/`}` outside quoted
/// string literals) while escaping dangerous characters (`\`, `%`, `#`, `&`,
/// `$`, `~`, and any unmatched `{`/`}`). Inside double-quoted string literals,
/// all LaTeX special characters are escaped verbatim.
pub fn ascii_to_latex_math(input: &str) -> String {
    ascii_to_latex_impl(input, true)
}

fn ascii_to_latex_impl(input: &str, math_mode: bool) -> String {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let matched_braces = if math_mode {
        matched_math_braces(input)
    } else {
        Vec::new()
    };
    let mut i = 0;
    let mut in_quotes = false;
    let mut out = String::with_capacity(input.len() + 16);

    while i < len {
        let rest = &input[i..];

        // Inside double-quoted string literals, escape every LaTeX special char verbatim
        // without translating operators or preserving raw backslashes (`R2-SEC-05`).
        if bytes[i] == b'"' {
            in_quotes = !in_quotes;
            out.push('"');
            i += 1;
            continue;
        }
        if in_quotes {
            let Some(ch) = rest.chars().next() else {
                break;
            };
            escape_latex_char(ch, &mut out);
            i += ch.len_utf8();
            continue;
        }

        // Multi-character symbolic operators (longest first; never pass raw `\` through).
        if rest.starts_with("~=_s") {
            out.push_str(r"\approx_s");
            i += 4;
            continue;
        }
        if rest.starts_with("~=_c") {
            out.push_str(r"\approx_c");
            i += 4;
            continue;
        }
        if rest.starts_with("~=_p") {
            out.push_str(r"\equiv");
            i += 4;
            continue;
        }
        if rest.starts_with("<-$") {
            out.push_str(r"\sample");
            i += 3;
            continue;
        }
        if rest.starts_with("<=>") {
            out.push_str(r"\Leftrightarrow");
            i += 3;
            continue;
        }
        if rest.starts_with("===") {
            out.push_str(r"\equiv");
            i += 3;
            continue;
        }
        if rest.starts_with("->") {
            out.push_str(r"\rightarrow");
            i += 2;
            continue;
        }
        if rest.starts_with("<-") {
            out.push_str(r"\gets");
            i += 2;
            continue;
        }
        if rest.starts_with("<=") {
            out.push_str(r"\le");
            i += 2;
            continue;
        }
        if rest.starts_with(">=") {
            out.push_str(r"\ge");
            i += 2;
            continue;
        }
        if rest.starts_with("!=") {
            out.push_str(r"\neq");
            i += 2;
            continue;
        }
        if rest.starts_with("~=") {
            out.push_str(r"\approx_c");
            i += 2;
            continue;
        }
        if rest.starts_with("=>") {
            out.push_str(r"\Rightarrow");
            i += 2;
            continue;
        }
        if rest.starts_with("++") {
            out.push_str(r"\parallel");
            i += 2;
            continue;
        }

        // Identifier / keyword token scan (escape underscores inside unknown words).
        if bytes[i].is_ascii_alphabetic() {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &input[start..i];
            match word {
                "xor" => out.push_str(r"\oplus"),
                "inter" => out.push_str(r"\cap"),
                "union" => out.push_str(r"\cup"),
                "delta" => out.push_str(r"\delta"),
                "Delta" => out.push_str(r"\Delta"),
                "lambda" => out.push_str(r"\lambda"),
                "Lambda" => out.push_str(r"\Lambda"),
                "kappa" => out.push_str(r"\kappa"),
                "sigma" => out.push_str(r"\sigma"),
                "epsilon" => out.push_str(r"\varepsilon"),
                "theta" => out.push_str(r"\theta"),
                "alpha" => out.push_str(r"\alpha"),
                "beta" => out.push_str(r"\beta"),
                "gamma" => out.push_str(r"\gamma"),
                "in" => out.push_str(r"\in"),
                _ => {
                    for (offset, ch) in word.char_indices() {
                        if math_mode {
                            let allow_brace =
                                matched_braces.get(start + offset).copied().unwrap_or(false);
                            escape_math_char(ch, allow_brace, &mut out);
                        } else {
                            escape_latex_char(ch, &mut out);
                        }
                    }
                }
            }
            continue;
        }

        let Some(ch) = rest.chars().next() else {
            break;
        };
        if math_mode {
            let allow_brace = matched_braces.get(i).copied().unwrap_or(false);
            escape_math_char(ch, allow_brace, &mut out);
        } else {
            escape_latex_char(ch, &mut out);
        }
        i += ch.len_utf8();
    }

    out
}

/// Render an identifier in LaTeX math mode, mapping Greek names and subscripts cleanly.
pub fn render_ident(name: &str) -> String {
    match name {
        "delta" => return r"\delta".to_string(),
        "Delta" => return r"\Delta".to_string(),
        "lambda" => return r"\lambda".to_string(),
        "Lambda" => return r"\Lambda".to_string(),
        "kappa" => return r"\kappa".to_string(),
        "sigma" => return r"\sigma".to_string(),
        "Sigma" => return r"\Sigma".to_string(),
        "pi" => return r"\pi".to_string(),
        "Pi" => return r"\Pi".to_string(),
        "eps" | "epsilon" => return r"\varepsilon".to_string(),
        "mu" => return r"\mu".to_string(),
        "rho" => return r"\rho".to_string(),
        "theta" => return r"\theta".to_string(),
        "tau" => return r"\tau".to_string(),
        "alpha" => return r"\alpha".to_string(),
        "beta" => return r"\beta".to_string(),
        "gamma" => return r"\gamma".to_string(),
        "omega" => return r"\omega".to_string(),
        "phi" => return r"\phi".to_string(),
        "psi" => return r"\psi".to_string(),
        "bot" => return r"\bot".to_string(),
        "Z_p" => return r"\mathbb{Z}_p".to_string(),
        "Z_q" => return r"\mathbb{Z}_q".to_string(),
        "Z_p_star" => return r"\mathbb{Z}_p^*".to_string(),
        "Z_q_star" => return r"\mathbb{Z}_q^*".to_string(),
        _ => {}
    }

    if let Some((base, sub)) = name.split_once('_') {
        if !sub.contains('_') && !base.is_empty() && !sub.is_empty() {
            let rendered_base = if base == "Z" {
                r"\mathbb{Z}".to_string()
            } else if base.len() <= 2 || is_greek(base) {
                render_ident(base)
            } else {
                format!(r"\mathsf{{{}}}", escape_latex_text(base))
            };
            let rendered_sub = if sub.len() <= 2 || is_greek(sub) {
                render_ident(sub)
            } else {
                format!(r"\mathsf{{{}}}", escape_latex_text(sub))
            };
            return format!("{rendered_base}_{{{rendered_sub}}}");
        }
        return format!(r"\mathsf{{{}}}", escape_latex_text(name));
    }

    if name.len() == 1 {
        escape_latex_text(name)
    } else {
        format!(r"\mathsf{{{}}}", escape_latex_text(name))
    }
}

fn is_greek(s: &str) -> bool {
    matches!(
        s,
        "delta"
            | "Delta"
            | "lambda"
            | "Lambda"
            | "kappa"
            | "sigma"
            | "Sigma"
            | "pi"
            | "Pi"
            | "eps"
            | "epsilon"
            | "mu"
            | "rho"
            | "theta"
            | "tau"
            | "alpha"
            | "beta"
            | "gamma"
            | "omega"
            | "phi"
            | "psi"
    )
}


pub(super) fn indent_quads(depth: usize) -> String {
    if depth == 0 {
        String::new()
    } else {
        r"\quad ".repeat(depth)
    }
}


pub(super) fn format_params(params: &[Param]) -> String {
    params
        .iter()
        .map(|p| render_ident(&p.name))
        .collect::<Vec<_>>()
        .join(", ")
}


pub(super) fn draft_tag(level: Level) -> &'static str {
    if level == Level::L0 {
        r" \PODraft{L0 Prototype}"
    } else {
        ""
    }
}
