use proofoven_syntax::ast::{Level, Param};

/// Escape plain text for safe LaTeX prose/labels outside math mode.
pub fn escape_latex_text(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 8);
    for ch in input.chars() {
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
    out
}

/// Convert keyboard-ASCII ProofOven operators and Greek names inside a formula
/// string into textbook LaTeX math notation.
///
/// Handles:
/// - `xor` -> `\oplus`
/// - `<-$` -> `\sample`
/// - `->` -> `\rightarrow`
/// - `<-` -> `\gets`
/// - `inter` -> `\cap`
/// - `union` -> `\cup`
/// - `<=` -> `\le`
/// - `>=` -> `\ge`
/// - `!=` -> `\neq`
/// - `~=` -> `\approx_c`
/// - `<=>` -> `\Leftrightarrow`
/// - `=>` -> `\Rightarrow`
/// - `delta` -> `\delta`
/// - `lambda` -> `\lambda`
pub fn ascii_to_latex_text(input: &str) -> String {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut out = String::with_capacity(input.len() + 16);

    while i < len {
        // Preserve already-escaped LaTeX control sequences verbatim.
        if bytes[i] == b'\\' {
            out.push('\\');
            i += 1;
            while i < len && bytes[i].is_ascii_alphabetic() {
                out.push(bytes[i] as char);
                i += 1;
            }
            continue;
        }

        let rest = &input[i..];

        // Multi-character symbolic operators (longest first).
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

        // Identifier / keyword token scan.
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
                _ => out.push_str(word),
            }
            continue;
        }

        let Some(ch) = rest.chars().next() else {
            break;
        };
        out.push(ch);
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
        name.to_string()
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
