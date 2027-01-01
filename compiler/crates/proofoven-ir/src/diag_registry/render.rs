//! Diagnostic lookup and Markdown reference rendering.

use crate::diag::Severity;
use super::{DIAGNOSTIC_REGISTRY, DiagnosticCategory, DiagnosticSpec, DiagnosticStatus};

/// Look up a diagnostic specification by exact code, falling back to custom plugin
/// wildcard families (`E_DET_*`, `E_ATK_*`, `E_POLICY_*`).
pub fn lookup_diagnostic(code: &str) -> Option<&'static DiagnosticSpec> {
    if let Some(spec) = DIAGNOSTIC_REGISTRY.iter().find(|d| d.code == code) {
        return Some(spec);
    }
    for (prefix, wildcard) in [
        ("E_DET_", "E_DET_*"),
        ("E_ATK_", "E_ATK_*"),
        ("E_POLICY_", "E_POLICY_*"),
    ] {
        if code.len() > prefix.len() && code.starts_with(prefix) {
            return DIAGNOSTIC_REGISTRY.iter().find(|d| d.code == wildcard);
        }
    }
    None
}

fn format_second_column(spec: &DiagnosticSpec) -> String {
    let base = match spec.category {
        DiagnosticCategory::AdequacyAndInfoFlow | DiagnosticCategory::CryptanalysisProtocolZk => {
            spec.verdict_hint.to_string()
        }
        _ => {
            let sev = match spec.severity {
                Severity::Error => "Error",
                Severity::Warning => "Warning",
                Severity::Note => "Note",
            };
            if spec.verdict_hint.is_empty() {
                sev.to_string()
            } else {
                format!("{sev} ({})", spec.verdict_hint)
            }
        }
    };

    match spec.status {
        DiagnosticStatus::Active => base,
        DiagnosticStatus::Reserved => {
            if base.is_empty() {
                "Reserved".to_string()
            } else {
                format!("{base} (Reserved)")
            }
        }
        DiagnosticStatus::TuiBaseline => {
            if base.is_empty() {
                "TUI baseline".to_string()
            } else {
                format!("{base} (TUI baseline)")
            }
        }
    }
}

fn escape_md_table_cell(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut prev_backslash = false;
    for ch in text.chars() {
        if ch == '|' && !prev_backslash {
            out.push('\\');
            out.push('|');
            prev_backslash = false;
        } else {
            prev_backslash = ch == '\\' && !prev_backslash;
            out.push(ch);
        }
    }
    out
}

/// Render the canonical `docs/reference/diagnostics.md` reference directly from
/// [`DIAGNOSTIC_REGISTRY`].
pub fn render_diagnostics_markdown() -> String {
    let mut md = String::with_capacity(64 * 1024);

    md.push_str("# Diagnostics Reference (`E_*`, `W_*`, `BRK-*`)\n\n");
    md.push_str(
        "ProofOven emits structured, machine-readable diagnostics across CLI cards, `--format json`, `--format sarif`, and `oven lsp`. Every error (`E_*`), warning (`W_*`), and verified cryptanalysis break (`BRK-*`) carries a stable code, source span, root-cause explanation, and repair hint. This reference is generated from the central diagnostic registry (`proofoven-ir/src/diag_registry.rs`).\n",
    );

    for &cat in DiagnosticCategory::ALL {
        md.push_str("\n---\n\n");
        md.push_str(&format!("## {}. {}\n\n", cat.section_number(), cat.heading()));
        if let Some(intro) = cat.intro_paragraph() {
            md.push_str(intro);
            md.push_str("\n\n");
        }
        md.push_str(&format!(
            "| Code | {} | Meaning & Typical Trigger | Recommended Fix |\n",
            cat.second_column_header()
        ));
        md.push_str("| :--- | :---: | :--- | :--- |\n");

        for spec in DIAGNOSTIC_REGISTRY.iter().filter(|s| s.category == cat) {
            let col2 = escape_md_table_cell(&format_second_column(spec));
            let meaning = escape_md_table_cell(spec.meaning);
            let fix = escape_md_table_cell(spec.recommended_fix);
            md.push_str(&format!(
                "| **`{}`** | {} | {} | {} |\n",
                spec.code, col2, meaning, fix
            ));
        }
    }

    md.push_str("\n## Further Reading\n\n");
    md.push_str("- [NIST SP 800-131A Rev. 2: Cryptographic Algorithm Transitions & Deprecations](https://csrc.nist.gov/pubs/sp/800/131/a/r2/final)\n");
    md.push_str("- [Benhamouda et al.: On the (In)security of ROS (ePrint 2020/945)](https://eprint.iacr.org/2020/945)\n");
    md.push_str("- [Trail of Bits: Frozen Heart (Weak Fiat-Shamir Vulnerabilities)](https://blog.trailofbits.com/2022/04/13/part-1-coordinated-disclosure-of-vulnerabilities-affecting-girault-bulletproofs-and-plonk/)\n");
    md.push_str("- [Picus: Under-Constrained ZK Circuit Verification](https://github.com/Veridise/Picus)\n");

    md
}
