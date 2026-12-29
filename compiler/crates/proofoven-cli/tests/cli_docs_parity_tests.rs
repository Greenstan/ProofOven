use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

const BEGIN: &str = "<!-- BEGIN GENERATED CLI REFERENCE";
const END: &str = "<!-- END GENERATED CLI REFERENCE -->";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root")
}

#[test]
fn commands_doc_matches_clap_generated_reference() {
    let generated = proofoven_cli::cli_reference_markdown();
    let doc_path = repo_root().join("docs/cli/commands.md");
    let raw = fs::read_to_string(&doc_path).expect("read commands.md");

    let updated = if let Some(start) = raw.find(BEGIN) {
        let end = raw[start..]
            .find(END)
            .map(|i| start + i + END.len())
            .expect("END marker for generated CLI reference");
        format!("{}{}{}", &raw[..start], generated.trim_end(), &raw[end..])
    } else {
        let anchor = "## Further Reading";
        let idx = raw.find(anchor).expect("Further Reading anchor");
        format!(
            "{}{}\n---\n\n{}",
            &raw[..idx],
            generated.trim_end(),
            &raw[idx..]
        )
    };

    if std::env::var_os("PROOFOVEN_REGEN_CLI_DOCS").is_some() {
        fs::write(&doc_path, updated).expect("write regenerated commands.md");
        return;
    }

    let start = raw
        .find(BEGIN)
        .expect("commands.md missing generated CLI reference begin marker");
    let end = raw[start..]
        .find(END)
        .map(|i| start + i + END.len())
        .expect("commands.md missing generated CLI reference end marker");
    let block = &raw[start..end];
    assert_eq!(
        block.trim_end(),
        generated.trim_end(),
        "docs/cli/commands.md generated CLI reference drifted from clap; regenerate with PROOFOVEN_REGEN_CLI_DOCS=1"
    );

    // Every flag token mentioned in commands.md must exist in the clap command tree.
    let known = collect_cli_flags();
    let mut unknown = BTreeSet::new();
    for token in extract_flag_tokens(&raw) {
        if !known.contains(&token) {
            unknown.insert(token);
        }
    }
    assert!(
        unknown.is_empty(),
        "docs/cli/commands.md mentions flags absent from clap: {:?}",
        unknown
    );
}

fn extract_flag_tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("<!--") {
            continue;
        }
        let bytes = trimmed.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
                // Do not treat `<!--` or em-dash prose as flags; require an ASCII letter.
                if i + 2 < bytes.len() && bytes[i + 2].is_ascii_alphabetic() {
                    let start = i;
                    i += 2;
                    while i < bytes.len()
                        && (bytes[i].is_ascii_alphanumeric()
                            || bytes[i] == b'-'
                            || bytes[i] == b'_')
                    {
                        i += 1;
                    }
                    out.push(trimmed[start..i].to_string());
                    continue;
                }
            }
            i += 1;
        }
    }
    out
}

fn collect_cli_flags() -> BTreeSet<String> {
    // Rebuild the clap tree through the public command factory helper.
    proofoven_cli::cli_docs::collect_flag_names()
}
