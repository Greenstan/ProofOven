//! Generate the CLI reference section of `docs/cli/commands.md` from clap metadata
//! (Spec 14 TOOL-13). The parity test in `tests/cli_docs_parity_tests.rs` keeps the
//! checked-in markdown in lock-step with the actual command tree.

use clap::{Arg, Command, CommandFactory};

fn value_spec(arg: &Arg) -> String {
    let mut out = String::new();
    if let Some(short) = arg.get_short() {
        out.push_str(&format!("-{short}, "));
    }
    if let Some(long) = arg.get_long() {
        out.push_str(&format!("--{long}"));
    } else if let Some(short) = arg.get_short() {
        // short-only already rendered
        let _ = short;
    } else {
        out.push_str(&arg.get_id().to_string());
    }
    if arg.get_action().takes_values() {
        let names = arg.get_value_names().map(|v| v.to_vec()).unwrap_or_default();
        if names.is_empty() {
            out.push_str(" <VALUE>");
        } else {
            for n in names {
                out.push_str(&format!(" <{n}>"));
            }
        }
    }
    out
}

fn arg_help(arg: &Arg) -> String {
    let mut parts = Vec::new();
    if let Some(h) = arg.get_help() {
        let text = h.to_string();
        if !text.trim().is_empty() {
            parts.push(text.trim().replace('\n', " "));
        }
    }
    if let Some(defaults) = arg.get_default_values().first() {
        let def = defaults.to_string_lossy();
        if !def.is_empty() {
            parts.push(format!("default: `{def}`"));
        }
    }
    if let Some(values) = arg.get_possible_values().first() {
        let _ = values;
        let all: Vec<String> = arg
            .get_possible_values()
            .iter()
            .map(|v| format!("`{}`", v.get_name()))
            .collect();
        if !all.is_empty() {
            parts.push(format!("possible values: {}", all.join(", ")));
        }
    }
    if arg.is_required_set() && arg.get_long().is_some() {
        // required option is already visible from usage; no extra marker needed
    }
    parts.join(" · ")
}

fn render_command(cmd: &Command, path: &str, level: usize, out: &mut String) {
    let heading_hashes = "#".repeat(level.min(6));
    let mut about = cmd
        .get_long_about()
        .or_else(|| cmd.get_about())
        .map(|s| s.to_string())
        .unwrap_or_default();
    about = about.trim().to_string();
    out.push_str(&format!("{heading_hashes} `{path}`\n\n"));
    if !about.is_empty() {
        out.push_str(&about);
        out.push_str("\n\n");
    }
    let aliases: Vec<String> = cmd
        .get_all_aliases()
        .into_iter()
        .map(str::to_string)
        .collect();
    if !aliases.is_empty() {
        out.push_str(&format!(
            "Aliases: {}\n\n",
            aliases.iter().map(|a| format!("`{a}`")).collect::<Vec<_>>().join(", ")
        ));
    }
    // Usage line from clap (plain text).
    let mut cmd_for_usage = cmd.clone();
    let usage = cmd_for_usage.render_usage().to_string();
    let usage = usage.trim();
    if !usage.is_empty() {
        out.push_str("```text\n");
        out.push_str(usage);
        out.push('\n');
        out.push_str("```\n\n");
    }

    let mut args: Vec<Arg> = cmd.get_arguments().cloned().collect();
    let has_help = args.iter().any(|a| a.get_long() == Some("help"));
    if has_help {
        args.retain(|a| !matches!(a.get_id().as_str(), "help" | "version"));
    }
    if !args.is_empty() {
        // Split positionals and options for readability.
        let mut positionals: Vec<Arg> = args.iter().filter(|a| a.is_positional()).cloned().collect();
        let mut options: Vec<Arg> = args.iter().filter(|a| !a.is_positional()).cloned().collect();
        positionals.sort_by_key(|a| a.get_index().unwrap_or(usize::MAX));
        options.sort_by_key(|a| {
            a.get_long()
                .map(str::to_string)
                .or_else(|| a.get_short().map(|c| c.to_string()))
                .unwrap_or_else(|| a.get_id().to_string())
        });
        if !positionals.is_empty() {
            out.push_str("**Arguments**\n\n| Argument | Description |\n| :--- | :--- |\n");
            for p in &positionals {
                let name = p
                    .get_value_names()
                    .and_then(|v| v.first())
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| p.get_id().to_string());
                let spec = if p.is_required_set() {
                    format!("`<{name}>`")
                } else {
                    format!("`[{name}]`")
                };
                out.push_str(&format!("| {spec} | {} |\n", arg_help(p)));
            }
            out.push('\n');
        }
        if !options.is_empty() {
            out.push_str("**Options**\n\n| Option | Description |\n| :--- | :--- |\n");
            for o in &options {
                out.push_str(&format!("| `{}` | {} |\n", value_spec(o), arg_help(o)));
            }
            out.push('\n');
        }
    }

    let mut subs: Vec<&Command> = cmd.get_subcommands().collect();
    subs.sort_by_key(|c| c.get_name().to_string());
    for sub in subs {
        if sub.get_name() == "help" {
            continue;
        }
        let child_path = format!("{path} {}", sub.get_name());
        render_command(sub, &child_path, level + 1, out);
    }
}

/// Render the complete deterministic CLI reference catalogue from clap metadata.
pub fn render_cli_reference_markdown(cmd: &Command) -> String {
    let mut out = String::new();
    out.push_str("<!-- BEGIN GENERATED CLI REFERENCE (do not edit by hand; regenerate with PROOFOVEN_REGEN_CLI_DOCS=1 cargo test -p proofoven-cli --test cli_docs_parity_tests) -->\n");
    out.push_str("## 8. Generated CLI Reference\n\n");
    out.push_str("This section is generated directly from the clap command tree so command names, arguments, defaults, and flags cannot drift from the binary. Global flags are listed on every command for convenience.\n\n");
    // Root global options once (non-help/version).
    let mut globals: Vec<Arg> = cmd
        .get_arguments()
        .filter(|a| !a.is_positional() && !matches!(a.get_id().as_str(), "help" | "version"))
        .cloned()
        .collect();
    globals.sort_by_key(|a| {
        a.get_long()
            .map(str::to_string)
            .unwrap_or_else(|| a.get_id().to_string())
    });
    if !globals.is_empty() {
        out.push_str("### Global Flags\n\n| Option | Description |\n| :--- | :--- |\n");
        for g in &globals {
            out.push_str(&format!("| `{}` | {} |\n", value_spec(g), arg_help(g)));
        }
        out.push('\n');
    }
    let mut subs: Vec<&Command> = cmd.get_subcommands().collect();
    subs.sort_by_key(|c| c.get_name().to_string());
    for sub in subs {
        if sub.get_name() == "help" {
            continue;
        }
        let path = format!("oven {}", sub.get_name());
        render_command(sub, &path, 3, &mut out);
    }
    out.push_str("<!-- END GENERATED CLI REFERENCE -->\n");
    out
}


/// Collect every long flag name (including global flags) present in a clap command tree.
pub fn collect_flag_names_from(cmd: &Command) -> std::collections::BTreeSet<String> {
    fn walk(cmd: &Command, out: &mut std::collections::BTreeSet<String>) {
        for arg in cmd.get_arguments() {
            if let Some(long) = arg.get_long() {
                out.insert(format!("--{long}"));
            }
        }
        for sub in cmd.get_subcommands() {
            walk(sub, out);
        }
    }
    let mut out = std::collections::BTreeSet::new();
    walk(cmd, &mut out);
    out
}

/// Collect every long flag name in the live CLI command tree.
pub fn collect_flag_names() -> std::collections::BTreeSet<String> {
    collect_flag_names_from(&crate::Cli::command())
}
