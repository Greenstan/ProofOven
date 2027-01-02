fn rust_raw_string_literal(s: &str) -> String {
    let mut hashes = 1usize;
    loop {
        let closing = format!("\"{}", "#".repeat(hashes));
        if !s.contains(&closing) {
            break;
        }
        hashes += 1;
    }
    let fence = "#".repeat(hashes);
    format!("r{fence}\"{s}\"{fence}")
}

pub(super) fn generate_cooked_main_rs(source_name: &str, source_text: &str, default_entry: Option<&str>) -> String {
    let src_lit = rust_raw_string_literal(source_text);
    let name_lit = rust_raw_string_literal(source_name);
    let entry_lit = match default_entry {
        Some(e) => format!("Some({})", rust_raw_string_literal(e)),
        None => "None".to_string(),
    };

    format!(
        r#"use proofoven_eval::{{eval_expr, roast_file, EvalOptions}};
use proofoven_syntax::{{parse, parse_expr}};
use std::io::Read;

const EMBEDDED_SOURCE: &str = {src_lit};
const SOURCE_NAME: &str = {name_lit};
const DEFAULT_ENTRY: Option<&str> = {entry_lit};

fn parse_seed(raw: &str) -> Result<u64, String> {{
    let trimmed = raw.trim();
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {{
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex seed: {{e}}"))
    }} else {{
        trimmed.parse::<u64>().map_err(|e| format!("invalid seed: {{e}}"))
    }}
}}

fn print_usage() {{
    println!("Standalone binary compiled by ProofOven from {{SOURCE_NAME}}");
    if let Some(e) = DEFAULT_ENTRY {{
        println!("Default entry: {{e}}");
    }}
    println!("Usage: <bin> [--eval <expr>] [--input <expr>] [--entry <fn>] [--stdin] [--seed <u64|0xhex>] [--format plain|json] [args...]");
}}

fn main() {{
    let raw_args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let mut eval_arg: Option<String> = None;
    let mut input_arg: Option<String> = None;
    let mut entry_override: Option<String> = DEFAULT_ENTRY.map(|s| s.to_string());
    let mut use_stdin = false;
    let mut json_fmt = false;
    let mut seed_arg: Option<u64> = None;
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < raw_args.len() {{
        match raw_args[i].as_str() {{
            "-h" | "--help" => {{
                print_usage();
                return;
            }}
            "--stdin" => {{
                use_stdin = true;
                i += 1;
            }}
            "--format" => {{
                i += 1;
                if i < raw_args.len() {{
                    json_fmt = raw_args[i].eq_ignore_ascii_case("json");
                }}
                i += 1;
            }}
            "--eval" => {{
                i += 1;
                if i < raw_args.len() {{
                    eval_arg = Some(raw_args[i].clone());
                }}
                i += 1;
            }}
            "--input" => {{
                i += 1;
                if i < raw_args.len() {{
                    input_arg = Some(raw_args[i].clone());
                }}
                i += 1;
            }}
            "--entry" => {{
                i += 1;
                if i < raw_args.len() {{
                    entry_override = Some(raw_args[i].clone());
                }}
                i += 1;
            }}
            "--seed" => {{
                i += 1;
                if i < raw_args.len() {{
                    match parse_seed(&raw_args[i]) {{
                        Ok(s) => seed_arg = Some(s),
                        Err(e) => {{
                            eprintln!("error: {{e}}");
                            std::process::exit(1);
                        }}
                    }}
                }}
                i += 1;
            }}
            other => {{
                positional.push(other.to_string());
                i += 1;
            }}
        }}
    }}

    let ast = match parse(EMBEDDED_SOURCE) {{
        Ok(a) => a,
        Err(errs) => {{
            eprintln!("error: embedded ProofOven source failed to parse: {{errs:?}}");
            std::process::exit(1);
        }}
    }};

    let opts = match seed_arg {{
        Some(s) => {{
            let mut o = EvalOptions::default();
            o.seed = s;
            o
        }}
        None => EvalOptions::default().with_os_entropy(),
    }};

    let stdin_data = if use_stdin {{
        let mut buf = String::new();
        if let Err(e) = std::io::stdin().read_to_string(&mut buf) {{
            eprintln!("error: failed reading stdin: {{e}}");
            std::process::exit(1);
        }}
        Some(buf.trim().to_string())
    }} else {{
        None
    }};

    let expr_to_eval: Option<String> = if let Some(ev) = eval_arg {{
        Some(ev)
    }} else if let Some(inp) = input_arg {{
        if let Some(ref entry) = entry_override {{
            Some(format!("{{entry}}({{inp}})"))
        }} else {{
            Some(inp)
        }}
    }} else if let Some(ref s) = stdin_data {{
        if s.is_empty() {{
            None
        }} else if let Some(ref entry) = entry_override {{
            Some(format!("{{entry}}({{s}})"))
        }} else {{
            Some(s.clone())
        }}
    }} else if !positional.is_empty() {{
        if let Some(ref entry) = entry_override {{
            Some(format!("{{entry}}({{}})", positional.join(", ")))
        }} else {{
            Some(positional.join(" "))
        }}
    }} else {{
        None
    }};

    let report_res = match expr_to_eval {{
        Some(ref expr_str) => match parse_expr(expr_str) {{
            Ok(parsed_expr) => eval_expr(Some(&ast), &parsed_expr, opts),
            Err(errs) => Err(format!("failed to parse expression `{{expr_str}}`: {{errs:?}}")),
        }},
        None => roast_file(&ast, opts),
    }};

    match report_res {{
        Ok(report) => {{
            if json_fmt {{
                let out = serde_json::json!({{
                    "ok": true,
                    "source": SOURCE_NAME,
                    "entry": entry_override,
                    "value": report.last_value.to_display_string(),
                    "prints": report.prints,
                    "logs": report.logs,
                    "party_views": report.party_views,
                    "trace_events": report.trace.len(),
                }});
                if let Ok(s) = serde_json::to_string_pretty(&out) {{
                    println!("{{s}}");
                }} else {{
                    println!("{{}}", "{{\"ok\":false,\"error\":\"json serialization failed\"}}");
                }}
            }} else {{
                for p in &report.prints {{
                    println!("{{p}}");
                }}
                let val_str = report.last_value.to_display_string();
                if expr_to_eval.is_some() || (!val_str.is_empty() && val_str != "()") {{
                    println!("{{val_str}}");
                }}
            }}
        }}
        Err(e) => {{
            if json_fmt {{
                let out = serde_json::json!({{
                    "ok": false,
                    "source": SOURCE_NAME,
                    "error": e,
                }});
                if let Ok(s) = serde_json::to_string_pretty(&out) {{
                    println!("{{s}}");
                }} else {{
                    println!("{{}}", "{{\"ok\":false,\"error\":\"json serialization failed\"}}");
                }}
            }} else {{
                eprintln!("error: {{e}}");
            }}
            std::process::exit(1);
        }}
    }}
}}
"#
    )
}
