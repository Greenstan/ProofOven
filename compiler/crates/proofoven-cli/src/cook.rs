use crate::common::{emit_io_error, find_lean_root, parse_and_lower_file, short_digest};
use crate::render::{render_card, render_diagnostics, RenderConfig};
use crate::rust_codegen::try_transpile_to_safe_rust;
use crate::sarif::build_sarif;
use proofoven_latex::{check_drift, export_latex, LatexStyle};
use proofoven_lean_bridge::{emit_lean_certificate, runner::verify_lean_source, verify_with_lean};
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::{Level, SourceFile, TopDecl};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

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

fn resolve_bin_output_path(
    stem: &str,
    out_opt: Option<&Path>,
    kitchen_bin_out_dir: Option<&Path>,
) -> PathBuf {
    let exe_name = if cfg!(windows) {
        format!("{stem}.exe")
    } else {
        stem.to_string()
    };
    if let Some(out) = out_opt {
        let as_str = out.to_string_lossy();
        if out.is_dir() || as_str.ends_with('/') || as_str.ends_with('\\') {
            out.join(exe_name)
        } else {
            out.to_path_buf()
        }
    } else if let Some(kdir) = kitchen_bin_out_dir {
        kdir.join(exe_name)
    } else {
        PathBuf::from(exe_name)
    }
}

fn generate_cooked_main_rs(source_name: &str, source_text: &str, default_entry: Option<&str>) -> String {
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
                println!("{{}}", serde_json::to_string_pretty(&out).unwrap());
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
                println!("{{}}", serde_json::to_string_pretty(&out).unwrap());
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

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_to_native_bin(
    source_path: &str,
    source_text: &str,
    ast: &SourceFile,
    stem: &str,
    entry: Option<&str>,
    out_opt: Option<&Path>,
    kitchen_bin_out_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let out_path = resolve_bin_output_path(stem, out_opt, kitchen_bin_out_dir);
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(e) = fs::create_dir_all(parent)
    {
        emit_io_error(
            &parent.display().to_string(),
            &format!("failed to create output directory: {e}"),
            cfg,
        );
        return 1;
    }

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let build_dir = std::env::temp_dir().join(format!(
        "proofoven_cook_bin_{}_{}_{}",
        std::process::id(),
        nanos,
        stem.chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect::<String>()
    ));
    let _guard = TempDirGuard(build_dir.clone());

    // Stage B fast path: pure typed top-level executable programs compile directly via
    // `rustc --edition=2021 -C opt-level=3` to a zero-dependency `#![forbid(unsafe_code)]`
    // standalone native binary. Function-only `.oven` files (no top-level statements, where
    // users invoke `./out --eval 'foo()'`) and files defining `fn main` (which would collide
    // with `rust_codegen`'s generated `fn main()`) fall through to the embedded-VM binary,
    // which provides the full `--eval`/`--input`/`--entry`/`--stdin`/`--format json` harness.
    let has_top_level_stmts = ast
        .items
        .iter()
        .any(|item| matches!(item.node, TopDecl::Stmt(_)));
    let has_user_fn_main = ast
        .items
        .iter()
        .any(|item| matches!(&item.node, TopDecl::Fn { name, .. } if name == "main"));
    if entry.is_none()
        && has_top_level_stmts
        && !has_user_fn_main
        && let Ok(rust_src) = try_transpile_to_safe_rust(ast, source_path)
    {
        if let Err(e) = fs::create_dir_all(&build_dir) {
            emit_io_error(
                &build_dir.display().to_string(),
                &format!("failed to create temporary build directory: {e}"),
                cfg,
            );
            return 1;
        }
        let rs_path = build_dir.join("main.rs");
        if let Err(e) = fs::write(&rs_path, &rust_src) {
            emit_io_error("cook", &format!("failed writing main.rs: {e}"), cfg);
            return 1;
        }
        let rustc_out = match Command::new("rustc")
            .args([
                "--edition=2021",
                "-C",
                "opt-level=3",
                "-C",
                "codegen-units=1",
                "-o",
            ])
            .arg(&out_path)
            .arg(&rs_path)
            .output()
        {
            Ok(o) => o,
            Err(e) => {
                emit_io_error("cook", &format!("failed to spawn rustc: {e}"), cfg);
                return 1;
            }
        };
        if !rustc_out.status.success() {
            let stderr = String::from_utf8_lossy(&rustc_out.stderr);
            emit_io_error(
                source_path,
                &format!("native rustc build failed:\n{stderr}"),
                cfg,
            );
            return 1;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if let Ok(meta) = fs::metadata(&out_path) {
                let mut perms = meta.permissions();
                perms.set_mode(0o755);
                let _ = fs::set_permissions(&out_path, perms);
            }
        }
        let size_bytes = fs::metadata(&out_path).map(|m| m.len()).unwrap_or(0);
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": true,
                "to": "bin",
                "backend": "native-rust",
                "file": source_path,
                "entry": entry,
                "output": out_path.display().to_string(),
                "size_bytes": size_bytes,
            }));
        } else {
            let sec = vec![
                format!("Source   {}", cfg.bold(source_path)),
                format!("Backend  {}", cfg.emerald("native-rust (#![forbid(unsafe_code)])")),
                format!("Entry    {}", "(standalone fn main)"),
                format!("Binary   {} ({size_bytes} bytes)", cfg.cyan(&out_path.display().to_string())),
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Cook (Native Binary)",
                    &cfg.emerald("✓ BUILT"),
                    &[sec],
                    cfg,
                    Some((52, 211, 153))
                )
            );
        }
        return 0;
    }

    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let crates_dir = match manifest_dir.parent() {
        Some(p) => p,
        None => {
            emit_io_error("cook", "could not determine compiler crates directory", cfg);
            return 1;
        }
    };
    let syntax_dir = crates_dir.join("proofoven-syntax");
    let eval_dir = crates_dir.join("proofoven-eval");

    let src_dir = build_dir.join("src");
    if let Err(e) = fs::create_dir_all(&src_dir) {
        emit_io_error(
            &src_dir.display().to_string(),
            &format!("failed to create temporary build directory: {e}"),
            cfg,
        );
        return 1;
    }

    let syntax_str = syntax_dir.display().to_string().replace('\\', "/");
    let eval_str = eval_dir.display().to_string().replace('\\', "/");
    let cargo_toml = format!(
        r#"[package]
name = "proofoven_cooked_bin"
version = "0.1.0"
edition = "2024"

[workspace]

[dependencies]
proofoven-syntax = {{ path = "{syntax_str}" }}
proofoven-eval = {{ path = "{eval_str}" }}
serde_json = "1.0"
"#
    );
    let main_rs = generate_cooked_main_rs(source_path, source_text, entry);

    if let Err(e) = fs::write(build_dir.join("Cargo.toml"), cargo_toml) {
        emit_io_error("cook", &format!("failed writing Cargo.toml: {e}"), cfg);
        return 1;
    }
    if let Err(e) = fs::write(src_dir.join("main.rs"), main_rs) {
        emit_io_error("cook", &format!("failed writing main.rs: {e}"), cfg);
        return 1;
    }

    // Use a separate cached target dir so invoking `oven cook --to bin` inside
    // `cargo test` never deadlocks on `compiler/target`.
    let shared_target_dir = std::env::temp_dir().join("proofoven_cook_bin_target");
    let run_cargo = |offline: bool| {
        let mut cmd = Command::new("cargo");
        cmd.current_dir(&build_dir)
            .env("CARGO_TARGET_DIR", &shared_target_dir)
            .arg("build");
        if offline {
            cmd.arg("--offline");
        }
        cmd.output()
    };

    let build_out = match run_cargo(true) {
        Ok(o) if o.status.success() => o,
        _ => match run_cargo(false) {
            Ok(o) => o,
            Err(e) => {
                emit_io_error("cook", &format!("failed to spawn cargo: {e}"), cfg);
                return 1;
            }
        },
    };

    if !build_out.status.success() {
        let stderr = String::from_utf8_lossy(&build_out.stderr);
        emit_io_error(
            source_path,
            &format!("native binary build failed:\n{stderr}"),
            cfg,
        );
        return 1;
    }

    let built_name = if cfg!(windows) {
        "proofoven_cooked_bin.exe"
    } else {
        "proofoven_cooked_bin"
    };
    let built_bin = shared_target_dir.join("debug").join(built_name);
    if let Err(e) = fs::copy(&built_bin, &out_path) {
        emit_io_error(
            &out_path.display().to_string(),
            &format!("failed copying compiled binary from `{}`: {e}", built_bin.display()),
            cfg,
        );
        return 1;
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if let Ok(meta) = fs::metadata(&out_path) {
            let mut perms = meta.permissions();
            perms.set_mode(0o755);
            let _ = fs::set_permissions(&out_path, perms);
        }
    }

    let size_bytes = fs::metadata(&out_path).map(|m| m.len()).unwrap_or(0);
    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "to": "bin",
            "backend": "embedded-vm",
            "file": source_path,
            "entry": entry,
            "output": out_path.display().to_string(),
            "size_bytes": size_bytes,
        }));
    } else {
        let sec = vec![
            format!("Source   {}", cfg.bold(source_path)),
            format!("Backend  embedded-vm"),
            format!("Entry    {}", entry.unwrap_or("(default roast / --eval)")),
            format!("Binary   {} ({size_bytes} bytes)", cfg.cyan(&out_path.display().to_string())),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Cook (Native Binary)",
                &cfg.emerald("✓ BUILT"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}

fn has_unsafe_rust_token(src: &str) -> bool {
    let body = src
        .lines()
        .filter(|l| !l.trim_start().starts_with("#![forbid(unsafe_code)]"))
        .collect::<Vec<_>>()
        .join("\n");
    body.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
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

fn sanitize_lean_ident(raw: &str) -> String {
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

fn collect_exported_fn_names(ast: &SourceFile) -> Vec<String> {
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
    let stem_escaped = escape_lean_string(stem);
    let oven_blake3_escaped = escape_lean_string(oven_blake3);
    let ir_blake3_escaped = escape_lean_string(ir_blake3);
    let rust_blake3_escaped = escape_lean_string(rust_blake3);
    let forbid_bool = if forbid_unsafe_code { "true" } else { "false" };
    let zero_unsafe_bool = if zero_unsafe_tokens { "true" } else { "false" };

    let fn_count = exported_fns.len();
    let lean = format!(
        r#"-- ProofOven Tier-0 Structural Digest & Provenance Certificate
-- Scope      : Structural BLAKE3 digest & safe-Rust metadata only
--              (NOT full Rust semantic translation equivalence).
-- Source     : {source_comment}
-- Oven BLAKE3: {oven_blake3_comment}
-- IR   BLAKE3: {ir_blake3_comment}
-- Rust BLAKE3: {rust_blake3_comment}
import ProofOven.Kernel.Cert

namespace {module_name}

open ProofOven.Kernel

/-- Structural provenance witness binding `.oven` source, `TypedIR`, and generated Rust digests. -/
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

/-- Embedded `ProofOven.Kernel.ProofCertificateV1` recording structural digest provenance metadata. -/
def kernelCert : ProofCertificateV1 String := {{
  schemaVersion       := 1
  protocolBlake3      := "{oven_blake3_escaped}"
  scenarioId          := "rust_codegen_tier0:{stem_escaped}"
  rigorLevel          := .L3
  targetClaim         := .gameIndist
  declaredAssumptions := ["safe_rust_subset", "forbid_unsafe_code", "blake3_provenance_lock"]
  hops                := [
    .eggEquiv "OvenTypedIR" "SafeRustStageB" ["forbid_unsafe_code", "blake3_provenance_lock"]
  ]
  finalBoundAst       := .zero
  axiomPolicy         := .strictClassical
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

theorem kernel_cert_strict_l3_valid :
    kernelCert.isStrictL3Valid = true := by
  decide

#print axioms witness_safe_rust
#print axioms witness_digests_valid
#print axioms witness_exports_preserved
#print axioms kernel_cert_strict_l3_valid

end {module_name}
"#
    );

    (module_name, lean)
}

fn verify_rust_pack_dirs() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Ok(custom) = std::env::var("PROOFOVEN_PANTRY_DIR")
        && !custom.trim().is_empty()
    {
        let base = PathBuf::from(custom).join("packs").join("verify-rust");
        dirs.push(base.join("bin"));
        dirs.push(base);
    }
    if let Some(home) = std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")) {
        let base = PathBuf::from(home)
            .join(".proofoven")
            .join("pantry")
            .join("packs")
            .join("verify-rust");
        dirs.push(base.join("bin"));
        dirs.push(base);
    }
    dirs
}

fn find_tool_in_path_or_pack(tool: &str, pack_dirs: &[PathBuf]) -> Option<PathBuf> {
    let candidates: Vec<String> = if cfg!(windows) {
        vec![format!("{tool}.exe"), tool.to_string()]
    } else {
        vec![tool.to_string()]
    };
    for dir in pack_dirs {
        for name in &candidates {
            let p = dir.join(name);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            for name in &candidates {
                let p = dir.join(name);
                if p.is_file() {
                    return Some(p);
                }
            }
        }
    }
    None
}

fn collect_lean_files(dir: &Path, out: &mut Vec<(PathBuf, u64)>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed reading directory `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("failed reading directory entry: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_lean_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            let meta = fs::metadata(&path)
                .map_err(|e| format!("failed stating `{}`: {e}", path.display()))?;
            if meta.is_file() {
                out.push((path, meta.len()));
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(())
}

fn copy_dir_all(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst)
        .map_err(|e| format!("failed creating output dir `{}`: {e}", dst.display()))?;
    for entry in fs::read_dir(src)
        .map_err(|e| format!("failed reading staging dir `{}`: {e}", src.display()))?
    {
        let entry = entry.map_err(|e| format!("failed reading staging entry: {e}"))?;
        let from = entry.path();
        let to = dst.join(entry.file_name());
        if from.is_dir() {
            copy_dir_all(&from, &to)?;
        } else {
            fs::copy(&from, &to).map_err(|e| {
                format!(
                    "failed copying `{}` to `{}`: {e}",
                    from.display(),
                    to.display()
                )
            })?;
        }
    }
    Ok(())
}

fn path_with_tool_dir(tool_bin: &Path) -> std::ffi::OsString {
    let mut entries = Vec::new();
    if let Some(parent) = tool_bin.parent() {
        entries.push(parent.to_path_buf());
    }
    if let Some(existing) = std::env::var_os("PATH") {
        entries.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(entries).unwrap_or_default()
}

fn verify_aeneas_lean_files(lean_files: &[PathBuf]) -> Result<(), String> {
    let lean_root_opt = find_lean_root(None);
    let lake_opt = proofoven_lean_bridge::runner::find_lake().ok();
    let lean_on_path = find_tool_in_path_or_pack("lean", &[]);

    let use_lake = lean_root_opt.is_some() && lake_opt.is_some();
    if !use_lake && lean_on_path.is_none() {
        return Err(
            "Aeneas Lean verification failed: Lean 4 toolchain (`lake` with `lean/` workspace or `lean` on PATH) is unavailable (fail closed)"
                .to_string(),
        );
    }

    for lean_file in lean_files {
        let output = if use_lake {
            let lean_root = lean_root_opt.as_deref().unwrap();
            let lake_bin = lake_opt.as_deref().unwrap();
            Command::new(lake_bin)
                .current_dir(lean_root)
                .env("PATH", path_with_tool_dir(lake_bin))
                .args(["env", "lean"])
                .arg(lean_file)
                .output()
                .map_err(|e| {
                    format!(
                        "failed to invoke `lake env lean` on `{}`: {e}",
                        lean_file.display()
                    )
                })?
        } else {
            let lean_bin = lean_on_path.as_deref().unwrap();
            Command::new(lean_bin)
                .arg(lean_file)
                .output()
                .map_err(|e| {
                    format!(
                        "failed to invoke `lean` on `{}`: {e}",
                        lean_file.display()
                    )
                })?
        };
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !output.status.success() {
            return Err(format!(
                "Lean 4 kernel check failed for Aeneas output `{}` (exit {:?}):\n{stderr}\n{stdout}",
                lean_file.display(),
                output.status.code()
            ));
        }
        if stdout.contains("declaration uses 'sorry'")
            || stderr.contains("declaration uses 'sorry'")
            || stdout.contains("sorryAx")
            || stderr.contains("sorryAx")
        {
            return Err(format!(
                "Lean 4 kernel check rejected Aeneas output `{}`: contains `sorry` / `sorryAx`",
                lean_file.display()
            ));
        }
    }
    Ok(())
}

fn run_aeneas_pipeline(
    charon_bin: &Path,
    aeneas_bin: &Path,
    stem: &str,
    rust_src: &str,
    out_dir: Option<&Path>,
) -> Result<serde_json::Value, String> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let crate_name = sanitize_lean_ident(stem).to_ascii_lowercase();
    let work_dir = std::env::temp_dir().join(format!(
        "proofoven_aeneas_{}_{}_{}",
        std::process::id(),
        nanos,
        crate_name
    ));
    let _guard = TempDirGuard(work_dir.clone());

    let src_dir = work_dir.join("src");
    fs::create_dir_all(&src_dir)
        .map_err(|e| format!("failed to create Aeneas temp workspace: {e}"))?;
    let cargo_toml = format!(
        "[package]\nname = \"{crate_name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n"
    );
    fs::write(work_dir.join("Cargo.toml"), cargo_toml)
        .map_err(|e| format!("failed writing temp Cargo.toml: {e}"))?;
    fs::write(src_dir.join("lib.rs"), rust_src)
        .map_err(|e| format!("failed writing temp src/lib.rs: {e}"))?;

    let llbc_path = work_dir.join(format!("{crate_name}.llbc"));
    let charon_out = Command::new(charon_bin)
        .current_dir(&work_dir)
        .args(["cargo", "--dest-file"])
        .arg(&llbc_path)
        .output()
        .map_err(|e| format!("failed to invoke `charon`: {e}"))?;
    if !charon_out.status.success() {
        let stderr = String::from_utf8_lossy(&charon_out.stderr);
        let stdout = String::from_utf8_lossy(&charon_out.stdout);
        return Err(format!(
            "Charon LLBC extraction failed (exit {:?}):\n{stderr}\n{stdout}",
            charon_out.status.code()
        ));
    }

    let llbc_len = fs::metadata(&llbc_path)
        .ok()
        .filter(|m| m.is_file())
        .map(|m| m.len())
        .unwrap_or(0);
    if llbc_len == 0 {
        return Err(format!(
            "Charon exited 0 but produced a missing or empty LLBC artifact at `{}`",
            llbc_path.display()
        ));
    }

    let lean_stage = work_dir.join("aeneas_lean_stage");
    fs::create_dir_all(&lean_stage)
        .map_err(|e| format!("failed creating Aeneas Lean staging dir: {e}"))?;

    let lean_dest = match out_dir {
        Some(p)
            if p.is_dir()
                || p.extension().and_then(|e| e.to_str()) != Some("rs") =>
        {
            p.join("aeneas_lean")
        }
        Some(p) => p
            .parent()
            .filter(|par| !par.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .join("aeneas_lean"),
        None => work_dir.join("aeneas_lean"),
    };

    let aeneas_out = Command::new(aeneas_bin)
        .args(["-backend", "lean", "-dest"])
        .arg(&lean_stage)
        .arg(&llbc_path)
        .output()
        .map_err(|e| format!("failed to invoke `aeneas`: {e}"))?;
    if !aeneas_out.status.success() {
        let stderr = String::from_utf8_lossy(&aeneas_out.stderr);
        let stdout = String::from_utf8_lossy(&aeneas_out.stdout);
        return Err(format!(
            "Aeneas Lean translation failed (exit {:?}):\n{stderr}\n{stdout}",
            aeneas_out.status.code()
        ));
    }

    let mut lean_entries = Vec::new();
    collect_lean_files(&lean_stage, &mut lean_entries)?;
    let non_empty_lean_files: Vec<PathBuf> = lean_entries
        .iter()
        .filter(|(_, len)| *len > 0)
        .map(|(p, _)| p.clone())
        .collect();
    if non_empty_lean_files.is_empty() {
        return Err(format!(
            "Aeneas exited 0 but produced no non-empty `.lean` files in `{}`",
            lean_dest.display()
        ));
    }

    let all_lean_paths: Vec<PathBuf> = lean_entries.iter().map(|(p, _)| p.clone()).collect();
    verify_aeneas_lean_files(&all_lean_paths)?;

    if out_dir.is_some() {
        copy_dir_all(&lean_stage, &lean_dest)?;
    }

    let checked_rel_paths: Vec<String> = all_lean_paths
        .iter()
        .map(|p| {
            p.strip_prefix(&lean_stage)
                .unwrap_or(p)
                .display()
                .to_string()
        })
        .collect();

    Ok(serde_json::json!({
        "status": "verified",
        "charon_bin": charon_bin.display().to_string(),
        "aeneas_bin": aeneas_bin.display().to_string(),
        "llbc_extracted": true,
        "llbc_bytes": llbc_len,
        "lean_files_checked": checked_rel_paths,
        "lean_verified": true,
        "aeneas_lean_dir": lean_dest.display().to_string(),
    }))
}

/// Validate that CLI flags apply to the requested `--to` target (Spec 14 TOOL-08).
#[allow(clippy::too_many_arguments)]
pub fn validate_cook_options(
    to: &str,
    has_entry: bool,
    verify_lean: bool,
    certify: bool,
    verify_aeneas: bool,
    has_style: bool,
    bib: bool,
    check: bool,
    strict_camera_ready: bool,
) -> Result<(), String> {
    let target = match to.to_ascii_lowercase().as_str() {
        "latex" | "tex" => "latex",
        "lean" => "lean",
        "ir" => "ir",
        "rust" | "rs" => "rust",
        "bin" => "bin",
        other => {
            return Err(format!(
                "invalid --to target `{other}` (expected latex|lean|ir|rust|bin)"
            ));
        }
    };

    let mut bad: Vec<&str> = Vec::new();
    let mut add = |flag: bool, name: &'static str| {
        if flag {
            bad.push(name);
        }
    };
    match target {
        "latex" => {
            add(has_entry, "--entry");
            add(verify_lean, "--verify");
            add(certify, "--certify");
            add(verify_aeneas, "--verify-aeneas");
        }
        "lean" => {
            add(has_entry, "--entry");
            add(certify, "--certify");
            add(verify_aeneas, "--verify-aeneas");
            add(has_style, "--style");
            add(bib, "--bib");
            add(check, "--check");
            add(strict_camera_ready, "--strict-camera-ready");
        }
        "ir" => {
            add(has_entry, "--entry");
            add(verify_lean, "--verify");
            add(certify, "--certify");
            add(verify_aeneas, "--verify-aeneas");
            add(has_style, "--style");
            add(bib, "--bib");
            add(check, "--check");
            add(strict_camera_ready, "--strict-camera-ready");
        }
        "rust" => {
            add(has_entry, "--entry");
            add(has_style, "--style");
            add(bib, "--bib");
            add(check, "--check");
            add(strict_camera_ready, "--strict-camera-ready");
            if verify_lean && !certify {
                bad.push("--verify (requires --certify with --to rust)");
            }
        }
        "bin" => {
            add(verify_lean, "--verify");
            add(certify, "--certify");
            add(verify_aeneas, "--verify-aeneas");
            add(has_style, "--style");
            add(bib, "--bib");
            add(check, "--check");
            add(strict_camera_ready, "--strict-camera-ready");
        }
        _ => {}
    }
    if bad.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "flags not applicable to `--to {target}`: {}",
            bad.join(", ")
        ))
    }
}

fn cook_verdict_rank(v: proofoven_ir::OvenVerdict) -> u8 {
    use proofoven_ir::OvenVerdict;
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::NoClaims => 2,
        OvenVerdict::ParBaked => 3,
        OvenVerdict::BurntWeak => 4,
        OvenVerdict::Underbaked => 5,
        OvenVerdict::Burnt => 6,
        OvenVerdict::Raw => 7,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn cmd_cook(
    file: &Path,
    to: &str,
    style: &str,
    bib: bool,
    out_dir: Option<&Path>,
    kitchen_out_dir: Option<&Path>,
    kitchen_bin_out_dir: Option<&Path>,
    entry: Option<&str>,
    verify_lean: bool,
    certify: bool,
    verify_aeneas: bool,
    check: bool,
    strict_camera_ready: bool,
    cfg: &RenderConfig,
) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    // GW5 FAM-23 (DS:EXT-GW5-171): Enforce Stage-1 static gates (type mismatches,
    // undefined symbols, adequacy errors, Stage-1 Burnt nonce reuse, etc.) before
    // dispatching to ANY cook target (`latex`, `ir`, `lean`, `rust`, `bin`).
    let stage1_errors: Vec<&proofoven_ir::DiagnosticEnvelope> = loaded
        .diagnostics
        .iter()
        .filter(|d| d.severity == proofoven_ir::Severity::Error)
        .collect();
    if !stage1_errors.is_empty() {
        let worst = stage1_errors
            .iter()
            .map(|d| match d.verdict_impact {
                proofoven_ir::OvenVerdict::Raw
                | proofoven_ir::OvenVerdict::Underbaked
                | proofoven_ir::OvenVerdict::BurntWeak
                | proofoven_ir::OvenVerdict::Burnt => d.verdict_impact,
                _ => proofoven_ir::OvenVerdict::Raw,
            })
            .max_by_key(|v| cook_verdict_rank(*v))
            .unwrap_or(proofoven_ir::OvenVerdict::Raw);
        let exit_code = worst.exit_code(false).max(1);
        if cfg.is_sarif() {
            cfg.print_json(&build_sarif(
                "cook",
                &loaded.path,
                &loaded.source,
                &loaded.diagnostics,
            ));
        } else if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "verified": false,
                "to": to.to_ascii_lowercase(),
                "verdict": worst,
                "exit_code": exit_code,
                "file": loaded.path,
                "diagnostics": loaded.diagnostics,
                "error": format!(
                    "source failed Stage-1 check(s) ({} error(s)); refusing `cook --to {to}`",
                    stage1_errors.len()
                ),
            }));
        } else {
            for line in render_diagnostics(&loaded.path, &loaded.source, &loaded.diagnostics, cfg) {
                println!("{line}");
            }
        }
        return exit_code;
    }
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    match to.to_ascii_lowercase().as_str() {
        "latex" | "tex" => {
            let latex_style = match style.to_ascii_lowercase().as_str() {
                "cryptocode" => LatexStyle::Cryptocode,
                "algorithm2e" | "alg2e" | "algpseudocode" => LatexStyle::Algorithm2e,
                "tikz" => LatexStyle::Tikz,
                other => {
                    emit_io_error(
                        other,
                        "invalid --style value (expected cryptocode|algorithm2e|alg2e|algpseudocode|tikz)",
                        cfg,
                    );
                    return 1;
                }
            };

            if check {
                let tex_path = match out_dir {
                    Some(dir) => dir.join(format!("{stem}.tex")),
                    None => {
                        let adjacent = file.with_extension("tex");
                        if adjacent.exists() {
                            adjacent
                        } else if let Some(kdir) = kitchen_out_dir {
                            kdir.join(format!("{stem}.tex"))
                        } else {
                            adjacent
                        }
                    }
                };
                let existing = match fs::read_to_string(&tex_path) {
                    Ok(s) => s,
                    Err(e) => {
                        emit_io_error(
                            &tex_path.display().to_string(),
                            &format!("drift check failed to read `{}`: {e}", tex_path.display()),
                            cfg,
                        );
                        return 1;
                    }
                };
                return match check_drift(&existing, &loaded.ir) {
                    Ok(()) => {
                        if cfg.is_json() {
                            cfg.print_json(&serde_json::json!({
                                "ok": true,
                                "file": loaded.path,
                                "tex": tex_path.display().to_string(),
                                "blake3_digest": loaded.ir.blake3_digest,
                                "drift": false,
                            }));
                        } else if !cfg.quiet {
                            println!(
                                "{} LaTeX provenance matches IR ({})",
                                cfg.emerald("✓"),
                                short_digest(&loaded.ir.blake3_digest)
                            );
                        }
                        0
                    }
                    Err(msg) => {
                        if cfg.is_json() {
                            cfg.print_json(&serde_json::json!({
                                "ok": false,
                                "file": loaded.path,
                                "tex": tex_path.display().to_string(),
                                "blake3_digest": loaded.ir.blake3_digest,
                                "drift": true,
                                "error": msg,
                            }));
                        } else {
                            eprintln!("{} {msg}", cfg.crimson("drift:"));
                        }
                        1
                    }
                };
            }

            let bundle = match export_latex(&loaded.ir, latex_style, strict_camera_ready) {
                Ok(b) => b,
                Err(e) => {
                    emit_io_error(&loaded.path, &e, cfg);
                    return 1;
                }
            };

            let effective_out = out_dir.or(kitchen_out_dir);
            let explicit_out = out_dir.is_some();
            let mut written = Vec::new();
            let mut bib_path_str: Option<String> = None;
            if let Some(dir) = effective_out {
                if let Err(e) = fs::create_dir_all(dir) {
                    emit_io_error(
                        &dir.display().to_string(),
                        &format!("failed to create output dir: {e}"),
                        cfg,
                    );
                    return 1;
                }
                let tex_path = dir.join(format!("{stem}.tex"));
                let tikz_path = dir.join(format!("{stem}.tikz.tex"));
                let bigo_path = dir.join(format!("{stem}_bigo.tex"));
                for (p, content) in [
                    (&tex_path, bundle.tex.as_str()),
                    (&tikz_path, bundle.tikz.as_str()),
                    (&bigo_path, bundle.bigo_table.as_str()),
                ] {
                    if let Err(e) = fs::write(p, content) {
                        emit_io_error(&p.display().to_string(), &e.to_string(), cfg);
                        return 1;
                    }
                    written.push(p.display().to_string());
                }
                if bib {
                    let bib_path = dir.join("oven_refs.bib");
                    let bib_content = if bundle.bibtex.contains('@') {
                        bundle.bibtex.clone()
                    } else {
                        proofoven_latex::generate_bibtex(&loaded.ast)
                    };
                    if let Err(e) = fs::write(&bib_path, &bib_content) {
                        emit_io_error(&bib_path.display().to_string(), &e.to_string(), cfg);
                        return 1;
                    }
                    let bp = bib_path.display().to_string();
                    written.push(bp.clone());
                    bib_path_str = Some(bp);
                }
                if explicit_out {
                    if cfg.is_json() {
                        cfg.print_json(&serde_json::json!({
                            "ok": true,
                            "to": "latex",
                            "style": style,
                            "blake3_digest": loaded.ir.blake3_digest,
                            "bib_path": bib_path_str,
                            "written": written,
                        }));
                    } else {
                        let mut sec = vec![
                            format!("Source  {}  (style: {style})", cfg.bold(&loaded.path)),
                            format!("Digest  {}", cfg.cyan(short_digest(&loaded.ir.blake3_digest))),
                        ];
                        for p in &written {
                            sec.push(format!("  → {p}"));
                        }
                        print!(
                            "{}",
                            render_card(
                                "ProofOven Cook (LaTeX)",
                                &cfg.emerald("✓ EXPORTED"),
                                &[sec],
                                cfg,
                                Some((52, 211, 153))
                            )
                        );
                    }
                    return 0;
                }
            }

            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": true,
                    "to": "latex",
                    "style": style,
                    "blake3_digest": loaded.ir.blake3_digest,
                    "provenance_header": bundle.provenance_header,
                    "tex": bundle.tex,
                    "tikz": bundle.tikz,
                    "bigo_table": bundle.bigo_table,
                    "bibtex": if bib { Some(bundle.bibtex) } else { None },
                    "bib_path": bib_path_str,
                    "written": written,
                }));
            } else {
                print!("{}", bundle.tex);
                if bib {
                    println!("\n% --- oven_refs.bib ---\n{}", bundle.bibtex);
                }
            }
            0
        }
        "ir" => {
            let json = match serde_json::to_string_pretty(&loaded.ir) {
                Ok(j) => j,
                Err(e) => {
                    emit_io_error(&loaded.path, &e.to_string(), cfg);
                    return 1;
                }
            };
            if let Some(dir) = out_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    emit_io_error(
                        &dir.display().to_string(),
                        &format!("failed to create output dir: {e}"),
                        cfg,
                    );
                    return 1;
                }
                let p = dir.join(format!("{stem}.ovenir.json"));
                if let Err(e) = fs::write(&p, &json) {
                    emit_io_error(&p.display().to_string(), &e.to_string(), cfg);
                    return 1;
                }
                if cfg.is_json() {
                    cfg.print_json(&serde_json::json!({
                        "ok": true,
                        "to": "ir",
                        "written": [p.display().to_string()],
                    }));
                } else {
                    println!("→ {}", p.display());
                }
            } else {
                println!("{json}");
            }
            0
        }
        "lean" => {
            // Kimi:RT-1-30: Enforce unified source-bake gates (Stage-1 static errors, scheme
            // round-trip auto-correctness, inline `test`/`property` execution) before proving
            // or claiming `ok: true` / `verified: true` in Lean export.
            let gate_failures = crate::bake::check_source_bake_gates(
                &loaded.ast,
                &loaded.ir,
                &loaded.diagnostics,
                Path::new(&loaded.path),
                0,
                None,
            );
            if !gate_failures.is_empty() {
                let has_roundtrip = gate_failures
                    .iter()
                    .any(|(code, _)| code == "E_SCHEME_ROUNDTRIP_FAILED");
                let primary_code = if has_roundtrip {
                    "E_SCHEME_ROUNDTRIP_FAILED"
                } else {
                    gate_failures[0].0.as_str()
                };
                let exit_code = if has_roundtrip { 5 } else { 1 };
                let errors: Vec<String> = gate_failures
                    .iter()
                    .map(|(code, msg)| format!("[{code}] {msg}"))
                    .collect();
                let diagnostics: Vec<serde_json::Value> = gate_failures
                    .iter()
                    .map(|(code, msg)| {
                        serde_json::json!({
                            "severity": "error",
                            "code": code,
                            "message": msg,
                        })
                    })
                    .collect();
                let summary = format!(
                    "source failed bake gate(s); refusing Lean export ({}): {}",
                    primary_code,
                    errors.join("; ")
                );
                if cfg.is_json() {
                    cfg.print_json(&serde_json::json!({
                        "ok": false,
                        "verified": false,
                        "to": "lean",
                        "code": primary_code,
                        "exit_code": exit_code,
                        "errors": errors,
                        "diagnostics": diagnostics,
                        "error": summary,
                    }));
                } else {
                    emit_io_error(&loaded.path, &summary, cfg);
                }
                return exit_code;
            }
            let prover_cfg = ProverConfig {
                strict_l3: loaded.ir.level == Level::L3,
                ..ProverConfig::default()
            };
            let prover_report = prove_ir(&loaded.ir, &prover_cfg);
            let prover_has_error = prover_report
                .diagnostics
                .iter()
                .any(|d| d.severity == proofoven_ir::Severity::Error);
            let prover_failing = matches!(
                prover_report.verdict,
                proofoven_ir::OvenVerdict::Burnt
                    | proofoven_ir::OvenVerdict::BurntWeak
                    | proofoven_ir::OvenVerdict::Raw
                    | proofoven_ir::OvenVerdict::Underbaked
            ) || prover_has_error;
            if prover_failing {
                let code = prover_report.verdict.exit_code(false);
                let exit_code = if code == 0 {
                    proofoven_ir::OvenVerdict::Underbaked.exit_code(false)
                } else {
                    code
                };
                if cfg.is_json() {
                    cfg.print_json(&serde_json::json!({
                        "ok": false,
                        "to": "lean",
                        "verdict": prover_report.verdict,
                        "exit_code": exit_code,
                        "diagnostics": prover_report.diagnostics,
                        "error": format!(
                            "proof failed ({:?}); refusing to report ok for Lean export",
                            prover_report.verdict
                        ),
                    }));
                } else {
                    emit_io_error(
                        &loaded.path,
                        &format!(
                            "proof failed ({:?}); refusing to emit passing Lean certificate",
                            prover_report.verdict
                        ),
                        cfg,
                    );
                }
                return exit_code;
            }
            let lean = emit_lean_certificate(&loaded.ir, &prover_report);

            let mut verified_res = None;
            if verify_lean {
                let lean_root = match find_lean_root(None) {
                    Some(r) => r,
                    None => {
                        emit_io_error("cook", "could not locate `lean/` directory for --verify", cfg);
                        return 5;
                    }
                };
                match verify_with_lean(&loaded.ir, &prover_report, &lean_root) {
                    Ok(res) => {
                        if !res.verified || !res.axiom_audit_clean {
                            emit_io_error(
                                &loaded.path,
                                &format!("Lean 4 verification failed:\n{}", res.stderr),
                                cfg,
                            );
                            return 5;
                        }
                        verified_res = Some(res);
                    }
                    Err(e) => {
                        emit_io_error(&loaded.path, &e, cfg);
                        return 5;
                    }
                }
            }

            if let Some(dir) = out_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    emit_io_error(
                        &dir.display().to_string(),
                        &format!("failed to create output dir: {e}"),
                        cfg,
                    );
                    return 1;
                }
                let p = dir.join(format!("{stem}.lean"));
                if let Err(e) = fs::write(&p, &lean) {
                    emit_io_error(&p.display().to_string(), &e.to_string(), cfg);
                    return 1;
                }
                if cfg.is_json() {
                    cfg.print_json(&serde_json::json!({
                        "ok": true,
                        "to": "lean",
                        "written": [p.display().to_string()],
                        "verified": verified_res.as_ref().map(|r| r.verified),
                        "axioms_used": verified_res.as_ref().map(|r| &r.axioms_used),
                    }));
                } else {
                    println!("→ {}", p.display());
                }
            } else if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": true,
                    "to": "lean",
                    "lean": lean,
                    "verified": verified_res.as_ref().map(|r| r.verified),
                    "axioms_used": verified_res.as_ref().map(|r| &r.axioms_used),
                }));
            } else {
                print!("{lean}");
            }
            0
        }
        "rust" | "rs" => {
            let rust_src = match try_transpile_to_safe_rust(&loaded.ast, &loaded.path) {
                Ok(s) => s,
                Err(reason) => {
                    emit_io_error(
                        &loaded.path,
                        &format!("cannot transpile to standalone safe Rust: {reason}"),
                        cfg,
                    );
                    return 1;
                }
            };

            let oven_blake3 = blake3::hash(loaded.source.as_bytes()).to_hex().to_string();
            let ir_blake3 = loaded.ir.blake3_digest.clone();
            let rust_blake3 = blake3::hash(rust_src.as_bytes()).to_hex().to_string();
            let forbid_unsafe = rust_src.starts_with("#![forbid(unsafe_code)]");
            let zero_unsafe = !has_unsafe_rust_token(&rust_src);
            let exported_fns = collect_exported_fn_names(&loaded.ast);

            // Resolve output paths (if --out was supplied)
            let mut written: Vec<String> = Vec::new();
            let rs_path_opt = if let Some(out) = out_dir {
                let as_str = out.to_string_lossy();
                let is_file_target = !out.is_dir()
                    && !as_str.ends_with('/')
                    && !as_str.ends_with('\\')
                    && out.extension().and_then(|e| e.to_str()) == Some("rs");
                let rs_path = if !is_file_target {
                    if let Err(e) = fs::create_dir_all(out) {
                        emit_io_error(
                            &out.display().to_string(),
                            &format!("failed to create output dir: {e}"),
                            cfg,
                        );
                        return 1;
                    }
                    out.join(format!("{stem}.rs"))
                } else {
                    if let Some(parent) = out.parent()
                        && !parent.as_os_str().is_empty()
                        && let Err(e) = fs::create_dir_all(parent)
                    {
                        emit_io_error(
                            &parent.display().to_string(),
                            &format!("failed to create output dir: {e}"),
                            cfg,
                        );
                        return 1;
                    }
                    out.to_path_buf()
                };
                if let Err(e) = fs::write(&rs_path, &rust_src) {
                    emit_io_error(&rs_path.display().to_string(), &e.to_string(), cfg);
                    return 1;
                }
                written.push(rs_path.display().to_string());
                Some(rs_path)
            } else {
                None
            };

            // Tier 0: `--certify` translation-validation `<stem>.cert.lean`
            let mut cert_meta: Option<serde_json::Value> = None;
            let mut cert_lean_src: Option<String> = None;
            let mut cert_path_str: Option<String> = None;
            if certify {
                let (mod_name, cert_lean) = emit_rust_codegen_cert_lean(
                    stem,
                    &loaded.path,
                    &oven_blake3,
                    &ir_blake3,
                    &rust_blake3,
                    forbid_unsafe,
                    zero_unsafe,
                    &exported_fns,
                );
                if let Some(ref rs_path) = rs_path_opt {
                    let rs_stem = rs_path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or(stem);
                    let cert_path = rs_path
                        .parent()
                        .filter(|p| !p.as_os_str().is_empty())
                        .unwrap_or_else(|| Path::new("."))
                        .join(format!("{rs_stem}.cert.lean"));
                    if let Err(e) = fs::write(&cert_path, &cert_lean) {
                        emit_io_error(&cert_path.display().to_string(), &e.to_string(), cfg);
                        return 1;
                    }
                    let cp = cert_path.display().to_string();
                    written.push(cp.clone());
                    cert_path_str = Some(cp);
                }

                // DEEP-AUX-06: Live Lean 4 verification runs ONLY when `--verify` is explicitly
                // requested, and `lean_verified` is true ONLY when live Lean 4 actually executed
                // and passed with 0 errors, 0 `sorry`, clean `#print axioms` audit, and safe Rust.
                let mut lean_verified = false;
                let mut lean_status = "not_verified".to_string();
                let mut axioms_used: Vec<String> = Vec::new();
                let mut axiom_audit_clean: Option<bool> = None;
                let mut elapsed_ms: Option<u64> = None;
                let lean_note: Option<String>;

                if verify_lean {
                    let Some(lean_root) = find_lean_root(None) else {
                        emit_io_error(
                            "cook",
                            "could not locate `lean/` directory for --certify --verify",
                            cfg,
                        );
                        return 5;
                    };
                    if cert_lean.contains("sorry") {
                        emit_io_error(
                            &loaded.path,
                            "Tier-0 structural digest certificate unexpectedly contains `sorry`",
                            cfg,
                        );
                        return 5;
                    }
                    match verify_lean_source(&mod_name, &cert_lean, &lean_root) {
                        Ok(res) => {
                            elapsed_ms = Some(res.elapsed_ms);
                            axioms_used = res.axioms_used.clone();
                            axiom_audit_clean = Some(res.axiom_audit_clean);
                            if res.verified
                                && res.axiom_audit_clean
                                && forbid_unsafe
                                && zero_unsafe
                            {
                                lean_verified = true;
                                lean_status = "verified".to_string();
                                lean_note = Some(
                                    "Structural digest certificate verified (NOT full Rust semantic translation equivalence)."
                                        .to_string(),
                                );
                            } else {
                                emit_io_error(
                                    &loaded.path,
                                    &format!(
                                        "Tier-0 structural digest certificate failed Lean 4 verification:\n{}",
                                        res.stderr
                                    ),
                                    cfg,
                                );
                                return 5;
                            }
                        }
                        Err(e) => {
                            emit_io_error(&loaded.path, &e, cfg);
                            return 5;
                        }
                    }
                } else {
                    lean_note = Some(
                        "Lean 4 was not executed (pass `--verify` to check structural digest cert with live Lean 4; NOT full Rust semantic translation equivalence)."
                            .to_string(),
                    );
                }

                let scope_note = if lean_verified {
                    "Structural digest certificate verified (NOT full Rust semantic translation equivalence)"
                } else {
                    "Unverified structural digest receipt (Lean 4 did not run; NOT full Rust semantic translation equivalence)"
                };

                cert_meta = Some(serde_json::json!({
                    "tier": "tier0_structural_digest",
                    "scope": "structural_digest_metadata_only",
                    "semantic_translation_verified": false,
                    "scope_note": scope_note,
                    "module_name": mod_name,
                    "cert_path": cert_path_str,
                    "oven_blake3": oven_blake3,
                    "ir_blake3": ir_blake3,
                    "rust_blake3": rust_blake3,
                    "forbid_unsafe_code": forbid_unsafe,
                    "zero_unsafe_tokens": zero_unsafe,
                    "exported_functions": exported_fns,
                    "lean_verified": lean_verified,
                    "lean_status": lean_status,
                    "axiom_audit_clean": axiom_audit_clean,
                    "axioms_used": axioms_used,
                    "elapsed_ms": elapsed_ms,
                    "note": lean_note,
                }));
                cert_lean_src = Some(cert_lean);
            }

            // Tier 2: `--verify-aeneas` (`@pack/verify-rust`: `charon` + `aeneas`)
            let mut aeneas_meta: Option<serde_json::Value> = None;
            if verify_aeneas {
                let pack_dirs = verify_rust_pack_dirs();
                let charon = find_tool_in_path_or_pack("charon", &pack_dirs);
                let aeneas = find_tool_in_path_or_pack("aeneas", &pack_dirs);
                let mut missing = Vec::new();
                if charon.is_none() {
                    missing.push("charon");
                }
                if aeneas.is_none() {
                    missing.push("aeneas");
                }
                if !missing.is_empty() {
                    let install_cmd = "oven pantry install @pack/verify-rust";
                    let searched: Vec<String> = std::iter::once("PATH".to_string())
                        .chain(pack_dirs.iter().map(|p| p.display().to_string()))
                        .collect();
                    let detail = format!(
                        "Tier-2 Aeneas verification requires `@pack/verify-rust` (missing: {}). Run `{install_cmd}` to install `charon` and `aeneas`.",
                        missing.join(", ")
                    );
                    if cfg.is_json() {
                        cfg.print_json(&serde_json::json!({
                            "ok": false,
                            "to": "rust",
                            "backend": "native-rust",
                            "file": loaded.path,
                            "code": "E_PACK_VERIFY_RUST_MISSING",
                            "error": detail,
                            "install_command": install_cmd,
                            "pack": "@pack/verify-rust",
                            "missing_binaries": missing,
                            "searched_locations": searched,
                            "oven_blake3": oven_blake3,
                            "rust_blake3": rust_blake3,
                            "written": written,
                            "cert": cert_meta,
                        }));
                    } else {
                        let sec = vec![
                            format!("Code     {}", cfg.crimson("E_PACK_VERIFY_RUST_MISSING")),
                            format!("Missing  {}", cfg.bold(&missing.join(", "))),
                            format!("Pack     @pack/verify-rust (charon + aeneas)"),
                            format!("Repair   Run `{}`", cfg.cyan(install_cmd)),
                        ];
                        print!(
                            "{}",
                            render_card(
                                "ProofOven Cook (Aeneas Tier-2 Verification)",
                                &cfg.crimson("✗ PACK NOT INSTALLED"),
                                &[sec],
                                cfg,
                                Some((239, 68, 68)),
                            )
                        );
                    }
                    return 1;
                }

                match run_aeneas_pipeline(
                    charon.as_deref().unwrap(),
                    aeneas.as_deref().unwrap(),
                    stem,
                    &rust_src,
                    out_dir,
                ) {
                    Ok(meta) => aeneas_meta = Some(meta),
                    Err(err) => {
                        emit_io_error(&loaded.path, &err, cfg);
                        return 5;
                    }
                }
            }

            if rs_path_opt.is_some() {
                if cfg.is_json() {
                    let mut payload = serde_json::json!({
                        "ok": true,
                        "to": "rust",
                        "backend": "native-rust",
                        "file": loaded.path,
                        "oven_blake3": oven_blake3,
                        "rust_blake3": rust_blake3,
                        "written": written,
                    });
                    if let Some(cm) = cert_meta {
                        payload["cert"] = cm;
                    }
                    if let Some(am) = aeneas_meta {
                        payload["aeneas"] = am;
                    }
                    cfg.print_json(&payload);
                } else if certify || verify_aeneas {
                    let mut sec = vec![
                        format!("Source   {}", cfg.bold(&loaded.path)),
                        format!(
                            "Digests  oven:{}  rust:{}",
                            cfg.cyan(short_digest(&oven_blake3)),
                            cfg.cyan(short_digest(&rust_blake3))
                        ),
                    ];
                    for p in &written {
                        sec.push(format!("  → {p}"));
                    }
                    let tier0_verified = cert_meta
                        .as_ref()
                        .and_then(|cm| cm["lean_verified"].as_bool())
                        .unwrap_or(false);
                    if let Some(ref cm) = cert_meta {
                        let status = cm["lean_status"].as_str().unwrap_or("not_verified");
                        if tier0_verified {
                            sec.push(format!(
                                "Tier 0   {} (forbid_unsafe={forbid_unsafe})",
                                cfg.amber("Structural digest certificate verified (NOT full Rust semantic translation equivalence)")
                            ));
                        } else {
                            sec.push(format!(
                                "Tier 0   {} (status={status}, forbid_unsafe={forbid_unsafe})",
                                cfg.amber("Unverified structural digest receipt — Lean 4 did not run (NOT full Rust semantic translation equivalence)")
                            ));
                        }
                    }
                    let aeneas_verified = aeneas_meta
                        .as_ref()
                        .is_some_and(|am| am["status"] == "verified" && am["lean_verified"] == true);
                    if aeneas_verified {
                        sec.push(format!(
                            "Tier 2   Aeneas + Charon LLBC→Lean: {}",
                            cfg.emerald("VERIFIED")
                        ));
                    }
                    let (title, badge, accent) =
                        if aeneas_verified && (!certify || tier0_verified) {
                            (
                                "ProofOven Cook (Rust + Aeneas)",
                                cfg.emerald("✓ AENEAS TRANSLATED"),
                                Some((52, 211, 153)),
                            )
                        } else if tier0_verified {
                            (
                                "ProofOven Cook (Rust Structural Digest Cert)",
                                cfg.amber("◐ STRUCTURAL DIGEST VERIFIED"),
                                Some((245, 158, 11)),
                            )
                        } else {
                            (
                                "ProofOven Cook (Rust Provenance Receipt — Unverified)",
                                cfg.amber("○ UNVERIFIED RECEIPT"),
                                Some((245, 158, 11)),
                            )
                        };
                    print!("{}", render_card(title, &badge, &[sec], cfg, accent));
                } else {
                    for p in &written {
                        println!("→ {p}");
                    }
                }
            } else if cfg.is_json() {
                let mut payload = serde_json::json!({
                    "ok": true,
                    "to": "rust",
                    "backend": "native-rust",
                    "file": loaded.path,
                    "oven_blake3": oven_blake3,
                    "rust_blake3": rust_blake3,
                    "rust": rust_src,
                });
                if let Some(cl) = cert_lean_src {
                    payload["cert_lean"] = serde_json::Value::String(cl);
                }
                if let Some(cm) = cert_meta {
                    payload["cert"] = cm;
                }
                if let Some(am) = aeneas_meta {
                    payload["aeneas"] = am;
                }
                cfg.print_json(&payload);
            } else {
                print!("{rust_src}");
                if let Some(ref cm) = cert_meta {
                    let scope_msg = if cm["lean_verified"].as_bool() == Some(true) {
                        "structural_digest_verified (NOT full Rust semantic translation equivalence)"
                    } else {
                        "unverified_receipt (Lean 4 did not run; NOT full Rust semantic translation equivalence)"
                    };
                    eprintln!(
                        "// [certify] oven_blake3={} rust_blake3={} lean_status={} scope={scope_msg}",
                        short_digest(&oven_blake3),
                        short_digest(&rust_blake3),
                        cm["lean_status"].as_str().unwrap_or("not_verified")
                    );
                }
            }
            0
        }
        "bin" => compile_to_native_bin(
            &loaded.path,
            &loaded.source,
            &loaded.ast,
            stem,
            entry,
            out_dir,
            kitchen_bin_out_dir,
            cfg,
        ),
        other => {
            emit_io_error(
                other,
                "invalid --to target (expected latex|lean|ir|rust|bin)",
                cfg,
            );
            1
        }
    }
}
