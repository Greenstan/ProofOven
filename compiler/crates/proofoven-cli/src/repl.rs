use crate::common::{
    apply_manifest_or_discovered_io_sandbox, build_eval_options, emit_io_error, read_source_file,
};
use crate::kitchen::ResolvedConfig;
use crate::render::{
    render_attack_report_card, render_bigo_table, render_card, render_logo_banner,
    render_party_views, RenderConfig,
};
use proofoven_cryptanalysis::run_l1_falsifier;
use proofoven_eval::{Session, Value};
use proofoven_ir::{analyze_bigo, lower_and_check};
use proofoven_syntax::SourceFile;
use std::io::{self, BufRead, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

fn combined_source(history: &[String]) -> String {
    history.join("\n")
}

fn load_into_session(
    path: &Path,
    session: &mut Session,
    history: &mut Vec<String>,
    cfg: &RenderConfig,
) -> Result<(), String> {
    let (_display, source) = read_source_file(path)?;
    let ast = proofoven_syntax::parse(&source)
        .map_err(|errs| format!("parse error in `{}`: {}", path.display(), errs[0].message))?;
    let val = session.load_file(&ast)?;
    history.push(source);
    if !cfg.quiet {
        println!(
            "{} loaded `{}`{}",
            cfg.emerald("✓"),
            path.display(),
            if val != Value::Unit {
                format!(" => {}", val.to_display_string())
            } else {
                String::new()
            }
        );
    }
    Ok(())
}

fn eval_repl_input(
    line: &str,
    session: &mut Session,
    history: &mut Vec<String>,
    cfg: &RenderConfig,
) -> Result<(), String> {
    let prev_prints = session.prints.len();
    let prev_logs = session.logs.len();

    // First try parsing as a single expression.
    let val = if let Ok(expr) = proofoven_syntax::parse_expr(line) {
        session.eval_expr(&expr)?
    } else if let Ok(ast) = proofoven_syntax::parse(line) {
        let v = session.load_file(&ast)?;
        history.push(line.to_string());
        v
    } else {
        // Retry inside a synthetic test block so standalone statements (`pt = ...`, `k <-$ ...`) work cleanly.
        let wrapped = format!("test \"__repl__\":\n  {line}\n");
        let ast = proofoven_syntax::parse(&wrapped)
            .map_err(|errs| format!("parse error: {}", errs[0].message))?;
        let mut last = Value::Unit;
        if let Some(decl) = ast.items.first()
            && let proofoven_syntax::TopDecl::Test { body, .. } = &decl.node
        {
            for stmt in body {
                last = session.eval_stmt(stmt)?;
            }
        }
        history.push(line.to_string());
        last
    };

    for p in session.prints.iter().skip(prev_prints) {
        println!("{p}");
    }
    if cfg.verbose {
        for l in session.logs.iter().skip(prev_logs) {
            println!("{} {l}", cfg.dim("[log]"));
        }
    }
    if val != Value::Unit {
        println!("{}", val.to_display_string());
    }
    Ok(())
}

fn build_repl_ast(history: &[String]) -> Result<SourceFile, String> {
    let src = combined_source(history);
    if src.trim().is_empty() {
        return Ok(SourceFile {
            items: Vec::new(),
            source: String::new(),
        });
    }
    proofoven_syntax::parse(&src).map_err(|errs| format!("parse error: {}", errs[0].message))
}

pub fn cmd_repl(
    files: &[PathBuf],
    seed: Option<&str>,
    device: &str,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let mut opts = match build_eval_options(seed, device, &[]) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("repl", &e, cfg);
            return 1;
        }
    };
    apply_manifest_or_discovered_io_sandbox(
        &mut opts,
        files.first().map(PathBuf::as_path),
        resolved,
        manifest_dir,
    );
    let mut session = Session::new(opts.clone());
    let mut history: Vec<String> = Vec::new();

    for f in files {
        if let Err(e) = load_into_session(f, &mut session, &mut history, cfg) {
            eprintln!("{} {e}", cfg.bright_red("error:"));
        }
    }

    let interactive = io::stdin().is_terminal() && io::stdout().is_terminal();
    if interactive && !cfg.quiet {
        print!(
            "{}",
            render_logo_banner(
                cfg,
                "Cryptographic specs, proofs & attacks",
                Some("Type expressions, :load <file>, :attack, :help, or :quit"),
            )
        );
    }

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    loop {
        if interactive {
            print!("{}", cfg.prompt("oven› "));
            let _ = stdout.flush();
        }
        let mut line = String::new();
        match stdin.lock().read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {}
            Err(e) => {
                eprintln!("{} stdin error: {e}", cfg.bright_red("error:"));
                return 1;
            }
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        if let Some(cmd) = trimmed.strip_prefix(':') {
            let mut parts = cmd.splitn(2, char::is_whitespace);
            let name = parts.next().unwrap_or("");
            let arg = parts.next().map(str::trim).unwrap_or("");
            match name {
                "q" | "quit" | "exit" => break,
                "help" | "h" => {
                    let cmds = vec![
                        format!("  {}  Show this help card", cfg.cyan(":help | :h      ")),
                        format!("  {}  Load an .oven file into session", cfg.cyan(":load <file>    ")),
                        format!("  {}  Show static Big-O estimates", cfg.cyan(":bigo [<fn>]    ")),
                        format!("  {}  Measure wall-clock time for <expr>", cfg.cyan(":time <expr>    ")),
                        format!(
                            "  {}  Run L1 falsifier & cryptanalysis audit",
                            cfg.cyan(":attack | :bake ")
                        ),
                        format!("  {}  Show accumulated PartyView table", cfg.cyan(":views          ")),
                        format!("  {}  Reset session state", cfg.cyan(":reset          ")),
                        format!("  {}  Exit REPL", cfg.cyan(":quit | :q      ")),
                    ];
                    print!(
                        "{}",
                        render_card(
                            "ProofOven REPL Help",
                            &cfg.cyan("META COMMANDS"),
                            &[cmds],
                            cfg,
                            Some((125, 211, 252)),
                        )
                    );
                }
                "load" => {
                    if arg.is_empty() {
                        eprintln!("{} :load <file.oven>", cfg.amber("usage:"));
                    } else if let Err(e) =
                        load_into_session(Path::new(arg), &mut session, &mut history, cfg)
                    {
                        eprintln!("{} {e}", cfg.bright_red("error:"));
                    }
                }
                "bigo" => match build_repl_ast(&history) {
                    Ok(ast) => {
                        let compiled = lower_and_check(ast);
                        let mut ests = analyze_bigo(&compiled.ir);
                        if !arg.is_empty() {
                            ests.retain(|e| e.target == arg);
                        }
                        if ests.is_empty() {
                            println!("{}", cfg.dim("(no matching Big-O targets)"));
                        } else {
                            println!(
                                "{} {}",
                                cfg.emerald("✓"),
                                cfg.dim(&format!("Big-O estimates ({} target(s)):", ests.len()))
                            );
                            println!("{}", render_bigo_table(&ests, cfg));
                        }
                    }
                    Err(e) => eprintln!("{} {e}", cfg.bright_red("error:")),
                },
                "time" => {
                    if arg.is_empty() {
                        eprintln!("{} :time <expr>", cfg.amber("usage:"));
                    } else {
                        match proofoven_syntax::parse_expr(arg) {
                            Ok(expr) => {
                                let t0 = Instant::now();
                                let res = session.eval_expr(&expr);
                                let dt = t0.elapsed();
                                match res {
                                    Ok(v) => println!(
                                        "{} {} {}",
                                        cfg.emerald("✓"),
                                        v.to_display_string(),
                                        cfg.dim(&format!("({:.3} ms)", dt.as_secs_f64() * 1000.0))
                                    ),
                                    Err(e) => eprintln!("{} {e}", cfg.bright_red("error:")),
                                }
                            }
                            Err(errs) => {
                                eprintln!("{} {}", cfg.bright_red("parse:"), errs[0].message)
                            }
                        }
                    }
                }
                "bake" | "attack" => match build_repl_ast(&history) {
                    Ok(ast) => {
                        let t0 = Instant::now();
                        let compiled = lower_and_check(ast);
                        let report = run_l1_falsifier(&compiled.ir);
                        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
                        let src = combined_source(&history);
                        print!(
                            "{}",
                            render_attack_report_card(
                                "ProofOven REPL Audit",
                                "<repl>",
                                &src,
                                &report,
                                elapsed_ms,
                                cfg,
                            )
                        );
                    }
                    Err(e) => eprintln!("{} {e}", cfg.bright_red("error:")),
                },
                "views" => {
                    if session.party_views.is_empty() {
                        println!("{}", cfg.dim("(no party views recorded yet)"));
                    } else {
                        println!(
                            "{} {}",
                            cfg.cyan("◆"),
                            cfg.dim(&format!(
                                "Party views ({} party/parties):",
                                session.party_views.len()
                            ))
                        );
                        println!("{}", render_party_views(&session.party_views, cfg));
                    }
                }
                "reset" => {
                    session = Session::new(opts.clone());
                    history.clear();
                    println!("{} session reset", cfg.emerald("✓"));
                }
                other => {
                    eprintln!(
                        "{} unknown command `:{other}` {}",
                        cfg.amber("repl:"),
                        cfg.dim("(try `:help`)")
                    );
                }
            }
            continue;
        }

        if let Err(e) = eval_repl_input(trimmed, &mut session, &mut history, cfg) {
            eprintln!("{} {e}", cfg.bright_red("error:"));
        }
    }
    0
}
