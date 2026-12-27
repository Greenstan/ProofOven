use crate::common::{emit_io_error, parse_and_lower_file, short_digest};
use crate::compile::render_lean_stub;
use crate::render::{render_card, RenderConfig};
use proofoven_latex::{check_drift, export_latex, LatexStyle};
use std::fs;
use std::path::Path;

#[allow(clippy::too_many_arguments)]
pub fn cmd_cook(
    file: &Path,
    to: &str,
    style: &str,
    bib: bool,
    out_dir: Option<&Path>,
    kitchen_out_dir: Option<&Path>,
    check: bool,
    strict_camera_ready: bool,
    cfg: &RenderConfig,
) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    match to.to_ascii_lowercase().as_str() {
        "latex" | "tex" => {
            let latex_style = match style.to_ascii_lowercase().as_str() {
                "cryptocode" => LatexStyle::Cryptocode,
                "algorithm2e" | "alg2e" => LatexStyle::Algorithm2e,
                "tikz" => LatexStyle::Tikz,
                other => {
                    emit_io_error(
                        other,
                        "invalid --style value (expected cryptocode|algorithm2e|tikz)",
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
                    if let Err(e) = fs::write(&bib_path, &bundle.bibtex) {
                        emit_io_error(&bib_path.display().to_string(), &e.to_string(), cfg);
                        return 1;
                    }
                    written.push(bib_path.display().to_string());
                }
                if explicit_out {
                    if cfg.is_json() {
                        cfg.print_json(&serde_json::json!({
                            "ok": true,
                            "to": "latex",
                            "style": style,
                            "blake3_digest": loaded.ir.blake3_digest,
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
                    emit_io_error(&dir.display().to_string(), &e.to_string(), cfg);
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
            let lean = render_lean_stub(&loaded.ir);
            if let Some(dir) = out_dir {
                if let Err(e) = fs::create_dir_all(dir) {
                    emit_io_error(&dir.display().to_string(), &e.to_string(), cfg);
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
                    }));
                } else {
                    println!("→ {}", p.display());
                }
            } else if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": true,
                    "to": "lean",
                    "lean": lean,
                }));
            } else {
                print!("{lean}");
            }
            0
        }
        other => {
            emit_io_error(other, "invalid --to target (expected latex|lean|ir)", cfg);
            1
        }
    }
}
