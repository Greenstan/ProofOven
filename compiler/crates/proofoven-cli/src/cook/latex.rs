use crate::common::{emit_io_error, short_digest, LoadedFile};
use crate::render::{render_card, RenderConfig};
use proofoven_latex::{check_drift, export_latex, LatexStyle};
use std::fs;
use std::path::Path;

#[allow(clippy::too_many_arguments)]
pub(super) fn cook_to_latex(
    loaded: &LoadedFile,
    file: &Path,
    stem: &str,
    style: &str,
    bib: bool,
    out_dir: Option<&Path>,
    kitchen_out_dir: Option<&Path>,
    check: bool,
    strict_camera_ready: bool,
    cfg: &RenderConfig,
) -> i32 {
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
