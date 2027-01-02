use super::aeneas::{find_tool_in_path_or_pack, run_aeneas_pipeline, verify_rust_pack_dirs};
use super::cert::{collect_exported_fn_names, emit_rust_codegen_cert_lean, has_unsafe_rust_token};
use crate::common::{emit_io_error, find_lean_root, short_digest, LoadedFile};
use crate::render::{render_card, RenderConfig};
use crate::rust_codegen::try_transpile_to_safe_rust;
use proofoven_lean_bridge::runner::verify_lean_source;
use std::fs;
use std::path::Path;

#[allow(clippy::too_many_arguments)]
pub(super) fn cook_to_rust(
    loaded: &LoadedFile,
    stem: &str,
    out_dir: Option<&Path>,
    verify_lean: bool,
    certify: bool,
    verify_aeneas: bool,
    cfg: &RenderConfig,
) -> i32 {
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

        // DEEP-AUX-06: Fail closed whenever safe-Rust guarantees are violated under `--certify`.
        if !forbid_unsafe || !zero_unsafe {
            emit_io_error(
                &loaded.path,
                "generated Rust failed safe-Rust check (`#![forbid(unsafe_code)]` / zero `unsafe` tokens)",
                cfg,
            );
            return 5;
        }
        // DEEP-AUX-06: Live Lean 4 verification runs ONLY when `--verify` is explicitly
        // requested, and `lean_verified` is true ONLY when live Lean 4 actually executed
        // and passed with 0 errors, 0 `sorry`, clean `#print axioms` audit, and safe Rust.
        let mut lean_verified = false;
        let mut lean_status = "unverified_structural_only".to_string();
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

        let (Some(charon_bin), Some(aeneas_bin)) = (charon.as_deref(), aeneas.as_deref()) else {
            emit_io_error(
                &loaded.path,
                "internal error: charon/aeneas path missing after check",
                cfg,
            );
            return 1;
        };
        match run_aeneas_pipeline(charon_bin, aeneas_bin, stem, &rust_src, out_dir) {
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
