use crate::common::{
    dedup_diagnostics, effect_label, emit_io_error, level_name, parse_and_lower_file,
    parse_file_only, problem_verdict, short_digest, worst_diagnostic_verdict, check_status_badge,
    CheckStatus,
};
use crate::render::{render_card, render_diagnostics, RenderConfig};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_ir::{check_adequacy, OvenVerdict, Severity, TypedIr};
use proofoven_lean_bridge::emit_lean_certificate;
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::Level;
use std::fs;
use std::path::{Path, PathBuf};

pub fn cmd_init(name: &str, template: &str, cfg: &RenderConfig) -> i32 {
    let template_norm = template.trim().to_ascii_lowercase();
    if !matches!(template_norm.as_str(), "protocol" | "cipher" | "pqc" | "zkp") {
        emit_io_error(
            "init",
            &format!(
                "unknown --template `{template}` (expected protocol|cipher|pqc|zkp)"
            ),
            cfg,
        );
        return 1;
    }
    let dir = PathBuf::from(name);
    if let Err(e) = fs::create_dir_all(&dir) {
        emit_io_error(name, &format!("failed to create directory `{name}`: {e}"), cfg);
        return 1;
    }

    let proj_name = dir
        .file_name()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or(name);
    let safe_ident: String = proj_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let toml_content = format!(
        r#"# ProofOven Kitchen Manifest (.kitchen — TOML syntax)

[project]
name = "{proj_name}"
version = "0.1.0"
edition = "2026"
license = "MIT"
level = "L1"
entry = "{proj_name}.oven"
src_dirs = ["."]
test_dirs = ["."]

[security]
target_bits = 128
metric = "br-fixed"
quantum = false
strict = false
falsify_budget_secs = 15

[exec]
seed = "0x50524F4F46303031"
device = "auto"
threads = 0
max_steps = 0                   # 0 = unlimited (native CLI); set e.g. 20_000_000 for CI sandboxing
property_trials = 1_000
allow_io_dirs = ["."]

[cook.latex]
out_dir = "target/oven/latex"
style = "cryptocode"
bib = true
strict_camera_ready = false

[cook.lean]
out_dir = "target/oven/lean"
kernel_version = "0.1.0"

[lint]
deny_warnings = false
ascii_only = true
require_domain_sep = true
warn_bigo_mismatch = true

[solvers]
timeout_secs = 30
max_memory_mib = 4096
cache = true
tier2_packs = []

[profile.camera-ready]
level = "L3"
strict = true
deny_warnings = true
strict_camera_ready = true
falsify_budget_secs = 120
"#
    );

    let oven_content = match template_norm.as_str() {
        "pqc" => format!(
            r#"// {name} — ProofOven post-quantum ML-KEM starter
level L1
import std.crypto.MLKEM

test "{name} ML-KEM-768 round-trip":
  kp = MLKEM.keygen(768)
  pk = kp[0]
  sk = kp[1]
  enc = MLKEM.encaps(pk)
  ct = enc[0]
  ss_enc = enc[1]
  ss_dec = MLKEM.decaps(sk, ct)
  assert(ss_enc == ss_dec, "ML-KEM shared secret mismatch")
"#
        ),
        "cipher" => format!(
            r#"// {name} — ProofOven symmetric cipher starter
level L1

fn xor_enc(pt: Z_256[*], key: Z_256[*]) -> Z_256[*]:
  [ pt[i] ^ key[i % len(key)] | i in 0..len(pt) ]

test "{name} round-trip":
  pt = [1, 2, 3, 4]
  k = [42, 7]
  assert(xor_enc(xor_enc(pt, k), k) == pt, "xor must invert itself")
"#
        ),
        "zkp" => format!(
            r#"// {name} — ProofOven zk_tx starter
level L1
import std.hash.SHA256

zk_tx {safe_ident}_Transfer(pub commitment: Bits(256); priv preimage: Bits(256)):
  require SHA256(preimage) == commitment

test "{name} sanity":
  assert(1 + 1 == 2)
"#
        ),
        _ => format!(
            r#"// {name} — ProofOven protocol starter
level L1

functionality F_{safe_ident}:
  parties: A, B
  on input(A, Msg(x)):
    deliver(B, Msg(x))

protocol {safe_ident}
  realizes F_{safe_ident}
:
  round 1:
    A -> B: x
    B: output x

test "{name} sanity":
  assert(1 + 1 == 2)
"#
        ),
    };

    let gitignore_content = "target/\n.proofoven/\n*.oventrace.jsonl\n";
    let main_oven = dir.join(format!("{proj_name}.oven"));
    let toml_path = dir.join("ProofOven.kitchen");
    let gi_path = dir.join(".gitignore");

    for (p, content) in [
        (&toml_path, toml_content.as_str()),
        (&main_oven, oven_content.as_str()),
        (&gi_path, gitignore_content),
    ] {
        if let Err(e) = fs::write(p, content) {
            emit_io_error(&p.display().to_string(), &format!("write failed: {e}"), cfg);
            return 1;
        }
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "name": name,
            "template": template,
            "files": [
                toml_path.display().to_string(),
                main_oven.display().to_string(),
                gi_path.display().to_string(),
            ],
        }));
    } else {
        let sec = vec![
            format!("Project   {}", cfg.bold(name)),
            format!("Template  {template}"),
            format!("Created   {}", toml_path.display()),
            format!("Created   {}", main_oven.display()),
            format!("Created   {}", gi_path.display()),
            String::new(),
            format!("Next: oven check {}", main_oven.display()),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Init",
                &cfg.emerald("✓ READY"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}

pub fn render_lean_module(ir: &TypedIr) -> String {
    let prover_cfg = ProverConfig {
        strict_l3: ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(ir, &prover_cfg);
    emit_lean_certificate(ir, &prover_report)
}


fn collect_derived_source(ast: &proofoven_syntax::SourceFile) -> Vec<(String, String, String)> {
    use proofoven_ir::invert::{context_from_source_file, derive_inverse, format_fn_decl, FnDecl};
    use proofoven_syntax::{Expr, Spanned, Stmt, TopDecl, UnaryOp};
    use std::collections::{BTreeMap, BTreeSet};

    let ctx = context_from_source_file(ast);
    let schemes = proofoven_ir::schemes::analyze_all_schemes(ast);
    let mut out: Vec<(String, String, String)> = Vec::new();
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();

    fn find_scheme_info<'a>(
        schemes: &'a [proofoven_ir::schemes::SchemeInfo],
        qname: &str,
    ) -> Option<&'a proofoven_ir::schemes::SchemeInfo> {
        schemes.iter().find(|s| s.qualified_name == qname)
    }

    fn wrt_for_role(
        info: Option<&proofoven_ir::schemes::SchemeInfo>,
        role: Option<&str>,
        f: &FnDecl,
    ) -> String {
        if let Some(info) = info {
            if let Some(roles) = info.roles.as_ref() {
                let name = match role {
                    Some("encrypt") | Some("encode") => roles.msg.as_deref(),
                    Some("decrypt") | Some("decode") => roles.ct.first().map(String::as_str),
                    _ => None,
                };
                if let Some(n) = name {
                    if f.params.iter().any(|p| p.name == n) {
                        return n.to_string();
                    }
                }
            }
        }
        if f.params.is_empty() {
            return String::new();
        }
        // Spec §7.1: default `wrt` outside schemes is the first parameter.
        f.params[0].name.clone()
    }

    fn role_of_method(name: &str) -> Option<&'static str> {
        match name {
            "encrypt" | "enc" => Some("encrypt"),
            "decrypt" | "dec" => Some("decrypt"),
            "encode" => Some("encode"),
            "decode" => Some("decode"),
            _ => None,
        }
    }

    fn walk_expr(
        expr: &Spanned<Expr>,
        ctx: &proofoven_ir::invert::DeriveContext,
        schemes: &[proofoven_ir::schemes::SchemeInfo],
        sibling_fns: &BTreeMap<String, FnDecl>,
        current_scheme: Option<(&str, Option<&str>)>,
        out: &mut Vec<(String, String, String)>,
        seen: &mut BTreeSet<(String, String)>,
    ) {
        match &expr.node {
            Expr::Unary { op: UnaryOp::Inv, expr: inner } => {
                if let Expr::Ident(name) = &inner.node {
                    let (decl_opt, role) = if let Some(d) = sibling_fns.get(name) {
                        (Some(d.clone()), role_of_method(name))
                    } else {
                        (ctx.functions.get(name).cloned(), None)
                    };
                    if let Some(decl) = decl_opt {
                        let info = current_scheme.and_then(|(n, _)| find_scheme_info(schemes, n));
                        let role = role.or(if sibling_fns.contains_key(name) { None } else { None });
                        let wrt = wrt_for_role(info, role, &decl);
                        if !wrt.is_empty() && seen.insert((decl.name.clone(), wrt.clone())) {
                            if let Ok(d) = derive_inverse(&decl, &wrt, ctx) {
                                let src = format_fn_decl(&d);
                                out.push((decl.name.clone(), wrt, src));
                            }
                        }
                    }
                }
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Ident(cname) = &callee.node {
                    if cname == "inv" && !args.is_empty() {
                        if let Expr::Ident(fname) = &args[0].value.node {
                            let decl_opt = sibling_fns
                                .get(fname)
                                .cloned()
                                .or_else(|| ctx.functions.get(fname).cloned());
                            if let Some(decl) = decl_opt {
                                let mut wrt = String::new();
                                for (i, a) in args.iter().enumerate() {
                                    if a.name.as_deref() == Some("wrt") {
                                        if let Expr::Str(s) = &a.value.node {
                                            wrt = s.clone();
                                        }
                                    } else if i == 1 {
                                        if let Expr::Str(s) = &a.value.node {
                                            wrt = s.clone();
                                        }
                                    }
                                }
                                if wrt.is_empty() {
                                    let info = current_scheme
                                        .and_then(|(n, _)| find_scheme_info(schemes, n));
                                    wrt = wrt_for_role(info, role_of_method(fname), &decl);
                                }
                                if !wrt.is_empty() && seen.insert((decl.name.clone(), wrt.clone())) {
                                    if let Ok(d) = derive_inverse(&decl, &wrt, ctx) {
                                        let src = format_fn_decl(&d);
                                        out.push((decl.name.clone(), wrt, src));
                                    }
                                }
                            }
                        }
                    }
                }
                walk_expr(callee, ctx, schemes, sibling_fns, current_scheme, out, seen);
                for a in args {
                    walk_expr(&a.value, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::Binary { lhs, rhs, .. } => {
                walk_expr(lhs, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(rhs, ctx, schemes, sibling_fns, current_scheme, out, seen);
            }
            Expr::Unary { expr: e, .. } => {
                walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen)
            }
            Expr::Field { base, .. } => {
                walk_expr(base, ctx, schemes, sibling_fns, current_scheme, out, seen)
            }
            Expr::Index { base, index } => {
                walk_expr(base, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(index, ctx, schemes, sibling_fns, current_scheme, out, seen);
            }
            Expr::Slice { base, start, end } => {
                walk_expr(base, ctx, schemes, sibling_fns, current_scheme, out, seen);
                if let Some(s) = start {
                    walk_expr(s, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                if let Some(e) = end {
                    walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    walk_expr(x, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::ListComp { elem, iter, filter, .. } => {
                walk_expr(elem, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(iter, ctx, schemes, sibling_fns, current_scheme, out, seen);
                if let Some(f) = filter {
                    walk_expr(f, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                walk_expr(cond, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(then_expr, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(else_expr, ctx, schemes, sibling_fns, current_scheme, out, seen);
            }
            _ => {}
        }
    }

    fn walk_stmts(
        stmts: &[Spanned<Stmt>],
        ctx: &proofoven_ir::invert::DeriveContext,
        schemes: &[proofoven_ir::schemes::SchemeInfo],
        sibling_fns: &BTreeMap<String, FnDecl>,
        current_scheme: Option<(&str, Option<&str>)>,
        out: &mut Vec<(String, String, String)>,
        seen: &mut BTreeSet<(String, String)>,
    ) {
        for st in stmts {
            match &st.node {
                Stmt::Assign { value, .. } => {
                    walk_expr(value, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                Stmt::Return(Some(e)) => {
                    walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                Stmt::Expr(e) => {
                    walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                Stmt::For { iter, body, .. } => {
                    walk_expr(iter, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    walk_stmts(body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                Stmt::If { cond, then_branch, else_branch } => {
                    walk_expr(cond, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    walk_stmts(then_branch, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    if let Some(eb) = else_branch {
                        walk_stmts(eb, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                    walk_expr(cond, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                _ => {}
            }
        }
    }

    fn walk_decls(
        items: &[Spanned<TopDecl>],
        prefix: &mut Vec<String>,
        ctx: &proofoven_ir::invert::DeriveContext,
        schemes: &[proofoven_ir::schemes::SchemeInfo],
        out: &mut Vec<(String, String, String)>,
        seen: &mut BTreeSet<(String, String)>,
    ) {
        for item in items {
            match &item.node {
                TopDecl::Scheme { name, body, .. } => {
                    prefix.push(name.clone());
                    let qname = prefix.join(".");
                    let info = find_scheme_info(schemes, &qname);
                    let mut sibling_fns: BTreeMap<String, FnDecl> = BTreeMap::new();
                    for m in body {
                        if let TopDecl::Fn { attrs, name: mn, params, ret, body: mb, .. } = &m.node {
                            sibling_fns.insert(
                                mn.clone(),
                                FnDecl::from_top_decl(mn, attrs, params, ret.as_ref(), mb),
                            );
                        }
                    }
                    for m in body {
                        match &m.node {
                            TopDecl::SchemeAlias { name: alias, value, .. } => {
                                if let Expr::Unary { op: UnaryOp::Inv, expr: inner } = &value.node {
                                    if let Expr::Ident(tname) = &inner.node {
                                        if let Some(decl) = sibling_fns.get(tname).cloned() {
                                            let scheme_role = role_of_method(alias);
                                            let target_role = match scheme_role {
                                                Some("decrypt") => Some("encrypt"),
                                                Some("decode") => Some("encode"),
                                                Some("encrypt") => Some("decrypt"),
                                                Some("encode") => Some("decode"),
                                                _ => role_of_method(tname),
                                            };
                                            let wrt = wrt_for_role(info, target_role, &decl);
                                            if !wrt.is_empty()
                                                && seen.insert((format!("{qname}.{tname}"), wrt.clone()))
                                            {
                                                if let Ok(mut d) = derive_inverse(&decl, &wrt, ctx) {
                                                    d.name = alias.clone();
                                                    let src = format_fn_decl(&d);
                                                    out.push((format!("{qname}.{alias}"), wrt, src));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            TopDecl::Fn { attrs, name: mn, params, ret, body: mb, .. } => {
                                let decl = FnDecl::from_top_decl(mn, attrs, params, ret.as_ref(), mb);
                                let info_scheme = (qname.as_str(), Some(mn.as_str()));
                                let stmts = &decl.body;
                                walk_stmts(
                                    stmts,
                                    ctx,
                                    schemes,
                                    &sibling_fns,
                                    Some(info_scheme),
                                    out,
                                    seen,
                                );
                            }
                            _ => {}
                        }
                    }
                    prefix.pop();
                }
                TopDecl::Module { name, body, .. } | TopDecl::Algebra { name, body, .. } => {
                    prefix.push(name.clone());
                    walk_decls(body, prefix, ctx, schemes, out, seen);
                    prefix.pop();
                }
                TopDecl::Fn { attrs, name, params, ret, body, .. } => {
                    let decl = FnDecl::from_top_decl(name, attrs, params, ret.as_ref(), body);
                    let stmts = &decl.body;
                    walk_stmts(stmts, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Test { body, .. }
                | TopDecl::Property { body, .. }
                | TopDecl::Bench { body, .. } => {
                    walk_stmts(body, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Stmt(st) => {
                    let single = vec![proofoven_syntax::Spanned::new(st.clone(), item.span)];
                    walk_stmts(&single, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                _ => {}
            }
        }
    }

    let mut prefix = Vec::new();
    walk_decls(&ast.items, &mut prefix, &ctx, &schemes, &mut out, &mut seen);
    out
}

pub fn cmd_compile(
    file: &Path,
    emit: Option<&str>,
    out_dir: Option<&Path>,
    show_derived: bool,
    cfg: &RenderConfig,
) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    let ir = &loaded.ir;
    let derived_items: Vec<(String, String, String)> = if show_derived {
        collect_derived_source(&loaded.ast)
    } else {
        Vec::new()
    };
    let diagnostics = dedup_diagnostics(
        loaded
            .diagnostics
            .into_iter()
            .chain(DetectorRegistry::validate_oven_plugins(&loaded.ast))
            .collect(),
    );
    let error_count = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let warn_count = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    let has_burnt = diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Burnt);
    let has_burnt_weak = diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::BurntWeak);

    let mut emitted_paths = Vec::new();
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    if let Some(emit_kind) = emit {
        let target_dir = out_dir
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("target/oven"));
        if let Err(e) = fs::create_dir_all(&target_dir) {
            emit_io_error(
                &target_dir.display().to_string(),
                &format!("failed to create output dir: {e}"),
                cfg,
            );
            return 1;
        }
        let ek = emit_kind.to_ascii_lowercase();
        if ek == "ir" || ek == "all" {
            let ir_path = target_dir.join(format!("{stem}.ovenir.json"));
            match serde_json::to_string_pretty(ir) {
                Ok(json) => {
                    if let Err(e) = fs::write(&ir_path, json) {
                        emit_io_error(&ir_path.display().to_string(), &e.to_string(), cfg);
                        return 1;
                    }
                    emitted_paths.push(ir_path.display().to_string());
                }
                Err(e) => {
                    emit_io_error(&ir_path.display().to_string(), &e.to_string(), cfg);
                    return 1;
                }
            }
        }
        if ek == "lean" || ek == "all" {
            let lean_path = target_dir.join(format!("{stem}.lean"));
            if let Err(e) = fs::write(&lean_path, render_lean_module(ir)) {
                emit_io_error(&lean_path.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
            emitted_paths.push(lean_path.display().to_string());
        }
        if ek != "ir" && ek != "lean" && ek != "all" {
            emit_io_error(
                emit_kind,
                "invalid --emit value (expected ir|lean|all)",
                cfg,
            );
            return 1;
        }
    }

    let (verdict, exit_code) = if error_count == 0 {
        (None, 0)
    } else if has_burnt {
        (Some(OvenVerdict::Burnt), 5)
    } else if has_burnt_weak {
        (Some(OvenVerdict::BurntWeak), 4)
    } else {
        (Some(OvenVerdict::Raw), 1)
    };
    let ok = exit_code == 0;
    let status_label = if ok { "Ok" } else { "Error" };

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("compile", &loaded.path, &loaded.source, &diagnostics));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": ok,
            "status": status_label,
            "verdict": verdict,
            "exit_code": exit_code,
            "file": loaded.path,
            "level": level_name(ir.level),
            "elapsed_ms": loaded.elapsed_ms,
            "blake3_digest": ir.blake3_digest,
            "proof_pure_digest": ir.proof_pure_digest,
            "counts": {
                "bitword": ir.bitword_items.len(),
                "alglatq": ir.alglatq_items.len(),
                "proto": ir.proto_items.len(),
                "zktx": ir.zktx_items.len(),
                "theorem": ir.theorem_items.len(),
                "stripped_non_semantic": ir.stripped_non_semantic_count,
            },
            "effects": ir.effects.iter().map(effect_label).collect::<Vec<_>>(),
            "bigo_estimates": ir.bigo_estimates,
            "diagnostics": diagnostics,
            "emitted": emitted_paths,
            "derived": derived_items.iter().map(|(target, wrt, source)| serde_json::json!({
                "target": target,
                "wrt": wrt,
                "source": source,
            })).collect::<Vec<_>>(),
        }));
        return exit_code;
    }

    let status = if ok {
        format!(
            "{} (0 errors, {} warnings)",
            cfg.emerald("✓ COMPILED"),
            warn_count
        )
    } else {
        format!(
            "{} ({} error(s), {} warnings · {})",
            cfg.bright_red("✗ FAILED"),
            error_count,
            warn_count,
            verdict.map(|v| v.label()).unwrap_or("Error")
        )
    };

    let header = vec![
        format!("Source      {}", cfg.bold(&loaded.path)),
        format!(
            "BLAKE3      {}  (short: {})",
            cfg.cyan(&ir.blake3_digest),
            short_digest(&ir.blake3_digest)
        ),
        format!(
            "Proof-Pure  {}  (short: {})",
            cfg.dim(&ir.proof_pure_digest),
            short_digest(&ir.proof_pure_digest)
        ),
        format!("Status      {status}"),
    ];

    let effects_str = if ir.effects.is_empty() {
        "Pure".to_string()
    } else {
        ir.effects
            .iter()
            .map(effect_label)
            .collect::<Vec<_>>()
            .join(", ")
    };
    let bigo_str = if ir.bigo_estimates.is_empty() {
        "none inferred".to_string()
    } else {
        ir.bigo_estimates
            .iter()
            .take(4)
            .map(|b| format!("{}: {}", b.target, b.time))
            .collect::<Vec<_>>()
            .join(" · ")
    };

    let summary = vec![
        cfg.bold("Stratified TypedIR Summary"),
        format!(
            "  • BitWordIR : {:>2} item(s)",
            ir.bitword_items.len()
        ),
        format!(
            "  • AlgLatQIR : {:>2} item(s)",
            ir.alglatq_items.len()
        ),
        format!(
            "  • ProtoIR   : {:>2} protocol(s)",
            ir.proto_items.len()
        ),
        format!(
            "  • ZkTx      : {:>2} transaction(s)",
            ir.zktx_items.len()
        ),
        format!(
            "  • Theorems  : {:>2} theorem(s) / lemma(s)",
            ir.theorem_items.len()
        ),
        format!("  • Effects   : {effects_str}"),
        format!("  • Big-O     : {bigo_str}"),
        format!(
            "  • Stripped  : {} non-semantic item(s)",
            ir.stripped_non_semantic_count
        ),
    ];

    let mut sections = vec![header, summary];

    if !diagnostics.is_empty() && (!cfg.quiet || !ok) {
        let mut dsec = vec![cfg.bold("Diagnostics")];
        dsec.extend(render_diagnostics(
            &loaded.path,
            &loaded.source,
            &diagnostics,
            cfg,
        ));
        sections.push(dsec);
    }

    if show_derived {
        let mut dsec = vec![cfg.bold("Derived Inverses (Tier C)")];
        if derived_items.is_empty() {
            dsec.push(format!("  {}", cfg.dim("(no Tier C inverse usages found)")));
        } else {
            for (target, wrt, source) in &derived_items {
                dsec.push(format!(
                    "  • {} (wrt = {})",
                    cfg.cyan(target),
                    wrt
                ));
                for line in source.lines() {
                    dsec.push(format!("    {line}"));
                }
            }
        }
        sections.push(dsec);
    }

    if !emitted_paths.is_empty() {
        let mut esec = vec![cfg.bold("Emitted Artifacts")];
        for p in &emitted_paths {
            esec.push(format!("  → {p}"));
        }
        sections.push(esec);
    }

    let badge = format!("[{} · {:.1}ms]", level_name(ir.level), loaded.elapsed_ms);
    let accent = if ok {
        (52, 211, 153)
    } else {
        (255, 85, 85)
    };
    print!(
        "{}",
        render_card("ProofOven Compile", &badge, &sections, cfg, Some(accent))
    );
    exit_code
}

pub fn cmd_check(file: &Path, cfg: &RenderConfig) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    let diags = dedup_diagnostics(
        loaded
            .diagnostics
            .into_iter()
            .chain(check_adequacy(&loaded.ir))
            .chain(DetectorRegistry::validate_oven_plugins(&loaded.ast))
            .chain(crate::bake::validate_claim_notion_resolution(
                &loaded.ast,
                &loaded.ir,
            ))
            .collect(),
    );
    let problem = problem_verdict(worst_diagnostic_verdict(&diags));
    let exit_code = match problem {
        Some(OvenVerdict::Raw) => 1,
        Some(OvenVerdict::Underbaked) => 3,
        Some(OvenVerdict::BurntWeak) => 4,
        Some(OvenVerdict::Burnt) => 5,
        _ => 0,
    };
    let errors = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let warnings = diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    let status = if exit_code != 0 {
        CheckStatus::Failed
    } else if warnings > 0 {
        CheckStatus::Warnings
    } else {
        CheckStatus::Ok
    };

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("check", &loaded.path, &loaded.source, &diags));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "exit_code": exit_code,
            "status": status,
            // Deprecated: problem verdict only (`null` when clean); use `status`.
            "verdict": problem,
            "file": loaded.path,
            "blake3_digest": loaded.ir.blake3_digest,
            "elapsed_ms": loaded.elapsed_ms,
            "diagnostics": diags,
        }));
        return exit_code;
    }

    let mut sections = vec![vec![
        format!(
            "File    {}  ({:.1}ms)",
            cfg.bold(&loaded.path),
            loaded.elapsed_ms
        ),
        format!(
            "Digest  {}  ·  {} error(s), {} warning(s)",
            cfg.cyan(short_digest(&loaded.ir.blake3_digest)),
            errors,
            warnings
        ),
    ]];
    if !diags.is_empty() {
        sections.push(render_diagnostics(&loaded.path, &loaded.source, &diags, cfg));
    }
    let (badge, border) = check_status_badge(status, problem, errors, warnings, cfg);
    print!(
        "{}",
        render_card("ProofOven Check", &badge, &sections, cfg, Some(border))
    );
    exit_code
}

pub fn cmd_check_watch(file: &Path, watch_cycles: Option<usize>, cfg: &RenderConfig) -> i32 {
    let mut cycle = 1usize;
    let mut last_mtime = fs::metadata(file).and_then(|m| m.modified()).ok();
    let mut last_code = cmd_check(file, cfg);
    if !cfg.is_json() && !cfg.quiet {
        eprintln!(
            "{} [watch cycle {cycle}] watching `{}` (poll 200ms)",
            cfg.cyan("watch:"),
            file.display()
        );
    }

    loop {
        if let Some(limit) = watch_cycles
            && cycle >= limit
        {
            return last_code;
        }
        std::thread::sleep(std::time::Duration::from_millis(200));
        cycle += 1;
        let cur_mtime = fs::metadata(file).and_then(|m| m.modified()).ok();
        if cur_mtime != last_mtime {
            last_mtime = cur_mtime;
            last_code = cmd_check(file, cfg);
            if !cfg.is_json() && !cfg.quiet {
                eprintln!(
                    "{} [watch cycle {cycle}] change detected in `{}` (exit {last_code})",
                    cfg.cyan("watch:"),
                    file.display()
                );
            }
        }
    }
}

pub fn cmd_fmt(files: &[PathBuf], check: bool, write: bool, cfg: &RenderConfig) -> i32 {
    if files.is_empty() {
        emit_io_error("fmt", "no `.oven` files specified", cfg);
        return 1;
    }
    let mut worst = 0;
    for file in files {
        let code = cmd_fmt_one(file, check, write, cfg);
        if code != 0 {
            worst = code;
        }
    }
    worst
}

fn cmd_fmt_one(file: &Path, check: bool, write: bool, cfg: &RenderConfig) -> i32 {
    let (display, source, _ast) = match parse_file_only(file, cfg) {
        Ok(x) => x,
        Err(code) => return code,
    };
    let formatted = match proofoven_syntax::format_source(&source) {
        Ok(f) => f,
        Err(errs) => {
            crate::common::emit_parse_errors(&display, &source, &errs, cfg);
            return 1;
        }
    };
    let changed = formatted != source;

    if check {
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": !changed,
                "file": display,
                "changed": changed,
            }));
        } else if changed {
            eprintln!(
                "{} `{display}` needs formatting (run `oven fmt --write {display}`)",
                cfg.amber("fmt:")
            );
        } else if !cfg.quiet {
            println!("{} `{display}` is formatted", cfg.emerald("✓"));
        }
        return if changed { 1 } else { 0 };
    }

    if write {
        if let Err(e) = fs::write(file, &formatted) {
            emit_io_error(&display, &format!("failed to write formatted file: {e}"), cfg);
            return 1;
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": true,
                "file": display,
                "changed": changed,
                "wrote": true,
            }));
        } else if !cfg.quiet {
            println!(
                "{} formatted `{display}` ({})",
                cfg.emerald("✓"),
                if changed { "updated" } else { "unchanged" }
            );
        }
        return 0;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "file": display,
            "changed": changed,
            "formatted": formatted,
        }));
    } else {
        print!("{formatted}");
    }
    0
}
pub fn cmd_lint(file: &Path, deny_warnings: bool, cfg: &RenderConfig) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let diags = dedup_diagnostics(
        loaded
            .diagnostics
            .into_iter()
            .chain(check_adequacy(&loaded.ir))
            .chain(DetectorRegistry::validate_oven_plugins(&loaded.ast))
            .collect(),
    );
    let errors = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let warnings = diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    let failed = errors > 0 || (deny_warnings && warnings > 0);
    let worst = worst_diagnostic_verdict(&diags);
    // Exit codes are unchanged: a failure with no error diagnostic (only denied
    // warnings) still exits as UNDERBAKED (3).
    let exit_code = if failed {
        match worst.unwrap_or(OvenVerdict::Underbaked) {
            OvenVerdict::Raw => 1,
            OvenVerdict::Underbaked => 3,
            OvenVerdict::BurntWeak => 4,
            OvenVerdict::Burnt => 5,
            _ => 1,
        }
    } else {
        0
    };
    let problem = problem_verdict(worst);
    let status = if failed {
        CheckStatus::Failed
    } else if warnings > 0 {
        CheckStatus::Warnings
    } else {
        CheckStatus::Ok
    };

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("lint", &loaded.path, &loaded.source, &diags));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": !failed,
            "status": status,
            // Deprecated: problem verdict only (`null` when clean); use `status`.
            "verdict": problem,
            "file": loaded.path,
            "errors": errors,
            "warnings": warnings,
            "diagnostics": diags,
        }));
        return exit_code;
    }

    let mut sections = vec![vec![format!(
        "File  {}  ·  {} error(s), {} warning(s)",
        cfg.bold(&loaded.path),
        errors,
        warnings
    )]];
    if !diags.is_empty() {
        sections.push(render_diagnostics(&loaded.path, &loaded.source, &diags, cfg));
    } else {
        sections.push(vec![cfg.emerald("✓ No lint or adequacy issues found.")]);
    }
    let (badge, border) = check_status_badge(status, problem, errors, warnings, cfg);
    print!(
        "{}",
        render_card("ProofOven Lint", &badge, &sections, cfg, Some(border))
    );
    exit_code
}
