use crate::kitchen::{discover_kitchen, resolve_dir_against_manifest, ResolvedConfig};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{
    ImportItem, Level, Pattern, SourceFile, Span, Spanned, Stmt, TopDecl,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Validate non-`std` file imports statically at `L1..=L3` without putting any
/// filesystem I/O inside `proofoven-ir` (`R2-CMP-08`).
///
/// Search roots match `proofoven-eval/src/eval/imports.rs`:
/// - `file`'s parent directory
/// - `ProofOven.kitchen` `src_dirs` (resolved against `manifest_dir`)
///
/// Checks:
/// 1. Target `.oven` (or `<mod>/mod.oven`) exists on disk (`E_IMPORT_NOT_FOUND`).
/// 2. Imported file parses cleanly (`E_IMPORT_PARSE`).
/// 3. Circular import graphs via 3-color DFS (`E_IMPORT_CYCLE`).
/// 4. Grouped import symbols (`import foo.{A, B}`) exist among the target file's
///    top-level exported declarations (`E_IMPORT_NOT_FOUND`).
///
/// Skips:
/// - `std` / `std.*` imports (validated by `proofoven-ir`)
/// - Imports whose leading segment matches a local inline `module <Name>:`
/// - All checks at `Level::L0` (sketch mode)
pub fn validate_file_imports(
    file: &Path,
    ast: &SourceFile,
    level: Level,
    resolved: Option<&ResolvedConfig>,
    manifest_dir: Option<&Path>,
) -> Vec<DiagnosticEnvelope> {
    if level == Level::L0 {
        return Vec::new();
    }

    let (discovered_resolved, discovered_dir) = if resolved.is_none() {
        discover_kitchen_for_file(file)
    } else {
        (None, None)
    };
    let eff_resolved = resolved.or(discovered_resolved.as_ref());
    let eff_manifest_dir = manifest_dir.or(discovered_dir.as_deref());

    let mut extra_dirs = Vec::new();
    if let Some(cfg) = eff_resolved {
        for d in &cfg.src_dirs {
            let p = resolve_dir_against_manifest(d, eff_manifest_dir);
            if !extra_dirs.contains(&p) {
                extra_dirs.push(p);
            }
        }
    }

    let root_canon = canonicalize_best_effort(file);
    let mut color: BTreeMap<PathBuf, u8> = BTreeMap::new();
    let mut stack: Vec<PathBuf> = vec![root_canon.clone()];
    let mut exports_cache: BTreeMap<PathBuf, Option<BTreeSet<String>>> = BTreeMap::new();
    let mut diags: Vec<DiagnosticEnvelope> = Vec::new();
    let mut reported_cycles: BTreeSet<String> = BTreeSet::new();

    color.insert(root_canon, 1);
    let local_modules = collect_local_modules(&ast.items);
    validate_imports_in_items(
        file,
        &ast.items,
        &local_modules,
        &extra_dirs,
        &mut color,
        &mut stack,
        &mut exports_cache,
        &mut reported_cycles,
        &mut diags,
        true,
    );
    diags
}

fn discover_kitchen_for_file(file: &Path) -> (Option<ResolvedConfig>, Option<PathBuf>) {
    let abs = if file.is_absolute() {
        file.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(file)
    } else {
        file.to_path_buf()
    };
    let start = if abs.is_dir() {
        Some(abs)
    } else {
        abs.parent().map(Path::to_path_buf)
    };
    if let Some(mut cur) = start {
        loop {
            let candidate = cur.join("ProofOven.kitchen");
            if candidate.is_file() {
                if let Ok(Some(loaded)) = discover_kitchen(Some(&candidate), None) {
                    return (Some(loaded.resolved), Some(loaded.dir));
                }
                break;
            }
            if !cur.pop() {
                break;
            }
        }
    }
    if let Ok(Some(loaded)) = discover_kitchen(None, None) {
        return (Some(loaded.resolved), Some(loaded.dir));
    }
    (None, None)
}

fn canonicalize_best_effort(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| {
        if path.is_absolute() {
            path.to_path_buf()
        } else if let Ok(cwd) = std::env::current_dir() {
            cwd.join(path)
        } else {
            path.to_path_buf()
        }
    })
}

fn collect_local_modules(items: &[Spanned<TopDecl>]) -> BTreeSet<String> {
    let mut mods = BTreeSet::new();
    for item in items {
        if let TopDecl::Module { name, .. } = &item.node {
            mods.insert(name.clone());
        }
    }
    mods
}

fn search_roots_for_file(file: &Path, extra_dirs: &[PathBuf]) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if let Some(parent) = file.parent() {
        if parent.as_os_str().is_empty() {
            roots.push(PathBuf::from("."));
        } else {
            roots.push(parent.to_path_buf());
        }
    }
    for d in extra_dirs {
        if !roots.contains(d) {
            roots.push(d.clone());
        }
    }
    if roots.is_empty() {
        if let Ok(cwd) = std::env::current_dir() {
            roots.push(cwd);
        } else {
            roots.push(PathBuf::from("."));
        }
    }
    roots
}

fn resolve_import_target(
    item: &ImportItem,
    search_dirs: &[PathBuf],
) -> Result<PathBuf, Vec<String>> {
    let mut tried = Vec::new();
    for dir in search_dirs {
        let mut p1 = dir.clone();
        for seg in &item.path[..item.path.len().saturating_sub(1)] {
            p1.push(seg);
        }
        if let Some(last) = item.path.last() {
            p1.push(format!("{last}.oven"));
        }
        if p1.is_file() {
            return Ok(p1);
        }
        tried.push(p1.display().to_string());

        let mut p2 = dir.clone();
        for seg in &item.path {
            p2.push(seg);
        }
        p2.push("mod.oven");
        if p2.is_file() {
            return Ok(p2);
        }
        tried.push(p2.display().to_string());
    }
    Err(tried)
}

fn collect_exported_names(ast: &SourceFile) -> Option<BTreeSet<String>> {
    let mut exports = BTreeSet::new();
    for item in &ast.items {
        match &item.node {
            TopDecl::Import(imps) => {
                for imp in imps {
                    if let Some(alias) = &imp.alias {
                        exports.insert(alias.clone());
                    } else if !imp.group.is_empty() {
                        for sym in &imp.group {
                            exports.insert(sym.clone());
                        }
                    } else if let Some(last) = imp.path.last() {
                        exports.insert(last.clone());
                    }
                }
            }
            TopDecl::Module { name, .. }
            | TopDecl::SecParam { name, .. }
            | TopDecl::Const { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::Scheme { name, .. }
            | TopDecl::SchemeAlias { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Oracle { name, .. }
            | TopDecl::Assumption { name, .. }
            | TopDecl::Reduction { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::ZkTx { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Simulator { name, .. }
            | TopDecl::Scenario { name, .. }
            | TopDecl::Detector { name, .. }
            | TopDecl::AttackModel { name, .. }
            | TopDecl::Fn { name, .. }
            | TopDecl::Sketch { name, .. }
            | TopDecl::Lemma { name, .. }
            | TopDecl::Theorem { name, .. } => {
                exports.insert(name.clone());
            }
            TopDecl::Algebra { name, body, .. } => {
                exports.insert(name.clone());
                let sub = SourceFile {
                    items: body.clone(),
                    source: String::new(),
                };
                if let Some(inner) = collect_exported_names(&sub) {
                    exports.extend(inner);
                }
            }
            TopDecl::Enum { name, variants, .. } => {
                exports.insert(name.clone());
                for (vname, _) in variants {
                    exports.insert(vname.clone());
                }
            }
            TopDecl::Stmt(stmt) => collect_stmt_exports(stmt, &mut exports),
            TopDecl::Level(_)
            | TopDecl::Impl { .. }
            | TopDecl::Test { .. }
            | TopDecl::Property { .. }
            | TopDecl::Bench { .. }
            | TopDecl::Refine { .. } => {}
        }
    }
    Some(exports)
}

fn collect_stmt_exports(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { pattern, .. }
        | Stmt::Sample { pattern, .. }
        | Stmt::Recv { pattern, .. } => collect_pattern_exports(pattern, out),
        Stmt::For { var, body, .. } => {
            collect_pattern_exports(var, out);
            for s in body {
                collect_stmt_exports(&s.node, out);
            }
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_stmt_exports(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_exports(&s.node, out);
                }
            }
        }
        Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_stmt_exports(&s.node, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (pat, body) in arms {
                collect_pattern_exports(pat, out);
                for s in body {
                    collect_stmt_exports(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_pattern_exports(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(name) => {
            if name != "_" {
                out.insert(name.clone());
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_exports(p, out);
            }
        }
        Pattern::Wildcard
        | Pattern::Literal(_)
        | Pattern::Index { .. }
        | Pattern::Field { .. }
        | Pattern::Place { .. } => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn validate_imports_in_items(
    current_file: &Path,
    items: &[Spanned<TopDecl>],
    local_modules: &BTreeSet<String>,
    extra_dirs: &[PathBuf],
    color: &mut BTreeMap<PathBuf, u8>,
    stack: &mut Vec<PathBuf>,
    exports_cache: &mut BTreeMap<PathBuf, Option<BTreeSet<String>>>,
    reported_cycles: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
    emit_leaf_diags: bool,
) {
    let search_dirs = search_roots_for_file(current_file, extra_dirs);
    for item in items {
        match &item.node {
            TopDecl::Import(import_items) => {
                for imp in import_items {
                    validate_one_file_import(
                        imp,
                        item.span,
                        local_modules,
                        &search_dirs,
                        extra_dirs,
                        color,
                        stack,
                        exports_cache,
                        reported_cycles,
                        diags,
                        emit_leaf_diags,
                    );
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                let mut inner_mods = local_modules.clone();
                inner_mods.extend(collect_local_modules(body));
                validate_imports_in_items(
                    current_file,
                    body,
                    &inner_mods,
                    extra_dirs,
                    color,
                    stack,
                    exports_cache,
                    reported_cycles,
                    diags,
                    emit_leaf_diags,
                );
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn validate_one_file_import(
    imp: &ImportItem,
    span: Span,
    local_modules: &BTreeSet<String>,
    search_dirs: &[PathBuf],
    extra_dirs: &[PathBuf],
    color: &mut BTreeMap<PathBuf, u8>,
    stack: &mut Vec<PathBuf>,
    exports_cache: &mut BTreeMap<PathBuf, Option<BTreeSet<String>>>,
    reported_cycles: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
    emit_leaf_diags: bool,
) {
    let Some(first) = imp.path.first().map(String::as_str) else {
        return;
    };
    if first == "std" || local_modules.contains(first) {
        return;
    }

    let resolved = match resolve_import_target(imp, search_dirs) {
        Ok(p) => p,
        Err(tried) => {
            if emit_leaf_diags {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_IMPORT_NOT_FOUND",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "cannot resolve module import '{}': tried [{}]",
                            imp.path.join("."),
                            tried.join(", ")
                        ),
                    )
                    .with_repair(
                        "Create the module `.oven` file or add its directory to `[project] src_dirs` in `ProofOven.kitchen`.",
                    ),
                );
            }
            return;
        }
    };

    let canon = canonicalize_best_effort(&resolved);
    match color.get(&canon).copied().unwrap_or(0) {
        1 => {
            let start_idx = stack.iter().position(|p| p == &canon).unwrap_or(0);
            let mut chain: Vec<String> = stack[start_idx..]
                .iter()
                .map(|p| p.display().to_string())
                .collect();
            chain.push(canon.display().to_string());
            let key = chain.join(" -> ");
            if reported_cycles.insert(key.clone()) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_IMPORT_CYCLE",
                        OvenVerdict::Raw,
                        span,
                        format!("circular import detected: {key}"),
                    )
                    .with_repair("Break the import cycle by extracting shared declarations into a separate module."),
                );
            }
            return;
        }
        2 => {
            if emit_leaf_diags && !imp.group.is_empty() {
                check_grouped_exports(imp, span, &canon, exports_cache, diags);
            }
            return;
        }
        _ => {}
    }

    let source = match fs::read_to_string(&canon) {
        Ok(s) => s,
        Err(e) => {
            if emit_leaf_diags {
                diags.push(DiagnosticEnvelope::error(
                    "E_IMPORT_NOT_FOUND",
                    OvenVerdict::Raw,
                    span,
                    format!("failed to read imported module '{}': {e}", canon.display()),
                ));
            }
            exports_cache.insert(canon.clone(), None);
            color.insert(canon, 2);
            return;
        }
    };

    let child_ast = match proofoven_syntax::parse(&source) {
        Ok(a) => a,
        Err(errs) => {
            if emit_leaf_diags {
                let first_msg = errs
                    .first()
                    .map(|e| e.message.as_str())
                    .unwrap_or("syntax error");
                diags.push(DiagnosticEnvelope::error(
                    "E_IMPORT_PARSE",
                    OvenVerdict::Raw,
                    span,
                    format!(
                        "parse error in imported module '{}': {first_msg}",
                        canon.display()
                    ),
                ));
            }
            exports_cache.insert(canon.clone(), None);
            color.insert(canon, 2);
            return;
        }
    };

    let exports = collect_exported_names(&child_ast);
    exports_cache.insert(canon.clone(), exports);
    if emit_leaf_diags && !imp.group.is_empty() {
        check_grouped_exports(imp, span, &canon, exports_cache, diags);
    }

    color.insert(canon.clone(), 1);
    stack.push(canon.clone());
    let child_local_mods = collect_local_modules(&child_ast.items);
    validate_imports_in_items(
        &canon,
        &child_ast.items,
        &child_local_mods,
        extra_dirs,
        color,
        stack,
        exports_cache,
        reported_cycles,
        diags,
        false,
    );
    stack.pop();
    color.insert(canon, 2);
}

fn check_grouped_exports(
    imp: &ImportItem,
    span: Span,
    canon: &Path,
    exports_cache: &BTreeMap<PathBuf, Option<BTreeSet<String>>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(Some(exports)) = exports_cache.get(canon) else {
        return;
    };
    let mod_name = imp.path.join(".");
    for sym in &imp.group {
        if !exports.contains(sym) {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_IMPORT_NOT_FOUND",
                    OvenVerdict::Raw,
                    span,
                    format!(
                        "symbol '{sym}' not found in imported module '{mod_name}' ({})",
                        canon.display()
                    ),
                )
                .with_repair(format!(
                    "Export '{sym}' from '{mod_name}' or remove it from the import list."
                )),
            );
        }
    }
}
