use super::rewrite_defs::prefix_module_defs;
use super::session::EvalSession;
use super::types::ImportedDefs;
use std::fs;
use crate::namespace::NamespaceBuilder;
use crate::stdlib::self;
use crate::value::Value;
use proofoven_ir::names::ImportMangle;
use proofoven_syntax::ImportItem;
use std::collections::BTreeMap;
use std::path::PathBuf;

impl EvalSession {
    fn resolve_import_path(&self, item: &ImportItem) -> Result<PathBuf, String> {
        let mut search_dirs: Vec<PathBuf> = Vec::new();
        if let Some(base) = &self.opts.base_dir {
            search_dirs.push(PathBuf::from(base));
        }
        for d in &self.opts.search_dirs {
            search_dirs.push(PathBuf::from(d));
        }
        if search_dirs.is_empty() {
            if let Ok(cwd) = std::env::current_dir() {
                search_dirs.push(cwd);
            } else {
                search_dirs.push(PathBuf::from("."));
            }
        }
        let mut tried = Vec::new();
        for dir in &search_dirs {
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
        Err(format!(
            "cannot resolve import '{}': tried [{}]",
            item.path.join("."),
            tried.join(", ")
        ))
    }

    fn merge_imported_defs(&mut self, defs: &ImportedDefs) {
        for (k, v) in &defs.fns {
            self.fns.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.sboxes {
            self.sboxes.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.inverse_pairs {
            self.inverse_pairs.insert(k.clone(), v.clone());
        }
        for (k, v) in &defs.scheme_inverse_redirects {
            self.scheme_inverse_redirects.insert(k.clone(), v.clone());
        }
        for (k, v) in &defs.scheme_inverse_blocked {
            self.scheme_inverse_blocked.insert(k.clone(), v.clone());
        }
        for (k, v) in &defs.protocols {
            self.protocols.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.zk_txs {
            self.zk_txs.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.enums {
            self.enums.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for v in &defs.enum_nullary_variants {
            self.enum_nullary_variants.insert(v.clone());
        }
        for (k, v) in &defs.structs {
            self.structs.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.struct_field_types {
            self.struct_field_types
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.type_aliases {
            self.type_aliases
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.stubs {
            self.stubs.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.stub_output_bytes {
            self.stub_output_bytes.entry(k.clone()).or_insert(*v);
        }
        for k in &defs.stub_returns_byte {
            self.stub_returns_byte.insert(k.clone());
        }
    }

    pub(super) fn eval_import_item(&mut self, item: &ImportItem) -> Result<(), String> {
        if item.path.is_empty() {
            return Ok(());
        }
        if item.path.first().map(|s| s.as_str()) == Some("std") {
            // Walk `std` namespace tree to bind imported stdlib symbols (e.g. `std.classical.Caesar`, `std.legacy.{DES, MD5}`)
            let mut cur: Option<&Value> = stdlib::lookup_stdlib("std");
            for seg in &item.path[1..] {
                cur = match cur {
                    Some(Value::Map(m)) => m.get(seg),
                    _ => None,
                };
            }
            if !item.group.is_empty() {
                if let Some(Value::Map(m)) = cur {
                    for sym in &item.group {
                        if let Some(val) = m.get(sym) {
                            self.define_local(sym.clone(), val.clone());
                        }
                    }
                }
            } else if let Some(alias) = &item.alias {
                if let Some(val) = cur.or_else(|| {
                    item.path
                        .last()
                        .and_then(|last| stdlib::lookup_stdlib(last))
                }) {
                    self.define_local(alias.clone(), val.clone());
                }
            } else if item.path.len() >= 2 {
                if let (Some(last), Some(val)) = (item.path.last(), cur) {
                    self.define_local(last.clone(), val.clone());
                }
            }
            return Ok(());
        }

        let resolved = self.resolve_import_path(item)?;
        let canon = fs::canonicalize(&resolved).unwrap_or_else(|_| resolved.clone());

        if self.active_imports.contains(&canon) {
            let mut chain: Vec<String> = self
                .import_stack
                .iter()
                .map(|p| p.display().to_string())
                .collect();
            chain.push(canon.display().to_string());
            return Err(format!("circular import detected: {}", chain.join(" -> ")));
        }

        let exports = if let Some(cached) = self.loaded_imports.get(&canon).cloned() {
            if let Some(cached_defs) = self.import_defs.get(&canon).cloned() {
                self.merge_imported_defs(&cached_defs);
            }
            cached
        } else {
            let source = fs::read_to_string(&canon)
                .map_err(|e| format!("failed to read import '{}': {e}", canon.display()))?;
            let ast = proofoven_syntax::parse(&source).map_err(|errs| {
                format!(
                    "parse error in imported file '{}': {errs:?}",
                    canon.display()
                )
            })?;

            let mut child_opts = self.opts.clone();
            child_opts.base_dir = canon
                .parent()
                .map(|p| p.to_string_lossy().into_owned());
            child_opts.scenario_filter = None;
            child_opts.input_overrides.clear();
            child_opts.gen_override = None;
            child_opts.random_inputs = false;

            let mut child = EvalSession::new(child_opts);
            child.active_imports = self.active_imports.clone();
            child.active_imports.insert(canon.clone());
            child.import_stack = self.import_stack.clone();
            child.import_stack.push(canon.clone());
            child.loaded_imports = self.loaded_imports.clone();
            child.import_defs = self.import_defs.clone();

            child.load_file(&ast)?;

            let mut raw_exports: BTreeMap<String, Value> = BTreeMap::new();
            for (k, v) in &child.scopes[0] {
                if k.starts_with("__") {
                    continue;
                }
                if stdlib::lookup_stdlib(k) == Some(v) {
                    continue;
                }
                raw_exports.insert(k.clone(), v.clone());
            }

            let import_mangle = ImportMangle::from_canonical_path(&canon.to_string_lossy());
            let defs = prefix_module_defs(&child, &import_mangle, &mut raw_exports);

            self.op_count += child.op_count;
            self.prints.extend(child.prints);
            self.logs.extend(child.logs);
            self.warnings.extend(child.warnings);
            for (p, ex) in child.loaded_imports {
                self.loaded_imports.entry(p).or_insert(ex);
            }
            for (p, df) in child.import_defs {
                self.import_defs.entry(p).or_insert(df);
            }
            self.loaded_imports.insert(canon.clone(), raw_exports.clone());
            self.import_defs.insert(canon.clone(), defs.clone());
            self.merge_imported_defs(&defs);
            raw_exports
        };

        let mod_name = item.path.join(".");
        if !item.group.is_empty() {
            for sym in &item.group {
                let val = exports.get(sym).cloned().ok_or_else(|| {
                    format!("import error: symbol '{sym}' not found in module '{mod_name}'")
                })?;
                self.define_local(sym.clone(), val);
            }
        } else {
            let ns_name = item
                .alias
                .clone()
                .or_else(|| item.path.last().cloned())
                .unwrap_or_default();
            let mut builder = NamespaceBuilder::module(&ns_name);
            builder.insert_exports(exports);
            let mmap = builder.build();
            self.modules.insert(ns_name.clone(), mmap.clone());
            self.define_local(ns_name, Value::Map(mmap));
        }

        Ok(())
    }
}
