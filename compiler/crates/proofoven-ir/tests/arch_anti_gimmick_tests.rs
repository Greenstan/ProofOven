#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

fn crates_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().expect("inside compiler/crates").to_path_buf()
}

fn rel_display(path: &Path) -> String {
    let root = crates_dir().parent().and_then(Path::parent).map(Path::to_path_buf).unwrap_or_else(crates_dir);
    path.strip_prefix(&root).unwrap_or(path).to_string_lossy().replace('\\', "/")
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() && path.file_name().and_then(|n| n.to_str()) != Some("target") {
            collect_rs_files(&path, out);
        } else if path.is_file() && path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

fn collect_crate_subdirs(subdir: &str) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = fs::read_dir(crates_dir()).expect("read crates dir")
        .filter_map(|e| e.ok().map(|x| x.path())).collect();
    dirs.sort();
    let mut files = Vec::new();
    for crate_path in dirs {
        let target = crate_path.join(subdir);
        if crate_path.is_dir() && target.is_dir() { collect_rs_files(&target, &mut files); }
    }
    files
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_word_at(b: &[u8], pos: usize, kw: &[u8]) -> bool {
    pos + kw.len() <= b.len()
        && &b[pos..pos + kw.len()] == kw
        && (pos == 0 || !is_ident_byte(b[pos - 1]))
        && (pos + kw.len() == b.len() || !is_ident_byte(b[pos + kw.len()]))
}

/// Blank Rust comments (and optionally string/char literals) while preserving newlines 1:1.
fn strip_rust(src: &str, strip_strings: bool) -> String {
    let b = src.as_bytes();
    let len = b.len();
    let mut out = Vec::with_capacity(len);
    let mut i = 0;
    let push = |buf: &mut Vec<u8>, slice: &[u8], blank: bool| {
        for &ch in slice {
            buf.push(if blank && ch != b'\n' { b' ' } else { ch });
        }
    };
    while i < len {
        if b[i] == b'/' && i + 1 < len && b[i + 1] == b'/' {
            let start = i;
            i += 2;
            while i < len && b[i] != b'\n' { i += 1; }
            push(&mut out, &b[start..i], true);
            continue;
        }
        if b[i] == b'/' && i + 1 < len && b[i + 1] == b'*' {
            let (start, mut depth) = (i, 1usize);
            i += 2;
            while i < len && depth > 0 {
                if b[i] == b'/' && i + 1 < len && b[i + 1] == b'*' { depth += 1; i += 2; }
                else if b[i] == b'*' && i + 1 < len && b[i + 1] == b'/' { depth -= 1; i += 2; }
                else { i += 1; }
            }
            push(&mut out, &b[start..i], true);
            continue;
        }
        let prev_ident = i > 0 && is_ident_byte(b[i - 1]);
        let raw_r = if prev_ident { None }
            else if b[i] == b'r' { Some(i) }
            else if (b[i] == b'b' || b[i] == b'c') && i + 1 < len && b[i + 1] == b'r' { Some(i + 1) }
            else { None };
        if let Some(r_pos) = raw_r {
            let mut j = r_pos + 1;
            while j < len && b[j] == b'#' { j += 1; }
            if j < len && b[j] == b'"' {
                let (hashes, start) = (j - (r_pos + 1), i);
                j += 1;
                while j < len {
                    if b[j] == b'"' && j + 1 + hashes <= len && b[j + 1..j + 1 + hashes].iter().all(|&h| h == b'#') {
                        j += 1 + hashes;
                        break;
                    }
                    j += 1;
                }
                push(&mut out, &b[start..j], strip_strings);
                i = j;
                continue;
            }
        }
        if b[i] == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if b[i] == b'\\' && i + 1 < len { i += 2; }
                else if b[i] == b'"' { i += 1; break; }
                else { i += 1; }
            }
            push(&mut out, &b[start..i], strip_strings);
            continue;
        }
        if b[i] == b'\'' {
            let mut char_end = None;
            if i + 1 < len && b[i + 1] == b'\\' {
                let mut j = (i + 3).min(len);
                while j < len && j <= i + 12 && b[j] != b'\n' {
                    if b[j] == b'\'' { char_end = Some(j + 1); break; }
                    j += 1;
                }
            } else if let Some(ch) = src[i + 1..].chars().next() {
                let after = i + 1 + ch.len_utf8();
                if after < len && b[after] == b'\'' { char_end = Some(after + 1); }
            }
            if let Some(end) = char_end {
                push(&mut out, &b[i..end], strip_strings);
                i = end;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8(out).expect("strip_rust preserves valid UTF-8")
}

fn compact_ws(s: &str) -> String {
    s.chars().filter(|c| !c.is_whitespace()).collect()
}

fn strip_cfg_test_items(code_only: &str) -> Vec<(usize, &str)> {
    let lines: Vec<&str> = code_only.lines().collect();
    let (mut prod, mut i) = (Vec::new(), 0usize);
    while i < lines.len() {
        let compact = compact_ws(lines[i]);
        if compact.starts_with("#![cfg(test)]") { return Vec::new(); }
        if compact.starts_with("#[cfg(test)]") {
            let (mut j, mut depth, mut saw_brace) = (i, 0isize, false);
            while j < lines.len() {
                let trimmed = compact_ws(lines[j]);
                if saw_brace || j == i || (!trimmed.is_empty() && !trimmed.starts_with("#[")) {
                    for ch in lines[j].chars() {
                        match ch {
                            '{' => { saw_brace = true; depth += 1; }
                            '}' if saw_brace => depth -= 1,
                            ';' if !saw_brace && depth == 0 => { depth = -1; break; }
                            _ => {}
                        }
                    }
                }
                j += 1;
                if (saw_brace && depth <= 0) || depth < 0 { break; }
            }
            i = j;
            continue;
        }
        prod.push((i + 1, lines[i]));
        i += 1;
    }
    prod
}

fn read_file(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

fn find_needles(path: &Path, needles: &[&str]) -> Vec<String> {
    let cleaned = strip_rust(&read_file(path), false);
    let mut hits = Vec::new();
    for (idx, line) in cleaned.lines().enumerate() {
        for needle in needles {
            if line.contains(needle) {
                hits.push(format!("{}:{} [{}]: {}", rel_display(path), idx + 1, needle, line.trim()));
            }
        }
    }
    hits
}

fn assert_no_hits(label: &str, hits: Vec<String>) {
    assert!(hits.is_empty(), "{label} violated ({} hit(s)):\n{}", hits.len(), hits.join("\n"));
}

#[test]
fn no_allow_unbound_v1_reduction_in_src() {
    let hits = collect_crate_subdirs("src").into_iter()
        .flat_map(|p| find_needles(&p, &["allow_unbound_v1_reduction"])).collect();
    assert_no_hits("Invariant 1 (no allow_unbound_v1_reduction in src/)", hits);
}

fn collect_target_module_files(rel: &str) -> Vec<PathBuf> {
    let path = crates_dir().join(rel);
    if path.is_file() {
        return vec![path];
    }
    let dir = path.with_extension("");
    let mut files = Vec::new();
    if dir.is_dir() {
        collect_rs_files(&dir, &mut files);
        files.sort();
    }
    assert!(
        !files.is_empty(),
        "expected file or split module dir missing: {}",
        rel_display(&path)
    );
    files
}

#[test]
fn no_synthetic_internal_prefixes() {
    let specs: &[(&str, &[&str])] = &[
        ("proofoven-prover/src/game_lower.rs", &["__arm_assign_", "__stmt_match", "starts_with(\"__\")", "__loop_mut", "$loop_idx_mut"]),
        ("proofoven-cryptanalysis/src/symbolic_msr.rs", &["__query__"]),
        ("proofoven-cryptanalysis/src/reduction_falsify.rs", &["__pow("]),
    ];
    let mut hits = Vec::new();
    for (rel, needles) in specs {
        for path in collect_target_module_files(rel) {
            hits.extend(find_needles(&path, needles));
        }
    }
    assert_no_hits("Invariant 2 (no synthetic internal prefixes)", hits);
}

#[test]
fn no_string_prefix_estimator_status_checks_in_prover() {
    let needles = &[
        "starts_with(\"Broken(\")", "starts_with(\"Unverified(\")",
        "starts_with(\"Inapplicable(\")", "starts_with(\"Unestablished(\")",
        "component_is_hard_issue",
    ];
    let mut files = Vec::new();
    collect_rs_files(&crates_dir().join("proofoven-prover/src"), &mut files);
    let hits = files.into_iter().flat_map(|p| find_needles(&p, needles)).collect();
    assert_no_hits("Invariant 3 (no string-prefix estimator status checks)", hits);
}

#[test]
fn no_pattern_c_substring_heuristics() {
    let needles = &[
        "owner_tail.starts_with(\"hmac\")", "scheme.contains(\"gcm\")",
        "owner_lower.starts_with(\"aes\")", "is_nonce_taking_cipher_callee",
        "reusable_key_arg_index",
    ];
    let targets = [
        "proofoven-ir/src/call_schema.rs", "proofoven-ir/src/scheme_roles.rs",
        "proofoven-prover/src/infoflow.rs", "proofoven-cryptanalysis/src/proto_falsify.rs",
        "proofoven-engines/src/ir_model.rs",
    ];
    let mut hits = Vec::new();
    for rel in targets {
        for path in collect_target_module_files(rel) {
            hits.extend(find_needles(&path, needles));
        }
    }
    assert_no_hits("Invariant 4 (no Pattern C substring heuristics)", hits);
}

#[test]
fn no_unwrap_or_expect_in_zero_unwrap_crates_prod() {
    const ZERO_UNWRAP_CRATES: &[&str] = &[
        "proofoven-certcheck",
        "proofoven-estimators",
        "proofoven-wasm",
        "proofoven-latex",
        "proofoven-lattice",
        "proofoven-lean-bridge",
        "proofoven-ir",
        "proofoven-rewrite",
        "proofoven-solver",
        "proofoven-prover",
        "proofoven-engines",
        "proofoven-pipeline",
    ];
    let mut hits = Vec::new();
    for crate_name in ZERO_UNWRAP_CRATES {
        let mut files = Vec::new();
        collect_rs_files(&crates_dir().join(crate_name).join("src"), &mut files);
        for path in files {
            let code_only = strip_rust(&read_file(&path), true);
            for (line_no, line) in strip_cfg_test_items(&code_only) {
                let no_ws: String = line.chars().filter(|c| !c.is_ascii_whitespace()).collect();
                if no_ws.contains(".unwrap(")
                    || no_ws.contains(".unwrap_err(")
                    || no_ws.contains(".expect(")
                    || no_ws.contains("panic!(")
                {
                    hits.push(format!("{}:{}: {}", rel_display(&path), line_no, line.trim()));
                }
            }
        }
    }
    assert_no_hits(
        "Invariant 5 (no .unwrap()/.unwrap_err()/.expect()/panic!() in 12 zero-unwrap crates prod)",
        hits,
    );
}

#[test]
fn no_unsafe_constructs_in_crates_src() {
    let mut hits = Vec::new();
    for path in collect_crate_subdirs("src") {
        let raw = read_file(&path);
        let code = strip_rust(&raw, true);
        let (b, mut i, mut line_no) = (code.as_bytes(), 0usize, 1usize);
        while i + 6 <= b.len() {
            if b[i] == b'\n' { line_no += 1; i += 1; continue; }
            if is_word_at(b, i, b"unsafe") {
                let mut j = i + 6;
                while j < b.len() && b[j].is_ascii_whitespace() { j += 1; }
                if j < b.len()
                    && (b[j] == b'{'
                        || is_word_at(b, j, b"fn")
                        || is_word_at(b, j, b"impl")
                        || is_word_at(b, j, b"trait")
                        || is_word_at(b, j, b"extern")
                        || is_word_at(b, j, b"mod")
                        || is_word_at(b, j, b"auto"))
                {
                    let line = raw.lines().nth(line_no - 1).unwrap_or("").trim();
                    hits.push(format!("{}:{}: {}", rel_display(&path), line_no, line));
                }
            }
            if b[i] == b'#' && i + 1 < b.len() && b[i + 1] == b'[' {
                let mut j = i + 2;
                while j < b.len() && b[j].is_ascii_whitespace() { j += 1; }
                if is_word_at(b, j, b"unsafe") {
                    let line = raw.lines().nth(line_no - 1).unwrap_or("").trim();
                    hits.push(format!("{}:{}: {}", rel_display(&path), line_no, line));
                }
            }
            i += 1;
        }
    }
    assert_no_hits("Invariant 6 (no unsafe fn/impl/trait/block in src/)", hits);
}

#[test]
fn no_bare_ignore_without_spec17_justification() {
    let mut hits = Vec::new();
    for path in collect_crate_subdirs("tests") {
        let raw = read_file(&path);
        let raw_lines: Vec<&str> = raw.lines().collect();
        let code = strip_rust(&raw, true);
        let mut depth = 0usize;
        for (idx, line) in code.lines().enumerate() {
            let (b, mut k, mut has_ignore) = (line.as_bytes(), 0usize, false);
            while k < b.len() {
                if depth == 0 && b[k] == b'#' && k + 1 < b.len() && b[k + 1] == b'[' {
                    depth = 1;
                    k += 2;
                    continue;
                }
                if depth > 0 {
                    if b[k] == b'[' { depth += 1; }
                    else if b[k] == b']' { depth -= 1; }
                    else if is_word_at(b, k, b"ignore") { has_ignore = true; }
                }
                k += 1;
            }
            if has_ignore {
                let same = raw_lines.get(idx).copied().unwrap_or("");
                let prev = idx.checked_sub(1).and_then(|p| raw_lines.get(p).copied()).unwrap_or("");
                if !same.contains("// IGNORED(SPEC17-") && !prev.contains("// IGNORED(SPEC17-") {
                    hits.push(format!("{}:{}: {}", rel_display(&path), idx + 1, same.trim()));
                }
            }
        }
    }
    assert_no_hits("Invariant 7 (no bare #[ignore] without // IGNORED(SPEC17-)", hits);
}

#[test]
fn no_hashmap_or_hashset_in_deterministic_crates_src() {
    const DETERMINISTIC_CRATES: &[&str] = &[
        "proofoven-certcheck",
        "proofoven-prover",
        "proofoven-estimators",
        "proofoven-engines",
        "proofoven-cryptanalysis",
        "proofoven-rewrite",
        "proofoven-ir",
        "proofoven-lean-bridge",
        "proofoven-solver",
        "proofoven-pipeline",
        "proofoven-lattice",
        "proofoven-latex",
    ];
    let mut hits = Vec::new();
    for crate_name in DETERMINISTIC_CRATES {
        let mut files = Vec::new();
        collect_rs_files(&crates_dir().join(crate_name).join("src"), &mut files);
        for path in files {
            // Strip comments, normal strings, char literals, and raw strings (r#"..."#, r##"..."##, ...)
            // so embedded Lean 4 `Std.HashMap` templates inside raw strings are ignored.
            let code_only = strip_rust(&read_file(&path), true);
            for (line_no, line) in strip_cfg_test_items(&code_only) {
                let b = line.as_bytes();
                let mut found = false;
                for i in 0..b.len() {
                    if is_word_at(b, i, b"HashMap") || is_word_at(b, i, b"HashSet") {
                        found = true;
                        break;
                    }
                }
                if found {
                    hits.push(format!("{}:{}: {}", rel_display(&path), line_no, line.trim()));
                }
            }
        }
    }
    assert_no_hits(
        "Invariant 8 (no HashMap/HashSet in non-test src/ of 12 deterministic crates)",
        hits,
    );
}

#[test]
fn no_prod_rust_file_over_1000_loc() {
    let mut offenders = Vec::new();
    for path in collect_crate_subdirs("src") {
        let loc = read_file(&path).lines().count();
        if loc > 1000 {
            offenders.push(format!("{} ({loc} LOC)", rel_display(&path)));
        }
    }
    assert!(
        offenders.is_empty(),
        "Invariant 9 (no Rust src/ file > 1,000 LOC) violated ({} file(s)):\n{}",
        offenders.len(),
        offenders.join("\n")
    );
}
