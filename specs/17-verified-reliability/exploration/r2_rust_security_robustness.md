# Round-2 Exploration: Rust Systems Security, Panics, Injection, Caching & Website Playground Audit

- **Scope:** All 14 workspace crates (`compiler/crates/*`), CLI subprocess/path/codegen boundaries, evaluator DoS/resource limits, determinism & caches, and `website/src/` playground & keyword-reference integrity.
- **Target Binary:** `compiler/target/release/oven` (`oven 0.5.1`, commit `488acf9`, read-only audit; no `cargo build`/`cargo test`/`lake build` run).
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` §4 (Spec 14/15/16, `S17-A-01..12`, `DEEP-*-*`). Every finding below is either completely new or materially broader than prior entries.

---

## 1. Summary Table of New Findings

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R2-SEC-01` | `ROBUSTNESS` | **CRITICAL** | Live Lean 4 code injection via unsanitized `source_path` in `cook --to rust --certify` (`/- ... -/` breakout executes arbitrary top-level Lean in live `lake env lean` and still prints `✓ CERTIFIED`) | **Confirmed** |
| `R2-SEC-02` | `ROBUSTNESS` | **CRITICAL** | Rust code injection via newline in `source_name` + unescaped Rust keywords (`pub`, `use`, `mod`, `unsafe`) emitted verbatim in `cook --to rust` / `cook --to bin` | **Confirmed** |
| `R2-SEC-03` | `ROBUSTNESS` | **CRITICAL** | Path traversal (arbitrary file write/copy outside workspace) in `pantry publish`, `pantry vendor`, and arbitrary file read/copy in `pantry install --mirror` | **Confirmed** |
| `R2-SEC-04` | `FAIL-OPEN` | **CRITICAL** | Default unrestricted filesystem read (`allow_io: true`, `allow_io_dirs: []`) AND total `allow_io_dirs` sandbox bypass in `oven verify-artifact` and `oven bake` | **Confirmed** |
| `R2-SEC-05` | `ROBUSTNESS` | **HIGH** | Raw LaTeX macro & math-mode injection in `proofoven-latex` (`cook --to latex`) via `ascii_to_latex_text` on `@ Cost` and protocol loop bounds | **Confirmed** |
| `R2-SEC-06` | `ROBUSTNESS` | **HIGH** | Unbounded parser recursion causes instant `SIGABRT` stack overflow (`rc=-6`) on nested brackets/parens/unary/binary expressions (`depth >= 4000`) | **Confirmed** |
| `R2-SEC-07` | `ROBUSTNESS` | **HIGH** | Unbounded positive allocations in `Bits(n)`, `Byte[n]`/`Bool[n]` (`ArrayDomain`), and `Set(T, n)` (`SetDomain`) trigger `SIGABRT` OOM; `Bits(2^64 - 6)` silently wraps to 0 bytes | **Confirmed** |
| `R2-SEC-08` | `ROBUSTNESS` | **HIGH** | `--max-steps` / `ProofOven.kitchen` `max_steps` resource cap bypassed by O(N)/exponential builtins (`^`, `clmul`, `is_prime`) and O(2^k) `List`/`Str`/`Bytes` doubling (`+`, `||`) | **Confirmed** |
| `R2-SEC-09` | `UNCERTAINTY-HIDDEN` / `DRIFT` | **HIGH** | Browser Playground styles `ParBaked` (admitted/unchecked hops) with an emerald-green badge, ships a broken `elgamal-proof` preset (`◐ PAR-BAKED`, 5 warnings), and has 19 failing/drifted `keyword-reference.ts` examples (7 parse errors) | **Confirmed** |
| `R2-SEC-10` | `ROBUSTNESS` | **MED** | Incomplete Lean 4 keyword sanitization in `core_v3_correct.rs::sanitize_lean_ident` (guards only 14 keywords, emitting invalid bare `theorem end/axiom/unsafe/open/...`) and `cook.rs::sanitize_lean_ident` (guards 0 keywords) | `(read-only)` |

**Totals:** 10 new findings (`4 CRITICAL`, `5 HIGH`, `1 MED`). Zero `unsafe` blocks exist in any of the 14 Rust workspace crates.

---

## 2. Detailed Findings (§6 Format)

---

### `R2-SEC-01` — Live Lean 4 Code Injection in `cook --to rust --certify` via Unsanitized `source_path`

- **ID / Class / Severity:** `R2-SEC-01` | `ROBUSTNESS` (Codegen Injection into TCB) | **CRITICAL**
- **Location:** `compiler/crates/proofoven-cli/src/cook.rs:596-607`
  ```rust
      let lean = format!(
          r#"/-
    ProofOven Tier-0 Certified Rust Codegen Translation-Validation Certificate
    Source     : {source_path}
    Oven BLAKE3: {oven_blake3}
    IR   BLAKE3: {ir_blake3}
    Rust BLAKE3: {rust_blake3}
  -/
  import ProofOven.Kernel.Cert
  ```
- **Observed vs. Expected Behaviour:**
  - *Observed:* Unlike `core_v3*.rs` (remediated under Spec 16 `PC-07`), `emit_rust_codegen_cert_lean` interpolates `source_path` verbatim inside a Lean 4 `/- ... -/` block comment, and `cmd_cook` immediately pipes the emitted `.cert.lean` source into live `lake env lean --stdin` (`cook.rs:1339`). Because `/` is a standard POSIX path separator, a completely ordinary directory path ending in `-` (e.g., `dir -/import ProofOven.Kernel.Cert /-demo.oven`, containing **no** newlines or control characters) closes the Lean block comment with `-/`, injects live top-level Lean 4 syntax (`import ...` or arbitrary Lean commands), re-opens `/-`, and is elaborated by live `lake env lean`. With a valid `import` injection, `oven cook --to rust --certify` exits `0` and prints `✓ CERTIFIED` (`Lean 4 translation cert: VERIFIED`).
  - *Expected:* Every non-literal metadata field interpolated into Lean comments must sanitize `/-`, `-/`, `\n`, and `\r` (e.g., via a shared `sanitize_lean_block_comment_field` helper), so untrusted paths or metadata can never break out of comments into the Lean 4 kernel/elaborator.
- **Minimal Repro & Real Output:**
  - Setup (benign marker using valid POSIX path components only):
    ```bash
    mkdir -p "/tmp/po-r2-rustsec/lean_esc/dir -/import ProofOven.Kernel.Cert "
    printf 'fn add(a: Int, b: Int) -> Int:\n  return a + b\n' \
      > "/tmp/po-r2-rustsec/lean_esc/dir -/import ProofOven.Kernel.Cert /-demo.oven"
    ```
  - Command:
    ```bash
    compiler/target/release/oven --format plain cook --to rust --certify \
      --out /tmp/po-r2-rustsec/lean_esc/out_inj \
      "/tmp/po-r2-rustsec/lean_esc/dir -/import ProofOven.Kernel.Cert /-demo.oven"
    ```
  - Observed output (`rc=0`):
    ```text
    == ProofOven Cook (Certified Rust) [✓ CERTIFIED] ==
    Source   /tmp/po-r2-rustsec/lean_esc/dir -/import ProofOven.Kernel.Cert /-demo.oven
    Digests  oven:3fe1e09bd77d4a89  rust:4bfd1928496ec111
      → /tmp/po-r2-rustsec/lean_esc/out_inj/-demo.rs
      → /tmp/po-r2-rustsec/lean_esc/out_inj/-demo.cert.lean
    Tier 0   Lean 4 translation cert: VERIFIED (forbid_unsafe=true)
    ```
    Generated `-demo.cert.lean` line 3:
    ```lean
    /-
      ProofOven Tier-0 Certified Rust Codegen Translation-Validation Certificate
      Source     : /tmp/po-r2-rustsec/lean_esc/dir -/import ProofOven.Kernel.Cert /-demo.oven
    ```
  - Control (non-`import` token after `-/`, confirming Lean 4 parses it as a live command):
    - Path `/tmp/po-r2-rustsec/inj/a -/demo.oven` fails with live Lean 4 parse error (`rc=5`):
      `<stdin>:3:42: error: unexpected identifier; expected command`
      `<stdin>:8:0: error: invalid 'import' command, it must be used in the beginning of the file`
- **Family Search:**
  - `compiler/crates/proofoven-certcheck/src/core_v3.rs`, `core_v3_mac.rs`, `core_v3_sim.rs`, `core_v3_hybrid.rs`, `core_v3_correct.rs` all call `sanitize_lean_block_comment_field` (safe).
  - `compiler/crates/proofoven-lean-bridge/src/emit.rs`, `certcheck_bridge.rs`, `certcheck_v2_bridge.rs` only put sanitized `module_ns` in `/- ... -/` headers (safe).
  - `compiler/crates/proofoven-cli/src/cook.rs:599` is the unguarded member of the `PC-07` family.
- **Proposed Fix:** Sanitize `source_path` (and `oven_blake3`/`ir_blake3`/`rust_blake3`) in `emit_rust_codegen_cert_lean` using the same `sanitize_lean_block_comment_field` function (stripping/breaking `/-`, `-/`, `\n`, `\r`), or omit raw filesystem paths from Lean comments altogether and keep only the escaped string literal inside `RustCodegenWitness`.

---

### `R2-SEC-02` — Rust Code Injection via Newline in `source_name` & Unescaped Rust Keywords in `cook --to rust` / `cook --to bin`

- **ID / Class / Severity:** `R2-SEC-02` | `ROBUSTNESS` (Codegen Injection into Native Compiler) | **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-cli/src/rust_codegen.rs:4289-4292` (unsanitized line comment):
    ```rust
        writeln!(
            &mut out,
            "// Generated by ProofOven Stage B safe native Rust transpiler from {source_name}\n"
        )
        .unwrap();
    ```
  - `compiler/crates/proofoven-cli/src/rust_codegen.rs:426, 489, 491, 524, 577, 613, 1038, 1286` (unescaped `.oven` identifiers emitted directly as Rust const/fn/param/local names without `r#` escaping or keyword sanitization).
- **Observed vs. Expected Behaviour:**
  - *Observed (A — Newline Code Injection):* `source_name` is interpolated verbatim into a `//` single-line Rust comment. On Linux/Unix, filenames may contain `\n`. Any newline in the `.oven` path breaks out of the line comment and injects arbitrary top-level Rust code directly into `main.rs` on line 4 — which `oven cook --to bin` (`cook.rs:321`) immediately compiles with `rustc --edition=2021 -C opt-level=3` (enabling compile-time macro expansion such as `include_str!` or arbitrary safe Rust execution in the compiled binary, including `std::process::Command`).
  - *Observed (B — Unescaped Rust Keywords):* ProofOven identifiers that are Rust keywords (`pub`, `use`, `mod`, `unsafe`, `extern`, `struct`, `impl`, `trait`, `crate`, `move`, `ref`, `dyn`, `async`, `await`, `static`, `type`, `where`) are emitted verbatim without `r#` or prefixing, producing syntactically broken Rust (`fn pub(mut use: i64, mut mod: i64) -> i64`, `fn unsafe(mut x: i64) -> i64`) with `rc=0` from `cook --to rust`.
  - *Expected:* Strip/replace `\r` and `\n` in comments, and escape all emitted Rust identifiers (`r#ident` or a dedicated `po_` prefix for reserved/raw-ineligible keywords like `self`, `super`, `crate`, `Self`).
- **Minimal Repro & Real Output:**
  - Repro A (newline injection with benign marker `fn injected_marker() {}`):
    ```bash
    # File path contains a literal newline: /tmp/po-r2-rustsec/inj/ok\nfn injected_marker() {}\n.oven
    compiler/target/release/oven --format plain cook --to rust \
      $'/tmp/po-r2-rustsec/inj/ok\nfn injected_marker() {}\n.oven'
    ```
    Observed output (`rc=0`, lines 1–6):
    ```rust
    #![forbid(unsafe_code)]
    #![allow(unused_variables, dead_code, unused_mut, unused_parens, non_snake_case, unreachable_code)]
    // Generated by ProofOven Stage B safe native Rust transpiler from /tmp/po-r2-rustsec/inj/ok
    fn injected_marker() {}
    .oven
    ```
  - Repro B (unescaped Rust keywords):
    ```oven
    fn pub(use: Int, mod: Int) -> Int:
      return use + mod
    ```
    Command:
    ```bash
    compiler/target/release/oven --format plain cook --to rust /tmp/po-r2-rustsec/inj2/rust_kw.oven
    ```
    Observed output (`rc=0`, tail):
    ```rust
    #[inline(always)]
    fn pub(mut use: i64, mut mod: i64) -> i64 {
        return ((use).wrapping_add(mod));
    }
    ```
    Similarly, `fn unsafe(x: Int) -> Int: return x + 1` emits `fn unsafe(mut x: i64) -> i64` (`rc=0`).
  - Control: Normal path `/tmp/po-r2-rustsec/det/pure_multi.oven` with non-keyword identifiers emits valid, deterministic Rust (`5/5` identical hashes).
- **Family Search:**
  - `cook.rs:416` interpolates `syntax_str` and `eval_str` into `Cargo.toml` (`path = "{syntax_str}"`) — lower risk since derived from `CARGO_MANIFEST_DIR`, though still unescaped TOML string.
  - `cook.rs:47-53` (`generate_cooked_main_rs`) uses `rust_raw_string_literal` (safe against string breakout).
  - `rust_codegen.rs:791, 1001, 1198` use `{:?}` formatting for string literals (safe).
- **Proposed Fix:** Replace `\r`/`\n` with spaces in `source_name` before writing the header comment, and route every identifier in `rust_codegen.rs` through a `mangle_rust_ident(name)` helper that prefixes all Rust strict/reserved keywords (and `__po_`-prefixed user names, preventing internal temporary collisions).

---

### `R2-SEC-03` — Path Traversal in `pantry publish`, `pantry vendor`, and `pantry install --mirror`

- **ID / Class / Severity:** `R2-SEC-03` | `ROBUSTNESS` (Arbitrary File Write / Read via Path Traversal) | **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-cli/src/pantry.rs:2893` (`cmd_publish`):
    ```rust
    Some(rel_dir.join(format!("{name}-{version}.receipt.json")))
    ```
  - `compiler/crates/proofoven-cli/src/pantry.rs:2653` (`cmd_vendor`):
    ```rust
    let dest_dir = packages_root.join(name);
    ```
  - `compiler/crates/proofoven-cli/src/pantry.rs:1120-1126` (`locate_mirror_pack_payload`):
    ```rust
    let cand1 = base.join(&file_name);
    let payload_path = if cand1.is_file() {
        cand1
    } else {
        mirror_dir.join(&file_name)
    };
    ```
- **Observed vs. Expected Behaviour:**
  - *Observed:* None of the three paths validate against `..`, leading `/`, or path separators:
    1. `pantry publish` joins `[project].name` directly under `.proofoven/releases/`; setting `name = "../../../escaped_pub"` writes `escaped_pub-0.1.0.receipt.json` outside the project directory (`rc=0`).
    2. `pantry vendor` joins `[dependencies]` keys directly under `.proofoven/pantry/packages/`; setting `"../../../../escaped_vend" = { path = "dep" }` creates directories and copies `.oven` files into arbitrary parent directories (`rc=0`).
    3. `pantry install @pack/smt --mirror <mirror>` reads `manifest.json`'s `"file"` field and joins it directly onto `mirror_dir`; setting `"file": "../../outside_file.txt"` with a matching SHA-256 reads and copies arbitrary files outside the mirror root into `.proofoven/pantry/packs/smt/` (`rc=0`).
  - *Expected:* Reject any project name, dependency name, or mirror manifest `file` containing `/`, `\`, `..`, NUL, or absolute path components; canonicalize resolved paths and assert `starts_with` the intended root directory.
- **Minimal Repro & Real Output:**
  1. **`pantry publish` traversal:**
     `ProofOven.kitchen`:
     ```toml
     [project]
     name = "../../../escaped_pub"
     version = "0.1.0"
     license = "MIT"
     ```
     Command (from `<root>/proj_pub/sub`):
     ```bash
     compiler/target/release/oven --format plain pantry publish
     ```
     Observed output (`rc=0`):
     ```text
     == ProofOven Pantry Publish [✓ RELEASE RECEIPT] ==
     Package    ../../../escaped_pub v0.1.0 (MIT)
     Receipt    /tmp/po-r2-rustsec/pathtrav/proj_pub/sub/.proofoven/releases/../../../escaped_pub-0.1.0.receipt.json
     ```
     File created at `/tmp/po-r2-rustsec/pathtrav/proj_pub/escaped_pub-0.1.0.receipt.json`.
  2. **`pantry vendor` traversal:**
     `ProofOven.kitchen`:
     ```toml
     [project]
     name = "vendtest"
     version = "0.1.0"
     [dependencies]
     "../../../../escaped_vend" = { path = "dep" }
     ```
     Command (from `<root>/proj_vend/sub`):
     ```bash
     compiler/target/release/oven --format plain pantry vendor
     ```
     Observed output (`rc=0`):
     ```text
     == ProofOven Pantry Vendor [✓ VENDORED] ==
     Packages   1 package(s) vendored, 0 pack(s) recorded
     ```
     Directory and copied `.oven` file created at `/tmp/po-r2-rustsec/pathtrav/proj_vend/escaped_vend/`.
  3. **`pantry install --mirror` traversal:**
     `mirror/manifest.json`: `{"packs": {"@pack/smt": {"file": "../../outside_file.txt", "sha256": "<sha256>"}}}`
     Command:
     ```bash
     compiler/target/release/oven --format plain pantry install @pack/smt --mirror <mirror>
     ```
     Observed output (`rc=0`):
     ```text
     == ProofOven Pantry Install [✓ SHA-256 VERIFIED] ==
     ✓ Installed @pack/smt (SHA-256 verified)
     Payload    outside_file.txt (1 file(s))
     ```
     Confirmed file contents of `../../outside_file.txt` copied into `.proofoven/pantry/packs/smt/outside_file.txt`.
  - Control: `try_extract_tar` (`pantry.rs:1203-1255`) DOES check `is_safe_tar_rel_path` (rejects `..`, root, prefix, and ignores symlinks `typeflag != '0'/'5'`).
- **Family Search:**
  - `compile.rs:19-40` (`oven init`) takes `name` as a user-supplied target path (expected), but interpolates `proj_name` unescaped into `ProofOven.kitchen` TOML strings (`name = "{proj_name}"`).
  - `bake.rs:3023, 3223, 3654` (`--export-lean`) join `format!("{stem}.lean")` where `stem` comes from `file.file_stem()`, which cannot contain `/` or `..` (safe).
- **Proposed Fix:** Enforce a strict package/project identifier grammar (`^[a-zA-Z0-9][a-zA-Z0-9._-]{0,63}$`, disallowing `..`) in `KitchenManifest`, and validate `locate_mirror_pack_payload` with `is_safe_tar_rel_path` plus canonicalized `starts_with(canonical_mirror_dir)`.

---

### `R2-SEC-04` — Unrestricted Default Filesystem Read (`allow_io: true`) & Total `allow_io_dirs` Sandbox Bypass in `verify-artifact` and `bake`

- **ID / Class / Severity:** `R2-SEC-04` | `FAIL-OPEN` (Sandbox Bypass) | **CRITICAL**
- **Location:**
  - `compiler/crates/proofoven-eval/src/value.rs:125-128`:
    ```rust
    allow_io: true,
    base_dir: None,
    search_dirs: Vec::new(),
    allow_io_dirs: Vec::new(),
    ```
  - `compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs:80-100`:
    ```rust
    if !opts.allow_io_dirs.is_empty() {
        ...
    }
    Ok(candidate)
    ```
  - `compiler/crates/proofoven-cli/src/artifact.rs:305-315` (`verify-artifact` never reads `allow_io_dirs` from `ProofOven.kitchen` and leaves `allow_io: true`).
  - `compiler/crates/proofoven-cli/src/bake.rs:4263` (`execute_scheme_auto_properties` uses `EvalOptions::default()` with `allow_io: true`, `allow_io_dirs: []`, ignoring `ProofOven.kitchen`).
  - `compiler/crates/proofoven-cli/src/bake.rs:5450, 5660` & `compiler/crates/proofoven-cli/src/exotic.rs:243, 341` (same pattern).
- **Observed vs. Expected Behaviour:**
  - *Observed:*
    1. **Fail-open default:** When no `ProofOven.kitchen` is present (or `allow_io_dirs` is empty), `allow_io: true` combined with `if !opts.allow_io_dirs.is_empty()` disables the filesystem sandbox completely. Any untrusted `.oven` file run via `oven roast` or `oven test` can read arbitrary JSON/CSV/hex files anywhere on the host (`io.read_json`, `io.read_csv`, `io.read_hex_lines`).
    2. **Explicit sandbox bypass:** Even when a project explicitly locks down `ProofOven.kitchen` with `[exec] allow_io_dirs = ["data"]`, BOTH `oven verify-artifact --no-lean` (designed to audit untrusted conference artifacts!) and `oven bake --no-lean` (Stage 1 scheme auto-properties) ignore `allow_io_dirs` and execute `io.read_json` on arbitrary paths outside the project.
  - *Expected:* Fail closed: `EvalOptions::default()` should set `allow_io: false` (opt-in only when `allow_io_dirs` is explicitly configured), and `verify-artifact`, `bake`, and `attack` must ALWAYS set `allow_io: false` (a verification/falsification pass on untrusted specs must never touch arbitrary host files).
- **Minimal Repro & Real Output:**
  - Setup: Create `/tmp/po-r2-rustsec/io_bypass/outside_secret.json` (`{"k": 7}`) and a sandboxed project `/tmp/po-r2-rustsec/io_bypass/sandboxed_proj/` with `ProofOven.kitchen`:
    ```toml
    [project]
    name = "sbx"
    version = "0.1.0"
    [exec]
    allow_io_dirs = ["data"]
    ```
    and `art.oven`:
    ```oven
    import std.io
    test "read_outside":
      d = io.read_json("/tmp/po-r2-rustsec/io_bypass/outside_secret.json")
      assert(d["k"] == 7)
    ```
  - Control (`oven test` honors `allow_io_dirs = ["data"]`):
    ```bash
    compiler/target/release/oven --format plain test art.oven
    ```
    Output (`rc=1`): `== ProofOven Test [✗ 1 FAILED] ==` (`sandbox error: path ... is outside allow_io_dirs`).
  - Bypass 1 (`oven verify-artifact` ignores `allow_io_dirs`):
    ```bash
    compiler/target/release/oven --format plain verify-artifact --no-lean /tmp/po-r2-rustsec/io_bypass/sandboxed_proj
    ```
    Output (`rc=0`):
    ```text
    == ProofOven Conference Artifact Verification [◐ SILVER / FUNCTIONAL] ==
    Summary  1 file(s) · 0 theorem(s) (0 certified, 0 failed) · 1 test(s) (1 passed, 0 failed)
    ```
  - Bypass 2 (`oven bake` scheme auto-properties ignore `allow_io_dirs`):
    `sch.oven`:
    ```oven
    import std.io
    scheme S is SymEnc:
      keygen() -> Z_26:
        d = io.read_json("/tmp/po-r2-rustsec/io_bypass/outside_secret.json")
        return Z_26(d["k"])
      encrypt(k: Z_26, pt: Z_26) -> Z_26:
        return (pt + k) % 26
      decrypt(k: Z_26, ct: Z_26) -> Z_26:
        return (ct + 26 - k) % 26
    ```
    With `outside_secret.json` present: `compiler/target/release/oven --format plain bake --no-lean sch.oven` exits `0` (round-trip passed by reading the outside file). Removing `outside_secret.json` flips the verdict to `rc=5 🔥 BURNT` (`E_SCHEME_ROUNDTRIP_FAILED`), proving `bake` read the out-of-sandbox file.
  - Bypass 3 (no `ProofOven.kitchen`): `compiler/target/release/oven --format plain roast read_bake.oven` prints `{secret_token: "READ_OUTSIDE_SANDBOX_OK"}` (`rc=0`).
- **Family Search:** Only `proofoven-wasm/src/lib.rs:191, 806`, `proofoven-cli/src/resolve.rs:375`, and `proofoven-cryptanalysis/src/proto_falsify.rs:2591` set `allow_io = false`. All other `EvalOptions::default()` callers (`bake.rs`, `artifact.rs`, `exotic.rs`, `common.rs`, `cook.rs`, `ct_audit.rs`) inherit `allow_io: true` with empty `allow_io_dirs`.
- **Proposed Fix:** Change `EvalOptions::default().allow_io` to `false`; enable I/O only in explicit `roast`/`test` invocations when `allow_io_dirs` is non-empty; require `allow_io = false` unconditionally in `bake`, `verify-artifact`, `attack`, and `resolve`.

---

### `R2-SEC-05` — Raw LaTeX Macro & Math-Mode Injection in `proofoven-latex` (`cook --to latex`)

- **ID / Class / Severity:** `R2-SEC-05` | `ROBUSTNESS` (Codegen Injection into LaTeX Output) | **HIGH**
- **Location:**
  - `compiler/crates/proofoven-latex/src/cryptocode.rs:51-59`:
    ```rust
        // Preserve already-escaped LaTeX control sequences verbatim.
        if bytes[i] == b'\\' {
            out.push('\\');
            i += 1;
            while i < len && bytes[i].is_ascii_alphabetic() {
                out.push(bytes[i] as char);
                i += 1;
            }
            continue;
        }
    ```
  - `compiler/crates/proofoven-latex/src/tables.rs:40-53` (`render_bigo_table` passes `est.time`, `est.rounds`, `est.queries`, `est.space`, and `est.declared_cost` through `ascii_to_latex_text`, NOT `escape_latex_text`).
  - Also `compiler/crates/proofoven-latex/src/cryptocode.rs:942` and `compiler/crates/proofoven-latex/src/tikz.rs:196` (`ascii_to_latex_text(&item.rounds_expr)`).
- **Observed vs. Expected Behaviour:**
  - *Observed:* `ascii_to_latex_text` preserves arbitrary `\macro` control sequences verbatim and does NOT escape `{`, `}`, `$`, `%`, `#`, `&`, `~`, `^`, or `_`. When a `.oven` file supplies a string literal in `@ Cost { time: "..." }` or a protocol `round t in 0.."..."`, `proofoven-ir/src/bigo.rs:59` serializes it via `format_expr` directly into `BigOEstimate`, and `tables.rs` emits the raw LaTeX control sequences and math-mode delimiters verbatim into `<stem>_bigo.tex`. If a user compiles the generated `.tex` file with `pdflatex`/`tectonic` (or via the website playground's `texlive.net` submission), untrusted `.oven` files can inject arbitrary LaTeX macros, break math mode (`$`), inject comments (`%`), or corrupt table columns (`&`).
  - *Expected:* Never pass arbitrary AST string literals through raw pass-through LaTeX emitters. Render `BigOEstimate` / `Cost` / `rounds_expr` directly from typed/structured expressions using `escape_latex_text` for strings and an explicit whitelist of math operators (`\oplus`, `\sample`, `\le`, Greek letters) rather than passing arbitrary `\...` control sequences verbatim.
- **Minimal Repro & Real Output:**
  - Repro 1 (`@ Cost { time: ... }`):
    ```oven
    level L1
    fn f(x: Int) -> Int @ Cost { time: "\\poInjectedMacro{payload} $x$" }:
      return x
    ```
    Command:
    ```bash
    compiler/target/release/oven --format plain cook --to latex --out /tmp/po-r2-rustsec/latex_inj2/out_cost_str /tmp/po-r2-rustsec/latex_inj2/cost_str.oven
    ```
    Observed line in `cost_str_bigo.tex` (`rc=0`):
    ```tex
    $\mathsf{f}$ & $O(1)$ & $O(1)$ & $O(0)$ & $O(1)$ & $"\poInjectedMacro{payload}$x$"$ (\textbf{!}) \\
    ```
  - Repro 2 (`protocol` loop bound):
    ```oven
    level L1
    protocol P:
      round t in 0.."\\poInjectedMacro{payload}":
        A -> B: x
    ```
    Observed line in `proto_round_str_bigo.tex` (`rc=0`):
    ```tex
    $\mathsf{P}$ & $O("\poInjectedMacro{payload}")$ & $O("\poInjectedMacro{payload}")$ & $O(0)$ & $O(1)$ & --- \\
    ```
  - Control: `render_expr` for `Expr::Str` (`cryptocode.rs:362`) and `phase` / `abort` strings properly call `escape_latex_text`, producing `\textbackslash{}poInjectedMacro\{payload\}` in `proto_round_str.tex` and `proto_round_str.tikz.tex`.
- **Family Search:** All 4 call sites of `ascii_to_latex_text`: `tables.rs:40-48` (`time`, `rounds`, `queries`, `space`, `declared_cost`), `cryptocode.rs:942` (`rounds_expr`), `tikz.rs:196` (`rounds_expr`).
- **Proposed Fix:** Remove the verbatim `\` pass-through branch from `ascii_to_latex_text`, escape all LaTeX special characters (`\`, `{`, `}`, `$`, `%`, `#`, `&`, `_`, `~`, `^`) first, and only then emit known ProofOven operator macros from a structured AST/token stream.

---

### `R2-SEC-06` — Unbounded Parser Recursion Causes Instant `SIGABRT` Stack Overflow on Untrusted `.oven` Input

- **ID / Class / Severity:** `R2-SEC-06` | `ROBUSTNESS` (DoS / Crash on Untrusted Input) | **HIGH**
- **Location:** `compiler/crates/proofoven-syntax/src/parser.rs:6919-6923` (`parse_expr`, `parse_expr_bp`, `parse_type`, `parse_stmt`, `parse_block` have zero recursion depth tracking).
- **Observed vs. Expected Behaviour:**
  - *Observed:* Deeply nested expressions (or long chains of binary/unary operators) recurse on the native OS call stack without any depth cap, crashing `oven check` (and any subcommand that parses `.oven`, including `roast`, `bake`, `attack`, `cook`, `lsp`, and WASM) with `fatal runtime error: stack overflow, aborting` (`SIGABRT`, `rc=-6`).
  - *Expected:* Track a `recursion_depth: usize` counter in `Parser` (capped at e.g. `MAX_PARSE_DEPTH = 256` or `512`) and return a clean `ParseError` (`E_SYN_NESTING_LIMIT`) instead of aborting the process.
- **Minimal Repro & Real Output:**
  - Brackets (depth 4,000): `x = [[[...1...]]]` (8,005 bytes)
  - Command:
    ```bash
    compiler/target/release/oven --format plain check /tmp/po-r2-rustsec/stack/brackets_4000.oven
    ```
    Observed output (`rc=-6` / `SIGABRT`):
    ```text
    thread 'main' has overflowed its stack
    fatal runtime error: stack overflow, aborting
    ```
  - Also confirmed `rc=-6` (`SIGABRT` stack overflow) on:
    - `parens_8000`: `fn f() -> Int:\n  return (((...1...)))` (8,000 parens)
    - `unary_8000`: `x = ---...1` (8,000 unary `-`)
    - `not_8000`: `x = not not ... true` (8,000 `not`)
    - `add_8000`: `x = 1 + 1 + ... + 1` (8,000 `+`)
  - Control: `parens_2500` and `parens_4000` return `rc=0 ✓ OK` (within default 8 MB Linux stack, though WASM's smaller stack will trap at far lower depth).
- **Family Search:**
  - `proofoven-eval` DOES guard call recursion (`MAX_TREE_CALL_DEPTH = 512` in `eval.rs:92`, `MAX_CALL_DEPTH = 16_384` in `vm.rs:21`), and `serde_json`/`toml` enforce built-in recursion limits (`verify-cert` and `ProofOven.kitchen` safely rejected 2,000–10,000 deep nesting with `rc=1`).
  - `proofoven-syntax` parser (and recursive AST walkers/Drop in `proofoven-ir`/`proofoven-eval`) lack a depth cap.
- **Proposed Fix:** Add `depth: usize` with `MAX_PARSE_DEPTH = 256` to `Parser` in `proofoven-syntax/src/parser.rs`, incremented/decremented via an RAII guard in `parse_expr_bp`, `parse_type`, `parse_pattern`, and `parse_stmt`/`parse_block`, returning a structured `ParseError` when exceeded.

---

### `R2-SEC-07` — Unbounded Positive Allocations in `Bits(n)` / `ArrayDomain` / `SetDomain` (`SIGABRT` OOM) & Silent `usize` Wraparound in `Bits(2^64 - 6)`

- **ID / Class / Severity:** `R2-SEC-07` | `ROBUSTNESS` (OOM Crash & Silent Semantic Wraparound) | **HIGH**
- **Location:** `compiler/crates/proofoven-eval/src/stdlib/dist.rs:58-97`
  ```rust
  "BitsDomain" => {
      let bits = m.get("width").and_then(|v| v.as_i128().ok()).unwrap_or(64) as usize;
      let nbytes = (bits + 7) / 8;
      let mut buf = vec![0u8; nbytes];
      ...
  }
  "ArrayDomain" => {
      let len = m.get("len").and_then(|v| v.as_i128().ok()).unwrap_or(0) as usize;
      if let Value::Map(em) = &elem {
          if matches!(em.get("kind"), Some(Value::Str(k)) if k == "Byte") {
              let mut buf = vec![0u8; len];
              ...
      }
      let mut out = Vec::with_capacity(len);
      ...
  }
  "SetDomain" => {
      let k = m.get("count").and_then(|v| v.as_i128().ok()).unwrap_or(4) as usize;
      let mut out = Vec::with_capacity(k);
  ```
- **Observed vs. Expected Behaviour:**
  - *Observed:* Materially broader than `DEEP-EVAL-21` (which only noted negative `Bits(-8)` and `Set(Bool, -1)`):
    1. All three domain samplers cast `i128` directly `as usize` with **zero upper bound** (unlike `Bytes(n)`, which properly checks bounds and returns `Bytes(n) length out of range: 1000000000`). A 1-line program sampling `Bits(100000000000)`, `Byte[100000000000]`, `Bool[100000000000]`, or `Set(Bool, 100000000000)` immediately triggers an unrecoverable `SIGABRT` OOM abort (`rc=-6`) even under `--max-steps 50`.
    2. In `BitsDomain`, `let nbytes = (bits + 7) / 8;` wraps around in release builds when `bits >= usize::MAX - 6`! Sampling `Bits(18446744073709551610)` (`2^64 - 6`) wraps `bits + 7` to `1`, computes `nbytes = 0`, and **silently succeeds (`rc=0`)** returning 0 bytes!
  - *Expected:* Enforce checked positive bounds on `width`, `len`, and `count` (e.g. `1..=MAX_SAMPLE_BYTES` / `MAX_COLLECTION_LEN`, consistent with `Bytes(n)` and `runner.rs:308`'s `<= 65_536`), and use `bits.div_ceil(8)` after range validation.
- **Minimal Repro & Real Output:**
  - Repro 1 (`Bits` positive OOM): `x <-$ Bits(100000000000)`
    ```bash
    ulimit -v 1048576 && compiler/target/release/oven --format plain roast --max-steps 50 /tmp/po-r2-rustsec/dos4/bits_100b.oven
    ```
    Observed (`rc=-6`): `memory allocation of 12500000000 bytes failed`
  - Repro 2 (`ArrayDomain` OOM): `x <-$ Byte[100000000000]` and `x <-$ Bool[100000000000]`
    Observed (`rc=-6`): `memory allocation of 100000000000 bytes failed` / `memory allocation of 22400000000000 bytes failed`
  - Repro 3 (`SetDomain` OOM): `x <-$ Set(Bool, 100000000000)`
    Observed (`rc=-6`): `memory allocation of 22400000000000 bytes failed`
  - Repro 4 (`Bits` silent wraparound): `x <-$ Bits(18446744073709551610)`
    Observed (`rc=0`): `== ProofOven Roast ==` (succeeds silently with 0 bytes!).
  - Control: `x <-$ Bytes(1000000000)` fails cleanly (`rc=1`): `error: Bytes(n) length out of range: 1000000000`.
- **Family Search:** `proofoven-eval/src/runner.rs:308` already caps `CanonType::Bits(Some(w))` at `1..=65_536`; `dist.rs` missed these bounds across all 3 arms (`BitsDomain`, `ArrayDomain`, `SetDomain`).
- **Proposed Fix:** Reject negative, zero (for `Bits`), or oversized widths/lengths/counts in `dist.rs` before casting to `usize`, using a single shared `MAX_SAMPLE_BITS` / `MAX_SAMPLE_ELEMS` constant and `usize::div_ceil`.

---

### `R2-SEC-08` — `--max-steps` / `ProofOven.kitchen` `max_steps` Bypassed by Unbounded Builtin Ops (`^`, `clmul`, `is_prime`, `+`/`||` Doubling)

- **ID / Class / Severity:** `R2-SEC-08` | `ROBUSTNESS` (Resource-Limit / Sandbox Bypass DoS) | **HIGH**
- **Location:**
  - `compiler/crates/proofoven-eval/src/eval.rs:10467-10476` (`eval_bin_pow` allows arbitrary non-modular exponents up to `u32::MAX = 4,294,967,295` in 1 step).
  - `compiler/crates/proofoven-eval/src/eval.rs:10480-10493` (`eval_bin_clmul` loops over every bit of `BigInt` `y` with no step accounting or bit-length cap).
  - `compiler/crates/proofoven-eval/src/stdlib/math.rs:163-220` (`is_prime_big` runs Miller-Rabin + Lucas on arbitrary-sized `BigInt` with no bit-length cap or step accounting).
  - `compiler/crates/proofoven-eval/src/eval.rs:9848-9853, 10866-10880` (`eval_bin_add` for `List`/`Str` and `eval_bin_concat` for `List`/`Str`/`Bytes` charge 1 step regardless of output length, allowing exponential memory doubling `2^k` in `k` iterations).
- **Observed vs. Expected Behaviour:**
  - *Observed:* Even with `--max-steps 50` (or `ProofOven.kitchen` `[exec] max_steps = 100`, or the WASM playground's `max_steps = 5_000_000` budget), single operations bypass step counting completely:
    - `2 ^ 50000000` hangs past `timeout 3s` (`rc=124`) in 1 step.
    - `1 clmul (2 ^ 500000)` hangs past `timeout 3s` (`rc=124`) in 2 steps.
    - `is_prime(2 ^ 100000 + 1)` hangs past `timeout 3s` (`rc=124`) in 2 steps.
    - Under `--max-steps 200`, a 26–28 iteration doubling loop (`x = x + x` on `[0]` / `"a"`, or `x = x || x` on `hex"00"`) allocates 234–268 MB in <150 steps (`list_double_26_steps200` OOMs under `ulimit -v 1G`; `str_double_28_steps200` and `bytes_concat_28_steps200` succeed allocating 268 MB each).
  - *Expected:* Bound non-modular `BigInt` bit-widths (similar to `<<`, which already enforces `E_SHIFT_INVALID_COUNT: exceeds limit 1000000`), cap `is_prime` bit-length, and charge `max_steps` proportionally to `BigInt` limbs and collection/string/byte output lengths (plus enforce a maximum single-value memory limit).
- **Minimal Repro & Real Output:**
  - Repro 1 (`^` bypass):
    ```bash
    printf 'x = 2 ^ 50000000\nprint(x)\n' > /tmp/po-r2-rustsec/dos3/roast_pow.oven
    ulimit -v 1048576 && timeout 3s compiler/target/release/oven --format plain roast --max-steps 50 /tmp/po-r2-rustsec/dos3/roast_pow.oven
    ```
    Observed: `rc=124` (timed out at 3s despite `--max-steps 50`).
  - Repro 2 (`clmul` bypass): `x = 1 clmul (2 ^ 500000)` -> `rc=124` (timed out at 3s under `--max-steps 50`).
  - Repro 3 (`is_prime` bypass): `import std.math.is_prime` + `is_prime(2 ^ 100000 + 1)` -> `rc=124` (timed out at 3s under `max_steps = 100`).
  - Repro 4 (`List` / `Str` / `Bytes` exponential doubling under `--max-steps 200`):
    ```oven
    x = [0]
    for i in 0..26:
      x = x + x
    print(len(x))
    ```
    Observed under `ulimit -v 1048576 && timeout 3s oven roast --max-steps 200`: `memory allocation of 234881024 bytes failed`. Same loop on `"a"` or `hex"00"` (28 iterations) completes with `rc=0` after allocating 268 MB.
  - Control: `1 << 50000000` fails cleanly (`rc=1`, `E_SHIFT_INVALID_COUNT: << count 50000000 exceeds limit 1000000`), and `while true: x = 1` fails cleanly (`rc=1`, `step limit exceeded`).
- **Family Search:** Applies identically to both the AST tree-walker (`eval.rs`) and the bytecode VM (`vm.rs:3394`, which delegates `Op::Pow`, `ClMul`, `Add`, `Concat`, and `is_prime` to the same functions), as well as the browser WASM playground (`proofoven-wasm/src/lib.rs:192`, `max_steps = 5_000_000`).
- **Proposed Fix:** Enforce a `MAX_BIGINT_BITS` cap (e.g., `65_536` bits for non-modular `pow`/`shl`/`mul`/`clmul` and `16_384` bits for `is_prime`), a `MAX_VALUE_BYTES` / `MAX_COLLECTION_LEN` cap on `+` / `||`, and charge `op_count` proportionally to output size when `max_steps > 0`.

---

### `R2-SEC-09` — Website Playground Misrenders `ParBaked` as Emerald Green, Ships a Broken `elgamal-proof` Preset, and Has 19 Drifted `keyword-reference.ts` Examples

- **ID / Class / Severity:** `R2-SEC-09` | `UNCERTAINTY-HIDDEN` & `DRIFT` | **HIGH**
- **Location:**
  - `website/src/routes/playground.tsx:795-806` (verdict badge styling bug):
    ```tsx
    <span
      className={`rounded-full px-3 py-1 font-mono text-xs font-bold ${
        String(res.verdict).toLowerCase().includes('burnt')
          ? 'bg-red-500/15 text-red-700 dark:text-red-300'
          : String(res.verdict).toLowerCase().includes('baked') &&
              !String(res.verdict).toLowerCase().includes('under')
            ? 'bg-emerald-500/15 text-emerald-700 dark:text-emerald-300'
            : 'bg-amber-500/15 text-amber-800 dark:text-amber-300'
      }`}
    >
      {res.verdict}
    </span>
    ```
  - `website/src/routes/playground.tsx:318-323` & `website/src/components/TerminalOutputView.tsx:565-572` (labels browser WASM Lean output `"Generated Lean 4 Certificate (.lean)"` / `"ProofOvenCert.lean (N lines ready in Lean 4 Cert tab)"` without marking it unverified/experimental).
  - `website/src/lib/playground-presets.ts:144-169` (`elgamal-proof` preset).
  - `website/src/lib/keyword-reference.ts` (150 keyword examples).
- **Observed vs. Expected Behaviour:**
  - *Observed (A — `ParBaked` styled emerald green):* `"parbaked".includes("baked") && !"parbaked".includes("under")` evaluates to `true`! Thus any proof with admitted or unchecked hops (`ParBaked`) receives the **same emerald-green success styling** as a fully `Baked` proof in the playground's Structured Output verdict banner (contrasting with `TerminalOutputView.tsx:188`, which correctly styles `parbaked` amber).
  - *Observed (B — Broken `elgamal-proof` preset):* The flagship proof preset `elgamal-proof` (`defaultCmd: 'bake_l2'`, tagline `"Run Bake (L0–L2) to verify hops & emit a Lean 4 certificate"`) references undeclared `ElGamal_Real`, `ElGamal_Ideal`, and `Red_ElGamal`. Running `oven bake --level L2 --no-lean` yields **`◐ PAR-BAKED`** with **0 verified hops** and **5 warnings** (`W_PROVER_UNLINKED_GAMES`, `W_PROVER_OPAQUE_REDUCTION`, `W_PROVER_UNCHECKED_TACTIC`, 2× `W_PROVER_UNBOUND_GAME`) — which then triggers Bug (A) and renders in emerald green in the playground UI!
  - *Observed (C — Unverified Lean Cert / Experimental WASM labelling):* Per `orchestrator_prompt.md` §5.4, browser WASM results must be clearly labelled `EXPERIMENTAL` / uncertified; the playground tab and terminal card present emitted `.lean` files as `"Lean 4 Certificate"` without warning that Lean 4 was not invoked. (Note: the footer at `playground.tsx:769` does mention L3 Lean requires the local CLI, and `proofoven-wasm/src/lib.rs:288` downgrades `Baked` → `Proofed`, but the badge/tab labels still obscure uncertainty.)
  - *Observed (D — `keyword-reference.ts` drift):* Checking all 150 examples in `website/src/lib/keyword-reference.ts` against `oven 0.5.1 check` fails on **30/150** entries; excluding 11 fragment snippets with unbound variables (`a`, `b`, etc.), **19 entries** fail with outright **parse errors (7)** or **semantic/schema drift (12)**:
    - **7 Parse errors (`E_SYN_UNEXPECTED_TOKEN`):** `abort` (`abort "bad_mac_tag"` instead of `abort("...")`), `network` (`scenario 'network:' clauses are not supported`), `phase`, `public`, `apply`, `ctrl`, `adjoint`.
    - **12 Semantic/contract drift errors:** `cost` (`E_UNKNOWN_ATTR: unknown attribute '@Cost'`), `Sig` (`E_SCHEME_KIND_MISMATCH: missing required method(s): keygen, sign`), `threshold` (`E_ADEQ_MOBILE_MISSING_ON_HEAL`), `when`/`on`/`input`/`leak`/`deliver` (`E_ADEQ_MISSING_PARTIES`), `case`/`realizes` (`E_ADEQ_UNKNOWN_REALIZES`), `PKE`/`KEM` (`E_NAME_UNDEFINED: g`).
  - *Expected:* Style only exact `baked` (not `parbaked` or `underbaked`) emerald; clearly label browser WASM verdicts as `EXPERIMENTAL / UNCERTIFIED (no Lean 4 kernel)`; keep every playground preset and keyword-reference example valid and CI-tested against the current `oven` binary.
- **Minimal Repro & Real Output:**
  - `elgamal-proof` preset:
    ```bash
    compiler/target/release/oven --format plain bake --level L2 --no-lean /tmp/po-r2-rustsec/presets/elgamal-proof.oven
    ```
    Observed (`rc=0`):
    ```text
    == ProofOven Bake [◐ PAR-BAKED [241ms]] ==
    ◐ admitted ElGamal_Real ~> ElGamal_Ideal by reduce | loss: Adv(DDH(G))
    Warnings: W_PROVER_UNLINKED_GAMES, W_PROVER_OPAQUE_REDUCTION, W_PROVER_UNCHECKED_TACTIC, W_PROVER_UNBOUND_GAME (x2)
    ```
  - All other 10 presets (`caesar-attack`, `crypto-math-pqc`, `aes-chacha-etm`, `schnorr-protocol`, `zk-underconstrained`, `scheme-contract`, `mlkem-aead`, `rsa-oaep-pss`, `lattice-reduction-ntru`, `frost-traitor`) pass `oven check` and `oven test` (`rc=0`).
- **Family Search:** `SecurityBadge.tsx` and `SecurityProfileCard.tsx` display static stdlib catalog metadata (not WASM verdicts) and do not fabricate "Lean 4 Verified" badges. `playground.tsx:730` also submits generated LaTeX via hidden POST form to third-party `https://texlive.net/cgi-bin/latexcgi` when the user clicks "Compile PDF" — compounding `R2-SEC-05` if shared `#code=` URLs are compiled.
- **Proposed Fix:**
  1. Fix `playground.tsx:798-804` to match `verdict.toLowerCase() === 'baked'` (excluding `parbaked`, `par-baked`, `par_baked`, `underbaked`).
  2. Label browser WASM Bake output explicitly as `EXPERIMENTAL (Browser WASM — Lean 4 not executed)` and rename the tab to `Draft Lean 4 (.lean, unverified)`.
  3. Update `elgamal-proof` to declare concrete games and a real reduction, and add a CI check running `oven check` over all `playground-presets.ts` and `keyword-reference.ts` examples.

---

### `R2-SEC-10` — Incomplete Lean 4 Keyword Sanitization in `core_v3_correct.rs` and `cook.rs` `(read-only)`

- **ID / Class / Severity:** `R2-SEC-10` | `ROBUSTNESS` (Codegen Syntax Breakage) | **MED**
- **Location:**
  - `compiler/crates/proofoven-certcheck/src/core_v3_correct.rs:1860-1883` & `2094`:
    ```rust
    match s.as_str() {
        "def" | "theorem" | "lemma" | "example" | "inductive" | "structure" | "where" | "match"
        | "with" | "fun" | "let" | "if" | "then" | "else" => format!("po_{s}"),
        _ => s,
    }
    ...
    out.push_str(&format!(
        "theorem {thm_id} : CorrectObligation {core_id} := by\n..."
    ));
    ```
  - `compiler/crates/proofoven-cli/src/cook.rs:540-557` (`sanitize_lean_ident` checks zero Lean keywords, though currently used only after a dotted namespace prefix `ProofOven.Cert.RustCodegen.{ns_ident}`).
- **Observed vs. Expected Behaviour:**
  - *Observed `(read-only)`:* `emit_lean_v3_correct_module` emits a **bare** top-level `theorem {thm_id}` and `#print axioms {thm_id}` with no namespace prefix. Its `sanitize_lean_ident` only guards 14 keywords, omitting dozens of Lean 4 reserved tokens (`axiom`, `end`, `import`, `namespace`, `section`, `open`, `private`, `protected`, `partial`, `unsafe`, `by`, `do`, `for`, `while`, `return`, `mut`, `try`, `catch`, `in`, `abbrev`, `class`, `instance`, `universe`, `variable`, `have`, `show`, `calc`, `forall`, `exists`, `sorry`, `admit`, `Type`, `Prop`, `Sort`, `true`, `false`). A V3 correctness certificate whose `theorem_name` is e.g. `"end"` or `"axiom"` or `"unsafe"` emits invalid Lean 4 (`theorem end : CorrectObligation end_core := by`), causing Lean rejection on an otherwise Rust-accepted certificate (Rust/Lean divergence!).
  - *Expected:* Share a single canonical `sanitize_lean_ident` across `proofoven-lean-bridge`, `proofoven-certcheck`, and `proofoven-cli` matching `emit.rs:64-137`'s full keyword list (or always prefix with `po_thm_`).
- **Control:** `proofoven-lean-bridge/src/emit.rs:64-137` guards all 55+ Lean keywords (confirmed live: `cook --to lean` on `theorem end` emitted `ProofOven.Cert.PoEnd` / `cert_po_end`, `rc=0`).
- **Proposed Fix:** Consolidate all three `sanitize_lean_ident` implementations into one shared helper (or always emit `po_thm_{sanitized}` for bare theorem declarations in `core_v3_correct.rs`).

---

## 3. Security Surface & DoS Probe Log (Defenses That Held Up)

Every attack surface probed during Round 2 is recorded below, including those where existing defenses held:

| Attack Surface | Probe / Audit | Result | Notes |
|---|---|---|---|
| **`unsafe` code audit (all 14 crates)** | `rg "\bunsafe\b" compiler/crates/` | **HELD** | **0 `unsafe` blocks** across all 14 Rust workspace crates (matches are only comments, Lean keyword list, and `has_unsafe_rust_token` check). |
| **V1/V2/V3 JSON `verify-cert` parsing** | Deep nesting (`2000`–`10000` `[`/`{`), duplicate keys, 50k-digit numbers, NUL bytes, invalid UTF-8, 10 MB string | **HELD** | All rejected cleanly (`rc=1` or `rc=3`), zero panics/crashes/timeouts. `serde_json` recursion cap & `prescan_strict_json` duplicate-key rejection held. |
| **`ProofOven.kitchen` TOML parsing** | 500-deep dotted keys, 1000–5000 nested arrays, huge integer, invalid UTF-8 | **HELD** | All rejected cleanly (`rc=1`), zero panics/crashes. |
| **Tar extraction in `pantry install`** | Audited `try_extract_tar` (`pantry.rs:1203-1255`) | **HELD** | `is_safe_tar_rel_path` blocks `..`, root, and prefix components; non-`0`/`5` typeflags (including symlinks `b'2'`) are ignored. (Traversal bug is in `manifest.json` `"file"` before tar extraction — `R2-SEC-03`.) |
| **`cook --to rust` string literals & embedded VM source** | Audited `rust_codegen.rs:791, 1001, 1198` & `cook.rs:13-24` | **HELD** | String literals use Rust `{:?}` escaping; embedded VM uses dynamic-hash `rust_raw_string_literal`. (Injection is via `source_name` comment newline — `R2-SEC-02`.) |
| **`cook --to lean` & V1/V2/V3 certificate emitters** | Audited `emit.rs`, `certcheck_bridge.rs`, `certcheck_v2_bridge.rs`, `core_v3*.rs` | **HELD** (except `R2-SEC-01`, `R2-SEC-10`) | `lean_string` / `lean_quote` properly escape `"`, `\`, `\n`, `\r`, `\t`; `core_v3*.rs` sanitize `/-` and `-/` in block comments (`PC-07`); `LeanWitnessV2` dotted ident validator (`lean_ident_from_dotted_if_safe`) restricts to `[A-Za-z0-9_'.]`. |
| **`oven roast` shift & RSA keygen & `Bytes(n)` bounds** | `1 << 50000000`, `RSA_OAEP.keygen(16384)`, `x <-$ Bytes(1000000000)`, `while true`, infinite recursion `f(n+1)` | **HELD** | Clean errors (`rc=1`): `E_SHIFT_INVALID_COUNT`, `RSA modulus size must be at most 4096 bits`, `Bytes(n) length out of range`, `step limit exceeded`, `maximum recursion depth exceeded`. (Bypasses are in `^`, `clmul`, `is_prime`, `Bits(n)`, `ArrayDomain`, `SetDomain`, `+`/`||` doubling — `R2-SEC-07`, `R2-SEC-08`.) |
| **Determinism & `HashMap` ordering** | Audited `HashMap`/`HashSet` across `proofoven-ir`, `-certcheck`, `-lean-bridge`, `-latex`, `-prover`, `rust_codegen.rs`; 5× repeated runs of `check`, `cook --to latex`, `cook --to rust` | **HELD** | `TypedIr` digests, `proof_pure_digest`, certificates, LaTeX, and Lean emitters all use `BTreeMap`/`BTreeSet`. `rust_codegen.rs` uses `HashMap`/`HashSet` internally, but emits in deterministic `Vec` declaration order (5/5 identical SHA-256 hashes on multi-function `.oven`). |
| **Lean cache (`runner.rs`) & stdlib flow-summary cache (`flow.rs`)** | Audited `runner.rs:12-75, 250-310` and `flow.rs:106-150, 248-320` | **HELD (with note)** | `runner.rs` keys `CERT_CACHE` by `lean_root :: lean_sources_fingerprint(lean_root) :: source_blake3(lean_source)` (invalidates on kernel edits; minor note: unbounded in-memory growth for long-lived processes). `flow.rs` checks `same_callable` (including spans) and recomputes full fixpoint on genuine user shadowing. |
| **Subprocess `Command::new` audit** | Audited all `Command::new` calls across all 14 crates | **HELD** | Zero shell invocations (`sh -c` / `bash -c`) in non-test code; all `Command::new` calls pass argv arrays directly (`lake`, `rustc`, `cargo`, `charon`, `aeneas`, `z3`). |
| **Playground presets (10 of 11)** | Tested all 11 presets in `website/src/lib/playground-presets.ts` with `oven check`, `oven test`, `oven bake --no-lean`, and default command | **10/11 HELD** | 10 presets pass `check` and `test`; `elgamal-proof` fails to verify (`◐ PAR-BAKED`, 5 warnings — `R2-SEC-09`). |
