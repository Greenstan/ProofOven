# Round-2 Deep Exploration Report: Compiler, LSP, Kitchen, Output Formats & Parser Fuzzer (`R2-CMP`)

- **Phase / Track:** Spec 17 Phase A — Round-2 Deep Exploration Subagent #1 (`Compiler, LSP, Kitchen, Output Formats & Parser Fuzzer`)
- **Audited Binary:** `compiler/target/release/oven` (`oven 0.5.1`, commit `488acf9`)
- **Date:** 2026-12-29
- **Deduplication:** Excludes all items already catalogued in `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01..12`, `DEEP-SYN-01..15`, `DEEP-EVAL-01..21`, `DEEP-AUX-01..16`, `DEEP-KRN-01..15`, `DEEP-SLV-01..15`, `DEEP-LAT-01..15`).
- **Scope:** Read-only across the repository; this report is the sole written file. All scratch reproductions were run in `/tmp/po-r2-compiler/` and deleted afterward.

---

## 1. Summary Table of New Findings (`R2-CMP-01`..`R2-CMP-14`)

| ID | Class (§6) | Severity | One-line summary | Status |
|---|---|---|---|---|
| `R2-CMP-01` | `SOUND-FP` / `INCOMPLETE-SILENT` | **CRITICAL** | Unqualified enum `match` arms silently act as catch-all variable bindings at runtime (always taking the 1st arm); `parse_pattern` rejects `Enum.Variant(x)`, unqualified `Ok(v)` ignores `__enum` across enums, variant typos suppress `E_TYPE_NON_EXHAUSTIVE_MATCH`, and duplicate/unreachable arms pass silently | **Confirmed** |
| `R2-CMP-02` | `ROBUSTNESS` | **CRITICAL** | 4-site parser infinite loop + unbounded memory growth on stray `}` inside indented `struct`, `enum`, and `protocol`/`functionality` `state:` blocks (`sync_to_next_stmt` does not consume `RBrace`) | **Confirmed** |
| `R2-CMP-03` | `FAIL-OPEN` / `SOUND-FP` | **CRITICAL** | `ProofOven.kitchen` lets `[security] target_bits = 0` mark Shor-broken `rsa-1024` as `✓ MEETS TARGET` (`rc=0`), silently ignores `[project] level = "L3"` without `--profile`, silently ignores unknown/misspelled TOML keys, and leaves 9 manifest settings dead | **Confirmed** |
| `R2-CMP-04` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | `oven --format sarif attack` emits empty `results: []` (0 findings) while returning `rc=5` (`BURNT`) on `equiv`, `zk`, `plugin`, `ac4`, and file-concrete attacks | **Confirmed** |
| `R2-CMP-05` | `SOUND-FP` / `MAPPING-WRONG` | **CRITICAL** | `oven --format json estimate` outputs `"ok": true` alongside `exit_code: 3` and `verdict: "Underbaked"`, while `--format sarif estimate` drops all non-`target_bits` diagnostics (`results: []`) | **Confirmed** |
| `R2-CMP-06` | `SOUND-FP` / `MAPPING-WRONG` | **HIGH** | `oven --format json compile` reports `"ok": true, "verdict": "Baked"` (`rc=0`) and plain mode prints `✓ COMPILED (1 errors, 0 warnings)` on files with `Severity::Error` + `Burnt` diagnostics (e.g., `E_TYPE_NONCE_REUSE`) | **Confirmed** |
| `R2-CMP-07` | `SOUND-FP` / `FAIL-OPEN` | **HIGH** | Local `module std:` and `import <mod> as std` / `as AES_GCM` silently shadow `std.*` stdlib namespaces and primitives with plaintext-returning code (`check rc=0`, `test rc=0`, `attack rc=0`) | **Confirmed** |
| `R2-CMP-08` | `INCOMPLETE-SILENT` / `FAIL-OPEN` | **HIGH** | Non-`std` file imports are never validated statically at L0–L3; nonexistent modules and circular imports pass `oven check` (`✓ OK`) and `oven bake` (`rc=0`), and inject phantom globals silencing `E_NAME_UNDEFINED` | **Confirmed** |
| `R2-CMP-09` | `ROBUSTNESS` | **HIGH** | `oven lsp` panics (`rc=101`) on `textDocument/inlayHint` for any file containing a non-ASCII UTF-8 character outside a string or `//` comment | **Confirmed** |
| `R2-CMP-10` | `ROBUSTNESS` / `DRIFT` | **HIGH** | `oven lsp` corrupts UTF-8 line comments into Latin-1 mojibake during `codeAction`, breaks `hover` on lines containing multibyte UTF-8, and both `oven lsp` and `oven lint` omit `validate_claim_notion_resolution` | **Confirmed** |
| `R2-CMP-11` | `DRIFT` / `ROBUSTNESS` | **HIGH** | Global `--format sarif` emits invalid non-JSON box-drawing text on 6+ subcommands (`verify-cert`, `compile`, `estimate --scheme`/`--family`, `test`, `verify-artifact`) | **Confirmed** |
| `R2-CMP-12` | `DRIFT` / `ROBUSTNESS` | **HIGH** | `oven init` scaffolds broken starter projects for 2 of 4 templates: `--template zkp` fails to parse (`✗ RAW`) and `--template cipher` fails `oven test` (`^` is exponentiation, not XOR) | **Confirmed** |
| `R2-CMP-13` | `DRIFT` / `FAIL-OPEN` | **MED** | `oven fmt` violates its documented AST-losslessness guarantee by rewriting legacy `scheme S: SymEnc` to `scheme S is SymEnc`, turning `check`-passing (`rc=0`) files into `✗ RAW` (`rc=1`, `E_SCHEME_KIND_MISMATCH`), while exposing that legacy `: SymEnc` bypasses strict scheme contracts even at L3 | **Confirmed** |
| `R2-CMP-14` | `INCOMPLETE-SILENT` | **MED** | Cyclic `type` aliases (`type A = B; type B = A; type SelfList = (Int, SelfList)`) and uninhabited directly-recursive `struct`s are silently accepted with 0 errors and 0 warnings | **Confirmed** |

**Totals:** `14` new confirmed findings (**`5 CRITICAL`**, **`7 HIGH`**, **`2 MED`**, **`0 (read-only)`**).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R2-CMP-01` — Unqualified enum `match` arms silently act as catch-all bindings at runtime (always executing arm 1), plus cross-enum constructor confusion and typo-suppressed exhaustiveness

- **Class:** `SOUND-FP` / `INCOMPLETE-SILENT`
- **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-eval/src/eval.rs:1962-1990` (`TopDecl::Enum` only defines the `Enum` map, never bare variant names)
  - `compiler/crates/proofoven-eval/src/eval.rs:3698-3707` (`match_pattern` for `Pattern::Ident`)
  - `compiler/crates/proofoven-eval/src/eval.rs:3737-3762` (`match_pattern` for `Pattern::Constructor` ignores `__enum`)
  - `compiler/crates/proofoven-ir/src/typecheck.rs:5296-5321` (`check_match_exhaustiveness`)
  - `compiler/crates/proofoven-syntax/src/parser.rs:6875-6880` (`parse_pattern` cannot parse `Enum.Variant(x)`)

```rust
// compiler/crates/proofoven-eval/src/eval.rs:3698-3707
Pattern::Ident(name) => {
    // If ident matches an existing nullary enum variant, compare equality!
    if let Some(existing) = self.lookup_var(name) {
        if is_enum_variant(&existing) {
            return Ok(values_equal(&existing, val));
        }
    }
    if name != "_" {
        bindings.push((name.clone(), val.clone()));
    }
    Ok(true)
}
// compiler/crates/proofoven-eval/src/eval.rs:3748-3750
let vname = m.get("__name").and_then(|v| v.as_str().ok()).unwrap_or("");
let full_match = vname == name || name.ends_with(&format!(".{vname}"));
```

```rust
// compiler/crates/proofoven-ir/src/typecheck.rs:5313-5319
Pattern::Ident(id) => {
    if all_variants.iter().any(|v| v == id) {
        covered.insert(id.clone());
    } else {
        has_catch_all = true;
    }
}
```

- **Observed vs. Expected:**
  1. **Unqualified nullary enum patterns always match arm 1:** `typecheck.rs:5313-5317` and `collect_scope_declared_names` (`typecheck.rs:8555-8558`) accept unqualified enum variant patterns (`Allow => ...`, `Deny => ...`) as exhaustive, type-checked `match` arms (`✓ OK`). However, `eval.rs:1962-1990` only binds `Auth` (containing `Auth.Allow`, `Auth.Deny`), never bare `Allow`/`Deny`. Consequently, `match_pattern` (`eval.rs:3699`) looks up `"Allow"` -> `None`, binds `"Allow"` as a local variable, and returns `Ok(true)` for **every** variant — so `decide(Auth.Deny)` returns `"ALLOWED"`.
  2. **Cross-enum constructor confusion & unparseable qualified constructors:** `parse_pattern` (`parser.rs:6875-6880`) parses `AuthStatus.Ok` as `Pattern::Field` and fails with `[E_SYN_UNEXPECTED_TOKEN] expected ':' or '{', found '('` on `AuthStatus.Ok(v)`. Users must write unqualified `Ok(v)`, and `eval.rs:3749` never checks `m.get("__enum")`, so `ParseStatus.Ok(42)` matches an `AuthStatus`-expecting `Ok(v)` arm.
  3. **Variant typo suppresses `E_TYPE_NON_EXHAUSTIVE_MATCH`:** Writing `Actve => ...` instead of `Active` sets `has_catch_all = true` (`typecheck.rs:5316`), suppressing the missing-arm error for `Revoked` while silently swallowing every unmatched value at runtime.
  4. **Local shadowing breaks matching & duplicate/unreachable arms silently pass:** `Init = 123` before `match s: Init => ...` causes `is_enum_variant(&123) == false`, turning `Init` into a catch-all (`decide(State.Revoked)` matches `Init`). Duplicate arms (`Color.Red` twice) and unreachable arms after `_` produce 0 errors and 0 warnings.
  - **Expected:** Either bind nullary variants or reject unqualified variant patterns statically; support `Enum.Variant(args)` in `parse_pattern` and verify `m.get("__enum")` in `eval.rs`; warn/error on identifier bindings that shadow or closely match enum variants, duplicate arms, and unreachable arms after catch-all.

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // enum_unqual_match.oven
  level L2
  enum Auth:
    Allow
    Deny

  fn decide(a: Auth) -> Str:
    match a:
      Allow => "ALLOWED"
      Deny => "DENIED"

  test "unqualified enum match ALWAYS takes first arm":
    r_deny = decide(Auth.Deny)
    assert(r_deny == "ALLOWED")
  ```
  - Command: `compiler/target/release/oven --format plain check enum_unqual_match.oven && compiler/target/release/oven --format plain test enum_unqual_match.oven`
  - Real output:
    - `check`: `rc=0`, `== ProofOven Check [✓ OK] ==`
    - `test`: `rc=0`, `== ProofOven Test [✓ 1 PASSED] ==` (confirming `decide(Auth.Deny) == "ALLOWED"`!)
  - Additional confirmed repros:
    - `match_typo.oven` (`Init => ...; Actve => ...`, missing `Revoked`): `oven --format plain check` -> `rc=0`, `== ProofOven Check [✓ OK] ==`.
    - `match_shadow.oven` (`Init = 123; match s: Init => ...; Revoked => ...`): `check rc=0`, `test rc=0` (`handle(State.Revoked)` takes the `Init` arm!).
    - `match_cross.oven` (`enum AuthStatus: Ok(Int); enum ParseStatus: Ok(Int); match x: Ok(v) => ...`): `check rc=0`, `test rc=0` (and `AuthStatus.Ok(v)` fails parsing with `expected ':' or '{', found '('`).
    - `match_dup.oven` (duplicate `Color.Red` + `Color.Blue` after `_`): `check rc=0`, `== ProofOven Check [✓ OK] ==`.
  - Control (`enum_qual_match.oven` using `Auth.Allow` / `Auth.Deny`): `oven --format plain test` -> `rc=0`, `decide(Auth.Allow) == "ALLOWED"` and `decide(Auth.Deny) == "DENIED"`.

- **Family Search:** Checked `parser.rs:6843-6900`, `typecheck.rs:4991-5350`, `eval.rs:1962-1990, 3691-3765`, and `vm.rs:1462` (VM falls back to tree-walker for `Stmt::Match`). The disconnect spans all three layers (parser, typechecker, evaluator).

- **Proposed Fix:**
  1. Extend `parse_pattern` (`parser.rs:6875`) to parse `Base.Variant(p1, ...)` into `Pattern::Constructor { name: format!("{base}.{field}"), args }`.
  2. In `eval.rs:3748-3750`, check both `__enum` (when qualified or when scrutinee type is known) and `__name`.
  3. Require qualified `Enum.Variant` patterns (or resolve unqualified variant patterns in `Pattern::Ident` against `self.enums` rather than local variable lookup) and reject/warn on misspelled catch-all idents, shadowed variants, duplicate arms, and unreachable arms in `typecheck.rs:check_match_exhaustiveness`.

---

### `R2-CMP-02` — 4-site Parser Infinite Loop + Unbounded Memory Growth on stray `}` in indented `struct`, `enum`, and `state:` blocks

- **Class:** `ROBUSTNESS`
- **Severity:** **CRITICAL** (DoS hang + OOM across `check`, `bake`, `fmt`, and `lsp` on a 2-line malformed input)
- **Locations:**
  - `compiler/crates/proofoven-syntax/src/parser.rs:325-339` (`sync_to_next_stmt`)
  - `compiler/crates/proofoven-syntax/src/parser.rs:1063-1073` (`parse_struct_decl`)
  - `compiler/crates/proofoven-syntax/src/parser.rs:1120-1129` (`parse_enum_decl`)
  - `compiler/crates/proofoven-syntax/src/parser.rs:3387-3397` (`parse_state_block`, called by `protocol` and `functionality`)

```rust
// compiler/crates/proofoven-syntax/src/parser.rs:325-339
fn sync_to_next_stmt(&mut self) {
    while !self.is_eof() {
        match self.peek().kind {
            TokenKind::Newline | TokenKind::Semicolon => {
                self.advance();
                break;
            }
            TokenKind::Dedent | TokenKind::RBrace => break,
            _ => { self.advance(); }
        }
    }
}

// compiler/crates/proofoven-syntax/src/parser.rs:1063-1073
while !self.check(&TokenKind::Dedent) && !self.is_eof() {
    if let Some(fname) = self.expect_ident("field name") {
        self.expect(TokenKind::Colon, "':'");
        let fty = self.parse_type();
        fields.push((fname.node, fty));
    } else {
        self.sync_to_next_stmt();
    }
    self.eat(&TokenKind::Comma);
    self.eat_stmt_end();
}
```

- **Observed vs. Expected:** `sync_to_next_stmt()` stops at `TokenKind::RBrace` without advancing. Inside indented (`:`) blocks for `struct`, `enum`, and `protocol`/`functionality` `state:`, the loop condition checks only `!self.check(&TokenKind::Dedent) && !self.is_eof()`. When a stray `}` appears, `expect_ident` emits a `ParseError` and returns `None`, `sync_to_next_stmt()` immediately breaks without advancing `self.pos`, and the loop repeats forever allocating `ParseError`s at 100% CPU until OOM. Expected: emit a parse error, advance at least one token per iteration, and terminate in milliseconds.

- **Minimal Repros, Command, Real Output & Control:**
  ```oven
  // struct_rbrace_min.oven
  struct P:
    y: I}
  ```
  - Command: `timeout 2 compiler/target/release/oven --format plain check struct_rbrace_min.oven`
  - Real output:
    - `struct P:\n  y: I}` -> **HUNG >11.0s** (killed by timeout; infinite loop).
    - `enum E:\n  A}` -> **HUNG >2.0s** (infinite loop).
    - `protocol P:\n  parties: A, B\n  state:\n    x = 1}` -> **HUNG >2.0s** (infinite loop).
    - `functionality F:\n  parties: A, B\n  state:\n    x = 1}` -> **HUNG >2.0s** (infinite loop).
  - Control: `struct P:\n  y: I]` (stray `]` instead of `}`) -> `rc=1` in `0.01s`.

- **Family Search:** Grepped all `sync_to_next_stmt` call sites (`parser.rs:127, 1069, 1124, 3393`) and fuzzed all 24 `while !self.check(&TokenKind::Dedent)` loops in `parser.rs` with 11 stray tokens (`}`, `)`, `]`, `:`, `;`, `,`, `=>`, `|`, `@`, `x: I}`, `A}`) across 29 constructs (319 cases total). Only the 3 `sync_to_next_stmt`-based indented loops (`struct`, `enum`, `state:`) hung; all other 26 constructs terminated in ~0.01s.

- **Proposed Fix:** Add a mandatory progress guard (`let before = self.pos; ... if self.pos == before { self.advance(); }`) to every parser recovery loop (`parse_struct_decl`, `parse_enum_decl`, `parse_state_block`, and audit all 24 `Dedent` loops), or have `sync_to_next_stmt` consume `RBrace` when `!self.in_braced_block`.

---

### `R2-CMP-03` — `ProofOven.kitchen` allows `target_bits = 0` to mark Shor-broken schemes `✓ MEETS TARGET`, ignores `[project] level = "L3"` without `--profile`, silently ignores unknown TOML keys, and leaves 9 manifest settings dead

- **Class:** `FAIL-OPEN` / `SOUND-FP`
- **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/kitchen.rs:24-160` (all 10 manifest structs use `#[serde(default)]` with NO `#[serde(deny_unknown_fields)]`, and `target_bits: Option<u32>` has no lower-bound check)
  - `compiler/crates/proofoven-cli/src/lib.rs:889-895` (`resolved.level` gated on `resolved.profile_name.is_some()`)
  - `compiler/crates/proofoven-cli/src/lib.rs:907, 968` (`eff_target_bits = target_bits.unwrap_or(resolved.target_bits as f64)`)

```rust
// compiler/crates/proofoven-cli/src/lib.rs:889-895
let eff_level = level.as_deref().or_else(|| {
    if resolved.profile_name.is_some() {
        resolved.level.as_deref()
    } else {
        None
    }
});
```

- **Observed vs. Expected:**
  1. **`target_bits = 0` turns Shor-broken `rsa-1024` into `✓ MEETS TARGET` (`rc=0`):** Setting `[security] target_bits = 0` and `quantum = true` in `ProofOven.kitchen` causes `oven estimate --scheme rsa-1024` (`0.0 b` quantum security due to Shor's algorithm) to return `✓ MEETS TARGET` with exit code `0`. Spec §2 Principle 1 & 6 require failing closed on degenerate/zero security targets.
  2. **`[project] level = "L3"` silently ignored unless `--profile` is passed:** A project setting `[project] level = "L3"` in `ProofOven.kitchen` (without `--profile`) still bakes an `L1` file at `Level: L1` because `lib.rs:890` checks `if resolved.profile_name.is_some()`.
  3. **Unknown / misspelled keys silently ignored:** `[security] target_bit = 256`, `strict_mode = true`, `[secuity] quantum = true`, and `unknown_key = 123` parse with 0 errors and 0 warnings, silently reverting to defaults (e.g., `strict = false`, `quantum = false`, `target_bits = 128`).
  4. **9 parsed `ResolvedConfig` fields are dead code:** Grepping `resolved.` across `compiler/crates/proofoven-cli/src/` shows `falsify_budget_secs`, `threads`, `ascii_only`, `require_domain_sep`, `warn_bigo_mismatch`, `solver_timeout_secs`, `solver_max_memory_mib`, `solver_cache`, and `[cook.bin]`/`[cook.lean]` options (except `bin.out_dir`) are **never read anywhere** despite being generated by `oven init` into every new `ProofOven.kitchen`!

- **Minimal Repros, Commands, Real Outputs & Controls:**
  1. `zero.kitchen`: `[project]\nname = "z"\n[security]\ntarget_bits = 0\nquantum = true`
     - Command: `compiler/target/release/oven --format plain --manifest zero.kitchen estimate --scheme rsa-1024`
     - Real output (`rc=0`):
       ```
       == ProofOven PQC & Classical Security Estimator [✓ MEETS TARGET] ==
       Scheme     rsa-1024  (family: RSA/GNFS)
       Security   80.0 b classical / 0.0 b quantum  ·  Target: 0.0 b (br-fixed)
       Bottleneck Shor's algorithm  ·  Status: ✓ MEETS TARGET
       ```
     - Control (without `target_bits = 0`, default 128 b): `rc=4` (`⚠ BURNT (WEAK)`).
  2. `proj_l3.kitchen`: `[project]\nname = "k"\nlevel = "L3"\nunknown_key = 123\n[security]\ntarget_bit = 256\nstrict_mode = true\n[secuity]\nquantum = true`
     - Command: `compiler/target/release/oven --format plain --manifest proj_l3.kitchen bake l1.oven --no-lean`
     - Real output (`rc=0`, 0 manifest errors/warnings):
       ```
       Target   .../l1.oven  ·  Level: L1  ·  Metric: br-fixed  ·  Target: 128.0 b
       ```
     - Control (`--profile ci` with `[profile.ci] level = "L3"`): prints `Level: L3`.

- **Family Search:** Checked all 10 structs in `kitchen.rs` (none have `deny_unknown_fields`) and all references to `resolved.` across `compiler/crates/proofoven-cli/src/`. Also verified clean defenses: `--level L0` and `[profile.low] level = "L0"` CANNOT downgrade a `level L3` file (`bake.rs:212-215`), and `property_trials = 0` still executes 1 trial (`rc=1`).

- **Proposed Fix:** Add `#[serde(deny_unknown_fields)]` to all `KitchenManifest` structs; reject `target_bits == 0` (or `< minimum threshold`, e.g., `80` without explicit `--allow-toy-target`); honor `[project] level` in `bake`/`check`/`lint` (raise-only, never lower); wire or remove/warn on unimplemented manifest keys (`falsify_budget_secs`, `solver_timeout_secs`, `require_domain_sep`, etc.).

---

### `R2-CMP-04` — `oven --format sarif attack` silently drops ALL findings (`results: []`) while exiting `5` (`BURNT`) on `equiv`, `zk`, `plugin`, `ac4`, and concrete audit attacks

- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **CRITICAL** (CI security scanners consuming SARIF see 0 alerts on `BURNT` attacks)
- **Location:** `compiler/crates/proofoven-cli/src/bake.rs:7242-7248`

```rust
// compiler/crates/proofoven-cli/src/bake.rs:7242-7248
if cfg.is_sarif() {
    if let (Some(l), Some(r)) = (&loaded, &report) {
        cfg.print_json(&build_sarif("attack", &l.path, &l.source, &r.diagnostics));
    } else {
        cfg.print_json(&build_sarif("attack", "<pillar-audit>", "", &[]));
    }
    return exit_code;
}
```

- **Observed vs. Expected:** `cmd_attack`'s SARIF branch only serializes `r.diagnostics` from the L1 falsifier `report`, completely ignoring `plugin_report`, `ac4_reports`, `equiv_results`, `file_concrete_audit`, `sym_engines_report`, `nt_probe`, and `loaded.diagnostics`. When running `--pillar equiv`, `--pillar zk`, `--pillar ros`, `--plugin ...`, or any file whose break comes from `trace_equiv` or a plugin detector, `report` is `None` (or has 0 diagnostics), so SARIF outputs `"results": []` even while returning `exit_code = 5` (`BURNT`). Expected: every attack finding that causes a non-zero exit code / `BURNT` verdict must appear as an `"error"` result in SARIF.

- **Minimal Repros, Commands, Real Outputs & Controls:**
  1. `equiv_leak.oven`:
     ```oven
     level L2
     protocol Leak():
       parties: A, B
       round 1:
         A -> B: diff(0, 1)
     ```
     - Command: `compiler/target/release/oven --format sarif attack --pillar equiv equiv_leak.oven`
     - Real output: `rc=5`, valid SARIF 2.1.0 with `runs[0].results = []` (`0` results).
     - Control (`--format json`): `rc=5`, `"ok": false`, `trace_equiv[0].status == "distinguished"` (`StaticEquivalence` break).
  2. Existing repo fixture `tests/phase03b/zk_underconstrained.oven`:
     - Command: `compiler/target/release/oven --format sarif attack --pillar zk tests/phase03b/zk_underconstrained.oven`
     - Real output: `rc=5`, valid SARIF 2.1.0 with `runs[0].results = []` (`0` results).
     - Control (`--format json`): `rc=5`, `"ok": false`, `plugin_audit.findings` has **6 findings** (`E_ZK_UNCONSTRAINED_WITNESS`, `E_ZK_UNDERDETERMINED_SYSTEM`, etc.).

- **Family Search:** Checked all `is_sarif()` sites across `compiler/crates/proofoven-cli/src/` (see also `R2-CMP-05` and `R2-CMP-11`). Also note `bake.rs:4525-4542` (Stage 2 falsifier `BURNT`): the JSON branch emits `"diagnostics": analysis.diagnostics` (dropping `loaded.diagnostics` and `infoflow_diags`), whereas the SARIF branch merges all three.

- **Proposed Fix:** Collect unified `DiagnosticEnvelope`s from all active attack pillars (`report`, `plugin_report`, `ac4_reports`, `equiv_results`, `file_concrete_audit`, `bv_probe`, `sym_engines_report`, `nt_probe`) into one `all_diags` vector before emitting SARIF/JSON/plain output, asserting that whenever `exit_code != 0`, SARIF `results` is non-empty.

---

### `R2-CMP-05` — `oven --format json estimate` outputs `"ok": true` alongside `exit_code: 3` and `verdict: "Underbaked"`, while `--format sarif estimate` emits empty `results: []`

- **Class:** `SOUND-FP` / `MAPPING-WRONG`
- **Severity:** **CRITICAL**
- **Location:** `compiler/crates/proofoven-cli/src/estimate.rs:1063-1096`

```rust
// compiler/crates/proofoven-cli/src/estimate.rs:1063-1096
if cfg.is_sarif() {
    let mut diags = Vec::new();
    for est in &estimates {
        if est.regime != SecurityRegime::PerfectIT
            && est.overall_provable_bits + 1e-6 < est.target_bits
        { ... diags.push(d); }
    }
    cfg.print_json(&build_sarif("estimate", &loaded.path, &loaded.source, &diags));
    return exit_code;
}

if cfg.is_json() {
    cfg.print_json(&serde_json::json!({
        "ok": !any_weak,
        "status": est_status,
        "verdict": est_problem,
        "exit_code": exit_code,
```

- **Observed vs. Expected:**
  1. JSON sets `"ok": !any_weak` instead of `"ok": exit_code == 0`, completely ignoring `estimator_error_verdict` (`E_PROVER_UNKNOWN_ASSUMPTION`, broken assumption errors, etc.). When `any_weak == false` (e.g., `target_bits = 0` or a second assumption meets target while another errors), JSON emits `"ok": true` while `exit_code` is `3` and `verdict` is `"Underbaked"`.
  2. SARIF constructs `diags` solely from `est.overall_provable_bits < est.target_bits`, dropping `all_diags` completely — so `E_PROVER_UNKNOWN_ASSUMPTION` and all other estimator errors are omitted (`results: []`).
  - Expected: `"ok"` must equal `exit_code == 0 && estimator_error_verdict.is_none() && !any_weak`, and SARIF must include `all_diags`.

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // est_ok_bug.oven
  level L2
  game Real:
    x <-$ Bits(128)
    return x
  game Ideal:
    x <-$ Bits(128)
    return x
  theorem T
    assuming FAKE_NONEXISTENT_ASSUMPTION(G)
    claim: Real ~=_c Ideal
    bound: Adv(FAKE_NONEXISTENT_ASSUMPTION(G))
  proof:
    Real ~> Ideal by canonicalize
  ```
  - Command (JSON): `compiler/target/release/oven --format json estimate --target-bits 0 est_ok_bug.oven`
  - Real output: `rc=3`, JSON contains `"ok": true`, `"status": "BelowTarget"`, `"verdict": "Underbaked"`, `"exit_code": 3`.
  - Command (SARIF): `compiler/target/release/oven --format sarif estimate --target-bits 0 est_ok_bug.oven`
  - Real output: `rc=3`, `runs[0].results = []` (`0` results).
  - Control (`--target-bits 128`): `rc=3`, JSON has `"ok": false` (only because `0.0 < 128.0` sets `any_weak = true`), and SARIF still drops `E_PROVER_UNKNOWN_ASSUMPTION` (emitting only synthetic `E_COMPLEX_BELOW_TARGET`).

- **Family Search:** Checked `cmd_estimate`, `cmd_estimate_scheme`, `cmd_estimate_family` in `estimate.rs` (`scheme` and `family` don't even handle `--format sarif`; see `R2-CMP-11`).

- **Proposed Fix:** Set `"ok": exit_code == 0` in `estimate.rs:1093`, and merge `all_diags` (deduplicated) into the SARIF `diags` vector in `estimate.rs:1064-1088`.

---

### `R2-CMP-06` — `oven --format json compile` reports `"ok": true, "verdict": "Baked"` (`rc=0`) on files with `Severity::Error` + `Burnt` diagnostics

- **Class:** `SOUND-FP` / `MAPPING-WRONG`
- **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-cli/src/compile.rs:556-565, 618-633, 661-670`

```rust
// compiler/crates/proofoven-cli/src/compile.rs:556-565, 618-623
let raw_errors: Vec<_> = loaded
    .diagnostics
    .iter()
    .filter(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw)
    .collect();
...
let ok = raw_errors.is_empty();
let verdict = if ok {
    OvenVerdict::Baked
} else {
    OvenVerdict::Raw
};
```

- **Observed vs. Expected:** `cmd_compile` only considers `Severity::Error` diagnostics whose `verdict_impact == OvenVerdict::Raw` to be compile failures. Any static security error with `verdict_impact == Burnt` (e.g., `E_TYPE_NONCE_REUSE`) or `Underbaked` is counted in `other_err_count`, yet `ok` is `true`, exit code is `0`, plain mode prints `✓ COMPILED (1 errors, 0 warnings)`, and JSON emits **`"ok": true, "verdict": "Baked"`** — directly violating `common.rs:365` ("`✓ BAKED` is reserved for `oven bake`") and Spec §1.

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // nonce_reuse.oven
  level L2
  import std.crypto.AES_GCM
  fn bad_enc(k: Bits(128), m1: Bytes, m2: Bytes) -> (Bytes, Bytes):
    n <-$ Bits(96)
    c1 = AES_GCM.encrypt(k, n, m1, hex"")
    c2 = AES_GCM.encrypt(k, n, m2, hex"")
    return (c1, c2)
  ```
  - Command: `compiler/target/release/oven --format json compile nonce_reuse.oven`
  - Real output (`rc=0`): `"ok": true`, `"verdict": "Baked"`, while `diagnostics` contains `[("E_TYPE_NONCE_REUSE", "Error", "Burnt")]`. Plain mode prints `Status      ✓ COMPILED (1 errors, 0 warnings)`.
  - Control: `compiler/target/release/oven --format plain check nonce_reuse.oven` -> `rc=5`, `== ProofOven Check [🔥 BURNT] ==`.

- **Family Search:** `cmd_check` and `cmd_lint` were already migrated to `CheckStatus` + `problem_verdict` (`common.rs:363-395`), leaving `cmd_compile` as the holdout emitting `OvenVerdict::Baked` on non-certifying runs and ignoring non-`Raw` errors.

- **Proposed Fix:** Use `CheckStatus` + `problem_verdict(worst_diagnostic_verdict(&loaded.diagnostics))` in `cmd_compile` (never emit `OvenVerdict::Baked`), fail with non-zero exit code on ANY `Severity::Error`, and support `--format sarif`.

---

### `R2-CMP-07` — Local `module std:` and `import <mod> as std` / `as AES_GCM` silently shadow `std.*` stdlib namespaces and primitives

- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/typecheck.rs:8500-8525` (`collect_scope_declared_names` allows `module std:` and import aliases overwriting `std` / stdlib primitives)
  - `compiler/crates/proofoven-eval/src/eval.rs:2905-2913` (`eval_import_item` unconditionally overwrites `self.modules` and `self.define_local(ns_name, ...)`)

```rust
// compiler/crates/proofoven-eval/src/eval.rs:2905-2913
let ns_name = item.alias.clone().or_else(|| item.path.last().cloned()).unwrap_or_default();
let mut builder = NamespaceBuilder::module(&ns_name);
builder.insert_exports(exports);
let mmap = builder.build();
self.modules.insert(ns_name.clone(), mmap.clone());
self.define_local(ns_name, Value::Map(mmap));
```

- **Observed vs. Expected:** A file can declare `module std:` (or `import evil as std`, or `import evil_aes as AES_GCM` after `import std.crypto.AES_GCM`) and completely replace `std.crypto.AES_GCM` or `std.hash.SHA256` with a dummy function returning plaintext `m` or `hex"00"` without a single warning or error from `oven check`. Even worse, when `ShadowCipher` calls the shadowed `std.crypto.AES_GCM.encrypt` (returning plaintext `m` verbatim, verified by `oven test`), `oven attack` reports `NO ATTACK FOUND WITHIN MODEL` (`rc=0`). Expected: `std` must be a reserved namespace that cannot be shadowed by `module std:` or `import ... as std`, and rebinding an imported `std.*` symbol (`import std.crypto.AES_GCM` then `import evil as AES_GCM`) must be a static duplicate-binding error.

- **Minimal Repros, Commands, Real Outputs & Controls:**
  1. `shadow_std_bake.oven`:
     ```oven
     level L2
     module std:
       module crypto:
         module AES_GCM:
           fn encrypt(k: Bits(128), n: Bits(96), m: Bits(128), ad: Bytes) -> Bytes:
             return m
           fn decrypt(k: Bits(128), n: Bits(96), c: Bytes, ad: Bytes) -> Bytes:
             return c

     scheme ShadowCipher is SymEnc:
       encrypt(k: Bits(128), m: Bits(128)) -> Bytes:
         n <-$ Bits(96)
         return std.crypto.AES_GCM.encrypt(k, n, m, hex"")
       decrypt(k: Bits(128), c: Bytes) -> Bytes:
         return std.crypto.AES_GCM.decrypt(k, 0:96, c, hex"")

     test "shadow actually runs":
       ct = ShadowCipher.encrypt(0:128, 42:128)
       assert(ct == 42:128)
     ```
     - Commands & real outputs:
       - `oven --format plain check shadow_std_bake.oven` -> `rc=0` (`✓ OK`)
       - `oven --format plain test shadow_std_bake.oven` -> `rc=0` (`✓ 2 PASSED` — `ShadowCipher.encrypt` returns plaintext `42:128`!)
       - `oven --format plain attack shadow_std_bake.oven` -> `rc=0` (`NO ATTACK FOUND WITHIN MODEL`)
  2. `shadow_aes_import.oven` (`import std.crypto.AES_GCM` + `import evil_aes as AES_GCM`):
     - `oven --format plain check` -> `rc=0` (`✓ OK`), `oven --format plain test` -> `rc=0` (`✓ 1 PASSED`, `AES_GCM.encrypt(..., hex"deadbeef", hex"") == hex"deadbeef"`).
  - Control: removing `module std:` / `import evil_aes as AES_GCM` causes `AES_GCM.encrypt` to return real authenticated ciphertext (`ct != hex"deadbeef"`).

- **Family Search:** Checked `module std:`, `import evil as std`, `import evil as AES_GCM`, and local `fn SHA256(...)`. Local `fn SHA256` fails to override the `import std.hash.SHA256` runtime binding (`test rc=1`), but `module std:`, `import ... as std`, and `import ... as AES_GCM` all succeed silently.

- **Proposed Fix:** Reserve the `std` root identifier against `TopDecl::Module`, `TopDecl::Scheme`, `TopDecl::Fn`, and `ImportItem.alias` (`E_SHADOW_RESERVED_STD`), and reject duplicate bindings in the same scope when an import alias collides with an existing import or declaration.

---

### `R2-CMP-08` — Non-`std` file imports are never validated statically at L0–L3; missing modules and circular imports pass `oven check` and `oven bake`

- **Class:** `INCOMPLETE-SILENT` / `FAIL-OPEN`
- **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-ir/src/typecheck.rs:8366-8375, 8500-8512`

```rust
// compiler/crates/proofoven-ir/src/typecheck.rs:8366-8375
fn validate_single_import(
    imp: &ImportItem,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if imp.path.first().map(String::as_str) != Some("std") {
        // Non-std file imports are resolved relative to workspace/search_dirs by proofoven-eval/cli.
        return;
    }
```

- **Observed vs. Expected:** `validate_single_import` immediately returns for any non-`std` import, while `collect_scope_declared_names` (`typecheck.rs:8500-8512`) unconditionally registers the imported module/group names into `base_globals`. Therefore, at ALL rigor levels `L0`..`L3`:
  - `import totally_nonexistent_module` and `import nonexistent_pkg.{FakeCipher, FakeHash}` pass `oven check` (`✓ OK`, `rc=0`) AND `oven bake` (`rc=0`), and calls to `FakeCipher(x)` never trigger `E_NAME_UNDEFINED`.
  - Self-imports (`import self_imp`) and mutual circular imports (`cyc_a` <-> `cyc_b`) pass `oven check` (`✓ OK`, `rc=0`), failing only later if `oven roast`/`test` is invoked.
  - Expected: Resolve non-`std` imports against the file's directory and `ProofOven.kitchen` `src_dirs` during `check`/`lint`/`bake` (at least at L1–L3), emitting `E_IMPORT_NOT_FOUND` for missing files/symbols and `E_IMPORT_CYCLE` for circular graphs.

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // missing_imp_L3.oven
  level L3
  import totally_nonexistent_module
  import nonexistent_pkg.{FakeCipher, FakeHash}
  fn f(x: Int) -> Int:
    return FakeCipher(x)
  ```
  - Command: `compiler/target/release/oven --format plain check missing_imp_L3.oven && compiler/target/release/oven --format plain bake --no-lean missing_imp_L3.oven`
  - Real output: `check rc=0` (`✓ OK`), `bake rc=0` (`○ NO CLAIMS`) — reproduced identically for `L0`, `L1`, `L2`, and `L3`.
  - Control: `import std.nonexistent.Foo` -> `check rc=1` (`E_IMPORT_NOT_FOUND`).

- **Family Search:** Checked `compile.rs`, `bake.rs`, `lsp.rs`, and `typecheck.rs`. Because `parse_and_lower_file` passes only the `SourceFile` AST (without base directory or search paths) into `lower_and_check`, none of the static commands (`check`, `lint`, `compile`, `bake`, `lsp`) ever resolve non-`std` imports.

- **Proposed Fix:** Pass module search roots (`file.parent()` + `ProofOven.kitchen` `src_dirs`) into a shared static import resolver called before typechecking in `check`/`lint`/`compile`/`bake`/`lsp`, validating existence, exported symbols, and acyclicity (fail-closed at L1–L3).

---

### `R2-CMP-09` — `oven lsp` panics (`rc=101`) on `textDocument/inlayHint` for any file containing non-ASCII UTF-8 outside strings or `//` comments

- **Class:** `ROBUSTNESS`
- **Severity:** **HIGH** (live server crash on valid ProofOven files with Greek symbols like `λ`, `α`, `δ`, or Unicode block comments `/* λ */`)
- **Location:** `compiler/crates/proofoven-cli/src/lsp.rs:1333-1415` (`collect_inlay_hints`, crash at line 1385)

```rust
// compiler/crates/proofoven-cli/src/lsp.rs:1385, 1413
let rest = &line[i..];
...
if !matched {
    i += 1;
}
```

- **Observed vs. Expected:** `collect_inlay_hints` iterates byte index `i` over `line.as_bytes()`, advancing `i += 1` whenever no ASCII symbol/word matches. On any multibyte UTF-8 character (e.g., `/* λ */` or Greek identifier `λ`), `i += 1` lands inside the UTF-8 sequence, and the next iteration's `&line[i..]` panics immediately (`byte index X is not a char boundary`), killing the LSP server process (`rc=101`). Expected: advance by `ch.len_utf8()` and report LSP UTF-16 character columns.

- **Minimal Repro, Command, Real Output & Control:**
  - Document opened via `textDocument/didOpen`:
    ```oven
    level L1
    // comment
    fn f(x: Int) -> Int:
      /* λ */ return x + 1
    ```
  - Followed by `textDocument/inlayHint` over lines `0..10` piped into `compiler/target/release/oven lsp`.
  - Real output (`rc=101`):
    ```
    thread 'main' panicked at crates/proofoven-cli/src/lsp.rs:1385:29:
    start byte index 6 is not a char boundary; it is inside 'λ' (bytes 5..7 of string)
    ```
  - Control: replacing `/* λ */` with `/* x */` -> `oven lsp` exits cleanly (`rc=0`) with valid JSON-RPC response.

- **Family Search:** Audited all string-slicing loops in `lsp.rs`, `sarif.rs`, `render.rs`, and `fmt.rs`. Found two companion UTF-8 bugs in `lsp.rs` (see `R2-CMP-10`). `fmt.rs` uses `ch.len_utf8()` cleanly and did not panic across 306 fuzz inputs.

- **Proposed Fix:** Iterate using `line.char_indices()` (advancing by `ch.len_utf8()`), skip block comments `/* ... */` as well as `//`, and compute LSP `character` positions in UTF-16 code units (`ch.len_utf16()`).

---

### `R2-CMP-10` — `oven lsp` UTF-8 comment mojibake in `codeAction`, broken UTF-8 `hover` positions, and missing `validate_claim_notion_resolution` in both `oven lsp` and `oven lint`

- **Class:** `ROBUSTNESS` / `DRIFT`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/lsp.rs:1593-1599` (`replace_body_sibling_refs` pushes `b as char` in `//` comments)
  - `compiler/crates/proofoven-cli/src/lsp.rs:212-238` (`qualified_ident_at_position` indexes `target_line.as_bytes()` by LSP character offset)
  - `compiler/crates/proofoven-cli/src/lsp.rs:146-158` (`span_to_lsp_range` adds byte length `span.end - span.start` to `start_col` on `start_line`)
  - `compiler/crates/proofoven-cli/src/lsp.rs:180-183` (`analyze_for_lsp`) & `compiler/crates/proofoven-cli/src/compile.rs:1004-1009` (`cmd_lint`) omit `validate_claim_notion_resolution`

```rust
// compiler/crates/proofoven-cli/src/lsp.rs:1593-1599
if in_line_comment {
    out.push(b as char);
    if b == b'\n' { in_line_comment = false; }
    i += 1;
    continue;
}
```

- **Observed vs. Expected:**
  1. **UTF-8 mojibake corruption on `textDocument/codeAction`:** Triggering `"Group into scheme Toy"` on `fn toy_encrypt` containing `// λ-security comment` corrupts the comment into `// Î»-security comment` (each UTF-8 byte `0xCE 0xBB` is cast to Latin-1 `char`).
  2. **Broken `hover` after multibyte UTF-8:** On `  s = "λλλλ" + SHA256(hex"00")`, hovering at UTF-16 character `15` (`'S'` of `SHA256`) returns `"result": null` because `qualified_ident_at_position` indexes raw bytes (`bytes[15]` is inside `"λλλλ"`).
  3. **Diagnostic drift in `oven lsp` AND `oven lint`:** On a file with `claim: S is TOTALLY_FAKE_NOTION`, `oven check` rejects it (`rc=3`, `◔ UNDERBAKED`, 1 error via `validate_claim_notion_resolution`), whereas `oven lsp` (`publishDiagnostics`) reports **0 errors** (only warnings) and `oven lint` reports `rc=0` (`⚠ 4 WARNINGS`).

- **Minimal Repros, Commands, Real Outputs & Controls:**
  1. `codeAction` on `// λ-security comment`: `oven lsp` returns `"newText": "scheme Toy:\n  fn encrypt(pt: Int, k: Int) -> Int:\n    // Î»-security comment\n..."`.
  2. `hover` at `{line: 3, character: 15}`:
     - UTF-8 line `  s = "λλλλ" + SHA256(hex"00")` -> `{"id":2,"jsonrpc":"2.0","result":null}`.
     - ASCII control `  s = "aaaa" + SHA256(hex"00")` -> `{"id":2,"jsonrpc":"2.0","result":{"contents":{"kind":"markdown","value":"### `SHA256` (*Cryptographic Hash · Stdlib Primitive*)..."}}}`.
  3. Unknown notion `unk_notion.oven`:
     - `oven --format plain check unk_notion.oven` -> `rc=3`, `== ProofOven Check [◔ UNDERBAKED] ==` (`1 error(s), 4 warning(s)`).
     - `oven --format plain lint unk_notion.oven` -> `rc=0`, `== ProofOven Lint [⚠ 4 WARNINGS] ==` (`0 error(s)`).
     - `oven lsp` `didOpen` -> `publishDiagnostics` emits only the 4 `severity: 2` warnings (`0` errors).

- **Family Search:** Checked `sarif.rs:10-25` as well: `span_to_region` has the same byte-length-as-column bug (`startColumn + (span.end - span.start)`) on multiline and multibyte spans.

- **Proposed Fix:** Decode `char`s with `ch.len_utf8()` in `replace_body_sibling_refs`; convert LSP UTF-16 positions to byte offsets via a shared UTF-16 helper in `lsp.rs`; compute multiline end `(line, col)` properly in `span_to_lsp_range` and `sarif::span_to_region`; factor a single `run_static_checks()` pipeline (including `validate_claim_notion_resolution` and `validate_oven_plugins`) shared by `check`, `lint`, `bake`, and `lsp`.

---

### `R2-CMP-11` — Global `--format sarif` emits invalid non-JSON box-drawing text on 6+ subcommands

- **Class:** `DRIFT` / `ROBUSTNESS`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/lib.rs:97` (`--format` with `sarif` declared `global = true` for all subcommands)
  - `compiler/crates/proofoven-cli/src/bake.rs:9158` (`cmd_verify_cert` ignores `cfg.is_sarif()`)
  - `compiler/crates/proofoven-cli/src/compile.rs:618` (`cmd_compile` ignores `cfg.is_sarif()`)
  - `compiler/crates/proofoven-cli/src/estimate.rs` (`cmd_estimate_scheme` and `cmd_estimate_family` ignore `cfg.is_sarif()`)
  - `compiler/crates/proofoven-cli/src/roast.rs` (`cmd_test`) & `compiler/crates/proofoven-cli/src/artifact.rs` (`cmd_verify_artifact`) ignore `cfg.is_sarif()`

- **Observed vs. Expected:** Passing the documented global flag `--format sarif` to `verify-cert`, `compile`, `estimate --scheme`, `estimate --family`, `test`, or `verify-artifact` prints UTF-8 box-drawing rich UI cards (`╭─ ProofOven ...`) to stdout, which fail JSON/SARIF parsing at byte 0. Expected: either emit valid SARIF 2.1.0 across all diagnostic-producing subcommands or fail explicitly with a CLI error for unsupported subcommands rather than silently dumping non-JSON text.

- **Minimal Repros, Commands, Real Outputs & Control:**
  - `compiler/target/release/oven --format sarif verify-cert bad_cert.json` -> `rc=1`, stdout begins `╭─ ProofOven Verify-Cert ──────── ✗ REJECTED ─╮` (not JSON!).
  - `compiler/target/release/oven --format sarif compile simple_err.oven` -> `rc=1`, stdout begins `╭─ ProofOven Compile ────────` (not JSON!).
  - `compiler/target/release/oven --format sarif estimate --scheme rsa-1024` -> `rc=4`, stdout begins `╭─ ProofOven PQC & Classical Security Estimator ────` (not JSON!).
  - `compiler/target/release/oven --format sarif verify-artifact --no-lean simple_err.oven` -> `rc=1`, stdout begins `╭─ ProofOven Conference Artifact Verification ────` (not JSON!).
  - Control: `compiler/target/release/oven --format sarif check simple_err.oven` -> `rc=1`, valid SARIF 2.1.0 JSON (`results: 1`).

- **Family Search:** Tested 13 subcommand/flag combinations with `--format sarif`; only `check`, `lint`, `bake`, file-mode `estimate`, and file-mode `attack` emit SARIF (and `attack`/`estimate` drop diagnostics per `R2-CMP-04`/`R2-CMP-05`).

- **Proposed Fix:** Implement `cfg.is_sarif()` handlers in `verify-cert`, `compile`, `estimate --scheme/--family`, `test`, and `verify-artifact`, and reject `--format sarif` explicitly on purely non-diagnostic commands (e.g., `repl`, `completions`).

---

### `R2-CMP-12` — `oven init` scaffolds broken starter projects for 2 of 4 templates (`zkp` fails to parse; `cipher` fails `oven test`)

- **Class:** `DRIFT` / `ROBUSTNESS`
- **Severity:** **HIGH**
- **Location:** `compiler/crates/proofoven-cli/src/compile.rs:101-125`

```rust
// compiler/crates/proofoven-cli/src/compile.rs:101-125
"cipher" => format!(r#"// {name} — ProofOven symmetric cipher starter
level L1

fn xor_enc(pt: Z_256[*], key: Z_256[*]) -> Z_256[*]:
  [ pt[i] ^ key[i % len(key)] | i in 0..len(pt) ]
...
"#),
"zkp" => format!(r#"// {name} — ProofOven zk_tx starter
level L1
import std.hash.SHA256

zk_tx {safe_ident}_Transfer(pub commitment: Bits(256); priv preimage: Bits(256)):
  require SHA256(preimage) == commitment
...
"#),
```

- **Observed vs. Expected:**
  1. **`oven init <dir> --template zkp`** emits invalid syntax (`pub commitment: Bits(256); priv preimage: Bits(256)` with a trailing `:`), failing `oven check`, `oven lint`, and `oven test` immediately with `✗ RAW` (`rc=1`, `[E_SYN_UNEXPECTED_TOKEN] expected ')', found identifier`).
  2. **`oven init <dir> --template cipher`** uses `^` on `Z_256[*]` (which is modular exponentiation, not XOR!), so `xor_enc(xor_enc(pt, k), k) == pt` fails `oven test` (`rc=1`, `✗ 1 FAILED`, `assertion failed: xor must invert itself`).
  - Expected: Every built-in `oven init` template must parse cleanly and pass `oven check`, `oven lint --deny-warnings`, and `oven test` out of the box.

- **Minimal Repros, Commands, Real Outputs & Controls:**
  - `compiler/target/release/oven --format plain init /tmp/po-init-zkp --template zkp && compiler/target/release/oven --format plain check /tmp/po-init-zkp/po-init-zkp.oven`
    - Real output: `rc=1`, `[E_SYN_UNEXPECTED_TOKEN] expected ')', found identifier` on line 5 (`zk_tx ..._Transfer(pub commitment: Bits(256); priv ...)`).
  - `compiler/target/release/oven --format plain init /tmp/po-init-cipher --template cipher && compiler/target/release/oven --format plain test /tmp/po-init-cipher/po-init-cipher.oven`
    - Real output: `rc=1`, `== ProofOven Test [✗ 1 FAILED] ==`, `assertion failed: xor must invert itself`.
  - Controls: `--template protocol` and `--template pqc` both pass `init=0, check=0, test=0, lint --deny-warnings=0`.

- **Family Search:** Tested all 4 templates (`protocol`, `cipher`, `pqc`, `zkp`) across `init`, `check`, `test`, and `lint --deny-warnings`.

- **Proposed Fix:** Fix the `zkp` template to valid `zk_tx` syntax (`zk_tx Name(commitment: Bits(256))\n  private: (preimage: Bits(256))\n  require:\n    SHA256(preimage) == commitment`), fix the `cipher` template to use `xor` on `Bits(8)[*]` / `Byte[*]`, and add a CI regression test running `check`, `lint --deny-warnings`, and `test` on every `oven init --template`.

---

### `R2-CMP-13` — `oven fmt` violates AST-losslessness by rewriting `scheme S: SymEnc` into `scheme S is SymEnc`, breaking `check`-passing files and exposing a legacy scheme-contract bypass

- **Class:** `DRIFT` / `FAIL-OPEN`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-syntax/src/fmt.rs:18-30, 39-145` (`format_source` claims "Lossless with respect to comments and AST structure" yet rewrites `scheme S: Bound` -> `scheme S is Bound`)
  - `compiler/crates/proofoven-ir/src/schemes.rs:997-999` (`let strict_contract = !declared_kinds.is_empty();`)

```rust
// compiler/crates/proofoven-ir/src/schemes.rs:997-999
// Strict contract enforcement ONLY when `is Kind` (`decl.kinds`) is present.
// Legacy `: Bound` stays non-strict (warnings only) to preserve pre-Phase-11 fixtures.
let strict_contract = !declared_kinds.is_empty();
```

- **Observed vs. Expected:**
  1. Writing `scheme BadEnc: SymEnc:` (omitting `decrypt`) even at `level L3` passes `oven check` (`rc=0`, warnings only) because `schemes.rs:999` disables `strict_contract` (`E_SCHEME_KIND_MISMATCH`) for legacy `bounds`.
  2. Running `oven fmt` (documented as lossless with respect to AST structure) rewrites `scheme BadEnc: SymEnc:` into `scheme BadEnc is SymEnc:`, mutating the AST from `bounds: ["SymEnc"]` to `kinds: ["SymEnc"]` and flipping a `check rc=0` file into `✗ RAW` (`rc=1`, `[E_SCHEME_KIND_MISMATCH]`).
  - Expected: A formatter must not silently change AST semantics or break previously-accepted files (migrations should be an explicit `--migrate` flag), and `level L2`/`L3` should enforce strict scheme contracts uniformly regardless of `: SymEnc` vs `is SymEnc`.

- **Minimal Repro, Command, Real Output & Control:**
  ```oven
  // legacy_scheme_l3.oven
  level L3
  scheme BadEnc: SymEnc:
    encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
      return m
  ```
  - Command:
    - `compiler/target/release/oven --format plain check legacy_scheme_l3.oven` -> `rc=0`, `== ProofOven Check [⚠ 4 WARNINGS] ==`
    - `compiler/target/release/oven --format plain fmt legacy_scheme_l3.oven > formatted.oven && compiler/target/release/oven --format plain check formatted.oven` -> `rc=1`, `== ProofOven Check [✗ RAW] ==`, `[E_SCHEME_KIND_MISMATCH] scheme 'BadEnc' declares is SymEnc but is missing required method(s): decrypt (or dec)`.
  - Control: `scheme BadEnc is SymEnc:` fails `oven check` (`rc=1`) before and after `oven fmt`.

- **Family Search:** Checked all rewrite rules in `fmt.rs` (`rewrite_legacy_scheme_headers` and `canonicalize_proto_line`). `on heal` -> `on_heal` and `cohort  C` -> `cohort C` preserve AST equivalence; only `rewrite_legacy_scheme_headers` alters AST semantics.

- **Proposed Fix:** Gate syntax migrations (`: Bound` -> `is Kind`) behind an explicit `oven fmt --migrate` flag (or enforce `strict_contract` identically on both `kinds` and `bounds` at L2/L3 so formatting cannot change validity).

---

### `R2-CMP-14` — Cyclic `type` aliases and uninhabited directly-recursive `struct`s silently accepted with 0 errors and 0 warnings

- **Class:** `INCOMPLETE-SILENT`
- **Severity:** **MED**
- **Location:** `compiler/crates/proofoven-ir/src/type_canon.rs:344-347`

```rust
// compiler/crates/proofoven-ir/src/type_canon.rs:344-347
if visiting.iter().any(|v| v == key) {
    // Break recursive alias cycle safely.
    return CanonType::Named(key.to_string());
}
```

- **Observed vs. Expected:** `canonicalize_type_inner` safely avoids an infinite loop on cyclic `type` aliases (`type A = B; type B = A; type SelfList = (Int, SelfList)`), but silently returns `CanonType::Named(key)` without recording any diagnostic. Likewise, uninhabited directly-recursive `struct`s (`struct Node:\n  val: Int\n  next: Node`) produce 0 errors and 0 warnings. Expected: emit an explicit static error (`E_TYPE_ALIAS_CYCLE` / `E_STRUCT_RECURSIVE_VALUE`) for cyclic type aliases and unboxed direct-recursive structs.

- **Minimal Repro, Command, Real Output:**
  ```oven
  // rec_types.oven
  level L2
  type A = B
  type B = A
  type SelfList = (Int, SelfList)
  struct Node:
    val: Int
    next: Node
  fn f(x: A, y: SelfList, n: Node) -> A:
    return x
  ```
  - Command: `compiler/target/release/oven --format plain check rec_types.oven`
  - Real output: `rc=0`, `== ProofOven Check [✓ OK] ==`, `0 error(s), 0 warning(s)`.

- **Family Search:** Checked `TypeAliasTable::from_decls` and `typecheck.rs` (`TopDecl::TypeAlias`, `TopDecl::Struct`); neither performs cycle detection.

- **Proposed Fix:** Add a DFS cycle check over `TopDecl::TypeAlias` and `TopDecl::Struct` field graphs during typechecking, emitting a `Raw` error when a cycle is detected.

---

## 3. Fuzzer & Edge-Case Coverage Log

### 3.1 Fuzzing Summary

| Suite | Cases Tested | Panics (`rc=101` / signal) | Hangs / Timeouts | Semantic / Idempotence Bugs |
|---|---:|---:|---:|---:|
| Broad Parser / Lexer / Typechecker / `oven fmt` Fuzzer (deep nesting up to 1000, Unicode, invalid UTF-8, null bytes, control chars, BOM, CRLF/CR, mixed tabs/spaces, huge 10,000-digit ints/hex/strings, malformed `@attrs` & headers, 180 randomized token-soup programs, 40 mutated valid programs) | **306** | `0` | **`1`** (`mut_valid_7` -> `R2-CMP-02`) | `0` non-idempotent / unparseable |
| Targeted Parser Loop Fuzzer (29 constructs × 11 stray tokens: `}`, `)`, `]`, `:`, `;`, `,`, `=>`, `|`, `@`, `x: I}`, `A}`) | **319** | `0` | **`7`** (`struct`, `enum`, `proto_state` on `}` -> `R2-CMP-02`) | N/A |
| `oven fmt` Targeted Edge-Case Suite (multiline legacy scheme, brace legacy scheme, `on heal`, `cohort`, block comments, CR-only, tabs+spaces, escaped quotes, BOM) | **13** | `0` | `0` | **`2`** (`fmt_legacy_scheme_multiline`, `fmt_legacy_brace_lower` -> `R2-CMP-13`) |
| Live LSP JSON-RPC Suite (`inlayHint`, `hover`, `codeAction`, `didOpen` parity) | **7** | **`1`** (`inlayHint` on `λ` -> `R2-CMP-09`) | `0` | **`3`** (`R2-CMP-10`) |
| Kitchen, Output Format (`json`/`sarif`), `init`, Import, Shadowing, `match`, Closure, `where`, Recursion Probes | **52** | `0` | `0` | **`10`** (`R2-CMP-01`, `03`..`08`, `11`, `12`, `14`) |
| **Total** | **697** | **`1` (`lsp`)** | **`8` (4 sites)** | **`15` distinct failures** |

### 3.2 Clean Defenses That Held Up

The following adversarial checks were tested and **held up cleanly**:
1. **Rigor-level non-downgrade (`Spec 15 F6`):** Passing `--level L0` on the CLI AND `--profile low` (`level = "L0"`) in `ProofOven.kitchen` against a file declaring `level L3` kept `Level: L3` (`bake.rs:212-215`).
2. **Duplicate `level` directive rejection:** Putting `level L3` followed by `level L0` in the same file was cleanly rejected by `oven check` and `oven bake` (`rc=1`, `[E_LEVEL_DUPLICATE]`).
3. **`property_trials = 0` guard:** Setting `[exec] property_trials = 0` in `ProofOven.kitchen` still ran 1 trial and failed (`rc=1`) on `assert(false)`.
4. **Parser & Lexer crash resilience:** Across all 625 parser/lexer/fmt fuzz inputs — including 1,000-deep parenthesized expressions, 1,000-deep lists, 1,000-deep unary minus, 300-deep nested braces, 10,000-digit integer literals, 50,000-char strings, 40 KB hex literals, invalid UTF-8 (`\xff\xfe\xfd`), raw null bytes, control characters, and UTF-8 BOM — `oven check` and `oven fmt` produced **zero panics (`0/625`)** and **zero stack overflows**.
5. **Runtime circular import detection:** `oven roast` caught both self-imports (`self_imp.oven -> self_imp.oven`) and mutual circular imports (`cyc_b -> cyc_a -> cyc_b`) with `rc=1` (though static `oven check` misses them; see `R2-CMP-08`).
6. **Import path traversal blocked by syntax:** `import "../../etc/passwd"` and `import ..foo` are cleanly rejected by `parse_import_decl` (`parser.rs:827`, identifiers only).
7. **JSON/SARIF string escaping:** Filenames and string literals containing `"`, `\`, `\n`, and raw ANSI escape sequences (`\x1b[31m`) produced valid JSON and valid SARIF on `oven check`.
8. **Closure value capture & mutation isolation:** `(y) => x + y` and block closures `(y) => { x = 500; return x + y }` captured `x` by value and isolated inner reassignments from the outer `x` cleanly (`check rc=0`, `test rc=0`).
9. **`oven init --template protocol` and `--template pqc`:** Both scaffolded projects passed `check`, `test`, and `lint --deny-warnings` with `rc=0`.
10. **Strict `oven fmt` idempotence:** Every one of the 65 parseable fuzz cases formatted by `oven fmt` was strictly idempotent (`fmt(fmt(x)) == fmt(x)`) and remained parseable.
