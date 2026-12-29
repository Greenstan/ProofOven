# Round-4 Convergence Exploration Report: Remaining CLI Surfaces (`R4-UI`)

- **Phase / Track:** Spec 17 Phase A — Round-4 Convergence Exploration Subagent #5 (`CLI Surfaces: kernel.rs, diff.rs, exotic.rs, render.rs, tui.rs, tui_attack.rs`)
- **Audited Binary:** `compiler/target/release/oven` (`oven 0.5.1`)
- **Audited Targets (~4,815 LOC):**
  1. `compiler/crates/proofoven-cli/src/kernel.rs` (838 LOC)
  2. `compiler/crates/proofoven-cli/src/diff.rs` (571 LOC)
  3. `compiler/crates/proofoven-cli/src/exotic.rs` (753 LOC)
  4. `compiler/crates/proofoven-cli/src/render.rs` (1,360 LOC)
  5. `compiler/crates/proofoven-cli/src/tui.rs` (393 LOC)
  6. `compiler/crates/proofoven-cli/src/tui_attack.rs` (901 LOC)
- **Date:** 2026-12-29
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01..12`, `DEEP-*-*`), `specs/17-verified-reliability/exploration/r2_compiler_lsp_kitchen.md` (`R2-CMP-01..14`, incl. `R2-CMP-04`/`R2-CMP-09`/`R2-CMP-11`), and `specs/17-verified-reliability/exploration/r3_pantry_cli_editors.md` (`R3-CLI-01..12`). Every finding below is newly discovered and non-overlapping.
- **Scope:** Read-only across the repository except this file. All scratch reproductions were executed under `/tmp/po-r4-cli/` against `compiler/target/release/oven` and deleted before completion.

---

## 1. Summary Table of New Findings (`R4-UI-01`..`R4-UI-08`)

| ID | Class (§6) | Severity | One-line summary | Status |
|---|---|---|---|---|
| `R4-UI-01` | `FAIL-OPEN` / `SOUND-FP` | **CRITICAL** | `oven diff` (`diff.rs`) reports `[IDENTICAL]` (`has_changes: false`, `rc=0`) on catastrophic security regressions (leaking secrets/plaintext in protocol & game bodies, replacing proofs with `admit`, importing broken `std.legacy.MD5`, dropping from information-theoretic `∞` to `RSA(512)` `57.2 b`, or swapping post-quantum `MLWE(768)` for Shor-broken `RSA(3072)`), discards all `loaded.diagnostics`, and always exits `0` even on `-70.8 b` regressions | **Confirmed** |
| `R4-UI-02` | `SOUND-FP` / `FAIL-OPEN` | **CRITICAL** | `oven exotic-scorecard` (`exotic.rs`) awards `18 / 20` (`PASS`) to a 0-byte empty file (`ex01_empty.oven`), awards `17 / 20` (`PASS`) to files importing broken `std.legacy.MD5` or with an uncaught paired mutant (`mutant_caught: false`), awards `4/4` Audit when no mutant file exists (22/24 in `tests/phase05`), ignores per-protocol `target_score` (5/24 in `tests/phase05` fall below `target_score` yet report `✓ ALL PASSED`), and exits `0` even on parse errors (`0/20 FAIL`) | **Confirmed** |
| `R4-UI-03` | `ROBUSTNESS` | **HIGH** | Two live UTF-8 slicing panics (`rc=101`) in `oven kernel --stdio` (`kernel.rs:464, 469`, `extract_completion_prefix`): any `complete` request whose `code` contains a non-ASCII UTF-8 character before the cursor panics even when `cursor_pos` is omitted (`idx + 1` instead of `idx + ch.len_utf8()`), and any mid-character `cursor_pos` panics at `&code[..end]` | **Confirmed** |
| `R4-UI-04` | `SOUND-FP` / `DRIFT` | **HIGH** | `AttackTuiApp` (`tui_attack.rs` + `bake.rs:7219`) renders `NO ATTACK FOUND` + `Findings (0)` + fabricated `■ CLEAR │ Wide Trail active S-box` while returning `rc=5` (`BURNT`) on `oven attack --pillar equiv --tui` (and drops `equiv_results`, `ac4_reports`, `file_concrete_audit`, `bv_probe`, `nt_probe`), while `build_zk_heatmap` fabricates 4 green `■ OK` rows (`constrained=4`) on a 0-byte empty file under `--pillar zk --tui` | **Confirmed** |
| `R4-UI-05` | `DRIFT` / `INCOMPLETE-SILENT` | **HIGH** | `oven kernel --install-jupyter` (`kernel.rs:344-354`) installs a non-functional Jupyter `kernel.json` missing `"{connection_file}"` and pointing to custom stdin/stdout JSON-RPC (`--stdio`) with zero Jupyter ZMQ/HMAC wire protocol; literate `.oven.md` runner skips all static verification (`level L3` notebooks with broken return types and `import std.legacy.MD5` report `✓ PASS`, `rc=0`), executes ` ```oven ` blocks nested inside outer ```` ````markdown ```` fences, and breaks markdown blockquotes/fences on multi-line prints | **Confirmed** |
| `R4-UI-06` | `ROBUSTNESS` / `MAPPING-WRONG` | **MED** | `run_trace_tui` (`tui.rs:365-393`) lacks any TTY check (crashing with `rc=1` `os error 6` in headless/CI runs and hanging/emitting raw ANSI when piped with a controlling TTY, unlike `run_attack_tui`), leaks future-round `Coins`, `RO Queries`, `Outputs`, and `ABORTED` state at Round 1 in the "Time-Travel PartyView Inspector (up to Round 1)", and leaves `FocusPane::PartyInspector` (`f` key) unscrollable/dead | **Confirmed** |
| `R4-UI-07` | `MAPPING-WRONG` | **MED** | `exotic.rs` (`match_file_to_ex`, lines 194-210) scans the full directory path including parent folders (so any `.oven` files inside a directory like `.../ex01/` all collide into `EX-01` and silently drop siblings), and custom directories containing even one EX-keyword file silently drop all other `.oven` files | **Confirmed** |
| `R4-UI-08` | `INCOMPLETE-SILENT` / `DRIFT` | **LOW** | `render.rs` `deduplicate_witnesses` fallback (lines 982-992) can fold an unrelated zero-key `decrypt*`/`*_dec`/`inv_*`/`*_sub` witness sharing an `attack_id` into another cipher's `(folded inverse helper)` entry (hiding its span/trace), and `render_source_snippet` (lines 502-507) computes underline width in raw bytes rather than display columns (overshooting on multibyte UTF-8) | `(read-only)` |

**Totals:** `8` new findings (**`2 CRITICAL`**, **`3 HIGH`**, **`2 MED`**, **`1 LOW`**; `7` **Confirmed** live against `oven 0.5.1`, `1` `(read-only)`).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R4-UI-01` — `oven diff` Reports `[IDENTICAL]` (`has_changes: false`, `rc=0`) on Catastrophic Security Regressions and Discards All Diagnostics

- **Class:** `FAIL-OPEN` / `SOUND-FP`
- **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/diff.rs:76-153` (`collect_decls` captures only declaration names and protocol `threat`/`assuming`/`requires`/oracle names; completely ignores bodies, imports, `claim:`, `params:`, `refine`, `scheme`/`module`/`algebra` names, `theorem` proofs, `const` values, `sbox` tables, and `game` expressions)
  - `compiler/crates/proofoven-cli/src/diff.rs:155-197` (`compute_security_deltas` hardcodes `quantum: false`, converts `∞` to `None` via `finite_opt`, and computes `delta_bits = None` whenever either side is `∞` or absent)
  - `compiler/crates/proofoven-cli/src/diff.rs:210-218, 381-413, 570` (`cmd_diff` discards `loaded1.diagnostics` and `loaded2.diagnostics`, ignores `∞ -> finite` transitions in `has_changes`, and unconditionally returns `0` with `"ok": true`)

```rust
// compiler/crates/proofoven-cli/src/diff.rs:155-190
fn finite_opt(v: f64) -> Option<f64> {
    if v.is_finite() { Some(v) } else { None }
}
...
let cfg = ProverConfig {
    target_bits: 128.0,
    metric,
    quantum: false,
    strict_l3: false,
    cli_strict: false,
};
...
let delta = match (b1, b2) {
    (Some(x), Some(y)) => Some(y - x),
    _ => None,
};

// compiler/crates/proofoven-cli/src/diff.rs:381-389
let has_changes = level_changed
    || !added.is_empty()
    || !removed.is_empty()
    || !protocol_diffs.is_empty()
    || !bigo_shifts.is_empty()
    || security_deltas
        .iter()
        .any(|d| d.delta_bits.is_some_and(|x| x.abs() > 1e-6));
```

- **Observed vs. Expected:**
  - *Observed (A — Sabotaged protocol, plaintext leak, `admit` proof, broken `MD5` import):* Taking `tests/phase05/ex01_rsw_tlp.oven` as v1 and creating v2 by (1) adding `import std.legacy.MD5`, (2) changing `Sender -> Solver: (N, a, delay_T, c_enc)` to `Sender -> Solver: (N, secret_bid, phi_N)` (leaking both the secret bid and Euler's totient $\varphi(N)$), (3) replacing `c_enc = pad xor m` with `c_enc = m`, and (4) replacing the entire 2-hop proof with `admit "unproven"` causes `oven --format plain diff` to print **`== ProofOven Semantic Diff [IDENTICAL] ==`**, JSON `"has_changes": false, "ok": true`, `Delta: +0.0 b`, and `rc=0` — despite different BLAKE3 IR digests (`b4ba38a7c2cc16c8` vs `6937b1da8e40eb01`). Similarly, sabotaging `tests/phase05/basic_01_otp_shamir_it.oven` to transmit `ct1 = secret` and `ct = m` reports `[IDENTICAL]` (`rc=0`).
  - *Observed (B — Information-theoretic `∞` → broken `RSA(512)` `57.2 b` drop):* When theorem `T` drops from `bound: 0` (`∞`, `"None (Information-Theoretic Perfect)"`) to `assuming RSA(512)` + `bound: Adv(RSA(512))` (`57.2 b`) + `admit "broken"`, `v1_bits` is `None` (`∞`) and `v2_bits` is `Some(57.2)`, so `delta_bits` is `None` and `has_changes` evaluates to `false`: **`== ProofOven Semantic Diff [IDENTICAL] ==`**, `rc=0`.
  - *Observed (C — Post-quantum `MLWE(768)` → Shor-broken `RSA(3072)` regression):* Because `compute_security_deltas` hardcodes `quantum: false` and ignores theorem `assuming` clauses, replacing `MLWE(768)` with `RSA(3072)` (collapsing quantum security to `0.0 b`) reports **`== ProofOven Semantic Diff [IDENTICAL] ==`** (`Delta: +0.0 b`, `rc=0`).
  - *Observed (D — Discarded diagnostics & always-zero exit code):* Even when `oven diff` detects a `-70.8 b` drop (`RSA-3072` → `RSA-512`), it exits `0` with `"ok": true`, and any new type, nonce-reuse, legacy-primitive, or prover errors in v2 are silently discarded.
  - *Expected:* `oven diff` must compare semantic IR / AST bodies (protocol rounds, messages, claims, theorem assumptions/bounds/proofs/admits, imports, function/scheme/game/const/sbox definitions), run `prove_ir` + classical **and** quantum `estimate_ir` (treating `∞ -> finite`, target removal, and bottleneck changes as diffs), surface new diagnostics/verdict regressions, and never report `[IDENTICAL]` when `v1_digest != v2_digest`.

- **Minimal Repro, Command, Real Output & Control:**
  - **Repro A (sabotaged `tests/phase05/ex01_rsw_tlp.oven`):**
    Mutate `ex01_v2.oven` from `tests/phase05/ex01_rsw_tlp.oven` by adding `import std.legacy.MD5`, replacing `Sender -> Solver: (N, a, delay_T, c_enc)` with `Sender -> Solver: (N, secret_bid, phi_N)`, replacing `c_enc = pad xor m` with `c_enc = m`, and replacing the proof hops with `admit "unproven"`.
    Command: `compiler/target/release/oven --format plain diff ex01_v1.oven ex01_v2.oven`
    Real output (`rc=0`):
    ```text
    == ProofOven Semantic Diff [IDENTICAL] ==
    Baseline  ex01_v1.oven  (level: L3, digest: b4ba38a7c2cc16c8)
    Updated   ex01_v2.oven  (level: L3, digest: 6937b1da8e40eb01)
    Level     L3 (unchanged)
    ----------------------------------------------------------------------------
    Declarations (+0 added, -0 removed, 5 retained)
      (no top-level declarations added or removed)
    ----------------------------------------------------------------------------
    Concrete Bit-Security Deltas (br-fixed & mw-workfactor)
     Metric          Target                       v1 Bits   v2 Bits   Delta
     br-fixed        rsw_tlp_sequential_secrecy   128.0 b   128.0 b   +0.0 b
     mw-workfactor   rsw_tlp_sequential_secrecy   128.0 b   128.0 b   +0.0 b
    ```
    JSON confirms `"has_changes": false, "ok": true`.
  - **Repro B (`∞` IT → `RSA(512)` `57.2 b`):**
    `inf_v1.oven` (`claim: G0 ~= G1; bound: 0`) vs `inf_v2.oven` (`assuming RSA(512); claim: G0 ~= G1; bound: Adv(RSA(512)); proof: admit "broken"`):
    Command: `compiler/target/release/oven --format plain diff inf_v1.oven inf_v2.oven`
    Real output (`rc=0`):
    ```text
    == ProofOven Semantic Diff [IDENTICAL] ==
    ...
     Metric          Target   v1 Bits   v2 Bits   Delta
     br-fixed        T        ∞ / n/a   57.2 b    n/a
     mw-workfactor   T        ∞ / n/a   57.2 b    n/a
    ```
    JSON: `"has_changes": false`, `"v1_bits": null, "v1_bottleneck": "None (Information-Theoretic Perfect)", "v2_bits": 57.2, "v2_bottleneck": "RSA(512)", "delta_bits": null`.
  - **Repro C (`MLWE(768)` → `RSA(3072)` quantum regression):**
    Command: `compiler/target/release/oven --format plain diff q_v1.oven q_v2.oven`
    Real output (`rc=0`): `== ProofOven Semantic Diff [IDENTICAL] ==`, `128.0 b -> 128.0 b (+0.0 b)`.
  - **Control:** `compiler/target/release/oven --format plain diff tests/phase03a/protocol_v1.oven tests/phase03a/protocol_v2.oven` detects header-only changes (`threat: semi-honest -> malicious`, `assuming: +[DDH]`, `oracles: +[H]`) and outputs `[DIFF DETECTED]` (`rc=0`).

- **Proposed Fix:**
  1. Hash/diff every declaration body (including `protocol` rounds/messages/claims, `theorem`/`lemma` assumptions/claims/bounds/proofs/admits, `fn`/`game`/`const`/`sbox`/`import`/`refine`), and never mark `has_changes = false` when `v1_digest != v2_digest`.
  2. Run `prove_ir` and both classical + quantum `estimate_ir` on v1 and v2; treat `v1_bits != v2_bits` (including `∞ -> finite`, target loss, bottleneck change, and verdict/admit/diagnostic regressions) as semantic diffs, and report a distinct regression flag/exit code (e.g., opt-in `--fail-on-regression` or non-zero on security/verdict regression).

---

### `R4-UI-02` — `oven exotic-scorecard` Awards `18/20 PASS` to a 0-Byte Empty File, Passes Broken `MD5` & Uncaught Mutants, Ignores `target_score`, and Always Exits `0`

- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/exotic.rs:367-516` (`evaluate_protocol_file` scoring rules for Axes 1–5 and `passed`)
  - `compiler/crates/proofoven-cli/src/exotic.rs:413-444` (Axis 3 awards `4/4` when `mutant_caught == None`, omits `scan_legacy_primitives(&ast)` on honest protocols, and ignores `OvenVerdict::BurntWeak`)
  - `compiler/crates/proofoven-cli/src/exotic.rs:513` (`let passed = check_errors == 0 && !burnt_honest && adeq_errors == 0 && total_score >= 15;` ignores `target_score`, `axis2 == 0`, `axis4 == 0`, and `mutant_caught == Some(false)`)
  - `compiler/crates/proofoven-cli/src/exotic.rs:667-670, 752` (`cmd_exotic_scorecard` unconditionally returns `0`)

```rust
// compiler/crates/proofoven-cli/src/exotic.rs:423-444
match mutant_caught {
    Some(true) => 4,
    Some(false) => {
        notes.push("paired broken mutant was NOT caught".to_string());
        2
    }
    None => {
        if adeq_warnings == 0 {
            4
        } else {
            3
        }
    }
}
...
// compiler/crates/proofoven-cli/src/exotic.rs:513
let passed = check_errors == 0 && !burnt_honest && adeq_errors == 0 && total_score >= 15;
```

- **Observed vs. Expected:**
  - *Observed (A — 0-byte empty file scores `18 / 20` `PASS`):* A completely empty file `ex01_empty.oven` (0 bytes, zero protocols, zero tests, zero proofs) receives `Check 4/4`, `Exec 3/4` (0 tests), `Audit 4/4` (no mutant!), `Proof 3/4` (`prove_ir` returns `Baked`/`Proofed` when `theorems.is_empty()`), `LaTeX 4/4` (boilerplate `.tex` passes `check_drift`) = **`18 / 20` (`PASS`)**!
  - *Observed (B — Broken `std.legacy.MD5` & uncaught broken mutant both `PASS`):*
    - `ex02_wesolowski.oven` importing broken `std.legacy.MD5` scores **`17 / 20` (`PASS`, `audit: 4/4`)** because `scan_legacy_primitives` is only called inside `is_mutant_caught` (line 227), never on the honest protocol!
    - `ex03_pietrzak.oven` paired with an uncaught mutant (`mutant_caught: false`, note `"paired broken mutant was NOT caught"`) still scores `4 + 4 + 2 + 3 + 4 = 17 / 20` and **`passed: true` (`PASS`)**!
  - *Observed (C — Live `tests/phase05` inflation):* Running `oven --format plain exotic-scorecard` on the repo's own `tests/phase05` prints **`[✓ ALL PASSED] 24/24 passed · overall avg 18.54 / 20`**, even though:
    - **5 of 24** protocols fail their own declared `EXOTIC_MATRIX` `target_score`: `EX-04` (`17 < 19`), `EX-12` (`17 < 18`), `EX-14` (`17 < 19`), `EX-15` (`17 < 18`), and `EX-22` (`17 < 18`) — all 5 have `Proof = 1/4` (`NoClaims`/`Underbaked`).
    - **22 of 24** protocols have **no paired broken mutant file** (`mutant_file: null`) yet still receive a perfect **`4/4` Audit** score.
  - *Observed (D — Unconditional exit `0`):* Even when a directory contains `ex04_bb84.oven` with a syntax error (`0 / 20`, `status: "parse_error"`) or 24 `MISSING` entries, `cmd_exotic_scorecard` exits `0`.
  - *Expected:* Empty/claimless files must not receive passing execution/audit/proof/LaTeX scores; honest protocols must run `scan_legacy_primitives`; missing paired mutants must cap Axis 3 below `4/4` (e.g. `<= 2/4`); `passed` must require `total_score >= target_score`, `axis2 > 0`, `axis4 > 0`, and `mutant_caught != Some(false)`; and `cmd_exotic_scorecard` must return non-zero when protocols fail or are missing.

- **Minimal Repro, Command, Real Output & Control:**
  - **Repro A (0-byte empty file):**
    ```bash
    mkdir -p /tmp/po-r4-cli/ex_empty && : > /tmp/po-r4-cli/ex_empty/ex01_empty.oven
    compiler/target/release/oven --format plain exotic-scorecard --dir /tmp/po-r4-cli/ex_empty
    ```
    Real output (`rc=0`):
    ```text
    == ProofOven Exotic Completeness Scorecard (EX-01..EX-24) [1/24 PASSED] ==
    Summary   1/24 passed  ·  1/24 present  ·  overall avg 0.75 / 20  ·  present avg 18.00 / 20
     ID      Protocol      Check   Exec   Audit   Proof   LaTeX   Score     Status
     EX-01   RSW ...       4/4     3/4    4/4     3/4     4/4     18 / 20   PASS
    ```
  - **Repro B (MD5, uncaught mutant, parse error — all exit `rc=0`):**
    JSON summary on directory with `ex02_wesolowski.oven` (`import std.legacy.MD5`), `ex03_pietrzak.oven` + uncaught `ex03_pietrzak_mutant.oven`, and `ex04_bb84.oven` (`syntax {{{ error`):
    ```text
    EX-02 score: 17 passed: True status: PASS mutant_caught: None axes: {'expressiveness': 3, 'execution': 3, 'audit': 4, 'proof': 3, 'latex': 4}
    EX-03 score: 17 passed: True status: PASS mutant_caught: False axes: {'expressiveness': 4, 'execution': 4, 'audit': 2, 'proof': 3, 'latex': 4} notes: ['paired broken mutant was NOT caught']
    EX-04 score: 0 passed: False status: parse_error ...
    RC=0
    ```
  - **Repro C (real `tests/phase05` JSON audit):**
    `compiler/target/release/oven --format json exotic-scorecard` reports `passed_count: 24/24` while:
    - `Below target_score yet passed=True: [('EX-04', 17, 19, True, 1), ('EX-12', 17, 18, True, 1), ('EX-14', 17, 19, True, 1), ('EX-15', 17, 18, True, 1), ('EX-22', 17, 18, True, 1)]`
    - `No mutant yet audit=4/4 count: 22 of 24`
  - **Control:** A non-existent `--dir` cleanly returns `rc=1` via `emit_io_error`, and `ex04_bb84.oven` with a syntax error scores `0/20` (`parse_error`, `passed: false`).

- **Proposed Fix:** Require non-empty protocol/scheme/test/theorem content before awarding Axis 1/2/4/5 credit; run `scan_legacy_primitives(&ast)` on honest files; cap Axis 3 at `2/4` when `mutant_path.is_none()` and `0/4` when `mutant_caught == Some(false)`; enforce `total_score >= target_score && axis2 >= 2 && axis4 >= 2 && mutant_caught != Some(false)` for `passed`; and exit `1` when `passed_count < total_matrix_entries`.

---

### `R4-UI-03` — Two Live UTF-8 Slicing Panics (`rc=101`) in `oven kernel --stdio` (`extract_completion_prefix`)

- **Class:** `ROBUSTNESS`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/kernel.rs:462-470` (`extract_completion_prefix`, panics at line 464 and line 469)

```rust
// compiler/crates/proofoven-cli/src/kernel.rs:462-470
fn extract_completion_prefix(code: &str, cursor_pos: Option<usize>) -> (usize, usize, &str) {
    let end = cursor_pos.unwrap_or(code.len()).min(code.len());
    let slice = &code[..end];
    let start = slice
        .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .map(|idx| idx + 1)
        .unwrap_or(0);
    (start, end, &code[start..end])
}
```

- **Observed vs. Expected:**
  - *Observed (Panic 1 — omitted `cursor_pos` with any non-ASCII UTF-8 char before cursor):* `slice.rfind(...)` returns the starting byte index `idx` of the matched non-ASCII character (e.g., `'é'`, 2 bytes at offset `6..8`). Adding `idx + 1` produces byte offset `7`, which lies inside `'é'`. Indexing `&code[start..end]` immediately panics (`rc=101`), killing the entire kernel session and losing all in-memory state.
  - *Observed (Panic 2 — mid-character `cursor_pos`):* `cursor_pos` from JSON is used directly as a raw byte index in `&code[..end]` without checking `code.is_char_boundary(end)` or converting from UTF-8 scalar / UTF-16 character offset, panicking (`rc=101`) on any mid-character offset (e.g., `{"code":"éx","cursor_pos":1}`).
  - *Expected:* Clamp/convert `cursor_pos` safely to a UTF-8 char boundary, and advance `start` by `idx + ch.len_utf8()` using `char_indices().rev().find(...)`.

- **Minimal Repro, Command, Real Output & Control:**
  - **Repro 1A (omitted `cursor_pos`):**
    `printf '{"id":1,"method":"complete","code":"// café"}\n' | compiler/target/release/oven --format plain kernel --stdio`
    Real output (`rc=101`):
    ```text
    thread 'main' panicked at crates/proofoven-cli/src/kernel.rs:469:23:
    start byte index 7 is not a char boundary; it is inside 'é' (bytes 6..8 of string)
    ```
  - **Repro 1B (mid-char `cursor_pos`):**
    `printf '{"id":2,"method":"complete","code":"éx","cursor_pos":1}\n' | compiler/target/release/oven --format plain kernel --stdio`
    Real output (`rc=101`):
    ```text
    thread 'main' panicked at crates/proofoven-cli/src/kernel.rs:464:22:
    end byte index 1 is not a char boundary; it is inside 'é' (bytes 0..2 of string)
    ```
  - **Control (ASCII):**
    `printf '{"id":3,"method":"complete","code":"SHA"}\n{"id":4,"method":"shutdown"}\n' | compiler/target/release/oven --format plain kernel --stdio`
    Real output (`rc=0`): `{"cursor_end":3,"cursor_start":0,"id":3,"matches":["SHA256"],"ok":true}`.

- **Proposed Fix:**
  ```rust
  fn extract_completion_prefix(code: &str, cursor_pos: Option<usize>) -> (usize, usize, &str) {
      let mut end = cursor_pos.unwrap_or(code.len()).min(code.len());
      while end > 0 && !code.is_char_boundary(end) {
          end -= 1;
      }
      let slice = &code[..end];
      let start = slice
          .char_indices()
          .rev()
          .find(|&(_, c)| !(c.is_ascii_alphanumeric() || c == '_'))
          .map(|(idx, c)| idx + c.len_utf8())
          .unwrap_or(0);
      (start, end, &code[start..end])
  }
  ```

---

### `R4-UI-04` — `AttackTuiApp` (`oven attack --tui`) Displays False `NO ATTACK FOUND` + Fabricated `Wide Trail` on `BURNT` Pillars and Fabricates 4 `■ OK` ZK Checks on Empty Files

- **Class:** `SOUND-FP` / `DRIFT`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/bake.rs:7219-7227` (passes only `report`, `plugin_report`, `sym_ref` to `AttackTuiApp::from_attack_outputs`, omitting `equiv_results`, `ac4_reports`, `file_concrete_audit`, `bv_probe`, `nt_probe`, and `pillar_horizon`)
  - `compiler/crates/proofoven-cli/src/tui_attack.rs:163-167` (`merge_horizons` falls back to `"Wide Trail active S-box & differential/linear S-box audit"` whenever `searched.is_empty()`, regardless of pillar)
  - `compiler/crates/proofoven-cli/src/tui_attack.rs:192-225` (`build_zk_heatmap` fabricates 4 green `■ OK` baseline checks purely from the absence of 4 specific finding codes)
  - `compiler/crates/proofoven-cli/src/tui_attack.rs:106-119` (`parse_heatmap_grid` silently falls back to a hardcoded 4-round AES 25-active-S-box grid if `cert.heatmap` has no `#`/`.` glyphs)

```rust
// compiler/crates/proofoven-cli/src/tui_attack.rs:163-165
if searched.is_empty() {
    searched.push("Wide Trail active S-box & differential/linear S-box audit".to_string());
}

// compiler/crates/proofoven-cli/src/tui_attack.rs:209-222
let baseline_checks = [
    ("E_ZK_UNCONSTRAINED_WITNESS", "private_witness_binding", "All private inputs referenced in require"),
    ("E_ZK_MISSING_RANGE_CHECK", "field_range_check", "Amount/value comparisons bounded"),
    ("E_ZK_WEAK_NULLIFIER", "nullifier_domain_sep", "Nullifier binds secret key + commitment"),
    ("E_ZK_MERKLE_UNCHECKED", "merkle_path_verify", "Merkle root membership verified"),
];
for (code, label, desc) in baseline_checks {
    let flagged = findings.iter().any(|f| f.code == code);
    if !flagged {
        rows.push((label.to_string(), true, desc.to_string()));
    }
}
```

- **Observed vs. Expected:**
  - *Observed (A — False `NO ATTACK FOUND` + fabricated `Wide Trail` on `BURNT` `equiv` attack):* Running `oven attack --pillar equiv --tui broken_equiv.oven` on a protocol with `s = diff(0, 1); Alice -> Bob: s` (which non-TUI reports as `✗ Leak — DISTINGUISHED`, `rc=5`) renders in a live PTY:
    - `Findings (0)`: **`✓ No attacks found within modeled horizon`**
    - Coverage Matrix: **`■ CLEAR │ Wide Trail active S-box & differential/linear S-box audit`**
    - Epistemic Horizon Receipt: **`Verdict : NO ATTACK FOUND WITHIN MODEL`** and **`✓ Wide Trail active S-box & differential/linear S-box audit`**
    - And then returns exit code **`5`** (`BURNT`) on quit!
    The exact same silent omission affects `ac4_reports`, `file_concrete_audit`, `bv_probe`, and `nt_probe` (none of which are passed to `AttackTuiApp::from_attack_outputs`).
  - *Observed (B — Fabricated `■ OK` ZK constraint matrix on 0-byte empty file and minimal circuits):* Running `oven attack --pillar zk --tui empty.oven` (a 0-byte file with zero circuits) renders:
    - `Circuit 'zk_tx' · constrained=4 unconstrained=0`
    - `■ OK │ private_witness_binding — All private inputs referenced in require` (plus `field_range_check`, `nullifier_domain_sep`, `merkle_path_verify`).
    Similarly, on a broken 1-line `@circuit(prime = 65537)` with no nullifier, Merkle tree, or range check, the TUI still reports `constrained=3` by fabricating `■ OK` for those three non-existent checks.
  - *Expected:* `AttackTuiApp` must ingest findings and horizons from **all** executed pillars (`equiv`, `ac4`, `file_concrete_audit`, `bv`, `nt`), never default an empty horizon to `"Wide Trail active S-box"`, and never synthesize positive `■ OK` ZK constraint rows when no circuit or check was verified.

- **Minimal Repro, Command, Real Output & Control:**
  - **Repro A (`--pillar equiv --tui` on `broken_equiv.oven`):**
    ```oven
    level L2
    protocol Leak:
      parties: [Alice, Bob]
      round 1:
        Alice:
          s = diff(0, 1)
        Alice -> Bob: s
    ```
    Run in a PTY (`compiler/target/release/oven attack --pillar equiv --tui broken_equiv.oven`, send `q`):
    - Real exit code: `RC=5`
    - Real rendered TUI text: `Findings (0) │ ✓ No attacks found within modeled... │ ■ CLEAR │ Wide Trail active S-box & differential/linear S-box audit │ Verdict : NO ATTACK FOUND WITHIN MODEL`
    - Control (without `--tui`): `✗ Leak — DISTINGUISHED (reexecuted_verified=true, nodes=2)`, `RC=5`.
  - **Repro B (`--pillar zk --tui` on 0-byte `empty.oven`):**
    Run in a PTY (`compiler/target/release/oven attack --pillar zk --tui empty.oven`, send `q`):
    - Real exit code: `RC=0`
    - Real rendered TUI text: `ZK Circuit Constraint & Witness Matrix │ Circuit 'zk_tx' · constrained=4 unconstrained=0 │ ■ OK │ private_witness_binding — All private inputs referenced in require`.
  - **Control (L1 `t_checks.oven`):** Running `oven attack --tui tests/audit/audit-5/t_checks.oven` in a 65-row PTY displays `findings: 1 · ATTACK FOUND` and `▲ HIT │ RED-FINITE-TVD` (`RC=5`).

- **Proposed Fix:** Pass `equiv_results`, `ac4_reports`, `file_concrete_audit`, `bv_probe`, `nt_probe`, and `pillar_horizon` into `AttackTuiApp::from_attack_outputs`; derive `status_badge()` from actual `exit_code` / all-pillar findings; remove the hardcoded Wide Trail fallback in `merge_horizons` and the 4-round AES fallback in `parse_heatmap_grid`; and render `ZkCircuitMatrix` rows strictly from actually analyzed circuits and constraints (showing `(no ZK circuits analyzed)` when none exist).

---

### `R4-UI-05` — Non-Functional Jupyter Kernelspec (`--install-jupyter`), Unchecked Literate `.oven.md` Runner, and Nested-Fence / Markdown-Injection Bugs (`kernel.rs`)

- **Class:** `DRIFT` / `INCOMPLETE-SILENT`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/kernel.rs:344-354` (`cmd_install_jupyter` emits `"argv": [oven_bin, "kernel", "--stdio"]` with no `"{connection_file}"` and zero Jupyter ZMQ / HMAC-SHA256 wire protocol implementation)
  - `compiler/crates/proofoven-cli/src/kernel.rs:117-151, 697-713` (`eval_code_in_session` and `cmd_kernel` never run `lower_and_check`, `scan_legacy_primitives`, `check_adequacy`, or `prove_ir`)
  - `compiler/crates/proofoven-cli/src/kernel.rs:58-97` (`parse_literate_markdown` does not track outer non-oven fences such as ```` ````markdown ````, executing documentation examples inside them)
  - `compiler/crates/proofoven-cli/src/kernel.rs:255-263` (`render_executed_markdown` writes multi-line `print(...)` outputs verbatim without prefixing continuation lines with `> ` or escaping triple-backtick fences)

- **Observed vs. Expected:**
  - *Observed (A — Broken Jupyter kernelspec):* `oven kernel --install-jupyter` prints `ProofOven Jupyter Kernelspec [✓ INSTALLED]` and writes:
    ```json
    {
      "argv": [".../oven", "kernel", "--stdio"],
      "display_name": "ProofOven",
      "interrupt_mode": "message",
      "language": "oven"
    }
    ```
    Jupyter kernels are required by the Jupyter Messaging Protocol to accept `"{connection_file}"` in `argv`, bind 5 ZeroMQ sockets (`shell`, `iopub`, `stdin`, `control`, `hb`), and sign/verify every multipart message with HMAC-SHA256 using the key from `connection_file`. `oven kernel --stdio` instead reads custom line-delimited JSON-RPC (`{"method":"execute",...}`) from stdin with zero ZMQ or authentication, so JupyterLab / `jupyter console --kernel proofoven` can never connect to the installed kernelspec.
  - *Observed (B — Literate notebook skips all static security/type checks):* Executing a `level L3` `.oven.md` notebook containing `import std.legacy.MD5`, a type-invalid function (`fn broken_types(x: Int) -> Str: return x + 1`), and `fn leak_plaintext(k: Bits(128), m: Bits(128)) -> Bits(128): return m` reports **`== ProofOven Literate Kernel [✓ PASS (1/1)] ==`** (`rc=0`).
  - *Observed (C — Executes nested ```` ```oven ```` inside outer ```` ````markdown ```` fence & corrupts rendered markdown):* A ```` ```oven\nassert(false)\n``` ```` snippet placed inside an outer ```` ````markdown ```` documentation block is extracted and executed as `Cell #2` (failing the notebook). Additionally, `print("line1\n```\n# Injected Heading\nline2")` writes raw unprefixed ```` ```\n# Injected Heading ```` into `--out`, breaking out of the output blockquote and code fence.
  - *Expected:* Either implement the real Jupyter ZMQ/HMAC wire protocol (with `{connection_file}`) or rename/document `--stdio` honestly instead of claiming Jupyter kernelspec installation; run `lower_and_check` + `scan_legacy_primitives` (or clearly mark runtime-only execution) on `.oven.md` cells; track outer fence length/characters in `parse_literate_markdown`; and prefix every line of multi-line output with `> ` while choosing a fence longer than any backtick run in the output.

- **Minimal Repro, Command, Real Output & Control:**
  - **Repro A (`--install-jupyter`):**
    `compiler/target/release/oven --format plain kernel --install-jupyter --kernelspec-dir /tmp/po-r4-cli/kspec`
    Real output: `ProofOven Jupyter Kernelspec [✓ INSTALLED]` with `"argv": [..., "kernel", "--stdio"]` (no `"{connection_file}"`).
  - **Repro B (unchecked `L3` + `MD5` + type error + markdown injection):**
    Notebook `nb_crypto.oven.md` with `level L3`, `import std.legacy.MD5`, `fn broken_types(x: Int) -> Str: return x + 1`, and `print("line1\n```\n# Injected Heading\nline2")`:
    Command: `compiler/target/release/oven --format plain kernel nb_crypto.oven.md --out nb_crypto_out.md`
    Real output (`rc=0`):
    ```text
    == ProofOven Literate Kernel [✓ PASS (1/1)] ==
    ```
    And `nb_crypto_out.md` contains unescaped breakout lines:
    ````markdown
    > ```text
    > line1
    ```
    # Injected Heading
    line2
    > ✓ test `ok` passed
    > ```
    ````
  - **Repro C (nested fence execution):** A ```` ```oven\nassert(false)\n``` ```` inside ```` ````markdown ```` fails as `#2 | Line 19 | ✗ FAIL | assertion failed` (`rc=1`).
  - **Control:** `property "always_false": assert(false)` in a top-level ```` ```oven ```` cell IS executed and fails cleanly (`rc=1`), and `reset` in `--stdio` properly clears prior bindings (`undefined identifier: x`).

- **Proposed Fix:** Track outer Markdown fence length/char (` ``` ` vs ` ```` ` vs `~~~`) in `parse_literate_markdown`; escape/split newlines and size the output fence dynamically in `render_executed_markdown`; run `lower_and_check` + legacy checks on `.oven.md` cells (or expose `--check` / report unchecked status); and either implement Jupyter's `{connection_file}` ZMQ+HMAC protocol or remove the misleading `--install-jupyter` kernelspec generator until ZMQ support exists.

---

### `R4-UI-06` — `oven trace --tui` (`tui.rs`) Lacks TTY Detection, Leaks Future-Round State in "Time-Travel" Inspector, and Has a Dead `PartyInspector` Focus Pane

- **Class:** `ROBUSTNESS` / `MAPPING-WRONG`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/tui.rs:365-393` (`run_trace_tui` calls `enable_raw_mode()?` without checking `io::stdout().is_terminal() && io::stdin().is_terminal()`, unlike `tui_attack.rs:870`)
  - `compiler/crates/proofoven-cli/src/tui.rs:254-352` (`build_inspector_lines` filters only `Sent` and `Received` by `*r <= cur_round`; `Coins`, `RO Queries`, `Outputs`, and `ABORTED` display final end-of-execution state immediately at Step 1 / Round 1)
  - `compiler/crates/proofoven-cli/src/tui.rs:190-206, 381-390` (`FocusPane::PartyInspector` toggled via `f` only changes border color; `inspector` has no `.scroll(...)` and `j`/`k` always step the timeline)
  - `compiler/crates/proofoven-cli/src/roast.rs:1276-1284` (`--tui` ignores `--format sarif` and drops `--break-on` hits and `--into-primitives` traces)

- **Observed vs. Expected:**
  - *Observed (A — Non-TTY failure / hang):* Running `setsid -w compiler/target/release/oven --format plain trace --tui tests/phase05/basic_01_otp_shamir_it.oven </dev/null | cat` fails with `error: TUI error: No such device or address (os error 6)` (`rc=1`), whereas `oven attack --tui` in the identical environment cleanly falls back with `rc=0`. Worse, when stdout is piped while a controlling TTY exists, `run_trace_tui` enters raw mode, dumps raw ANSI alternate-screen frames to the pipe, and hangs waiting for `'q'`.
  - *Observed (B — Time-travel future-state leak):* Launching `oven trace --tui tests/phase03a/protocol_v1.oven` at **Step 1/10 · Round 1** (`PartyView Inspector (up to Round 1)`) and pressing `Tab` to view party `V` immediately displays `Coins: r2 <-$ ...` (sampled in Round 2) and `Outputs: true` (emitted at Step 9 / Round 3), as well as Round 1 `Sent`/`Received` messages even at Step 0 (`round 1` entry before any `send` occurs).
  - *Expected:* Check `!io::stdout().is_terminal() || !io::stdin().is_terminal()` and fall back cleanly to the plain trace table; timestamp/step-tag `PartyView` entries (or reconstruct state up to `selected_step`) so the time-travel inspector never leaks future rounds; and wire `j`/`k` scrolling when `FocusPane::PartyInspector` is active.

- **Minimal Repro, Command, Real Output & Control:**
  - **Repro A (headless non-TTY crash):**
    `setsid -w compiler/target/release/oven --format plain trace --tui tests/phase05/basic_01_otp_shamir_it.oven </dev/null 2>&1 | cat`
    Real output (`rc=1`): `error: TUI error: No such device or address (os error 6)`.
    Control (`oven attack --tui`): `note: --tui requested without an interactive TTY; falling back to standard attack report.` (`rc=0`).
  - **Repro B (PTY Round 1 future-state leak on `tests/phase03a/protocol_v1.oven`):**
    Launch `compiler/target/release/oven trace --tui tests/phase03a/protocol_v1.oven` in a PTY, send `\t` (switch to party `V` while staying at Step 1/10 · Round 1), then `q`.
    Real rendered inspector for `[V]` at Round 1:
    ```text
    Coins:    r2 <-$ 6116...        <-- Round 2 coin shown at Round 1!
    Sent (round <= 1): (none yet)
    Received (round <= 1): r1 <- P: {__type: "ECPoint", ...}
    RO Queries: (none)
    Outputs:  true                  <-- Round 3 (Step 9) output shown at Round 1!
    ```

- **Proposed Fix:** Guard `run_trace_tui` with `!io::stdout().is_terminal() || !io::stdin().is_terminal()` (returning `Ok(false)` for fallback, matching `run_attack_tui`); record step/round indices on `coins`, `ro_queries`, `outputs`, and `aborted` in `PartyView` (or derive step-accurate snapshots from `TraceEvent`s) and filter by `step <= selected_step`; add `inspector_scroll: u16` for `FocusPane::PartyInspector`.

---

### `R4-UI-07` — `exotic.rs` Parent-Directory Path Hijacking & Silent Dropping of Unmatched Files

- **Class:** `MAPPING-WRONG`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/exotic.rs:194-210` (`match_file_to_ex` scans full `path.to_string_lossy()` via `extract_ex_number_from_str`, matching parent directory names like `/tmp/.../ex01/`)
  - `compiler/crates/proofoven-cli/src/exotic.rs:582-621` (`main_by_ex.entry(ex_num).or_insert(path)` silently drops collisions, and `if main_by_ex.is_empty() && !unmatched_files.is_empty()` drops all unmatched files if even one file matches an EX keyword)

- **Observed vs. Expected:**
  - *Observed:* Placing three arbitrary files `alpha.oven`, `beta.oven`, `gamma.oven` inside a directory named `/tmp/po-r4-cli/ex01/` and running `oven --format json exotic-scorecard --dir /tmp/po-r4-cli/ex01` maps all three files to `EX-01` because `ex01` appears in the parent path, keeps only `alpha.oven`, and silently drops `beta.oven` and `gamma.oven` (`present: 1`, `[('EX-01', '.../ex01/alpha.oven')]`).
  - *Expected:* Match `EX-nn` only against `path.file_stem()` (or relative path beneath `scan_dir`), report collisions instead of silently discarding files, and do not silently drop unrelated custom files.

- **Minimal Repro, Command, Real Output & Control:**
  - Command: Create `ex01/alpha.oven`, `ex01/beta.oven`, `ex01/gamma.oven` and run `compiler/target/release/oven --format json exotic-scorecard --dir ex01`.
  - Real output: `present: 1 [('EX-01', '.../ex01/alpha.oven')]` (`beta.oven` and `gamma.oven` silently discarded).
  - Control: Placing the same three files in a directory without `ex01` in its path evaluates all 3 as `CUSTOM-01..CUSTOM-03`.

- **Proposed Fix:** Strip `scan_dir` prefix (or match only `file_name` / `file_stem`) in `match_file_to_ex`, warn on duplicate `EX-nn` mappings, and surface unmatched files rather than dropping them silently.

---

### `R4-UI-08` — `render.rs` `deduplicate_witnesses` Cross-Target Folding Fallback & Byte-Width UTF-8 Caret Overshoot (`(read-only)`)

- **Class:** `INCOMPLETE-SILENT` / `DRIFT`
- **Severity:** **LOW**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/render.rs:982-995` (`deduplicate_witnesses` fallback `.or_else(...)` matches any witness with the same `attack_id` regardless of stem)
  - `compiler/crates/proofoven-cli/src/render.rs:502-507` (`render_source_snippet` sets `raw_len = span.end - span.start` in UTF-8 bytes rather than scalar/column width)

- **Observed vs. Expected:**
  - *Observed (read-only code inspection):*
    1. In `deduplicate_witnesses`, if a file has two distinct vulnerable functions under the same `attack_id` — one with a non-trivial secret (e.g. `cipher_a` with `k=42`) and a second unrelated function whose name matches `decrypt*`/`*_dec`/`inv_*`/`*_sub` with a zero secret (e.g. `decrypt_other` with `k=0`) — the stem match returns `None` and the `.or_else(...)` fallback folds `decrypt_other` into `cipher_a`'s `Also affected (folded inverse helper)` line, suppressing `decrypt_other`'s source span, summary, and trace steps.
    2. In `render_source_snippet`, `raw_len = span.end - span.start` is measured in UTF-8 bytes rather than characters/display columns, causing `^^^` underlines to overshoot on multibyte UTF-8 tokens. (Verified live on `utf8_err.oven`: no panic occurs because `render_source_snippet` never slices `source` and clamps to `line_chars`.)
  - *Expected:* Only fold an inverse helper when its stem actually matches the primary target's name (drop the stemless `.or_else` fallback), and measure span caret width in Unicode display columns via safe char-boundary slicing or `char_indices()`.

- **Proposed Fix:** Require a matching stem in `deduplicate_witnesses` before folding `deferred_folds` into `also_affected`, and compute `raw_len` from `display_width` of the span slice (guarded by `is_char_boundary`) in `render_source_snippet`.

---

## 3. Clean Invariants & Convergence Assessment per File

| File | LOC | New Findings | Clean / Verified Invariants | Convergence Assessment |
|---|---:|---|---|---|
| `compiler/crates/proofoven-cli/src/diff.rs` | 571 | `R4-UI-01` (**CRIT**) | Parses both files cleanly via `parse_and_lower_file`; header-only protocol diffs (`threat`, `assuming`, `requires`, `oracles` names) and finite-to-finite classical `br-fixed`/`mw-workfactor` deltas work as coded; no panics observed. | **Needs redesign** for body/proof/import/quantum/`∞`-delta/diagnostic diffing — fully audited. |
| `compiler/crates/proofoven-cli/src/exotic.rs` | 753 | `R4-UI-02` (**CRIT**), `R4-UI-07` (**MED**) | No panics; cleanly skips `target`/`.git`/`.lake`/`node_modules` during directory walk; rejects non-existent explicit `--dir` with `rc=1`. | **Needs rubric tightening** (anti-vacuity, `target_score`, legacy scan, exit code, relative path matching) — fully audited. |
| `compiler/crates/proofoven-cli/src/kernel.rs` | 838 | `R4-UI-03` (**HIGH**), `R4-UI-05` (**HIGH**) | `--stdio` JSON-RPC handles malformed JSON without crashing, persists session variables across cells, isolates state cleanly on `reset`, and runs `test` and `property` blocks added per cell. | **Converged** — both panics and protocol/runner gaps fully mapped. |
| `compiler/crates/proofoven-cli/src/tui_attack.rs` | 901 | `R4-UI-04` (**HIGH**) | Properly checks `is_terminal()` on both stdin and stdout (clean fallback on non-TTY); RAII `TerminalGuard` restores raw mode + alternate screen on drop; zero UTF-8 slicing or out-of-bounds panics; `ProtocolMatrix` accurately highlights L1 witnesses (`▲ HIT`). | **Converged** — main issues are missing non-L1 pillar wiring and fabricated ZK/Wide-Trail fallbacks. |
| `compiler/crates/proofoven-cli/src/tui.rs` | 393 | `R4-UI-06` (**MED**) | RAII `TerminalGuard` restores terminal cleanly on drop; zero UTF-8 slicing or index panics (all list/party indices bounds-checked via `min`/`saturating_sub`/`%`). | **Converged** — TTY guard, step-accurate time-travel filtering, and inspector scrolling are the remaining gaps. |
| `compiler/crates/proofoven-cli/src/render.rs` | 1,360 | `R4-UI-08` (**LOW**) | **Solid & panic-free**: `offset_to_line_col` uses `char_indices()`, `render_source_snippet` handles empty files, EOF spans, out-of-bounds lines, inverted spans (`start > end`), and multibyte UTF-8 (`"🚀🔥éü中文"`) without panicking; `render_card` and `wrap_plain_line` use `saturating_sub` and ASCII-only prefix slicing; `render_diagnostics` emits all diagnostics without dropping; `NO_COLOR` is strictly honored even under `--color always`. (`OutputFormat::Sarif` fallback in callers is already tracked in `R2-CMP-11`.) | **Clean / Converged** — zero CRIT/HIGH/MED findings; only 1 minor LOW item. |
