# Round-3 Deep Exploration Report: Pantry Supply-Chain Integrity, Trace/Sweep/Bench CLI, Statistics, Editors & Studio (`R3-CLI`)

- **Phase / Track:** Spec 17 Phase A — Round-3 Deep Exploration Subagent #4 (`Pantry Supply-Chain Integrity, Trace/Sweep/Bench CLI, Editors & Studio`)
- **Audited Binary:** `compiler/target/release/oven` (`oven 0.5.1`, commit `280d2cc` / base `488acf9`)
- **Date:** 2026-12-29
- **Deduplication:** Checked against `specs/17-verified-reliability/reports/gate-G-A.md` §4 (`S17-A-01..12`, `DEEP-*-*`), `specs/17-verified-reliability/exploration/r2_rust_security_robustness.md` (`R2-SEC-01..10`, esp. `R2-SEC-03` Pantry path traversal), and `specs/17-verified-reliability/exploration/r2_compiler_lsp_kitchen.md` (`R2-CMP-01..14`, esp. `R2-CMP-03`, `R2-CMP-09/10`, `R2-CMP-12`). Every finding below is newly discovered and non-overlapping.
- **Scope:** Read-only across the repository; this report is the sole written file. All scratch reproductions were run in `/tmp/po-r3-pantry/` and deleted afterward. No `cargo build`, `cargo test`, or `lake build` commands were run.

---

## 1. Summary Table of New Findings (`R3-CLI-01`..`R3-CLI-12`)

| ID | Class (§6) | Severity | One-Line Summary | Status |
|---|---|---|---|---|
| `R3-CLI-01` | `FAIL-OPEN` / `SOUND-FP` | **CRITICAL** | `oven pantry audit` skips all `@pack/*` digest checks (`let _ = &pack.blake3`), ignores `workspace_blake3`, and passes (`✓ AUDIT PASS`, `rc=0`) on poisoned packs and tampered workspaces/path-deps when lockfile fields (`manifest_blake3`, `[files]`, `path`) are stripped; `proofoven.lock` is never enforced by `check`/`bake`/`test`/`roast`/`cook` | **Confirmed** |
| `R3-CLI-02` | `ROBUSTNESS` / `FAIL-OPEN` | **CRITICAL** | `pantry install --mirror` follows pre-existing symlinks in uncleaned `install_dir` to overwrite arbitrary files outside `.proofoven/` and retains stale poisoned files; relies on self-attested mirror SHA-256 (zero signatures/pins); `pantry update` wipes mirror-verified pack digests; `oven lock` erases all `[packages]` and `[packs]` | **Confirmed** |
| `R3-CLI-03` | `FAIL-OPEN` / `INCOMPLETE-SILENT` | **HIGH** | `pantry install` installs `-revoked` and nonexistent packages (`rc=0`, synthetic string hash), ignores path-dep `ProofOven.kitchen` (defaulting `GPL-3.0` deps to `MIT` and ignoring transitive/revoked deps), and has inverted SecSemVer pre-release ordering (`0.1.2 < 0.1.2-alpha < 0.1.2-revoked`) | **Confirmed** |
| `R3-CLI-04` | `ROBUSTNESS` | **HIGH** | Live panic (`rc=101`, `min > max`) in `oven bench` (`run_bigo_sweep`) on inverted `bigo(..., vary = (n: 100..10))` ranges, plus systematic empirical Big-O misclassifications (`O(log n)` → `O(1)`, `O(2^n)` → `O(n^3)`, single-point range → `O(1)`) | **Confirmed** |
| `R3-CLI-05` | `SOUND-FP` / `FAIL-OPEN` | **HIGH** | `oven roast --redact-secrets` leaks secret `sk` in plaintext via `print`, `log`, and `--save-trace` JSONL (`kind: "log"`), ignores non-keyword secret variables (`my_material`) in `state_snapshots`, and `oven trace` has no `--redact-secrets` option at all | **Confirmed** |
| `R3-CLI-06` | `MAPPING-WRONG` / `DRIFT` | **HIGH** | `oven trace --into-primitives` fabricates SHA-256/AES-128 round traces via raw source-text scanning (tracing dead `if false:` branches and string literals, and substituting empty/all-zero inputs for runtime variables); `--break-on nonce_reuse` never fires on real sampling (`sample`/`coin` trace events are never emitted); `.oven` files starting with `{` fail as malformed JSONL | **Confirmed** |
| `R3-CLI-07` | `DRIFT` / `UNCERTAINTY-HIDDEN` | **HIGH** | ProofOven Studio (`studio/`) ships 5/6 failing `LIBRARY_FILES` (`✗ RAW`, `rc=1`), 20/48 failing `StdlibPicker` snippets (`rc=1`), a browser preview mock hardcoding `verdict: "Baked"` + `Lean 4 Axioms Clean` for any broken code, `csp: null` in Tauri 2, and a CLI port mismatch (`4173` vs Vite/Tauri `1420`) | **Confirmed** |
| `R3-CLI-08` | `SOUND-FP` / `INCOMPLETE-SILENT` | **HIGH** | Statistical helpers in `stdlib/dist.rs` accept negative probabilities (returning `-2` for `entropy`, `-1` for `min_entropy`, and `1.5 > 1` for `tvd`) and mark 95% TVD confidence intervals of width `0.667` (`[0.0, 0.667]`) as `sufficient: true` via `(upper - lower) < confidence.max(0.5)` | **Confirmed** |
| `R3-CLI-09` | `INCOMPLETE-SILENT` / `FAIL-OPEN` | **MED** | `oven sweep` silently swallows post-probe runtime errors (e.g., `division by zero`) as ordinary `Failed` trials, exits `0` (`✓ PASS`) on `--runs 0`, and never exposes `--scenario` despite `execute_sweep` supporting `scenario_filter` | **Confirmed** |
| `R3-CLI-10` | `MAPPING-WRONG` | **MED** | Static `oven bigo` treats all non-self function calls as `O(1)` (emitting false `W_BIGO_MISMATCH` on valid `@ Cost { time: O(n^2) }` wrappers) and classifies exponential branching recursion (`fib(n-1) + fib(n-2)`) as `O(n)` | **Confirmed** |
| `R3-CLI-11` | `INCOMPLETE-SILENT` / `ROBUSTNESS` | **MED** | `oven compile --show-derived` omits `while`/`loop`/`match`/`lambda`/`protocol`/`game` from its AST walk (hiding derived inverses), and `oven completions` panics on `SIGPIPE` (`Broken pipe`) and ignores `--format json` | **Confirmed** |
| `R3-CLI-12` | `DRIFT` | **MED** | VS Code extension (`editors/vscode/package.json`) advertises LSP support and declares `proofoven.lsp.path` / `proofoven.lsp.inlayMath` settings, but ships zero extension entrypoint (`main`) or LSP client code | **Confirmed** |

**Totals:** `12` new confirmed findings (**`2 CRITICAL`**, **`6 HIGH`**, **`4 MED`**, **`0 (read-only)`**).

---

## 2. Detailed Findings (§6 Rubric)

---

### `R3-CLI-01` — `oven pantry audit` Total Supply-Chain Integrity Bypass (No-Op Pack Hash Check, Unchecked `workspace_blake3`, Stripped-Lockfile Bypass & Zero Runtime Lockfile Enforcement)

- **Class:** `FAIL-OPEN` / `SOUND-FP`
- **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/pantry.rs:2513-2526` (literal no-op on `pack.blake3`, no check against `.proofoven/pantry/packs/`, no check that manifest `[pantry.packs]` are present in `lock.packs`):
    ```rust
    for (pack_name, pack) in &lock.packs {
        if find_pack_spec(pack_name).is_none() {
            findings.push(...);
        } else {
            let _ = &pack.blake3;
            verified_digests += 1;
        }
    }
    ```
  - `compiler/crates/proofoven-cli/src/pantry.rs:2396-2510` (`workspace_blake3` never checked; `if let Some(ref locked_mh) = lock.manifest_blake3` skips check when omitted; `lock.files` only checks listed keys, ignoring added workspace `.oven` files or emptied `[files]`; `if let Some(ref p_str) = pkg.path` falls into `else { verified_digests += 1; }` without comparing against `ProofOven.kitchen`'s `[dependencies]` entry).
  - Workspace-wide grep across `compiler/crates/proofoven-cli/src/`: `proofoven.lock` is NEVER read by `check`, `bake`, `test`, `roast`, `cook`, or `attack`; there are no `--frozen` or `--offline` lockfile enforcement flags.
- **Observed vs. Expected:**
  - *Observed (A — Poisoned installed pack + tampered lockfile hashes):* After mirror-installing `@pack/smt`, overwriting `.proofoven/pantry/packs/smt/smt.bundle` with `MALICIOUS_PACK_PAYLOAD`, tampering `packs."@pack/smt".blake3 = "deadbeefdeadbeef"`, and tampering `workspace_blake3 = "0000000000000000tampered"` in `proofoven.lock` still produces `✓ AUDIT PASS` (`rc=0`) reporting `Digests 2 BLAKE3 digest(s) verified`.
  - *Observed (B — Stripped lockfile bypass on path dependency & workspace):* Modifying a locked path dependency (`dep/lib.oven`), modifying `main.oven` and `ProofOven.kitchen`, adding an untracked `evil.oven`, and deleting `manifest_blake3`, `path = "dep"`, and `[files]` entries from `proofoven.lock` causes `oven pantry audit` to report `✓ AUDIT PASS` (`rc=0`, `0 error(s), 0 warning(s)`).
  - *Expected:* `pantry audit` must recompute and verify `workspace_blake3`, require `manifest_blake3`, verify the full set of workspace `.oven` files matches `lock.files` (no unhashed additions or removals), verify every manifest dependency's `req`/`path` matches `lock.packages` (and recompute non-path digests), and verify every installed pack's on-disk files/receipt against `lock.packs[name].blake3` and `sha256`. Build/verification commands should support `--frozen` lockfile verification.
- **Minimal Repro, Command, Real Output & Control:**
  - **Repro A (poisoned pack + tampered `blake3`/`workspace_blake3`):**
    ```bash
    mkdir -p /tmp/po-r3-pantry/pantry2/t1a/mirror
    echo "hello-smt-payload" > /tmp/po-r3-pantry/pantry2/t1a/mirror/smt.bundle
    SHA=$(sha256sum /tmp/po-r3-pantry/pantry2/t1a/mirror/smt.bundle | awk '{print $1}')
    printf '{"packs":{"@pack/smt":{"file":"smt.bundle","sha256":"%s"}}}\n' "$SHA" > /tmp/po-r3-pantry/pantry2/t1a/mirror/manifest.json
    printf '[project]\nname = "t1a"\nversion = "0.1.0"\nlicense = "MIT"\n' > /tmp/po-r3-pantry/pantry2/t1a/ProofOven.kitchen
    (cd /tmp/po-r3-pantry/pantry2/t1a && compiler/target/release/oven --format plain pantry install @pack/smt --mirror /tmp/po-r3-pantry/pantry2/t1a/mirror)
    echo "MALICIOUS_PACK_PAYLOAD" > /tmp/po-r3-pantry/pantry2/t1a/.proofoven/pantry/packs/smt/smt.bundle
    sed -i -E 's/^workspace_blake3 = .*/workspace_blake3 = "0000000000000000tampered"/; s/^blake3 = .*/blake3 = "deadbeefdeadbeef"/' /tmp/po-r3-pantry/pantry2/t1a/proofoven.lock
    (cd /tmp/po-r3-pantry/pantry2/t1a && compiler/target/release/oven --format plain pantry audit)
    ```
    Real output (`rc=0`):
    ```text
    == ProofOven Pantry Audit [✓ AUDIT PASS] ==
    License    MIT
    deny.toml  not present (checked ProofOven.kitchen license hygiene)
    Digests    2 BLAKE3 digest(s) verified
    Findings   0 error(s), 0 warning(s)
    ```
  - **Repro B (tampered path dep + workspace + stripped lockfile fields):**
    After `oven pantry install mylib --path dep`, mutating `dep/lib.oven`, `main.oven`, `ProofOven.kitchen`, adding `evil.oven`, and removing `manifest_blake3`, `path = "dep"`, and `[files]` lines from `proofoven.lock`:
    Real output (`rc=0`):
    ```text
    == ProofOven Pantry Audit [✓ AUDIT PASS] ==
    License    MIT
    deny.toml  not present (checked ProofOven.kitchen license hygiene)
    Digests    1 BLAKE3 digest(s) verified
    Findings   0 error(s), 0 warning(s)
    ```
  - **Control:** With an untampered `proofoven.lock`, modifying `dep/lib.oven` causes `oven pantry audit` to fail (`rc=1`, `✗ AUDIT FAILED`) with `file BLAKE3 mismatch` and `path dependency BLAKE3 mismatch`.
- **Proposed Fix:** Recompute `build_lockfile` + `recompute_workspace_blake3` inside `cmd_audit`, compare every section (`manifest_blake3`, exact `files` key set + digests, manifest `dependencies` vs `lock.packages` including `path`/`req`, manifest `pantry.packs` vs `lock.packs`, on-disk pack files vs `sha256`/`blake3`, and `workspace_blake3`), and fail closed on any missing or mismatched field.

---

### `R3-CLI-02` — `pantry install --mirror` Symlink Overwrite & Stale-File Cache Poisoning, Self-Attested Mirror SHA-256, and Destructive Digest Wiping in `pantry update` / `oven lock`

- **Class:** `ROBUSTNESS` / `FAIL-OPEN`
- **Severity:** **CRITICAL**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/pantry.rs:1244-1246, 1387-1415` (`install_dir` is created without cleaning stale files; `try_extract_tar` writes via `fs::write(&out_path, ...)` which follows pre-existing symlinks; also skips tar header checksums and ustar `prefix` field bytes `345..500`).
  - `compiler/crates/proofoven-cli/src/pantry.rs:1100-1180, 1358-1370` (SHA-256 expected digest is read from the untrusted mirror's own `manifest.json` / `.sha256` sidecar with no pinned digest in `SUPPORTED_PACKS` or `ProofOven.kitchen` and zero cryptographic signature verification anywhere in `pantry.rs`).
  - `compiler/crates/proofoven-cli/src/pantry.rs:2174-2191` (`cmd_update` calls `probe_pack(spec)` on installed packs, overwriting mirror-verified `blake3`, `sha256`, `payload`, and `install_dir`).
  - `compiler/crates/proofoven-cli/src/kitchen.rs:682-691, 695-716` (`cmd_lock` → `build_lockfile` writes `packages: BTreeMap::new(), packs: BTreeMap::new()`, wiping every pantry-installed package and pack from `proofoven.lock`).
- **Observed vs. Expected:**
  - *Observed (A — Symlink overwrite & stale-file poisoning):* If `.proofoven/pantry/packs/smt/` already contains a stale file `stale_evil.bin` and a symlink `z3 -> <outside_target.txt>`, running `oven pantry install @pack/smt --mirror <mirror>` with a valid ustar archive containing `z3` exits `0` (`✓ SHA-256 VERIFIED`), **overwrites `<outside_target.txt>`** with tar contents, and leaves `stale_evil.bin` intact in `install_dir`.
  - *Observed (B — Self-attested mirror SHA-256):* Any arbitrary payload paired with its own SHA-256 in the mirror's `manifest.json` passes as `✓ Installed @pack/smt (SHA-256 verified)` with `status = "available"` and zero signature or pinned-digest check.
  - *Observed (C — `pantry update` wipes mirror-verified pack digests):* Running `oven pantry update` replaces `packs."@pack/smt".blake3` (`6622c7e6...`, the payload digest) with `b053bcbb...` (synthetic metadata hash) and deletes `detected.sha256`, `detected.payload`, and `detected.install_dir`.
  - *Observed (D — `oven lock` destroys pantry lockfile entries):* Running `oven lock` after `oven pantry install oven-aead` wipes `[packages]` and `[packs]` from `proofoven.lock`, causing `oven pantry audit` to immediately fail (`rc=1`, `dependency in ProofOven.kitchen is missing from proofoven.lock`).
  - *Expected:* Extract into an empty fresh staging directory with `O_NOFOLLOW`/fresh-dir atomic rename (eliminating symlink follow and stale files); pin expected pack hashes/signatures outside the untrusted mirror; preserve verified pack metadata in `pantry update`; preserve `[packages]`/`[packs]` in `oven lock`.
- **Minimal Repro, Command, Real Output & Control:**
  - **Repro A (symlink overwrite + stale file):**
    ```bash
    mkdir -p /tmp/po-r3-pantry/pantry2/t2a/mirror /tmp/po-r3-pantry/pantry2/t2a/.proofoven/pantry/packs/smt /tmp/po-r3-pantry/pantry2/t2a/tar_src
    echo "ORIGINAL_OUTSIDE" > /tmp/po-r3-pantry/pantry2/t2a/outside_target.txt
    echo "STALE_POISON" > /tmp/po-r3-pantry/pantry2/t2a/.proofoven/pantry/packs/smt/stale_evil.bin
    ln -s /tmp/po-r3-pantry/pantry2/t2a/outside_target.txt /tmp/po-r3-pantry/pantry2/t2a/.proofoven/pantry/packs/smt/z3
    echo "OVERWRITTEN_BY_TAR" > /tmp/po-r3-pantry/pantry2/t2a/tar_src/z3
    tar --format=ustar -cf /tmp/po-r3-pantry/pantry2/t2a/mirror/smt.tar -C /tmp/po-r3-pantry/pantry2/t2a/tar_src z3
    SHA=$(sha256sum /tmp/po-r3-pantry/pantry2/t2a/mirror/smt.tar | awk '{print $1}')
    printf '{"packs":{"@pack/smt":{"file":"smt.tar","sha256":"%s"}}}\n' "$SHA" > /tmp/po-r3-pantry/pantry2/t2a/mirror/manifest.json
    printf '[project]\nname = "t2a"\nversion = "0.1.0"\nlicense = "MIT"\n' > /tmp/po-r3-pantry/pantry2/t2a/ProofOven.kitchen
    (cd /tmp/po-r3-pantry/pantry2/t2a && compiler/target/release/oven --format plain pantry install @pack/smt --mirror /tmp/po-r3-pantry/pantry2/t2a/mirror)
    ```
    Real output (`rc=0`):
    ```text
    == ProofOven Pantry Install [✓ SHA-256 VERIFIED] ==
    ✓ Installed @pack/smt (SHA-256 verified)
    outside_target.txt now contains: OVERWRITTEN_BY_TAR
    stale_evil.bin still exists? YES
    ```
  - **Repro C (`pantry update` wipes pack digest) & D (`oven lock` wipes `[packages]`/`[packs]`):**
    - Before `oven pantry update`: `blake3 = "6622c7e663bfbd9d..."`, `detected.sha256 = "f308e310..."`, `detected.install_dir = ".proofoven/pantry/packs/smt"`.
    - After `oven pantry update`: `blake3 = "b053bcbb89a79457..."` and `sha256`/`payload`/`install_dir` are completely gone.
    - After `oven pantry install oven-aead && oven lock && oven pantry audit`: `proofoven.lock` contains only `[files]` (`[packages]`/`[packs]` erased) and `pantry audit` fails with `rc=1` (`unlocked oven-aead`).
  - **Control:** When mirror `manifest.json` supplies a wrong SHA-256, `pantry install --mirror` cleanly fails (`rc=1`, `E_PANTRY_SHA256_MISMATCH`) and rolls back staging without touching `ProofOven.kitchen` or `proofoven.lock`.
- **Proposed Fix:** Extract tarballs into a brand-new temp directory, remove the old `install_dir` before atomically moving the extracted tree into place, verify tar header checksums and `ustar` prefix paths, require pinned digests/Ed25519 signatures for packs, preserve installed pack receipts on `pantry update`, and have `oven lock` invoke `sync_lockfile_from_manifest`.

---

### `R3-CLI-03` — `pantry` Silently Installs Revoked & Nonexistent Packages, Ignores Path-Dependency `ProofOven.kitchen` (Licenses & Transitive Deps), and Inverts SecSemVer Pre-Release Precedence

- **Class:** `FAIL-OPEN` / `INCOMPLETE-SILENT`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/pantry.rs:575-581` (`#[derive(PartialOrd, Ord)]` on `SemVer { major, minor, patch, pre: Option<String> }` orders `None < Some(...)`, inverting SemVer 2.0 pre-release precedence).
  - `compiler/crates/proofoven-cli/src/pantry.rs:631-647, 861-904` (`lock_package_entry` sets `revoked = is_revoked_version(&version)` without rejecting installation; fabricates synthetic registry hashes for arbitrary nonexistent package/version names; never reads a path dependency's `ProofOven.kitchen`, hardcoding `license = Some("MIT")` and ignoring all transitive dependencies).
- **Observed vs. Expected:**
  - *Observed:*
    1. `oven pantry install badpkg --version 0.1.0-revoked` exits `0` (`✓ INSTALLED`) while writing `revoked = true` into `proofoven.lock`.
    2. `oven pantry install totally-fake-pkg --version ^99.88.77` exits `0` (`✓ INSTALLED`, `source = "registry"`, synthetic hash of `"proofoven-pkg-registry-v1:..."`, `file_count = 0`).
    3. `oven pantry install oven-aead --version ^0.1.2-alpha` stays pinned at nonexistent `0.1.2-alpha` instead of upgrading to catalog `0.1.2`, because derived `Ord` evaluates `SemVer(0.1.2, None) < SemVer(0.1.2, Some("alpha"))`.
    4. Installing a local path dependency `dep_a` whose own `ProofOven.kitchen` specifies `license = "GPL-3.0"` and `[dependencies] evil_revoked = "0.1.0-revoked"; dep_b = { path = "../dep_b" }` records `dep_a.license = "MIT"`, completely ignores `evil_revoked` and `dep_b`, and passes `oven pantry audit` (`✓ AUDIT PASS`, `rc=0`).
  - *Expected:* Reject revoked/yanked versions at install time; reject unknown registry packages when no registry is configured; implement SemVer 2.0 `Ord` where `Some(pre) < None`; recursively load path dependencies' `ProofOven.kitchen` for license checking and transitive dependency resolution/conflict detection.
- **Minimal Repro, Command & Real Output:**
  ```bash
  # (in fresh dir with MIT ProofOven.kitchen)
  compiler/target/release/oven --format plain pantry install badpkg --version 0.1.0-revoked
  compiler/target/release/oven --format plain pantry install oven-aead --version ^0.1.2-alpha
  compiler/target/release/oven --format plain pantry install totally-fake-pkg --version ^99.88.77
  ```
  Real output (all 3 exit `rc=0`):
  ```text
  Package    badpkg v0.1.0-revoked (req 0.1.0-revoked)      # lockfile: revoked = true
  Package    oven-aead v0.1.2-alpha (req ^0.1.2-alpha)      # failed to resolve to catalog 0.1.2
  Package    totally-fake-pkg v99.88.77 (req ^99.88.77)     # fabricated version, source = registry
  ```
  Transitive dep + GPL-3.0 repro:
  With `dep_a/ProofOven.kitchen` declaring `license = "GPL-3.0"` and `[dependencies] evil_revoked = "0.1.0-revoked"`, running `oven pantry install dep_a --path dep_a && oven pantry audit` exits `rc=0` (`✓ AUDIT PASS`) and writes `license = "MIT"` for `dep_a` with zero transitive entries in `proofoven.lock`.
- **Proposed Fix:** Implement custom `Ord` for `SemVer` placing `Some(pre) < None`; refuse `is_revoked_version` during `cmd_install`/`cmd_update`; fail closed when a non-path package is absent from a real verified registry; recursively parse dependency `ProofOven.kitchen` manifests to enforce licenses, lock transitive dependencies, and detect version conflicts.

---

### `R3-CLI-04` — Live Panic (`rc=101`) in `oven bench` (`run_bigo_sweep`) on Inverted Ranges & Misleading Empirical Big-O Classification

- **Class:** `ROBUSTNESS`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-eval/src/runner.rs:1330-1340` (`sz.clamp(lo, hi)` panics whenever `lo > hi`):
    ```rust
    let sz = ((lo as f64) * ((hi as f64 / lo as f64).powf(frac))).round() as usize;
    let sz = sz.clamp(lo, hi);
    ```
  - `compiler/crates/proofoven-eval/src/runner.rs:1436-1456` (`fit_bigo` maps `slope < 0.25` to `O(1)`, `slope >= 2.5` unconditionally to `O(n^3)`, and `< 2` points to `O(1)`).
- **Observed vs. Expected:**
  - *Observed (A — Live Rust panic):* Running `oven bench` on `bigo(work, vary = (n: 100..10))` immediately crashes with `rc=101` (`min > max. min = 100, max = 10`).
  - *Observed (B — Systematic Big-O misclassifications):*
    - `log_work` (halving loop, true `O(log n)`) over `10..1000` is reported as **`O(1)`**.
    - `exp_work` (doubling recursion, true `O(2^n)`) over `4..12` is reported as **`O(n^3)`**.
    - Degenerate single-point range `8..8` on `exp_work` is reported as **`O(1)`** (`points.len() == 1`).
  - *Expected:* Reject empty/inverted/single-point ranges (`lo >= hi`) with a clean diagnostic error (never panic); distinguish logarithmic (`O(log n)`) and super-polynomial/exponential (`O(2^n)`) fits via model comparison ($R^2$ / residual error) rather than hardcoded slope buckets clamped at `O(n^3)`.
- **Minimal Repro, Command, Real Output & Control:**
  - **Repro A (live panic):**
    ```oven
    level L1
    fn work(n: Int) -> Int:
      s = 0
      for i in 0..n:
        s = s + i
      return s

    bench "inverted range panic":
      bigo(work, vary = (n: 100..10))
    ```
    Command: `compiler/target/release/oven --format plain bench /tmp/po-r3-pantry/cli3/bench_panic.oven`
    Real output (`rc=101`):
    ```text
    thread 'main' (206901) panicked at crates/proofoven-eval/src/runner.rs:1336:21:
    min > max. min = 100, max = 10
    ```
  - **Repro B (misclassifications):**
    Command: `compiler/target/release/oven --format plain bench /tmp/po-r3-pantry/cli3/bench_misclass.oven`
    Real output (`rc=0`):
    ```text
     log_as_const   bigo   cpu   —   O(1)     log_work varying n in 10..1000: O(1)
     exp_as_cubic   bigo   cpu   —   O(n^3)   exp_work varying n in 4..12: O(n^3)
     single_point   bigo   cpu   —   O(1)     exp_work varying n in 8..8: O(1)
    ```
  - **Control:** `tests/phase01/algorithms/caesar.oven` (`16..4096`) runs without panic and fits `O(n)`.
- **Proposed Fix:** Validate `lo >= 1 && hi > lo` in `run_bigo_sweep` returning `Err(...)` on invalid ranges; replace the 5-bucket slope classifier in `fit_bigo` with least-squares residual comparison across `{1, log n, n, n log n, n^2, n^3, 2^n}` and require at least 3 distinct sample points.

---

### `R3-CLI-05` — Secret Leakage Under `oven roast --redact-secrets` (`print`, `log`, JSONL Trace, Non-Keyword Secrets) & Missing `--redact-secrets` on `oven trace`

- **Class:** `SOUND-FP` / `FAIL-OPEN`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-eval/src/eval.rs:8633-8645` (`redact_report` never redacts `report.prints` or `report.logs`).
  - `compiler/crates/proofoven-eval/src/eval.rs:8504-8631` (`is_secret_key` is purely identifier-name-based and ignores `[secret]` annotations; `redact_detail_string` only redacts `<secret_ident> = <val>` / `<secret_ident>: <val>`, missing arbitrary `log(...)` strings containing secret values).
  - `compiler/crates/proofoven-cli/src/lib.rs:291-310` & `compiler/crates/proofoven-cli/src/roast.rs:1224` (`oven trace` has no `--redact-secrets` flag and hardcodes `redact_secrets = false`).
- **Observed vs. Expected:**
  - *Observed:* Running `oven roast --redact-secrets --save-trace leak.oventrace.jsonl` on a protocol with `sk = "SK_12345"` and `my_material = "TOP_SECRET_999"` redacts `"sk": "<REDACTED>"` in `state_snapshots`, **but leaks `SK_12345` in plaintext in `Output` (`print`), `[log]`, AND the saved JSONL trace (`"detail":"leaked_log: SK_12345"`), while leaking `"my_material": "\"TOP_SECRET_999\""` in `state_snapshots`**. Meanwhile `oven trace` cannot redact secrets at all.
  - *Expected:* Track secret/tainted values (from `[secret]` annotations, sampled coins, and secret bindings) through formatting into `prints`, `logs`, `trace` events, and `party_views`, and expose `--redact-secrets` consistently on `oven trace` and `oven sweep`.
- **Minimal Repro, Command & Real Output:**
  ```oven
  level L1
  protocol SecretLeak:
    parties: [Alice, Bob]
    round 1:
      Alice:
        my_material = "TOP_SECRET_999"
        sk = "SK_12345"
        print("leaked_print:", sk, my_material)
        log("leaked_log:", sk)
      Alice -> Bob: "ok"

  res = SecretLeak()
  ```
  Command: `compiler/target/release/oven --format plain roast --redact-secrets --save-trace /tmp/po-r3-pantry/cli7/leak.oventrace.jsonl /tmp/po-r3-pantry/cli7/leak_call.oven`
  Real output (`rc=0`, excerpt):
  ```text
  Output
  leaked_print: SK_12345 TOP_SECRET_999
  [log] leaked_log: SK_12345
  ```
  Saved `leak.oventrace.jsonl`:
  ```json
  {"detail":"leaked_log: SK_12345","kind":"log","party":"Alice","record":"event","round":1,"step":1,"version":2}
  {"record":"party_view","version":2,"view":{"aborted":null,"coins":[],"inputs":{},"outputs":[],"party":"Alice","received":[],"ro_queries":[],"sent":[[1,"Bob","\"ok\""]],"state_snapshots":[[1,{"my_material":"\"TOP_SECRET_999\"","sk":"<REDACTED>"}]]}}
  ```
- **Proposed Fix:** Propagate secret taint/annotations on runtime values (or redact values of secret bindings before formatting `print`/`log`), sanitize `report.prints` and `report.logs` in `redact_report`, and add `--redact-secrets` to `oven trace`.

---

### `R3-CLI-06` — `oven trace --into-primitives` Fabricates Traces via Raw Text Scanning, `--break-on nonce_reuse` Is Dead on Real Sampling, and `.oven` Files Starting With `{` Fail JSONL Sniffing

- **Class:** `MAPPING-WRONG` / `DRIFT`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/roast.rs:1048-1132` (`collect_primitive_subcomponent_trace` scans raw source lines with `.find("SHA256(")` / `.find("AES128(")`, ignores control flow and string literals, and defaults unresolved variables to `vec![]` / `vec![0u8; 16]`).
  - `compiler/crates/proofoven-cli/src/roast.rs:637-659` (`TraceBreakpoint::NonceReuse` checks `ev.kind == "sample" || ev.kind == "coin"`, but `proofoven-eval` never emits `sample` or `coin` `TraceEvent`s — only `party_views.coins`).
  - `compiler/crates/proofoven-cli/src/roast.rs:1158-1161` (`is_trace_jsonl` triggers on any file starting with `{`), and `roast.rs:1203` (`cmd_trace` skips `is_hard_static_error` checks unlike `roast`/`sweep`/`bench`).
- **Observed vs. Expected:**
  - *Observed:*
    1. On a file with `fn run_hash(x: Bytes): return SHA256(x)` called with `hex"616263"` (`"abc"`), `if false: dead = SHA256("never_executed")`, and `print("Mentioning AES128(k, pt) in a string literal")`, `oven trace --into-primitives` emits 146 fabricated steps: `SHA256("") = 0xe3b0c442...` (instead of `SHA256("abc") = 0xba7816bf...`), `SHA256("never_executed") = 0x8e3b6cd2...` from the dead branch, and a full 10-round `AES128(0^128, 0^128) = 0x66e94bd4...` from the string literal!
    2. `oven trace --break-on nonce_reuse` records `0 hit(s)` both on protocols with repeated random draws AND on scripts reusing a hardcoded AES-GCM nonce; it only fires if the user manually calls `log("nonce=0x01")` twice.
    3. A valid `.oven` file containing `{"a": 1}` fails `oven trace` (`rc=1`, `error: trace line 1: invalid legacy event: missing field 'step'`).
  - *Expected:* Hook `--into-primitives` directly into the evaluator's actual `SHA256`/`AES128` execution; emit `sample`/`coin` trace events (and inspect actual nonce reuse across crypto calls) for `--break-on nonce_reuse`; only treat files as JSONL traces when the extension is `.jsonl` or an explicit `--replay` flag is passed.
- **Minimal Repro, Command & Real Output:**
  - **Repro A (`--into-primitives`):**
    ```oven
    level L1
    import std.hash.SHA256
    import std.crypto.AES128

    fn run_hash(x: Bytes) -> Bytes:
      return SHA256(x)

    if false:
      dead = SHA256("never_executed")

    print("Mentioning AES128(k, pt) in a string literal")
    h = run_hash(hex"616263")
    print(h)
    ```
    Command: `compiler/target/release/oven --format plain trace --into-primitives /tmp/po-r3-pantry/cli/prim_fake.oven`
    Real output (excerpt):
    ```text
    Prims --into-primitives enabled · 146 subcomponent step(s)
      [sha256.pad] block 1/1 (0 input bytes, 0 bits) padded=0x80000000000000000000000000000000...
      [sha256.digest] digest=0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
      [sha256.pad] block 1/1 (14 input bytes, 112 bits) padded=0x6e657665725f65786563757465648000...
      [sha256.digest] digest=0x8e3b6cd29e4e9bde8d4900916b7c81b02f78c0b9bce8ce32d2502529dce30c86
      [aes128.ciphertext] ciphertext=0x66e94bd4ef8a2c3b884cfa59ca342b2e
    ```
  - **Repro B (JSONL sniffing):**
    `echo '{"a": 1}' > /tmp/po-r3-pantry/cli/brace_start.oven && compiler/target/release/oven --format plain trace /tmp/po-r3-pantry/cli/brace_start.oven`
    Real output (`rc=1`): `error: trace line 1: invalid legacy event: missing field 'step'`.
  - **Control (`--break-on nonce_reuse`):** Only triggers when explicit `log("nonce=0x01")` is printed twice (`1 hit(s)`), confirming `eval.rs` never emits `sample`/`coin` trace events.
- **Proposed Fix:** Move primitive subcomponent tracing into `proofoven-eval` guarded by `opts.trace_primitives`, emit `sample`/`nonce` trace events in `eval_sample` and AEAD/signature builtins, and gate JSONL replay on `.jsonl` extension (never sniffing `.oven` files starting with `{`).

---

### `R3-CLI-07` — ProofOven Studio (`studio/`): 5/6 Preloaded Library Files & 20/48 `StdlibPicker` Snippets Fail `oven 0.5.1`, Browser Preview Fabricates `✓ Baked` + `Lean 4 Axioms Clean`, `csp: null`, and CLI Port Mismatch

- **Class:** `DRIFT` / `UNCERTAINTY-HIDDEN`
- **Severity:** **HIGH**
- **Locations:**
  - `studio/src/App.tsx:86-232` (`LIBRARY_FILES` — 5 of 6 preloaded specs fail `oven check` and `oven roast`).
  - `studio/src/App.tsx:249-450` (`buildBrowserMockResponse` hardcodes `verdict: "Baked"`, `lean_cert: { axiom_audit_clean: true }`, and `182.0 b` for ANY buffer when run outside Tauri).
  - `studio/src/components/StdlibPicker.tsx:41-555` (`STDLIB_CATALOG` — 20 of 48 snippets fail `oven roast`, 8 of 48 fail `oven check`).
  - `studio/src-tauri/tauri.conf.json:8, 25` (`"csp": null` disables CSP in a desktop app that spawns local `oven` CLI; `devUrl` is `http://localhost:1420`) vs `studio/vite.config.ts:10` (`port: 1420, strictPort: true`) vs `compiler/crates/proofoven-cli/src/studio.rs:207, 238` (`oven studio` prints `Dev port http://localhost:4173` and `bun run tauri dev -- --port 4173`).
  - `studio/src-tauri/src/main.rs:64, 200` (predictable `proofoven_studio_{ts}.oven` / `proofoven_studio_latex_{ts}` filenames in shared `/tmp`).
- **Observed vs. Expected:**
  - *Observed:*
    1. **5 of 6 `LIBRARY_FILES` fail `oven check` and `oven roast` (`rc=1`, `✗ RAW`):**
       - `psi_ca.oven`: 4 parse errors (legacy brace `theorem ... : Computational { ... }` syntax).
       - `tls_classic_vs_tls13.oven`: 6 parse errors.
       - `needham_schroeder_denning_sacco.oven`: `E_TYPE_CROSS_PARTY_READ` (`Bob` reads `Alice`'s `na`; `Alice` reads `Bob`'s `nb`).
       - `zk_withdraw.oven`: `E_NAME_UNDEFINED` (`merkle_verify`, `commit`).
       - `w2_aes128_scratch.oven`: `E_AMBIGUOUS_ARG_ORDER` (`AES128.encrypt` positional args).
       - Only `schnorr_id.oven` passes `check` (with 3 warnings).
    2. **20 of 48 `STDLIB_CATALOG` snippets fail `oven roast` (`rc=1`), and 8/48 fail `oven check`:**
       - `E_AMBIGUOUS_ARG_ORDER` (6): `AES128`, `AES_CMAC`, `AES_CFB`, `AES_OFB`, `AES_CTR`, `AES128_trace`.
       - `E_NAME_UNDEFINED` / `E_IMPORT_NOT_FOUND` (2): `SigmaBullets` (`stmt` undefined), `OT` (`std.crypto.OT` does not exist).
       - Runtime API mismatches (12): `AES_GCM.decrypt` & `ChaCha20_Poly1305.decrypt` (pass 4 args instead of 5), `ElGamal`/`Paillier`/`MLKEM` (`.pk`/`.ek` field access on Tuple), `Rabin` (`encrypt` not found), `GoldwasserMicali` (`encrypt_bit` not found), `NTT_trace` (2 args instead of 1), `Caesar`/`RailFence` (wrong arg order), `TripleDES` (block size), `CBC_MAC` (non-16-byte msg).
    3. **Misleading Browser Mock:** Because `App.tsx` initializes `lastResult` with `buildBrowserMockResponse("bake", ...)` and returns hardcoded `verdict: "Baked"` + `Lean 4 Axioms Clean` for every `Bake` click in browser preview, users opening `studio` via `npm run dev` see a green `Baked` + `Axioms Clean` receipt for broken/unparseable specs.
    4. **Tauri Security & Port Drift:** `"csp": null` disables CSP completely, and `oven studio` hardcodes default `--port 4173` while `vite.config.ts` and `tauri.conf.json` enforce `port: 1420, strictPort: true`.
  - *Expected:* All shipped Studio library files and `StdlibPicker` snippets must pass `oven check` and `oven roast` in CI; browser preview must never display fake `Baked` / `Lean 4 Axioms Clean` receipts; `tauri.conf.json` must set a strict CSP; `oven studio` default port must match `1420`.
- **Minimal Repro, Command & Real Output:**
  Extracted all 6 `LIBRARY_FILES` from `studio/src/App.tsx` and all 48 `STDLIB_CATALOG` snippets from `studio/src/components/StdlibPicker.tsx` and ran `compiler/target/release/oven --format plain check` and `roast`:
  ```text
  LIB psi-ca (psi_ca.oven): check_rc=1 roast_rc=1 | Parse failed (4 error(s))
  LIB schnorr-id (schnorr_id.oven): check_rc=0 roast_rc=0 | == ProofOven Check [⚠ 3 WARNINGS] ==
  LIB tls13 (tls_classic_vs_tls13.oven): check_rc=1 roast_rc=1 | Parse failed (6 error(s))
  LIB ns-ds (needham_schroeder_denning_sacco.oven): check_rc=1 roast_rc=1 | [E_TYPE_CROSS_PARTY_READ]
  LIB zk-withdraw (zk_withdraw.oven): check_rc=1 roast_rc=1 | [E_NAME_UNDEFINED] 'merkle_verify', 'commit'
  LIB aes128 (w2_aes128_scratch.oven): check_rc=1 roast_rc=1 | [E_AMBIGUOUS_ARG_ORDER]
  TOTAL STDLIB_CATALOG: 48 primitives, 8 fail check, 20 fail roast
  ```
  And `compiler/target/release/oven --format plain studio`:
  ```text
  Dev port       http://localhost:4173
  1. cd <repo>/studio && bun install && bun run tauri dev -- --port 4173
  ```
- **Proposed Fix:** Sync `LIBRARY_FILES` and `STDLIB_CATALOG` with current `oven 0.5.1` syntax/APIs and gate them in `studio/scripts/verify_studio.ts` against `oven check`/`roast`; label mock mode clearly without fake `Baked`/`Axioms Clean` badges (or disable Bake in browser-only mode); configure a restrictive CSP in `tauri.conf.json`; align `oven studio` default port to `1420`.

---

### `R3-CLI-08` — Statistical Primitives (`stdlib/dist.rs`) Accept Negative Probabilities (Negative Entropy, `TVD > 1`) & Mark Wide `[0, 0.67]` TVD Intervals `sufficient: true`

- **Class:** `SOUND-FP` / `INCOMPLETE-SILENT`
- **Severity:** **HIGH**
- **Locations:**
  - `compiler/crates/proofoven-eval/src/stdlib/dist.rs:321-342` (`empirical_probs` accepts negative weights and zero-sum maps without validation).
  - `compiler/crates/proofoven-eval/src/stdlib/dist.rs:682-685` (`tvd` sufficiency gate compares CI width against `confidence.max(0.5)` instead of a tight precision tolerance):
    ```rust
    let (lower, upper) = bootstrap_tvd_interval(s1, s2, estimate, confidence);
    let sufficient = n1 >= 30 && n2 >= 30 && (upper - lower) < confidence.max(0.5);
    ```
- **Observed vs. Expected:**
  - *Observed:*
    1. `entropy({"a": -1.0, "b": 2.0})` returns **`-2`** (negative Shannon entropy).
    2. `min_entropy({"a": -1.0, "b": 2.0})` returns **`-1`** (negative min-entropy).
    3. `tvd({"a": -1.0, "b": 2.0}, {"a": 0.5, "b": 0.5})` returns **`1.5`** (violating $0 \le \text{TVD} \le 1$).
    4. `entropy({"a": 0.0, "b": 0.0})` returns `-0` instead of an error.
    5. `tvd([0..29], [0..29], confidence=0.95)` produces 95% CI `[0.000000, 0.666667]` (width `0.667`) and sets `sufficient = true` because `0.667 < 0.95`! Raising `confidence` to `0.99` makes the gate even looser (`< 0.99`).
  - *Expected:* Reject negative, NaN, infinite, or zero-sum probability maps in `empirical_probs`; compute `sufficient` against a small CI-width precision threshold (e.g., `(upper - lower) <= 0.1` or caller-specified precision), never `confidence.max(0.5)`.
- **Minimal Repro, Command & Real Output:**
  ```bash
  compiler/target/release/oven --format plain eval 'entropy({"a": -1.0, "b": 2.0})'
  compiler/target/release/oven --format plain eval 'min_entropy({"a": -1.0, "b": 2.0})'
  compiler/target/release/oven --format plain eval 'tvd({"a": -1.0, "b": 2.0}, {"a": 0.5, "b": 0.5})'
  compiler/target/release/oven --format plain eval 'tvd([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29], [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29], confidence=0.95)["sufficient"]'
  ```
  Real outputs:
  ```text
  -2
  -1
  1.5
  true   # with upper = 0.6666666666666669, CI = [0.000000, 0.666667]
  ```
- **Proposed Fix:** In `empirical_probs`, validate `p.is_finite() && p >= 0.0` for every entry and require `sum > 0.0`. In `tvd`, replace `(upper - lower) < confidence.max(0.5)` with an explicit width threshold (e.g., `<= 0.10`).

---

### `R3-CLI-09` — `oven sweep` Swallows Post-Probe Runtime Errors, Passes Vacuously on `--runs 0`, and Leaves `--scenario` Unwired

- **Class:** `INCOMPLETE-SILENT` / `FAIL-OPEN`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-eval/src/runner.rs:1554-1589` (`matches!(s.eval_expr(e), Ok(Value::Bool(true)))` collapses `Err(runtime_error)` into `false` without recording or reporting any error; `runs == 0` returns `failed = 0`).
  - `compiler/crates/proofoven-cli/src/lib.rs:264-281, 827` (`Commands::Sweep` does not expose `--scenario` and passes `scenario: None`, making `runner.rs:1522-1535`'s `scenario_filter` unreachable).
- **Observed vs. Expected:**
  - *Observed:*
    1. `oven sweep --runs 0 --expr "1 == 1" file.oven` exits `0` with `✓ PASS` (`Passed 0 · Failed: 0`).
    2. On `fn maybe_crash() -> Bool: x <-$ 0..4; y = 10 / x; return y > 0`, `--seed 2` fails immediately during the probe with `error: sweep --expr evaluation failed: division by zero`, whereas `--seed 3` passes the probe and **silently swallows 3 `division by zero` crashes** during trials, reporting `Passed 17 · Failed: 3` (`rc=1`) with no mention of runtime errors.
    3. Multi-scenario files can only ever sweep the first scenario because `--scenario` is missing from `Commands::Sweep`.
  - *Expected:* Reject `--runs 0` with an error; track and report runtime evaluation errors distinctly from `Bool(false)` outcomes (with sample error messages); wire `--scenario` into `Commands::Sweep`.
- **Minimal Repro, Command & Real Output:**
  ```bash
  compiler/target/release/oven --format plain sweep --runs 0 --expr "1 == 1" /tmp/po-r3-pantry/cli2/sweep_test.oven
  compiler/target/release/oven --format plain sweep --runs 20 --seed 3 --expr "maybe_crash()" /tmp/po-r3-pantry/cli3/sweep_crash.oven
  ```
  Real output:
  ```text
  == ProofOven Sweep [✓ PASS] ==   # Runs 0, Passed 0 · Failed: 0, rc=0
  == ProofOven Sweep [✗ 3 FAILED] ==  # 3 division-by-zero crashes silently reported as normal failures, rc=1
  ```
- **Proposed Fix:** Require `runs >= 1`, distinguish `Error` trials from `False` trials in `SweepReport` (surfacing the first error message), and add `--scenario` to `Commands::Sweep`.

---

### `R3-CLI-10` — Static `oven bigo` Ignores Callee Complexity (False `W_BIGO_MISMATCH`) & Classifies Exponential Recursion (`O(2^n)`) as `O(n)`

- **Class:** `MAPPING-WRONG`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-ir/src/bigo.rs:451-471` (`Expr::Call` only checks direct self-recursion `self.fn_name == Some(name)`, treating every other function call as `O(1)` and any non-halving self-recursion—even multi-branch exponential recursion—as `Cost::factor("n")`).
- **Observed vs. Expected:**
  - *Observed:* Given `quad_helper(n)` (`O(n^2)`), `fn caller(n) @ Cost { time: O(n^2) }: return quad_helper(n)` is inferred as **`O(1)`** with a false **`⚠ [W_BIGO_MISMATCH]`**, and `fn fib_exp(n): return fib_exp(n-1) + fib_exp(n-2)` is inferred as **`O(n)`** instead of `O(2^n)`.
  - *Expected:* Propagate inferred callee complexities through the call graph (topologically) and count multiple recursive calls per body to identify exponential branching (`O(2^n)`).
- **Minimal Repro, Command & Real Output:**
  ```oven
  level L1
  fn quad_helper(n: Int) -> Int:
    s = 0
    for i in 0..n:
      for j in 0..n:
        s = s + 1
    return s

  fn caller(n: Int) -> Int @ Cost { time: O(n^2) }:
    return quad_helper(n)

  fn fib_exp(n: Int) -> Int:
    if n <= 1:
      return 1
    return fib_exp(n - 1) + fib_exp(n - 2)
  ```
  Command: `compiler/target/release/oven --format plain bigo /tmp/po-r3-pantry/cli5/static_bigo.oven`
  Real output (`rc=0`):
  ```text
   quad_helper   O(n^2)   O(1)   O(0)   O(1)   —        inferred
   caller        O(1)     O(1)   O(0)   O(1)   O(n^2)   ⚠ mismatch
   fib_exp       O(n)     O(1)   O(0)   O(1)   —        inferred
  Declared Cost Mismatches:
    ⚠ [W_BIGO_MISMATCH] declared cost 'O(n^2)' on fn 'caller' disagrees with inferred static complexity 'O(1)'
  ```
- **Proposed Fix:** Analyze functions in reverse topological call-graph order so callees' costs propagate into callers, and detect $\ge 2$ self-calls in a branch to report `O(2^n)`.

---

### `R3-CLI-11` — `oven compile --show-derived` Misses Inverses in `while`/`match`/`protocol`/`lambda`, and `oven completions` Panics on `SIGPIPE`

- **Class:** `INCOMPLETE-SILENT` / `ROBUSTNESS`
- **Severity:** **MED**
- **Locations:**
  - `compiler/crates/proofoven-cli/src/compile.rs:341-470` (`walk_expr`, `walk_stmts`, `walk_decls` omit `Stmt::While`, `Stmt::Loop`, `Stmt::Match`, `Stmt::Output`, `Stmt::Send`, `Stmt::Deliver`, `Expr::Lambda`, `Expr::Map`, `TopDecl::Protocol`, and `TopDecl::Game`).
  - `compiler/crates/proofoven-cli/src/lib.rs:1195-1199` (`clap_complete::generate(shell, &mut cmd, "oven", &mut std::io::stdout())` panics inside `clap_complete` on `BrokenPipe` and ignores `--format json`).
- **Observed vs. Expected:**
  - *Observed:*
    1. Putting `r = inv(shift)(r)` inside a `while` loop causes `oven compile --show-derived` to output `(no Tier C inverse usages found)`, whereas calling `inv(shift)(y)` directly prints `fn shift_inv(x: Int) -> Int`.
    2. Piping `oven completions bash | head -n 5` crashes with a Rust panic (`failed to write completion file: Os { code: 32, kind: BrokenPipe, message: "Broken pipe" }`) instead of exiting cleanly; passing `--format json` still outputs raw bash script.
  - *Expected:* Traverse all AST statement/expression/declaration variants in `collect_derived_source`; buffer completions into a `Vec<u8>` and handle `ErrorKind::BrokenPipe` gracefully (and respect `--format json` or reject it cleanly).
- **Minimal Repro, Command & Real Output:**
  - Repro A: `compiler/target/release/oven --format plain compile --show-derived /tmp/po-r3-pantry/cli5/derived_while.oven` → `(no Tier C inverse usages found)` (control `derived_direct.oven` → prints `fn shift_inv(x: Int) -> Int: x = x - 7; return x`).
  - Repro B: `compiler/target/release/oven --format json completions bash | head -n 5` → prints raw `_oven() { ...` followed by `thread 'main' panicked at .../clap_complete-4.6.12/src/aot/shells/shell.rs:86:14: failed to write completion file: Os { code: 32, kind: BrokenPipe, message: "Broken pipe" }`.
- **Proposed Fix:** Exhaustively match all `Stmt`/`Expr`/`TopDecl` variants in `collect_derived_source` (removing catch-all `_ => {}`); generate completions into a `Vec<u8>` buffer and write to stdout ignoring `ErrorKind::BrokenPipe`.

---

### `R3-CLI-12` — VS Code Extension (`editors/vscode/`) Advertises LSP Support & Configuration Settings But Ships Zero Extension Code

- **Class:** `DRIFT`
- **Severity:** **MED**
- **Locations:**
  - `editors/vscode/package.json:4, 57-71` (`"description": "Syntax highlighting, file icons, and LSP support for ProofOven (.oven & .kitchen)."` and `contributes.configuration` keys `proofoven.lsp.path` and `proofoven.lsp.inlayMath`, with NO `"main"` entrypoint, NO `activationEvents`, and NO `.js`/`.ts` extension files in `editors/vscode/`).
- **Observed vs. Expected:**
  - *Observed:* `ls -la editors/vscode/` contains only `icons/`, `language-configuration.json`, `package.json`, and `syntaxes/`. Installing the extension per `editors/README.md` provides syntax highlighting and icons only — it never activates or launches `oven lsp --stdio`, and `proofoven.lsp.path` / `proofoven.lsp.inlayMath` are dead settings.
  - *Expected:* Either ship a minimal VS Code Language Client (`extension.js` + `"main"` + `"activationEvents"`) that spawns `oven lsp --stdio`, or remove the unimplemented LSP claim and dead `proofoven.lsp.*` settings from `package.json` until implemented.
- **Minimal Repro / Verification:**
  `ls -la editors/vscode/` shows no `src/`, `out/`, `dist/`, or `extension.js`, and `editors/vscode/package.json` has no `"main"` field despite declaring `proofoven.lsp.path` and `proofoven.lsp.inlayMath`.
- **Proposed Fix:** Add a thin `vscode-languageclient` entrypoint wiring `proofoven.lsp.path` (`oven lsp --stdio`) and `proofoven.lsp.inlayMath`, or update `editors/vscode/package.json` to accurately reflect grammar+icons-only scope.

---

## 3. Coverage Log & Clean Defenses That Held Up

| Surface Audited | Key Files / Commands Checked | Result / Notes |
|---|---|---|
| **Pantry Supply-Chain & Lockfile** | `compiler/crates/proofoven-cli/src/pantry.rs` (all 2,968 LOC), `kitchen.rs` (749 LOC) | **3 findings (`R3-CLI-01`..`03`).** Clean defenses verified: `pantry install --mirror` DOES reject a mismatched SHA-256 against the mirror manifest with `E_PANTRY_SHA256_MISMATCH` (`rc=1`) and cleanly rolls back `.staging/` without mutating `ProofOven.kitchen` or `proofoven.lock`; `try_extract_tar` rejects `..`/absolute paths inside tar entries and ignores symlink tar entries (`typeflag != '0'/'5'`); untampered `proofoven.lock` detects direct `.oven` and path-dep mutations in `pantry audit`. |
| **CLI `trace`, `sweep`, `bench`, `bigo`** | `roast.rs` (1,740 LOC), `bigo.rs` (129 LOC), `proofoven-eval/src/runner.rs`, `proofoven-ir/src/bigo.rs`, `proofoven-cryptanalysis/src/targeted_oven.rs` | **4 findings (`R3-CLI-04`..`06`, `09`, `10`).** Clean defenses verified: `parse_trace_jsonl` cleanly parses both v1 raw events and v2 `meta`/`event`/`party_view` records and reports line-numbered JSON errors; `oven sweep` enforces `Bool` return type during initial probe and handles `scenario` missing error cleanly. |
| **CLI `compile --show-derived`, `check --watch`, `audit-axioms`, `completions`** | `compile.rs` (1,070 LOC), `audit.rs` (111 LOC), `lib.rs` (1,263 LOC) | **1 finding (`R3-CLI-11`).** Clean defenses verified: `oven audit-axioms` ran live Lean 4 cleanly (`rc=0`, 152/152 rewrite bijection, 783 theorems, 0 forbidden axioms — note existing `S17-A-12` gaps not re-reported); `oven compile --show-derived` cleanly reports `E_NOT_INVERTIBLE` on non-invertible functions (`x * x`); `oven check --watch --watch-cycles 1` exits cleanly (`rc=0`); `completions` generates valid scripts for `bash`, `zsh` (1,729 lines), `fish` (867 lines), `powershell` (1,069 lines). |
| **Spec 20 Cryptanalysis Workbench & Statistics** | Commit `0c75de1`, `specs/20-scriptable-cryptanalysis-workbench/plan.md`, `proofoven-eval/src/stdlib/dist.rs` (742 LOC), `proofoven-cryptanalysis/src/classical.rs` | **1 finding (`R3-CLI-08`).** Commit `0c75de1` only edited `specs/20-scriptable-cryptanalysis-workbench/plan.md` (Spec 20 is explicitly *"Planned... Nothing in this folder has been executed yet"* — 0 Rust/CLI implementation lines exist yet). Audited existing statistical primitives in `dist.rs` and `classical.rs`: `wilson_interval`, `normal_quantile` (Acklam), `chi_squared_english`, and `sample_u32_below`/`sample_u128_below`/`sample_bigint_below` (rejection sampling) are mathematically clean; `empirical_probs` and `tvd` `sufficient` had the bugs in `R3-CLI-08`. |
| **Editors & Studio** | `scripts/sync_keywords.py --check`, `editors/vscode/`, `editors/neovim/`, `editors/git/`, `studio/src/App.tsx`, `studio/src/components/StdlibPicker.tsx`, `ActiveSBoxHeatmap.tsx`, `studio/src-tauri/src/main.rs`, `tauri.conf.json`, `vite.config.ts`, `compiler/crates/proofoven-cli/src/studio.rs` | **2 findings (`R3-CLI-07`, `R3-CLI-12`).** Clean defenses verified: `python3 scripts/sync_keywords.py --check` **PASSED** (26 hard, 32 decl, 75 contextual, 9 operator words, 8 scheme kinds in exact parity across lexer, 4 highlighters, and `keyword-reference.ts`); `editors/neovim/lua/proofoven.lua` properly wires `oven lsp --stdio` and `:OvenBake`/`:OvenRoast` with `vim.fn.shellescape`; `studio/src-tauri/src/main.rs`'s trailing `--format json` flag is accepted by `oven` (`global = true`). (`node editors/test/check-vim.mjs` could not execute because `nvim` is not installed on this host.) |
