use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn make_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_pantry_test_{}_{}_{}",
        label,
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn run_oven_in(cwd: &Path, args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(cwd)
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).to_string()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).to_string()
}

fn assert_ok(out: &Output, ctx: &str) {
    assert!(
        out.status.success(),
        "{ctx} failed (code {:?})\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        stdout_str(out),
        stderr_str(out)
    );
}

#[test]
fn pantry_full_lifecycle_plain_and_json() {
    let root = make_temp_dir("lifecycle");
    let proj_dir = root.join("demo_pantry");

    // 1. Scaffold isolated project
    let init = run_oven_in(&root, &["init", "demo_pantry", "--template", "cipher"]);
    assert_ok(&init, "oven init");
    assert!(proj_dir.join("ProofOven.kitchen").is_file());

    // Create a local path .oven dependency
    let local_pkg = proj_dir.join("local_aead");
    fs::create_dir_all(&local_pkg).unwrap();
    fs::write(
        local_pkg.join("aead.oven"),
        "level L1\nfn tag(x: Z_256[*]) -> Z_256[*]: x\n",
    )
    .unwrap();

    // 2. Install local path .oven package using `i` alias (plain format)
    let inst_local = run_oven_in(
        &proj_dir,
        &[
            "pantry",
            "i",
            "local-aead",
            "--path",
            "./local_aead",
            "--version",
            "^0.1.0",
            "--format",
            "plain",
        ],
    );
    assert_ok(&inst_local, "pantry i local-aead");
    let inst_local_out = stdout_str(&inst_local);
    assert!(inst_local_out.contains("local-aead"), "{inst_local_out}");
    assert!(inst_local_out.contains("INSTALLED"), "{inst_local_out}");

    // Verify ProofOven.kitchen and proofoven.lock were updated
    let kitchen_raw = fs::read_to_string(proj_dir.join("ProofOven.kitchen")).unwrap();
    assert!(kitchen_raw.contains("local-aead"), "{kitchen_raw}");
    let lock_raw = fs::read_to_string(proj_dir.join("proofoven.lock")).unwrap();
    assert!(lock_raw.contains("local-aead"), "{lock_raw}");

    // 3. Install catalog package using `install` + `--format json`
    let inst_cat = run_oven_in(
        &proj_dir,
        &[
            "pantry",
            "install",
            "oven-sigs",
            "--version",
            "^0.1.0",
            "--format",
            "json",
        ],
    );
    assert_ok(&inst_cat, "pantry install oven-sigs");
    let inst_cat_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&inst_cat)).expect("valid json");
    assert_eq!(inst_cat_json["ok"], true);
    assert_eq!(inst_cat_json["kind"], "package");
    assert_eq!(inst_cat_json["target"], "oven-sigs");
    assert_eq!(inst_cat_json["package"]["version"], "0.1.1");
    assert!(!inst_cat_json["package"]["blake3"]
        .as_str()
        .unwrap_or("")
        .is_empty());

    // 4. Install Tier 2 packs (`@pack/smt` via `i` alias plain, `@pack/lean` via `install` json)
    let inst_smt = run_oven_in(&proj_dir, &["pantry", "i", "@pack/smt", "--format", "plain"]);
    assert_ok(&inst_smt, "pantry i @pack/smt");
    let smt_out = stdout_str(&inst_smt);
    assert!(smt_out.contains("@pack/smt"), "{smt_out}");
    assert!(smt_out.contains("z3"), "{smt_out}");

    let inst_lean = run_oven_in(
        &proj_dir,
        &["pantry", "install", "@pack/lean", "--format", "json"],
    );
    assert_ok(&inst_lean, "pantry install @pack/lean");
    let lean_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&inst_lean)).expect("valid json");
    assert_eq!(lean_json["ok"], true);
    assert_eq!(lean_json["kind"], "pack");
    assert_eq!(lean_json["target"], "@pack/lean");
    let lean_status = lean_json["pack"]["status"].as_str().unwrap();
    assert!(
        lean_status == "available" || lean_status == "missing-binary",
        "unexpected pack status: {lean_status}"
    );

    // Unsupported @pack/* should fail cleanly
    let bad_pack = run_oven_in(
        &proj_dir,
        &["pantry", "install", "@pack/does-not-exist", "--format", "json"],
    );
    assert!(!bad_pack.status.success());
    let bad_pack_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&bad_pack)).expect("valid json");
    assert_eq!(bad_pack_json["ok"], false);

    // 5. List (`ls` plain and `list` json)
    let ls_plain = run_oven_in(&proj_dir, &["pantry", "ls", "--format", "plain"]);
    assert_ok(&ls_plain, "pantry ls plain");
    let ls_plain_out = stdout_str(&ls_plain);
    assert!(ls_plain_out.contains("local-aead"), "{ls_plain_out}");
    assert!(ls_plain_out.contains("oven-sigs"), "{ls_plain_out}");
    assert!(ls_plain_out.contains("egg"), "{ls_plain_out}");
    assert!(ls_plain_out.contains("blake3"), "{ls_plain_out}");
    assert!(ls_plain_out.contains("@pack/smt"), "{ls_plain_out}");

    let ls_json_out = run_oven_in(&proj_dir, &["pantry", "list", "--format", "json"]);
    assert_ok(&ls_json_out, "pantry list json");
    let ls_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&ls_json_out)).expect("valid json");
    assert_eq!(ls_json["ok"], true);
    assert_eq!(ls_json["dependencies"].as_array().unwrap().len(), 2);
    assert!(ls_json["tier1_engines"].as_array().unwrap().len() >= 5);
    assert_eq!(ls_json["tier2_packs"].as_array().unwrap().len(), 5);

    // 6. Search (plain + json)
    let search_smt = run_oven_in(&proj_dir, &["pantry", "search", "smt", "--format", "json"]);
    assert_ok(&search_smt, "pantry search smt");
    let search_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&search_smt)).expect("valid json");
    assert_eq!(search_json["ok"], true);
    assert!(search_json["count"].as_u64().unwrap() >= 1);
    assert!(search_json["results"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r["name"] == "@pack/smt"));

    let search_nonce = run_oven_in(
        &proj_dir,
        &["pantry", "search", "nonce", "--format", "plain"],
    );
    assert_ok(&search_nonce, "pantry search nonce");
    assert!(stdout_str(&search_nonce).contains("detector.nonce-reuse"));

    // 7. Audit passes on clean workspace
    let audit_clean = run_oven_in(&proj_dir, &["pantry", "audit", "--format", "json"]);
    assert_ok(&audit_clean, "pantry audit clean");
    let audit_clean_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&audit_clean)).expect("valid json");
    assert_eq!(audit_clean_json["ok"], true);
    assert_eq!(audit_clean_json["error_count"], 0);
    assert!(audit_clean_json["verified_digests"].as_u64().unwrap() >= 3);

    // 8. Mutate path dependency -> audit MUST detect BLAKE3 digest mismatch
    fs::write(
        local_pkg.join("aead.oven"),
        "level L1\nfn tag(x: Z_256[*]) -> Z_256[*]: x // modified\n",
    )
    .unwrap();
    let audit_dirty = run_oven_in(&proj_dir, &["pantry", "audit", "--format", "json"]);
    assert!(
        !audit_dirty.status.success(),
        "audit should fail after tampering with path dep"
    );
    let audit_dirty_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&audit_dirty)).expect("valid json");
    assert_eq!(audit_dirty_json["ok"], false);
    assert!(audit_dirty_json["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["category"] == "digest" && f["target"] == "local-aead"));

    // 9. Update (`up`) refreshes lockfile digest -> audit passes again
    let up = run_oven_in(&proj_dir, &["pantry", "up", "--format", "json"]);
    assert_ok(&up, "pantry up");
    let up_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&up)).expect("valid json");
    assert_eq!(up_json["ok"], true);
    assert!(up_json["changed_count"].as_u64().unwrap() >= 1);

    let audit_after_up = run_oven_in(&proj_dir, &["pantry", "audit", "--format", "plain"]);
    assert_ok(&audit_after_up, "pantry audit after up");
    assert!(stdout_str(&audit_after_up).contains("AUDIT PASS"));

    // 10. Vendor (default `.proofoven/pantry` json + custom `--out` plain)
    let vendor_default = run_oven_in(&proj_dir, &["pantry", "vendor", "--format", "json"]);
    assert_ok(&vendor_default, "pantry vendor default");
    let vendor_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&vendor_default)).expect("valid json");
    assert_eq!(vendor_json["ok"], true);
    assert!(proj_dir
        .join(".proofoven/pantry/packages/local-aead/aead.oven")
        .is_file());
    assert!(proj_dir.join(".proofoven/pantry/proofoven.lock").is_file());
    assert!(proj_dir
        .join(".proofoven/pantry/vendor-manifest.json")
        .is_file());

    let custom_vendor = root.join("airgap_bundle");
    let vendor_custom = run_oven_in(
        &proj_dir,
        &[
            "pantry",
            "vendor",
            "--out",
            custom_vendor.to_str().unwrap(),
            "--format",
            "plain",
        ],
    );
    assert_ok(&vendor_custom, "pantry vendor --out");
    assert!(custom_vendor.join("packages/local-aead/aead.oven").is_file());
    assert!(custom_vendor.join("proofoven.lock").is_file());

    // 11. Publish `--dry-run` (json & plain)
    let pub_dry_json_out = run_oven_in(
        &proj_dir,
        &["pantry", "publish", "--dry-run", "--format", "json"],
    );
    assert_ok(&pub_dry_json_out, "pantry publish --dry-run json");
    let pub_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&pub_dry_json_out)).expect("valid json");
    assert_eq!(pub_json["ok"], true);
    assert_eq!(pub_json["dry_run"], true);
    assert_eq!(pub_json["name"], "demo_pantry");
    assert_eq!(pub_json["version"], "0.1.0");
    assert!(pub_json["receipt_path"].is_null());
    assert!(!proj_dir.join(".proofoven/releases").exists());

    let pub_dry_plain = run_oven_in(
        &proj_dir,
        &["pantry", "publish", "--dry-run", "--format", "plain"],
    );
    assert_ok(&pub_dry_plain, "pantry publish --dry-run plain");
    assert!(stdout_str(&pub_dry_plain).contains("DRY-RUN RECEIPT"));

    // 12. Remove (`rm` plain + `remove` json)
    let rm_pkg = run_oven_in(
        &proj_dir,
        &["pantry", "rm", "local-aead", "--format", "plain"],
    );
    assert_ok(&rm_pkg, "pantry rm local-aead");
    assert!(stdout_str(&rm_pkg).contains("REMOVED"));

    let rm_pack = run_oven_in(
        &proj_dir,
        &["pantry", "remove", "@pack/smt", "--format", "json"],
    );
    assert_ok(&rm_pack, "pantry remove @pack/smt");
    let rm_pack_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&rm_pack)).expect("valid json");
    assert_eq!(rm_pack_json["ok"], true);
    assert_eq!(rm_pack_json["kind"], "pack");

    // Verify pruned from manifest & lockfile
    let kitchen_after = fs::read_to_string(proj_dir.join("ProofOven.kitchen")).unwrap();
    assert!(!kitchen_after.contains("local-aead"));
    assert!(!kitchen_after.contains("@pack/smt"));
    let lock_after = fs::read_to_string(proj_dir.join("proofoven.lock")).unwrap();
    assert!(!lock_after.contains("local-aead"));
    assert!(!lock_after.contains("@pack/smt"));

    // Removing already-removed package fails cleanly
    let rm_missing = run_oven_in(&proj_dir, &["pantry", "rm", "local-aead"]);
    assert!(!rm_missing.status.success());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn pantry_manifest_flag_and_audit_hygiene_checks() {
    let root = make_temp_dir("hygiene");
    let proj_dir = root.join("strict_pkg");
    let init = run_oven_in(&root, &["init", "strict_pkg", "--template", "protocol"]);
    assert_ok(&init, "oven init strict_pkg");

    let manifest_path = proj_dir.join("ProofOven.kitchen");

    // `pantry install` must refuse revoked/yanked versions before touching manifest or lockfile.
    let inst = run_oven_in(
        &root,
        &[
            "pantry",
            "install",
            "bad-revoked-pkg",
            "--version",
            "0.0.0-revoked",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert!(
        !inst.status.success(),
        "pantry install must refuse revoked version, got:\n{}",
        stdout_str(&inst)
    );
    let inst_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&inst)).expect("valid json");
    assert_eq!(inst_json["ok"], false);
    assert!(
        inst_json["error"]
            .as_str()
            .is_some_and(|e| e.to_ascii_lowercase().contains("revoked")),
        "expected revoked refusal error, got: {inst_json}"
    );

    // Initialize lockfile, then inject a revoked entry directly into ProofOven.kitchen
    // (and proofoven.lock, since `pantry audit` checks `lock.packages` for `category: "revoked"`).
    let up = run_oven_in(
        &root,
        &[
            "pantry",
            "up",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert_ok(&up, "pantry up with --manifest");

    let mut kitchen_raw = fs::read_to_string(&manifest_path).unwrap();
    if kitchen_raw.contains("[dependencies]") {
        kitchen_raw = kitchen_raw.replace(
            "[dependencies]",
            "[dependencies]\nbad-revoked-pkg = \"0.0.0-revoked\"",
        );
    } else {
        kitchen_raw.push_str("\n[dependencies]\nbad-revoked-pkg = \"0.0.0-revoked\"\n");
    }
    fs::write(&manifest_path, kitchen_raw).unwrap();

    let lock_path = proj_dir.join("proofoven.lock");
    let mut lock_raw = fs::read_to_string(&lock_path).unwrap();
    lock_raw.push_str(
        "\n[packages.bad-revoked-pkg]\nversion = \"0.0.0-revoked\"\nreq = \"0.0.0-revoked\"\nsource = \"registry\"\nblake3 = \"0000000000000000000000000000000000000000000000000000000000000000\"\nrevoked = true\n",
    );
    fs::write(&lock_path, lock_raw).unwrap();

    // Audit should flag the revoked package
    let audit = run_oven_in(
        &root,
        &[
            "pantry",
            "audit",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert!(!audit.status.success(), "audit must fail on revoked version");
    let audit_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&audit)).expect("valid json");
    assert_eq!(audit_json["ok"], false);
    assert!(audit_json["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["category"] == "revoked" && f["target"] == "bad-revoked-pkg"));

    // Also test disallowed license hygiene
    let mut raw = fs::read_to_string(&manifest_path).unwrap();
    if raw.contains("license = \"MIT\"") {
        raw = raw.replace("license = \"MIT\"", "license = \"Proprietary\"");
    } else {
        raw = raw.replace(
            "edition = \"2026\"",
            "edition = \"2026\"\nlicense = \"Proprietary\"",
        );
    }
    fs::write(&manifest_path, raw).unwrap();

    let audit_lic = run_oven_in(
        &root,
        &[
            "pantry",
            "audit",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--format",
            "json",
        ],
    );
    assert!(!audit_lic.status.success());
    let audit_lic_json: serde_json::Value =
        serde_json::from_str(&stdout_str(&audit_lic)).expect("valid json");
    assert!(audit_lic_json["findings"]
        .as_array()
        .unwrap()
        .iter()
        .any(|f| f["category"] == "license"));

    let _ = fs::remove_dir_all(&root);
}
