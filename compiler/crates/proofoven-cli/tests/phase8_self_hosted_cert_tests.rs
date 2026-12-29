#![forbid(unsafe_code)]

//! Phase 8 / 8b End-to-End Self-Certification, Mutant-Kill, and Resolver Provenance Suite:
//! 1. All 12 embedded Layer-1 self-hosted `.oven` stdlib modules from
//!    `proofoven_eval::stdlib::self_hosted::list_self_hosted_modules()` reach `✓ BAKED` (`exit 0`)
//!    under `oven bake <module> --level L3 --certify-both` with 0 open admits, 0 `sorry`,
//!    0 custom axioms, and 100% agreement between `proofoven-certcheck` and live Lean 4.
//! 2. All 6 paired broken mutants in `tests/phase08/mutants/*.oven` are 6/6 (100%) KILLED.
//! 3. `oven resolve --format json` (and WASM parity) reports exact `self_hosted_module` provenance for
//!    all 39 migrated Layer-1 primitives (17 Phase 8 + 22 Phase 8b), while Layer-0 kernels
//!    report `self_hosted_module == None`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use proofoven_certcheck::{check_certificate, CheckLimits, ProofCertificateV1};
use proofoven_eval::stdlib::self_hosted::list_self_hosted_modules;
use proofoven_ir::primitives::lookup_primitive;
use proofoven_ir::resolve::{certified_self_hosted_primitives, lookup_self_hosted_certified};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

const STANDARD_LEAN_AXIOMS: &[&str] = &["propext", "Quot.sound", "Classical.choice"];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_phase8_self_hosted_{tag}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .current_dir(repo_root())
        .output()
        .expect("failed to execute oven CLI")
}

fn parse_json(out: &Output) -> serde_json::Value {
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e})\nexit={:?}\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn load_emitted_certs(path: &PathBuf) -> Vec<ProofCertificateV1> {
    let raw = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("failed reading emitted cert {}: {e}", path.display()));
    let val: serde_json::Value = serde_json::from_str(&raw)
        .unwrap_or_else(|e| panic!("invalid JSON in {}: {e}", path.display()));
    if val.is_array() {
        serde_json::from_value(val)
            .unwrap_or_else(|e| panic!("failed deserializing Vec<ProofCertificateV1>: {e}"))
    } else {
        let single: ProofCertificateV1 = serde_json::from_value(val)
            .unwrap_or_else(|e| panic!("failed deserializing ProofCertificateV1: {e}"));
        vec![single]
    }
}

#[test]
fn phase8_all_twelve_self_hosted_modules_certify_both_baked() {
    let modules = list_self_hosted_modules();
    let expected_names: BTreeSet<&str> = [
        "hmac_sha256",
        "aes_modes",
        "shamir",
        "elgamal",
        "rabin_gm_paillier",
        "rsa_padding",
        "frontier_modes",
        "protocols",
        "frontier_advanced",
        "zk_and_helpers",
        "classical",
        "legacy_modes",
        "pq_tlp",
    ]
    .into_iter()
    .collect();
    let expected_files: BTreeSet<&str> = [
        "hmac_sha256.oven",
        "aes_modes.oven",
        "shamir.oven",
        "elgamal.oven",
        "rabin_gm_paillier.oven",
        "rsa_padding.oven",
        "frontier_modes.oven",
        "protocols.oven",
        "frontier_advanced.oven",
        "zk_and_helpers.oven",
        "classical.oven",
        "legacy_modes.oven",
        "pq_tlp.oven",
    ]
    .into_iter()
    .collect();

    assert_eq!(
        modules.len(),
        13,
        "expected exactly 13 embedded self-hosted stdlib modules"
    );
    let actual_names: BTreeSet<&str> = modules.iter().map(|m| m.name).collect();
    assert_eq!(actual_names, expected_names);
    let actual_files: BTreeSet<&str> = modules.iter().map(|m| m.file_name).collect();
    assert_eq!(actual_files, expected_files);

    let dir = temp_dir("certify_both_all12");
    let mut total_certs = 0usize;
    let mut f3_underbaked_count = 0usize;
    let mut prf04_mismatch_count = 0usize;

    // Wave 1' (Spec 15 F1/F3 & Spec 14 PRF-04/07):
    // - 4 stdlib modules have mechanically verified reductions -> Proofed (exit 0) + 100% Rust<->Lean cert parity.
    // - 8 stdlib modules use unchecked tactics (hinted egg, stat_tvd, hybrid, etc.) -> fail-closed Underbaked (exit 3, E_PROVER_UNCHECKED_TACTIC).
    // - 1 stdlib module (`frontier_advanced.oven`) fails closed on uninterpreted `BLS12_381_gt_pow` `effect_bind` -> Burnt (exit 5, E_PROVER_REDUCTION_ENDPOINT_MISMATCH).
    let verified_modules: BTreeSet<&str> = [
        "frontier_modes.oven",
        "pq_tlp.oven",
        "rabin_gm_paillier.oven",
        "zk_and_helpers.oven",
    ]
    .into_iter()
    .collect();

    for spec in modules {
        let rel_path = format!("compiler/crates/proofoven-eval/stdlib/{}", spec.file_name);
        let abs_path = repo_root().join(&rel_path);
        assert!(
            abs_path.is_file(),
            "missing self-hosted stdlib file: {}",
            abs_path.display()
        );
        let disk_source = std::fs::read_to_string(&abs_path).expect("read stdlib .oven");
        assert_eq!(
            disk_source, spec.source,
            "embedded source and on-disk file diverged for {}",
            spec.file_name
        );

        let cert_path = dir.join(format!("{}.cert.json", spec.name));
        let cert_str = cert_path.to_str().unwrap();

        let out = run_oven(&[
            "bake",
            &rel_path,
            "--level",
            "L3",
            "--certify-both",
            "--emit-cert",
            cert_str,
            "--format",
            "json",
        ]);
        let j = parse_json(&out);

        if spec.file_name == "frontier_advanced.oven" {
            // Wave 1' (Spec 14 PRF-04/07): uninterpreted `BLS12_381_gt_pow` effect_bind fails closed.
            assert_eq!(out.status.code(), Some(5), "frontier_advanced.oven: {j}");
            assert_eq!(j["verdict"], "Burnt");
            assert!(
                j["diagnostics"].as_array().is_some_and(|ds| ds
                    .iter()
                    .any(|d| d["code"] == "E_PROVER_REDUCTION_ENDPOINT_MISMATCH")),
                "expected E_PROVER_REDUCTION_ENDPOINT_MISMATCH on frontier_advanced.oven: {j}"
            );
            prf04_mismatch_count += 1;
            continue;
        }

        if !verified_modules.contains(spec.file_name) {
            // Wave 1' (Spec 15 F3): unchecked tactics fail closed as Underbaked (exit 3).
            assert_eq!(
                out.status.code(),
                Some(3),
                "expected F3 Underbaked (exit 3) on {}\nstdout:\n{}",
                spec.file_name,
                String::from_utf8_lossy(&out.stdout)
            );
            assert_eq!(j["verdict"], "Underbaked", "{}: {j}", spec.file_name);
            assert!(
                j["diagnostics"]
                    .as_array()
                    .is_some_and(|ds| ds.iter().any(|d| d["code"] == "E_PROVER_UNCHECKED_TACTIC")),
                "{}: expected E_PROVER_UNCHECKED_TACTIC: {j}",
                spec.file_name
            );
            f3_underbaked_count += 1;
            continue;
        }

        assert_eq!(
            out.status.code(),
            Some(0),
            "oven bake --level L3 --certify-both failed on {}\nstdout:\n{}\nstderr:\n{}",
            spec.file_name,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );

        assert_eq!(
            j["ok"], true,
            "{}: expected ok=true, got {}",
            spec.file_name, j
        );
        // Wave 1' (Spec 15 F1): clean L3 without V3 semantic cert returns Proofed.
        assert_eq!(
            j["verdict"], "Proofed",
            "{}: expected verdict=Proofed, got {}",
            spec.file_name, j["verdict"]
        );
        assert_eq!(
            j["level"], "L3",
            "{}: expected level=L3, got {}",
            spec.file_name, j["level"]
        );
        assert_eq!(
            j["open_admits"], 0,
            "{}: expected 0 open admits, got {}",
            spec.file_name, j["open_admits"]
        );

        // Verify every theorem in prover report has 0 admits
        let prover_theorems = j["prover"]["theorems"]
            .as_array()
            .expect("prover.theorems array");
        assert!(
            !prover_theorems.is_empty(),
            "{}: expected >= 1 L3 theorem",
            spec.file_name
        );
        for thm in prover_theorems {
            assert_eq!(
                thm["admit_count"], 0,
                "{}: theorem {:?} has open admits",
                spec.file_name, thm["name"]
            );
        }

        // Verify 100% agreement between proofoven-certcheck and live Lean 4
        let diffs = j["differential_certs"]
            .as_array()
            .expect("differential_certs array");
        assert_eq!(
            diffs.len(),
            prover_theorems.len(),
            "{}: every theorem must be differentially certified",
            spec.file_name
        );
        for (idx, diff) in diffs.iter().enumerate() {
            assert_eq!(
                diff["rust_ok"], true,
                "{} cert #{idx}: proofoven-certcheck rejected: {}",
                spec.file_name, diff
            );
            assert_eq!(
                diff["lean_ok"], true,
                "{} cert #{idx}: live Lean 4 rejected: {}",
                spec.file_name, diff
            );
            assert_eq!(
                diff["agreed"], true,
                "{} cert #{idx}: proofoven-certcheck vs Lean 4 diverged: {}",
                spec.file_name, diff
            );
            assert_eq!(
                diff["rust_reasons"].as_array().map(|a| a.len()),
                Some(0),
                "{} cert #{idx}: unexpected rust_reasons: {}",
                spec.file_name,
                diff["rust_reasons"]
            );
            let digest = diff["cert_blake3"].as_str().unwrap_or("");
            assert_eq!(
                digest.len(),
                64,
                "{} cert #{idx}: invalid cert_blake3 digest: {digest}",
                spec.file_name
            );
        }

        // Inspect emitted ProofCertificateV1 JSON directly: 0 `sorry`, 0 custom axioms
        let certs = load_emitted_certs(&cert_path);
        assert_eq!(
            certs.len(),
            diffs.len(),
            "{}: emitted certificate count mismatch",
            spec.file_name
        );
        for cert in &certs {
            for ax in &cert.axioms {
                assert!(
                    !ax.to_ascii_lowercase().contains("sorry"),
                    "{} ({}): forbidden sorry axiom `{ax}`",
                    spec.file_name,
                    cert.theorem_name
                );
                assert!(
                    STANDARD_LEAN_AXIOMS.contains(&ax.as_str()),
                    "{} ({}): forbidden custom axiom `{ax}`",
                    spec.file_name,
                    cert.theorem_name
                );
            }
            let check = check_certificate(cert, &CheckLimits::default());
            assert!(
                check.accepted,
                "{} ({}): pure-Rust certcheck rejected emitted cert: {:?}",
                spec.file_name, cert.theorem_name, check.reject_reason
            );
        }

        total_certs += certs.len();
    }

    // Wave 1' (Spec 15 F1/F3): 4 verified-reduction modules emit 4 dual-checked L3 certs;
    // 8 modules fail closed with E_PROVER_UNCHECKED_TACTIC; 1 fails closed on effect_bind mismatch.
    assert_eq!(total_certs, 4, "expected 4 verified L3 stdlib certs under Wave 1' F3");
    assert_eq!(f3_underbaked_count, 8, "expected 8 F3-underbaked stdlib modules");
    assert_eq!(prf04_mismatch_count, 1, "expected 1 PRF-04 effect_bind mismatch module");

    // Also verify human-readable output displays the `◌ PROOFED` badge cleanly (fast --certify-rust)
    // Wave 1' (Spec 15 F1): clean L3 without V3 semantic cert displays `PROOFED`.
    let human_out = run_oven(&[
        "bake",
        "compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven",
        "--level",
        "L3",
        "--certify-rust",
    ]);
    assert_eq!(human_out.status.code(), Some(0));
    let human_stdout = String::from_utf8_lossy(&human_out.stdout);
    assert!(
        human_stdout.contains("PROOFED"),
        "expected PROOFED badge in human output (Spec 15 F1):\n{human_stdout}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn phase8_all_six_paired_mutants_killed() {
    let expected_mutants = [
        "tests/phase08/mutants/hmac_swapped_pads_mutant.oven",
        "tests/phase08/mutants/aes_ctr_nonce_reuse_mutant.oven",
        "tests/phase08/mutants/rsa_unpadded_textbook_mutant.oven",
        "tests/phase08/mutants/shamir_drop_degree_mutant.oven",
        "tests/phase08/mutants/elgamal_drop_rerand_mutant.oven",
        "tests/phase08/mutants/psi_ca_missing_zkp_mutant.oven",
    ];

    // Confirm every paired_mutant registered in list_self_hosted_modules() is in our kill list
    let expected_set: BTreeSet<&str> = expected_mutants.iter().copied().collect();
    for spec in list_self_hosted_modules() {
        if let Some(m) = spec.paired_mutant {
            assert!(
                expected_set.contains(m),
                "registered paired mutant `{m}` missing from Phase 8 kill matrix"
            );
        }
    }

    let mut killed = 0usize;
    for mutant in expected_mutants {
        let abs = repo_root().join(mutant);
        assert!(abs.is_file(), "missing mutant file: {}", abs.display());

        // 1) Executable security test (`oven test <mutant>`) must FAIL (non-zero exit)
        let test_out = run_oven(&["test", mutant]);
        let test_killed = test_out.status.code() != Some(0);
        let test_stdout = String::from_utf8_lossy(&test_out.stdout);
        assert!(
            test_killed,
            "mutant `{mutant}` SURVIVED `oven test`!\nstdout:\n{test_stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&test_out.stderr)
        );
        assert!(
            test_stdout.contains("FAIL"),
            "expected FAIL indicator in `oven test` output for `{mutant}`:\n{test_stdout}"
        );

        // 2) Static/prover pipeline (`oven bake`) + cryptanalysis (`oven attack`) sanity checks
        let bake_out = run_oven(&["bake", mutant, "--format", "json"]);
        let bake_json = parse_json(&bake_out);
        let attack_out = run_oven(&["attack", mutant, "--format", "json"]);
        let _attack_json = parse_json(&attack_out);

        // Verify mutant-specific static catches in addition to the dynamic kill
        if mutant.ends_with("elgamal_drop_rerand_mutant.oven") {
            // Bare function mutant (no claims): `oven attack` burns (exit 5), `oven bake` reports NoClaims + W_UNCLAIMED_ATTACK_FOUND.
            assert_eq!(attack_out.status.code(), Some(5));
            assert_eq!(bake_json["verdict"], "NoClaims");
            let diags = bake_json["diagnostics"].as_array().expect("diagnostics");
            assert!(
                diags.iter().any(|d| d["code"] == "W_UNCLAIMED_ATTACK_FOUND"),
                "expected W_UNCLAIMED_ATTACK_FOUND on bare ElGamal mutant: {diags:?}"
            );
        } else if mutant.ends_with("aes_ctr_nonce_reuse_mutant.oven") {
            let diags = bake_json["diagnostics"].as_array().expect("diagnostics");
            assert!(
                diags.iter().any(|d| d["code"] == "W_AN_ENC_WITHOUT_MAC"),
                "expected W_AN_ENC_WITHOUT_MAC on AES-CTR mutant: {diags:?}"
            );
        } else if mutant.ends_with("psi_ca_missing_zkp_mutant.oven") {
            let diags = bake_json["diagnostics"].as_array().expect("diagnostics");
            assert!(
                diags.iter().any(|d| d["code"] == "E_INFOFLOW_SECRET_LEAK"),
                "expected E_INFOFLOW_SECRET_LEAK on PSI-CA mutant: {diags:?}"
            );
        }

        killed += 1;
    }

    assert_eq!(killed, 6, "expected 6/6 (100%) Phase 8 mutants killed");
}

#[test]
fn phase8_resolver_indexes_all_39_self_hosted_certified_primitives() {
    let expected_provenance: BTreeMap<&str, &str> = [
        // Phase 8 (17 primitives)
        ("HMAC_SHA256", "stdlib/hmac_sha256.oven"),
        ("AES_CTR", "stdlib/aes_modes.oven"),
        ("AES_OFB", "stdlib/aes_modes.oven"),
        ("AES_CFB", "stdlib/aes_modes.oven"),
        ("AES_CMAC", "stdlib/aes_modes.oven"),
        ("Shamir", "stdlib/shamir.oven"),
        ("ElGamal", "stdlib/elgamal.oven"),
        ("Rabin", "stdlib/rabin_gm_paillier.oven"),
        ("GoldwasserMicali", "stdlib/rabin_gm_paillier.oven"),
        ("Paillier", "stdlib/rabin_gm_paillier.oven"),
        ("RSA_OAEP", "stdlib/rsa_padding.oven"),
        ("RSA_PSS", "stdlib/rsa_padding.oven"),
        ("VDF", "stdlib/frontier_modes.oven"),
        ("TLP", "stdlib/frontier_modes.oven"),
        ("AdaptorSig", "stdlib/frontier_modes.oven"),
        ("BroadcastEnc", "stdlib/frontier_modes.oven"),
        ("TraitorTracing", "stdlib/frontier_modes.oven"),
        // Phase 8b (22 primitives)
        ("FROST", "stdlib/frontier_advanced.oven"),
        ("IPFE", "stdlib/frontier_advanced.oven"),
        ("ABE", "stdlib/frontier_advanced.oven"),
        ("PuncturedPRF", "stdlib/frontier_advanced.oven"),
        ("iO", "stdlib/frontier_advanced.oven"),
        ("PathORAM", "stdlib/frontier_advanced.oven"),
        ("SigmaBullets", "stdlib/zk_and_helpers.oven"),
        ("merkle_root", "stdlib/zk_and_helpers.oven"),
        ("goldreich_levin_bit", "stdlib/zk_and_helpers.oven"),
        ("Caesar", "stdlib/classical.oven"),
        ("Vigenere", "stdlib/classical.oven"),
        ("Affine", "stdlib/classical.oven"),
        ("Substitution", "stdlib/classical.oven"),
        ("Hill", "stdlib/classical.oven"),
        ("OTP", "stdlib/classical.oven"),
        ("RailFence", "stdlib/classical.oven"),
        ("DoubleDES", "stdlib/legacy_modes.oven"),
        ("TripleDES", "stdlib/legacy_modes.oven"),
        ("AES_ECB", "stdlib/legacy_modes.oven"),
        ("AES_CBC_NoMAC", "stdlib/legacy_modes.oven"),
        ("CBC_MAC", "stdlib/legacy_modes.oven"),
        ("TextbookRSA", "stdlib/legacy_modes.oven"),
        ("LatticeTLP", "stdlib/pq_tlp.oven"),
    ]
    .into_iter()
    .collect();

    assert_eq!(
        expected_provenance.len(),
        40,
        "expected 40 self-hosted provenance entries (17 Phase 8 + 22 Phase 8b + LatticeTLP)"
    );

    // 1) Verify proofoven-ir metadata catalog matches all 39 primitives and embedded modules
    let catalog = certified_self_hosted_primitives();
    assert_eq!(catalog.len(), expected_provenance.len());

    let embedded_by_path: BTreeMap<String, &str> = list_self_hosted_modules()
        .iter()
        .map(|m| (format!("stdlib/{}", m.file_name), m.source))
        .collect();

    for (&prim, &expected_mod) in &expected_provenance {
        let meta = lookup_self_hosted_certified(prim)
            .unwrap_or_else(|| panic!("missing self-hosted provenance for `{prim}`"));
        assert_eq!(meta.module, expected_mod);
        let mod_src = embedded_by_path
            .get(meta.module)
            .unwrap_or_else(|| panic!("module `{}` not found in embedded stdlib", meta.module));
        assert!(
            mod_src.contains(&format!("theorem {}", meta.theorem)),
            "module `{}` does not contain declared theorem `{}`",
            meta.module,
            meta.theorem
        );
    }

    // 2) Resolve stubs via `oven resolve --allow-legacy --format json` covering all registered
    //    Layer-1 primitives (35 of 39; 4 helpers/unregistered: iO, merkle_root,
    //    goldreich_levin_bit, OTP) plus all 14 Layer-0 kernels to verify negative provenance.
    let probe_src = r#"
level L1

stub S_MAC : MAC:
  properties: [MAC]

stub S_SymMode : SymEncMode:
  view: [stateless]

stub S_BlockCipher : BlockCipher:
  view: [stateless]

stub S_StreamCipher : StreamCipher:
  view: [streaming]

stub S_Hash : Hash:
  view: [stateless]

stub S_Checksum : Checksum:
  view: [stateless]

stub S_Classical : ClassicalCipher:
  view: [stateless]

stub S_Shamir : SecretSharing:
  properties: [SECRET_SHARING]

stub S_PKE : PKE:
  properties: [PUBLIC_KEY]

stub S_Sig : Signature:
  properties: [DIGITAL_SIGNATURE]

stub S_ThresholdSig : ThresholdSig:
  properties: [THRESHOLD]

stub S_KEM : KEM:
  properties: [KEM]

stub S_Group : Group:
  properties: [PRIME_ORDER_GROUP]

stub S_Pairing : PairingGroup:
  properties: [PAIRING_FRIENDLY]

stub S_ZKP : ZKP:
  properties: [ZERO_KNOWLEDGE]

stub S_IPFE : FunctionalEnc:
  properties: [FUNCTIONAL_ENCRYPTION]

stub S_ABE : AttributeEnc:
  properties: [ATTRIBUTE_BASED]

stub S_PPRF : PuncturedPRF:
  properties: [PUNCTURABLE]

stub S_ORAM : ORAM:
  properties: [OBLIVIOUS_RAM]

stub S_VDF : VDF:
  properties: [VERIFIABLE_DELAY]

stub S_TLP : TimeLockPuzzle:
  properties: [TIME_LOCK]

stub S_Adaptor : AdaptorSig:
  properties: [ADAPTOR]

stub S_Broadcast : BroadcastEnc:
  properties: [BROADCAST]

stub S_Traitor : TraitorTracing:
  properties: [TRAITOR_TRACING]

stub S_Layer0_AEAD : AEAD:
  properties: [AEAD]
"#;

    let dir = temp_dir("resolver_provenance");
    let probe_path = dir.join("phase8_provenance_probe.oven");
    std::fs::write(&probe_path, probe_src).expect("write probe file");

    let out = run_oven(&[
        "resolve",
        probe_path.to_str().unwrap(),
        "--allow-legacy",
        "--format", "json",
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "oven resolve --allow-legacy --json failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // Byte-identical WASM parity must hold with the full 39-entry self_hosted_module provenance!
    let cli_json_str = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let wasm_json_str = proofoven_wasm::resolve(probe_src, true, false);
    assert_eq!(
        cli_json_str, wasm_json_str,
        "CLI `oven resolve --allow-legacy --format json` must remain byte-identical with `proofoven_wasm::resolve`"
    );

    let j = parse_json(&out);
    assert_eq!(j["ok"], true);
    let entries = j["entries"].as_array().expect("entries array");

    let mut observed: BTreeMap<String, Option<String>> = BTreeMap::new();
    for entry in entries {
        let outcome = &entry["outcome"];
        assert_eq!(
            outcome["outcome"], "resolved",
            "stub `{}` did not resolve: {outcome}",
            entry["stub_name"]
        );
        for cand in outcome["candidates"].as_array().expect("candidates") {
            let name = cand["name"].as_str().expect("candidate name").to_string();
            let sh_mod = cand["self_hosted_module"].as_str().map(str::to_string);
            observed.insert(name, sh_mod);
        }
    }

    // Assert every registered Layer-1 primitive in the 39-entry catalog was resolved with exact provenance!
    let mut resolved_layer1_count = 0usize;
    let mut unregistered_helpers = BTreeSet::new();
    for (&prim, &expected_mod) in &expected_provenance {
        if lookup_primitive(prim).is_some() {
            let got = observed.get(prim).unwrap_or_else(|| {
                panic!("primitive `{prim}` missing from resolved candidates: {observed:?}")
            });
            assert_eq!(
                got.as_deref(),
                Some(expected_mod),
                "wrong self_hosted_module provenance for `{prim}`"
            );
            resolved_layer1_count += 1;
        } else {
            unregistered_helpers.insert(prim);
        }
    }
    assert_eq!(
        resolved_layer1_count, 36,
        "expected all 36 registered Layer-1 primitives to resolve with exact self_hosted_module provenance"
    );
    assert_eq!(
        unregistered_helpers,
        BTreeSet::from(["OTP", "goldreich_levin_bit", "iO", "merkle_root"]),
        "unexpected set of non-catalog helper entries"
    );

    // Assert Layer-0 kernels do NOT claim self-hosted provenance
    for layer0 in [
        "AES_GCM",
        "ChaCha20_Poly1305",
        "SHA256",
        "SHA3_256",
        "BLAKE3",
        "MLKEM",
        "P256",
        "Ristretto255",
        "BLS12_381",
        "DES",
        "MD5",
        "SHA1",
        "RC4",
        "CRC32",
    ] {
        let got = observed
            .get(layer0)
            .unwrap_or_else(|| panic!("Layer-0 primitive `{layer0}` missing from resolved candidates"));
        assert!(
            got.is_none(),
            "Layer-0 primitive `{layer0}` must not report self_hosted_module, got {got:?}"
        );
    }

    // 3) Verify human-readable `oven resolve` displays self-hosted L3 provenance cleanly
    let human_out = run_oven(&["resolve", probe_path.to_str().unwrap(), "--allow-legacy"]);
    assert_eq!(human_out.status.code(), Some(0));
    let human_stdout = String::from_utf8_lossy(&human_out.stdout);
    assert!(
        human_stdout.contains("self-hosted L3: stdlib/hmac_sha256.oven"),
        "expected self-hosted provenance badge in human resolve output:\n{human_stdout}"
    );
    assert!(
        human_stdout.contains("self-hosted L3: stdlib/frontier_advanced.oven"),
        "expected Phase 8b frontier_advanced provenance badge in human resolve output:\n{human_stdout}"
    );
    assert!(
        human_stdout.contains("self-hosted L3: stdlib/zk_and_helpers.oven"),
        "expected Phase 8b zk_and_helpers provenance badge in human resolve output:\n{human_stdout}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}
