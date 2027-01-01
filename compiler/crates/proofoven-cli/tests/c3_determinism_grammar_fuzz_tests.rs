#![forbid(unsafe_code)]
//! Wave C3 Worker C3-4: Multi-thread CLI determinism, seeded grammar-aware
//! `.oven` differential fuzzer, and cross-engine symbolic protocol sanity tests.

use proofoven_cryptanalysis::AttackOptions;
use proofoven_ir::{OvenVerdict, Severity};
use proofoven_pipeline::{run_pure_verification_pipeline, PurePipelineConfig};
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const FUZZ_SEED: u64 = 0x5052_4F4F_4643_3301;
const TIMING_KEYS: [&str; 4] = ["elapsed_ms", "wall_ms", "duration_ms", "timestamp"];

fn oven_bin() -> &'static str { env!("CARGO_BIN_EXE_oven") }
fn repo_root() -> PathBuf { PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..") }

struct DirGuard(PathBuf);
impl Drop for DirGuard {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let p = std::env::temp_dir().join(format!("proofoven_c3_{}_{}_{}", std::process::id(), nanos, tag));
    fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn write_spec(dir: &Path, name: &str, content: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, content).expect("write .oven spec");
    path
}

fn run_oven_env(args: &[&str], extra_env: &[(&str, &str)]) -> (i32, String, String) {
    let mut cmd = Command::new(oven_bin());
    cmd.current_dir(repo_root()).args(args).env("NO_COLOR", "1");
    for (k, v) in extra_env { cmd.env(k, v); }
    let out = cmd.output().expect("execute oven binary");
    (out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

fn assert_no_panic(code: i32, stderr: &str, ctx: &str) {
    assert_ne!(code, 101, "{ctx}: exit 101 (panic)\nstderr:\n{stderr}");
    assert!(!stderr.contains("panicked at"), "{ctx}: panic in stderr:\n{stderr}");
}

fn parse_json(stdout: &str, stderr: &str, ctx: &str) -> Value {
    serde_json::from_str(stdout.trim()).unwrap_or_else(|e| panic!("{ctx}: invalid JSON ({e})\nstdout:\n{stdout}\nstderr:\n{stderr}"))
}

fn strip_timing_keys(val: &Value) -> Value {
    match val {
        Value::Object(map) => {
            let mut sorted: BTreeMap<String, Value> = BTreeMap::new();
            for (k, v) in map {
                if !TIMING_KEYS.contains(&k.as_str()) {
                    sorted.insert(k.clone(), strip_timing_keys(v));
                }
            }
            let mut out = Map::new();
            for (k, v) in sorted { out.insert(k, v); }
            Value::Object(out)
        }
        Value::Array(items) => Value::Array(items.iter().map(strip_timing_keys).collect()),
        other => other.clone(),
    }
}

fn canonical_json(val: &Value) -> String {
    serde_json::to_string(&strip_timing_keys(val)).expect("canonical JSON serialize")
}

fn has_diag_code(json: &Value, code: &str) -> bool {
    json["diagnostics"].as_array().is_some_and(|ds| ds.iter().any(|d| d["code"].as_str() == Some(code)))
}

fn assert_stage_audits_timeless(json: &Value, required: bool, ctx: &str) {
    match json.get("stage_audits").and_then(Value::as_array) {
        Some(audits) => {
            assert!(!audits.is_empty(), "{ctx}: stage_audits must be non-empty");
            for entry in audits {
                assert_eq!(entry.get("elapsed_ms"), Some(&Value::Null), "{ctx}: non-null elapsed_ms in {entry}");
            }
        }
        None => assert!(!required, "{ctx}: expected non-empty stage_audits array"),
    }
}

fn has_tool_on_path(name: &str) -> bool {
    Command::new("which").arg(name).output().map(|o| o.status.success()).unwrap_or(false)
}

#[derive(Clone, Copy)]
struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn choose<'a, T>(&mut self, items: &'a [T]) -> &'a T { &items[(self.next_u64() as usize) % items.len()] }
    fn range(&mut self, lo: u64, hi_excl: u64) -> u64 { lo + (self.next_u64() % (hi_excl - lo)) }
}

const HONEST_L3_SPEC: &str = "level L3\nimport std.assump.DDH\nmodule DetHonestL3(secparam lambda = 128):\n  algebra G : PrimeOrderGroup(secparam = lambda)\n  game Real_EG:\n    a <-$ Z_q\n    b <-$ Z_q\n    pk = g^a\n    c1 = g^b\n    c2 = m * pk^b\n    return (pk, c1, c2)\n  game H_Blind:\n    a <-$ Z_q\n    b <-$ Z_q\n    pk = g^a\n    c1 = g^b\n    c2 = m * g^(a * b)\n    return (pk, c1, c2)\n  game Ideal_EG:\n    a <-$ Z_q\n    b <-$ Z_q\n    c <-$ Z_q\n    pk = g^a\n    c1 = g^b\n    c2 = m * g^c\n    return (pk, c1, c2)\n  reduction Red_EG_DDH(ch) for DDH(G):\n    (pk, c1, z) = ch\n    c2 = m * z\n    return (pk, c1, c2)\n  theorem elgamal_ind_cpa_det\n    assuming DDH(G)\n    threat chosen-plaintext adversary (PPT)\n    claim: Real_EG ~=_c Ideal_EG\n    bound: Adv(DDH(G))\n  proof:\n    Real_EG\n      ~> H_Blind  by egg                           | loss: 0\n      ~> Ideal_EG by reduce DDH(G) using Red_EG_DDH | loss: Adv(DDH(G))\n  refine elgamal_ind_cpa_det:\n    profile: lambda = 128, metric = br-fixed\n    target: classical 128 bits\n    params: G = P256\n";

const INFOFLOW_LEAK_SPEC: &str = "level L2\nprotocol DetSecretLeak\n  parties: Alice, Bob\n:\n  round 1:\n    Alice:\n      sk <-$ Bits(128)\n    Alice -> Bob: sk\n";

const ZK_UNDERCONSTRAINED_SPEC: &str = "level L2\nzk_tx DetUnderConstrained(pub_y: Field)\n  private: (w1: Field, w2: Field)\n  require:\n    pub_y == w1 + w2\n";

const BROKEN_PRIMITIVE_SPEC: &str = "level L1\nimport std.legacy.MD5\nprotocol DetBrokenMd5\n  parties: Alice, Bob\n:\n  round 1:\n    Alice:\n      m <-$ Bits(128)\n      tag = MD5(m)\n    Alice -> Bob: tag\n";

#[test]
fn cli_bake_json_byte_identical_across_runs_and_rayon_threads() {
    let dir = make_temp_dir("det_bake");
    let _guard = DirGuard(dir.clone());
    let cases = [
        ("honest_l3.oven", HONEST_L3_SPEC, None, true),
        ("infoflow_leak.oven", INFOFLOW_LEAK_SPEC, Some("E_INFOFLOW_SECRET_LEAK"), false),
        ("zk_under.oven", ZK_UNDERCONSTRAINED_SPEC, Some("E_ZK_UNCONSTRAINED_WITNESS"), false),
        ("broken_md5.oven", BROKEN_PRIMITIVE_SPEC, Some("E_BROKEN_PRIMITIVE"), false),
    ];

    for (fname, src, expected_code, req_audits) in cases {
        let path = write_spec(&dir, fname, src);
        let fstr = path.to_str().expect("utf8 path");
        let args = ["--format", "json", "bake", "--no-lean", fstr];

        let (rc_a, out_a, err_a) = run_oven_env(&args, &[("RAYON_NUM_THREADS", "1")]);
        let (rc_b, out_b, err_b) = run_oven_env(&args, &[("RAYON_NUM_THREADS", "1")]);
        let (rc_c, out_c, err_c) = run_oven_env(&args, &[("RAYON_NUM_THREADS", "4")]);
        assert_no_panic(rc_a, &err_a, &format!("{fname} run A"));
        assert_no_panic(rc_b, &err_b, &format!("{fname} run B"));
        assert_no_panic(rc_c, &err_c, &format!("{fname} run C"));
        assert_eq!(rc_a, rc_b, "{fname}: rc drift A vs B");
        assert_eq!(rc_a, rc_c, "{fname}: rc drift A vs C");

        let ja = parse_json(&out_a, &err_a, &format!("{fname} run A"));
        let jb = parse_json(&out_b, &err_b, &format!("{fname} run B"));
        let jc = parse_json(&out_c, &err_c, &format!("{fname} run C"));
        if let Some(code) = expected_code {
            assert!(has_diag_code(&ja, code), "{fname}: missing `{code}` in {ja}");
        }
        assert_stage_audits_timeless(&ja, req_audits, fname);
        if req_audits {
            for key in ["verdict", "diagnostics", "claim_provenance", "prover", "complexity"] {
                assert!(ja.get(key).is_some(), "{fname}: missing `{key}` in {ja}");
            }
        }
        let (ca, cb, cc) = (canonical_json(&ja), canonical_json(&jb), canonical_json(&jc));
        assert_eq!(ca, cb, "{fname}: JSON drift A (1t) vs B (1t)");
        assert_eq!(ca, cc, "{fname}: JSON drift A (1t) vs C (4t)");
    }
}

fn gen_scheme(rng: &mut SplitMix64, idx: usize) -> String {
    let kind = *rng.choose(&["SymEnc", "AEAD", "MAC", "PKE", "Sig"]);
    let width = *rng.choose(&[64u64, 128, 256]);
    let level = *rng.choose(&["L1", "L2"]);
    let mask = rng.range(1, 255);
    match kind {
        "SymEnc" | "AEAD" => format!(
            "level {level}\nscheme FuzzScheme{idx} is {kind}:\n  fn keygen() -> Bits({width}):\n    return <-$ Bits({width})\n  fn encrypt(pt: Bits({width}), key: Bits({width})) -> Bits({width}):\n    n <-$ Bits({width})\n    return (pt xor key) xor n\n  fn decrypt(ct: Bits({width}), key: Bits({width})) -> Bits({width}):\n    return ct xor key\n"
        ),
        "MAC" => format!(
            "level {level}\nscheme FuzzScheme{idx} is MAC:\n  fn keygen() -> Bits({width}):\n    return <-$ Bits({width})\n  fn tag(k: Bits({width}), m: Bits({width})) -> Bits({width}):\n    return (m xor k) xor {mask}\n  fn verify(k: Bits({width}), m: Bits({width}), t: Bits({width})) -> Bool:\n    return t == ((m xor k) xor {mask})\n"
        ),
        "PKE" => format!(
            "level {level}\nscheme FuzzScheme{idx} is PKE:\n  fn keygen() -> (Bits({width}), Bits({width})):\n    sk <-$ Bits({width})\n    return (sk xor {mask}, sk)\n  fn encrypt(pk: Bits({width}), m: Bits({width})) -> Bits({width}):\n    r <-$ Bits({width})\n    return (m xor pk) xor r\n  fn decrypt(sk: Bits({width}), ct: Bits({width})) -> Bits({width}):\n    return ct xor sk\n"
        ),
        _ => format!(
            "level {level}\nscheme FuzzScheme{idx} is Sig:\n  fn keygen() -> (Bits({width}), Bits({width})):\n    sk <-$ Bits({width})\n    return (sk xor {mask}, sk)\n  fn sign(sk: Bits({width}), m: Bits({width})) -> Bits({width}):\n    return (m xor sk) xor {mask}\n  fn verify(pk: Bits({width}), m: Bits({width}), sig: Bits({width})) -> Bool:\n    return sig == ((m xor pk) xor {mask})\n"
        ),
    }
}

fn gen_game_pair(rng: &mut SplitMix64, idx: usize) -> String {
    let (c1, c2, iters) = (rng.range(1, 31), rng.range(1, 17), rng.range(2, 5));
    let extra = if (rng.next_u64() & 1) == 0 {
        format!("    match (x % 2):\n      0 =>\n        t = t xor {c1}\n      _ =>\n        t = t + {c2}")
    } else {
        format!("    if x > {c2}:\n      t = t xor {c1}\n    else:\n      t = t + {c2}")
    };
    format!(
        "level L2\ngame FuzzG0_{idx}:\n  x <-$ Z_q\n  t = x + {c1}\n  for i in 0..{iters}:\n    t = (t xor i) + {c2}\n{extra}\n  return t\ngame FuzzG1_{idx}:\n  y <-$ Z_q\n  u = (y xor {c1}) + {c2}\n  return u\ntheorem fuzz_thm_{idx}\n  threat chosen-plaintext adversary (PPT)\n  claim: FuzzG0_{idx} ~=_c FuzzG1_{idx}\n  bound: 2^-64\nproof:\n  FuzzG0_{idx}\n    ~> FuzzG1_{idx} by egg | loss: 2^-64\n"
    )
}

fn gen_protocol(rng: &mut SplitMix64, idx: usize, with_headers: bool) -> String {
    let leak = (rng.next_u64() & 1) == 0;
    let width = *rng.choose(&[128u64, 256]);
    let header = if with_headers { "  threat semi-honest (1-of-2, PPT)\n  parties: Alice, Bob\n" } else { "  parties: Alice, Bob\n" };
    let send = if leak { "    Alice -> Bob: sk\n" } else { "    Alice:\n      ct = PKE_Enc(pk_B, sk)\n    Alice -> Bob: ct\n" };
    let mut s = format!("level L1\nprotocol FuzzProto{idx}\n{header}:\n  round 1:\n    Alice:\n      sk <-$ Bits({width})\n{send}");
    if with_headers && (rng.next_u64() & 1) == 0 {
        s.push_str(&format!(
            "game ProtoG0_{idx}:\n  r <-$ Z_q\n  return r\ngame ProtoG1_{idx}:\n  r <-$ Z_q\n  return r\ntheorem proto_thm_{idx}\n  threat semi-honest (1-of-2, PPT)\n  claim: ProtoG0_{idx} === ProtoG1_{idx}\n  bound: 0\nproof:\n  ProtoG0_{idx}\n    ~> ProtoG1_{idx} by egg | loss: 0\n"
        ));
    }
    s
}

fn gen_zk_circuit(rng: &mut SplitMix64, idx: usize) -> String {
    let modulus = *rng.choose(&[2u64, 5, 7, 17, 4, 15]);
    let kind = rng.range(0, 3);
    let (priv_vars, body) = match kind {
        0 => ("(w: Field)", "    w == pub_y\n"),
        1 => ("(w: Field, aux: Field)", "    pub_y == w + aux\n"),
        _ => ("(w: Field)", "    w == 0\n    w == 1\n"),
    };
    format!("level L2\nzk_tx FuzzZk{idx}(pub_y: Field)\n  private: {priv_vars}\n  state:\n    prime = {modulus}\n  require:\n{body}")
}

fn generate_40_programs(seed: u64) -> Vec<(String, String)> {
    let mut rng = SplitMix64(seed);
    (0..40)
        .map(|i| {
            let (family, src) = match i / 8 {
                0 => ("scheme", gen_scheme(&mut rng, i)),
                1 => ("game_pair", gen_game_pair(&mut rng, i)),
                2 => ("protocol", gen_protocol(&mut rng, i, false)),
                3 => ("zk_tx", gen_zk_circuit(&mut rng, i)),
                _ => ("proto_header", gen_protocol(&mut rng, i, true)),
            };
            (format!("fuzz_{i:02}_{family}.oven"), src)
        })
        .collect()
}

#[test]
fn seeded_grammar_aware_differential_fuzzer_40_programs() {
    let dir = make_temp_dir("fuzz40");
    let _guard = DirGuard(dir.clone());
    let programs = generate_40_programs(FUZZ_SEED);
    assert_eq!(programs.len(), 40);
    let pure_cfg = PurePipelineConfig {
        strict: false,
        attack_opts: AttackOptions::with_seed(FUZZ_SEED),
        ..PurePipelineConfig::default()
    };

    for (name, src) in &programs {
        let path = write_spec(&dir, name, src);
        let fstr = path.to_str().expect("utf8 path");
        let (b_rc, b_out, b_err) = run_oven_env(&["--format", "json", "bake", "--no-lean", fstr], &[]);
        let (v_rc, v_out, v_err) = run_oven_env(&["--format", "json", "verify-artifact", "--no-lean", fstr], &[]);
        assert_no_panic(b_rc, &b_err, &format!("{name} bake"));
        assert_no_panic(v_rc, &v_err, &format!("{name} verify-artifact"));

        let bj = parse_json(&b_out, &b_err, &format!("{name} bake"));
        let vj = parse_json(&v_out, &v_err, &format!("{name} verify-artifact"));
        let (b_verdict, v_verdict) = (bj["verdict"].as_str().unwrap_or(""), vj["verdict"].as_str().unwrap_or(""));
        let (v_tier, v_witnesses, v_errors) = (
            vj["badge_tier"].as_str().unwrap_or(""),
            vj["attack_witnesses"].as_u64().unwrap_or(0),
            vj["total_errors"].as_u64().unwrap_or(0),
        );

        if matches!(b_verdict, "Burnt" | "BurntWeak" | "Raw" | "Underbaked") {
            assert_ne!(v_tier, "Gold / Certified", "{name}: bake={b_verdict} vs Gold/Certified");
            assert!(!matches!(v_verdict, "Baked" | "Proofed"), "{name}: bake={b_verdict} vs verify={v_verdict}");
        }
        // `verify-artifact` does not invoke external symbolic engines (`tamarin`/`proverif`),
        // so it may conservatively return `Underbaked` (`E_PROVER_EMPTY_PROOF`) for a protocol
        // that `bake` proved via live reference symbolic engines.
        let verify_only_missing_sym_coverage = v_verdict == "Underbaked"
            && v_witnesses == 0
            && bj["symbolic_engines"]["disagreement_or_replay_failed"].as_bool() == Some(false)
            && bj["symbolic_engines"]["results"]
                .as_array()
                .is_some_and(|rs| {
                    !rs.is_empty()
                        && rs.iter().all(|r| {
                            r["verdict"].as_str() == Some("PROVED")
                                && r["experimental_badge"].as_bool() == Some(false)
                                && (r["tamarin_report"].is_object()
                                    || r["proverif_report"].is_object())
                        })
                })
            && vj["files"]
                .as_array()
                .is_some_and(|fs| {
                    !fs.is_empty()
                        && fs.iter().all(|f| {
                            f["details"].as_array().is_some_and(|ds| {
                                !ds.is_empty()
                                    && ds.iter().all(|d| {
                                        d.as_str()
                                            .is_some_and(|s| s.starts_with("[E_PROVER_EMPTY_PROOF]"))
                                    })
                            })
                        })
                });
        if (v_verdict == "Burnt" || v_witnesses > 0 || v_errors > 0)
            && !verify_only_missing_sym_coverage
        {
            assert!(
                !(b_rc == 0 && matches!(b_verdict, "Baked" | "Proofed")),
                "{name}: verify={v_verdict}/w={v_witnesses}/e={v_errors} vs bake={b_verdict} rc={b_rc}"
            );
        }

        match run_pure_verification_pipeline(src, &pure_cfg) {
            Err(err) => assert!(
                !matches!(b_verdict, "Baked" | "Proofed" | "NoClaims") && b_rc != 0,
                "{name}: pure error ({err}) vs bake={b_verdict} rc={b_rc}"
            ),
            Ok(pure) => {
                let pure_raw = pure.static_diags.iter().any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw);
                if pure_raw {
                    assert!(!matches!(b_verdict, "Baked" | "Proofed" | "NoClaims") && b_rc != 0, "{name}: pure Raw vs bake={b_verdict} rc={b_rc}");
                }
                if bj["stage"].as_str() != Some("preheat") {
                    let pure_leak = pure.infoflow_diags.iter().any(|d| d.code == "E_INFOFLOW_SECRET_LEAK");
                    assert_eq!(pure_leak, has_diag_code(&bj, "E_INFOFLOW_SECRET_LEAK"), "{name}: infoflow leak mismatch");
                    for code in ["E_ZK_UNCONSTRAINED_WITNESS", "E_ZK_OVERCONSTRAINED_INCONSISTENT", "E_ZK_INVALID_MODULUS"] {
                        let pure_has = pure.analysis.diagnostics.iter().any(|d| d.code == code);
                        assert_eq!(pure_has, has_diag_code(&bj, code), "{name}: {code} mismatch");
                    }
                }
            }
        }
    }
}

const SYM_HONEST_NSLPK: &str = "level L1\nprotocol SymHonestNSLPK\n  threat malicious static (1-of-2, PPT)\n  parties: Alice, Bob\n:\n  round 1:\n    Alice:\n      na <-$ Bits(128)\n      m1 = PKE_Enc(pk_B, (na, Alice))\n    Alice -> Bob: m1\n  round 2:\n    Bob:\n      na_rec = PKE_Dec(sk_B, m1)\n      nb <-$ Bits(128)\n      m2 = PKE_Enc(pk_A, (na_rec, nb, Bob))\n    Bob -> Alice: m2\n  round 3:\n    Alice:\n      nb_rec = PKE_Dec(sk_A, m2)\n      m3 = PKE_Enc(pk_B, nb_rec)\n      output (na, nb_rec)\n    Alice -> Bob: m3\n    Bob:\n      nb_check = PKE_Dec(sk_B, m3)\n      output (na_rec, nb_check)\n";

const SYM_HONEST_ENC_NONCE: &str = "level L1\nprotocol SymHonestEncNonce\n  threat malicious static (1-of-2, PPT)\n  parties: Alice, Bob\n:\n  round 1:\n    Alice:\n      k <-$ Bits(128)\n      c = PKE_Enc(pk_B, (k, Alice))\n    Alice -> Bob: c\n  round 2:\n    Bob:\n      k_rec = PKE_Dec(sk_B, c)\n      output k_rec\n";

const SYM_LEAK_KEY: &str = "level L1\nprotocol SymLeakKey\n  threat malicious static (1-of-2, PPT)\n  parties: Alice, Bob\n:\n  round 1:\n    Alice:\n      sk <-$ Bits(128)\n    Alice -> Bob: sk\n";

const SYM_LEAK_NONCE: &str = "level L1\nprotocol SymLeakNonce\n  threat malicious static (1-of-2, PPT)\n  parties: Alice, Bob\n:\n  round 1:\n    Alice:\n      na <-$ Bits(128)\n    Alice -> Bob: na\n  round 2:\n    Bob:\n      output na\n";

#[test]
fn cross_engine_symbolic_protocol_sanity() {
    if !has_tool_on_path("tamarin-prover") || !has_tool_on_path("proverif") {
        eprintln!("skipping cross_engine_symbolic_protocol_sanity: tamarin-prover and/or proverif not on PATH");
        return;
    }
    let dir = make_temp_dir("sym_sanity");
    let _guard = DirGuard(dir.clone());
    let cases = [
        ("honest_nslpk.oven", SYM_HONEST_NSLPK, false),
        ("honest_enc_nonce.oven", SYM_HONEST_ENC_NONCE, false),
        ("leak_key.oven", SYM_LEAK_KEY, true),
        ("leak_nonce.oven", SYM_LEAK_NONCE, true),
    ];

    for (fname, src, is_leak) in cases {
        let path = write_spec(&dir, fname, src);
        let fstr = path.to_str().expect("utf8 path");
        let (rc, out, err) = run_oven_env(&["--format", "json", "bake", "--no-lean", "--engine", "both", fstr], &[]);
        assert_no_panic(rc, &err, fname);
        let j = parse_json(&out, &err, fname);
        let verdict = j["verdict"].as_str().unwrap_or("");
        if is_leak {
            assert!(!(rc == 0 && matches!(verdict, "Baked" | "Proofed")), "{fname}: leak reported {verdict}");
        }
        if let Some(results) = j["symbolic_engines"]["results"].as_array() {
            for r in results {
                assert_ne!(r["verdict"].as_str(), Some("ENGINE-DISAGREEMENT"), "{fname}: disagreement: {r}");
                let tam = r["tamarin_report"]["overall"]["verdict"].as_str();
                let pv = r["proverif_report"]["overall"]["verdict"].as_str();
                assert!(
                    !((tam == Some("proved") && pv == Some("candidate_burnt"))
                        || (pv == Some("proved") && tam == Some("candidate_burnt"))),
                    "{fname}: Proved vs Burnt contradiction: tam={tam:?} pv={pv:?}"
                );
                if is_leak {
                    assert_ne!(r["verdict"].as_str(), Some("PROVED"), "{fname}: leak PROVED: {r}");
                }
            }
        }
    }
}
