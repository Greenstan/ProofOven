#![forbid(unsafe_code)]

//! Phase 7 Mega-Differential Live Lean 4 ↔ Pure-Rust `proofoven-certcheck` Test Suite.
//!
//! 1. **304-Case ALL-152-Rules Differential Test**:
//!    Instantiates EVERY ONE of the 152 rules in `proofoven_certcheck::canonical_rule_table()`
//!    into 152 valid single-hop `ProofCertificateV1` certificates AND 152 tampered single-hop
//!    certificates (mutating each rule's post-state by one constant/node).
//!    Checks all 304 certificates through pure-Rust `proofoven_certcheck::check_certificate` AND
//!    batch-verifies all 304 in ONE live `lake env lean --stdin` invocation importing
//!    `ProofOven.Kernel.HopProof` and `ProofOven.Kernel.CryptoExpr`, asserting:
//!    **304 / 304 = 100.0% exact agreement (`152` accepted by BOTH, `152` rejected by BOTH, `0` discrepancies!)**.
//!
//! 2. **Full L3 Corpus Live Differential Check**:
//!    Scans EVERY L3 `.oven` specification in:
//!    - `tests/phase05/`
//!    - `tests/phase06/`
//!    - `compiler/crates/proofoven-eval/stdlib/*.oven`
//!    - `benchmarks/v2/correctness_suite/cases/strong/`
//!    Runs `emit_certcheck_v1` + `verify_with_certcheck_and_lean` on every emitted certificate,
//!    asserting **100% agreement (`0` divergences!)** between `proofoven-certcheck` and live `lake env lean`.

use proofoven_certcheck::{
    canonical_rule_table, check_certificate, CheckLimits, CryptoBinOp, CryptoConst, CryptoExpr,
    CryptoExprStep, CryptoUnOp, ExprPath, HopEvidence, HopProof, ProofCertificateV1, RatBound,
    RewriteDir, RigorLevel,
};
use proofoven_ir::lower_and_check;
use proofoven_lean_bridge::runner::find_lake;
use proofoven_lean_bridge::{
    emit_certcheck_v1, emit_lean_from_cert_v1, verify_with_certcheck_and_lean_bound,
    DifferentialCertReport,
};
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::Level;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::time::Instant;

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn lean_root() -> PathBuf {
    repo_root().join("lean")
}

/// Deterministically mutate a `CryptoExpr` by altering one constant or leaf node,
/// guaranteeing `mutate_post_state(e) != e`.
fn mutate_post_state(expr: &CryptoExpr) -> CryptoExpr {
    match expr {
        CryptoExpr::Const(CryptoConst::Zero) => CryptoExpr::Const(CryptoConst::One),
        CryptoExpr::Const(_) => CryptoExpr::Const(CryptoConst::Zero),
        CryptoExpr::Var(s) => CryptoExpr::Var(format!("{s}_tampered")),
        CryptoExpr::UnOp(op, inner) => CryptoExpr::UnOp(*op, Box::new(mutate_post_state(inner))),
        CryptoExpr::BinOp(op, l, r) => {
            CryptoExpr::BinOp(*op, Box::new(mutate_post_state(l)), r.clone())
        }
        CryptoExpr::LetBind(x, val, body) => {
            CryptoExpr::LetBind(x.clone(), Box::new(mutate_post_state(val)), body.clone())
        }
        CryptoExpr::Sample(x, dist, body) => {
            CryptoExpr::Sample(x.clone(), dist.clone(), Box::new(mutate_post_state(body)))
        }
        CryptoExpr::App(f, args) => {
            if let Some(first) = args.first() {
                let mut mutated_args = args.clone();
                mutated_args[0] = mutate_post_state(first);
                CryptoExpr::App(f.clone(), mutated_args)
            } else {
                CryptoExpr::App(format!("{f}_tampered"), Vec::new())
            }
        }
    }
}

fn build_single_rule_cert(
    rule_id: &str,
    tag: &str,
    lhs: CryptoExpr,
    rhs: CryptoExpr,
) -> ProofCertificateV1 {
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: format!("RuleCheck_{tag}_{rule_id}"),
        theorem_name: format!("thm_{tag}_{rule_id}"),
        typed_ir_blake3: VALID_BLAKE3.to_string(),
        proof_pure_digest: String::new(),
        claim_start: "G0".to_string(),
        claim_end: "G1".to_string(),
        declared_assumptions: Vec::new(),
        claimed_bound: RatBound::zero(),
        hops: vec![HopProof {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: RatBound::zero(),
            evidence: HopEvidence::CryptoExprEquiv {
                lhs,
                rhs,
                steps: vec![CryptoExprStep {
                    rule_id: rule_id.to_string(),
                    dir: RewriteDir::Forward,
                    path: ExprPath::Here,
                }],
                reversed: false,
            },
        }],
        axioms: vec![
            "propext".to_string(),
            "Classical.choice".to_string(),
            "Quot.sound".to_string(),
        ],
        lrat_proofs: Vec::new(),
    };
    cert.seal_pure_digest();
    cert
}

fn lean_str(s: &str) -> String {
    let escaped = s
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n");
    format!("\"{escaped}\"")
}

fn lean_const(c: &CryptoConst) -> String {
    match c {
        CryptoConst::Zero => ".zero".to_string(),
        CryptoConst::One => ".one".to_string(),
        CryptoConst::Id => ".id".to_string(),
        CryptoConst::Bot => ".bot".to_string(),
        CryptoConst::AllOnes => ".allOnes".to_string(),
        CryptoConst::Nat(n) => format!("(.nat {n})"),
        CryptoConst::Sym(s) => format!("(.sym {})", lean_str(s)),
    }
}

fn lean_unop(op: CryptoUnOp) -> &'static str {
    match op {
        CryptoUnOp::Neg => ".neg",
        CryptoUnOp::BvNeg => ".bvNeg",
        CryptoUnOp::BvNot => ".bvNot",
        CryptoUnOp::GrpInv => ".grpInv",
        CryptoUnOp::Ntt => ".ntt",
        CryptoUnOp::Intt => ".intt",
        CryptoUnOp::RoHash => ".roHash",
        CryptoUnOp::SpongePad => ".spongePad",
        CryptoUnOp::MdChop => ".mdChop",
        CryptoUnOp::BlindHandle => ".blindHandle",
        CryptoUnOp::ProjFst => ".projFst",
        CryptoUnOp::ProjSnd => ".projSnd",
    }
}

fn lean_binop(op: CryptoBinOp) -> &'static str {
    match op {
        CryptoBinOp::Xor => ".xor",
        CryptoBinOp::BvAnd => ".bvAnd",
        CryptoBinOp::BvOr => ".bvOr",
        CryptoBinOp::BvAdd => ".bvAdd",
        CryptoBinOp::BvSub => ".bvSub",
        CryptoBinOp::BvShl => ".bvShl",
        CryptoBinOp::BvShr => ".bvShr",
        CryptoBinOp::Rotl => ".rotl",
        CryptoBinOp::Rotr => ".rotr",
        CryptoBinOp::ModAdd => ".modAdd",
        CryptoBinOp::ModSub => ".modSub",
        CryptoBinOp::ModMul => ".modMul",
        CryptoBinOp::Gmul => ".gmul",
        CryptoBinOp::Gexp => ".gexp",
        CryptoBinOp::Pairing => ".pairing",
        CryptoBinOp::CtMul => ".ctMul",
        CryptoBinOp::Dec => ".dec",
        CryptoBinOp::TdpEval => ".tdpEval",
        CryptoBinOp::TdpInv => ".tdpInv",
        CryptoBinOp::PedersenCom => ".pedersenCom",
        CryptoBinOp::GlInnerProd => ".glInnerProd",
        CryptoBinOp::RoQuery => ".roQuery",
        CryptoBinOp::RoDomainSplit => ".roDomainSplit",
        CryptoBinOp::PkgSeq => ".pkgSeq",
        CryptoBinOp::PkgPar => ".pkgPar",
        CryptoBinOp::FrameSep => ".frameSep",
        CryptoBinOp::PresampleCommit => ".presampleCommit",
        CryptoBinOp::PresampleReprogram => ".presampleReprogram",
        CryptoBinOp::RejectUnroll => ".rejectUnroll",
        CryptoBinOp::HcoeffSplit => ".hcoeffSplit",
        CryptoBinOp::IndiffSim => ".indiffSim",
        CryptoBinOp::AgmLinRep => ".agmLinRep",
        CryptoBinOp::AgmPairCheck => ".agmPairCheck",
        CryptoBinOp::KzgOpen => ".kzgOpen",
    }
}

fn lean_expr(e: &CryptoExpr) -> String {
    match e {
        CryptoExpr::Var(s) => format!("(.var {})", lean_str(s)),
        CryptoExpr::Const(c) => format!("(.const {})", lean_const(c)),
        CryptoExpr::UnOp(op, inner) => {
            format!("(.unOp {} {})", lean_unop(*op), lean_expr(inner))
        }
        CryptoExpr::BinOp(op, l, r) => format!(
            "(.binOp {} {} {})",
            lean_binop(*op),
            lean_expr(l),
            lean_expr(r)
        ),
        CryptoExpr::LetBind(x, val, body) => format!(
            "(.letBind {} {} {})",
            lean_str(x),
            lean_expr(val),
            lean_expr(body)
        ),
        CryptoExpr::Sample(x, dist, body) => format!(
            "(.sample {} {} {})",
            lean_str(x),
            lean_str(dist),
            lean_expr(body)
        ),
        CryptoExpr::App(f, args) => {
            let inner = args.iter().map(lean_expr).collect::<Vec<_>>().join(", ");
            format!("(.app {} [{inner}])", lean_str(f))
        }
    }
}

fn run_lake_env_lean(lean_dir: &Path, source: &str) -> (bool, String, String, u64) {
    let lake_bin = find_lake().expect("lake binary must be installed for live Lean 4 differential check");
    let mut path_entries = Vec::new();
    if let Some(parent) = lake_bin.parent() {
        path_entries.push(parent.to_path_buf());
    }
    if let Some(existing) = std::env::var_os("PATH") {
        path_entries.extend(std::env::split_paths(&existing));
    }
    let path_env = std::env::join_paths(path_entries).unwrap_or_default();

    let t0 = Instant::now();
    let mut child = Command::new(&lake_bin)
        .args(["env", "lean", "--stdin"])
        .current_dir(lean_dir)
        .env("PATH", path_env)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn `lake env lean --stdin`");

    let stdin_handle = child.stdin.take();
    let output = std::thread::scope(|scope| {
        let writer = scope.spawn(move || {
            if let Some(mut stdin) = stdin_handle {
                stdin.write_all(source.as_bytes()).expect("stdin write failed");
                stdin.flush().expect("stdin flush failed");
            }
        });
        let out = child
            .wait_with_output()
            .expect("failed waiting on `lake env lean`");
        writer.join().expect("stdin writer thread panicked");
        out
    });
    let elapsed_ms = t0.elapsed().as_millis() as u64;
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
        elapsed_ms,
    )
}

// ============================================================================
// 1. 304-Case ALL-152-Rules Live Lean 4 <-> `proofoven-certcheck` Differential
// ============================================================================

fn instantiate_guarded_rule_pair(rule: &proofoven_certcheck::RewriteRule) -> (CryptoExpr, CryptoExpr) {
    let mut subst = std::collections::BTreeMap::new();
    match rule.rule_id {
        "rw_mul_mask_left_elim" => {
            subst.insert("m".to_string(), CryptoExpr::Const(CryptoConst::One));
        }
        "rw_aead_aad_mismatch_reject" => {
            subst.insert("ad1".to_string(), CryptoExpr::Const(CryptoConst::Sym("ad1".into())));
            subst.insert("ad2".to_string(), CryptoExpr::Const(CryptoConst::Sym("ad2".into())));
        }
        "rw_frame_disjoint_table_swap" => {
            subst.insert("k1".to_string(), CryptoExpr::Const(CryptoConst::Sym("k1".into())));
            subst.insert("k2".to_string(), CryptoExpr::Const(CryptoConst::Sym("k2".into())));
        }
        "rw_presample_reprogram_disjoint" => {
            subst.insert("kv".to_string(), CryptoExpr::Const(CryptoConst::Sym("kv".into())));
            subst.insert("k".to_string(), CryptoExpr::Const(CryptoConst::Sym("k".into())));
        }
        "rw_tdp_eval_invert" | "rw_tdp_invert_eval" => {
            subst.insert("pk".to_string(), CryptoExpr::Var("pk$kp$1".into()));
            subst.insert("td".to_string(), CryptoExpr::Var("td$kp$1".into()));
        }
        "rw_kem_encaps_decaps_roundtrip"
        | "rw_paillier_rerand_dec"
        | "rw_elgamal_rerand_dec"
        | "rw_gm_rerand_dec" => {
            subst.insert("pk".to_string(), CryptoExpr::Var("pk$kp$1".into()));
            subst.insert("sk".to_string(), CryptoExpr::Var("sk$kp$1".into()));
        }
        "rw_frame_fresh_comm" => {
            subst.insert(
                "s1".to_string(),
                CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Var("fs1".into())]),
            );
            subst.insert(
                "s2".to_string(),
                CryptoExpr::App("fresh_frame".into(), vec![CryptoExpr::Var("fs2".into())]),
            );
        }
        "rw_frame_indep_drop_unused" => {
            subst.insert(
                "s".to_string(),
                CryptoExpr::App("unused_frame".into(), vec![CryptoExpr::Var("uf1".into())]),
            );
        }
        "rw_itree_reject_uniform" => {
            subst.insert(
                "k".to_string(),
                CryptoExpr::App(
                    "indep_reject_param".into(),
                    vec![CryptoExpr::Const(CryptoConst::Nat(1))],
                ),
            );
        }
        _ => return (rule.lhs.clone(), rule.rhs.clone()),
    }
    (
        proofoven_certcheck::subst_expr(&subst, &rule.lhs),
        proofoven_certcheck::subst_expr(&subst, &rule.rhs),
    )
}

#[test]
fn mega_differential_all_152_rules_304_cases_live_lean_vs_certcheck() {
    let rules = canonical_rule_table();
    assert_eq!(
        rules.len(),
        153,
        "expected exactly 153 canonical rewrite rules in proofoven-certcheck"
    );

    // Build all 306 certificates (153 valid + 153 post-state mutated) and check in pure Rust.
    struct RuleCase {
        idx: usize,
        rule_id: &'static str,
        is_valid: bool,
        lhs: CryptoExpr,
        rhs: CryptoExpr,
        rust_ok: bool,
    }

    let rust_start = Instant::now();
    let mut cases: Vec<RuleCase> = Vec::with_capacity(306);

    for (i, rule) in rules.iter().enumerate() {
        let (inst_lhs, inst_rhs) = instantiate_guarded_rule_pair(rule);
        // Valid certificate for rule `i`
        let valid_cert = build_single_rule_cert(
            rule.rule_id,
            "valid",
            inst_lhs.clone(),
            inst_rhs.clone(),
        );
        let valid_res = check_certificate(&valid_cert, &CheckLimits::default());
        assert!(
            valid_res.accepted,
            "proofoven-certcheck rejected valid single-hop rule #{} `{}`: {:?}",
            i, rule.rule_id, valid_res.reject_reason
        );
        cases.push(RuleCase {
            idx: i * 2,
            rule_id: rule.rule_id,
            is_valid: true,
            lhs: inst_lhs.clone(),
            rhs: inst_rhs.clone(),
            rust_ok: valid_res.accepted,
        });

        // Tampered certificate for rule `i` (mutate post-state by one constant/node)
        let tampered_rhs = mutate_post_state(&inst_rhs);
        assert_ne!(
            tampered_rhs, inst_rhs,
            "mutate_post_state must strictly alter rhs for `{}`",
            rule.rule_id
        );
        let tampered_cert = build_single_rule_cert(
            rule.rule_id,
            "tampered",
            inst_lhs.clone(),
            tampered_rhs.clone(),
        );
        let tampered_res = check_certificate(&tampered_cert, &CheckLimits::default());
        assert!(
            !tampered_res.accepted,
            "proofoven-certcheck ACCEPTED tampered single-hop rule #{} `{}`!",
            i, rule.rule_id
        );
        cases.push(RuleCase {
            idx: i * 2 + 1,
            rule_id: rule.rule_id,
            is_valid: false,
            lhs: inst_lhs,
            rhs: tampered_rhs,
            rust_ok: tampered_res.accepted,
        });
    }
    let rust_elapsed_us = rust_start.elapsed().as_micros();
    assert_eq!(cases.len(), 306);

    // Emit ONE self-contained Lean 4 batch module importing `ProofOven.Kernel.HopProof`
    // and `ProofOven.Kernel.CryptoExpr` that verifies all 304 cases in a single `lake env lean` call.
    // Chunked into 8 groups of 38 cases to keep elaboration & kernel checking fast (< 5 s) and
    // well below Lean's default `maxRecDepth`.
    let mut lean_src = String::with_capacity(128 * 1024);
    lean_src.push_str(
        r#"import ProofOven.Kernel.HopProof
import ProofOven.Kernel.CryptoExpr

open ProofOven.Kernel

namespace ProofOven.Cert.MegaBatch304

private def mkRuleHop (ruleId : String) (lhs rhs : CryptoExpr) : HopProof :=
  { fromGame := "G0"
    toGame   := "G1"
    loss     := RatBound.zero
    evidence := .cryptoExprEquiv lhs rhs
      [{ ruleId := ruleId, dir := .forward, path := [], before := lhs, after := rhs }] }

"#,
    );

    const CHUNK_SIZE: usize = 38;
    let num_chunks = cases.len().div_ceil(CHUNK_SIZE);
    for (chunk_idx, chunk) in cases.chunks(CHUNK_SIZE).enumerate() {
        lean_src.push_str(&format!(
            "def batchChunk{chunk_idx} : List (Nat × String × Bool × HopProof) := [\n"
        ));
        for (pos, c) in chunk.iter().enumerate() {
            let sep = if pos + 1 < chunk.len() { "," } else { "" };
            lean_src.push_str(&format!(
                "  ({}, {}, {}, mkRuleHop {} {} {}){sep}\n",
                c.idx,
                lean_str(c.rule_id),
                if c.is_valid { "true" } else { "false" },
                lean_str(c.rule_id),
                lean_expr(&c.lhs),
                lean_expr(&c.rhs),
            ));
        }
        lean_src.push_str("]\n\n");
    }

    let chunk_list = (0..num_chunks)
        .map(|i| format!("batchChunk{i}"))
        .collect::<Vec<_>>()
        .join(", ");

    lean_src.push_str(&format!(
        "def allChunks : List (List (Nat × String × Bool × HopProof)) := [{chunk_list}]\n\n"
    ));
    lean_src.push_str(
        r#"theorem batch_case_count : (allChunks.foldl (fun acc c => acc + c.length) 0) = 306 := by rfl

def evalAll306 : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  for chunk in allChunks do
    for (idx, ruleId, expected, hop) in chunk do
      let ok := checkCryptoExprHopChain [hop] RatBound.zero
      if ok != expected then
        throw (IO.userError s!"MISMATCH at case {idx} ({ruleId}): expected {expected}, got {ok}")
      if ok then accepted := accepted + 1 else rejected := rejected + 1
      IO.println s!"VERDICT|{idx}|{ruleId}|{expected}|{ok}"
  IO.println s!"SUMMARY|{accepted}|{rejected}"

#eval evalAll306

-- Fast kernel-checked `by decide` anchor on rule #0 (head) and rule #152 (tail of 153-rule table)
theorem boundary_rules_kernel_exact :
    (batchChunk0.take 2).all (fun (_, _, expected, hop) =>
      checkCryptoExprHopChain [hop] RatBound.zero == expected) = true ∧
    (batchChunk8.take 2).all (fun (_, _, expected, hop) =>
      checkCryptoExprHopChain [hop] RatBound.zero == expected) = true := by
  decide

#print axioms boundary_rules_kernel_exact

"#,
    );

    lean_src.push_str("end ProofOven.Cert.MegaBatch304\n");

    let (ok, stdout, stderr, lean_elapsed_ms) = run_lake_env_lean(&lean_root(), &lean_src);
    assert!(
        ok,
        "Live Lean 4 306-case batch module failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !stdout.contains("sorryAx") && !stderr.contains("sorryAx"),
        "Forbidden sorryAx detected in Lean batch verification!"
    );

    // Parse all 306 individual `VERDICT|<idx>|<rule_id>|<expected>|<lean_ok>` lines from Lean stdout
    // and assert 100.0% 1-to-1 agreement with `proofoven-certcheck`!
    let mut lean_verdicts: std::collections::BTreeMap<usize, (String, bool)> =
        std::collections::BTreeMap::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("VERDICT|") {
            let parts: Vec<&str> = rest.split('|').collect();
            if parts.len() == 4 {
                let idx: usize = parts[0].parse().expect("valid idx");
                let rule_id = parts[1].to_string();
                let lean_ok = match parts[3] {
                    "true" => true,
                    "false" => false,
                    other => panic!("unexpected Lean bool verdict `{other}`"),
                };
                lean_verdicts.insert(idx, (rule_id, lean_ok));
            }
        }
    }

    assert_eq!(
        lean_verdicts.len(),
        306,
        "expected 306 VERDICT lines from live Lean 4, got {}\nstdout:\n{stdout}",
        lean_verdicts.len()
    );

    let mut accepted_both = 0usize;
    let mut rejected_both = 0usize;
    let mut discrepancies = 0usize;

    for c in &cases {
        let (lean_rule_id, lean_ok) = lean_verdicts
            .get(&c.idx)
            .unwrap_or_else(|| panic!("missing Lean verdict for case #{} (`{}`)", c.idx, c.rule_id));
        assert_eq!(lean_rule_id, c.rule_id);

        if c.rust_ok != *lean_ok {
            discrepancies += 1;
            eprintln!(
                "DISCREPANCY on case #{} (`{}`, expected_valid={}): rust_ok={} vs lean_ok={}",
                c.idx, c.rule_id, c.is_valid, c.rust_ok, lean_ok
            );
        } else if c.rust_ok && *lean_ok {
            accepted_both += 1;
        } else {
            rejected_both += 1;
        }
    }

    println!(
        "\n=== Phase 7 Mega-Differential ALL-153-Rules (306 Cases) ===\n\
         Total Cases        : 306 (153 valid + 153 tampered)\n\
         Accepted by BOTH   : {accepted_both} / 153\n\
         Rejected by BOTH   : {rejected_both} / 153\n\
         Discrepancies      : {discrepancies}\n\
         Rust certcheck     : {rust_elapsed_us} us (306 certs)\n\
         Live Lean 4 batch  : {lean_elapsed_ms} ms (single `lake env lean` invocation)\n"
    );

    assert_eq!(discrepancies, 0, "306-case rule differential had discrepancies!");
    assert_eq!(accepted_both, 153, "all 153 valid rules must be accepted by BOTH");
    assert_eq!(rejected_both, 153, "all 153 tampered rules must be rejected by BOTH");
}

// ============================================================================
// 2. Full Corpus Live Differential Check across EVERY L3 `.oven` Spec
// ============================================================================

fn collect_oven_files_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect_oven_files_recursive(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("oven") {
            out.push(p);
        }
    }
}

#[test]
fn mega_differential_full_l3_corpus_live_lean_vs_certcheck() {
    let root = repo_root();
    let scan_dirs = [
        root.join("tests/phase05"),
        root.join("tests/phase06"),
        root.join("compiler/crates/proofoven-eval/stdlib"),
        root.join("benchmarks/v2/correctness_suite/cases/strong"),
    ];

    let mut all_oven_files = Vec::new();
    for dir in &scan_dirs {
        assert!(
            dir.is_dir(),
            "expected corpus directory to exist: {}",
            dir.display()
        );
        collect_oven_files_recursive(dir, &mut all_oven_files);
    }

    // Parse & lower every file; keep EVERY L3 `.oven` spec and emit all its `ProofCertificateV1`s.
    let mut l3_file_count = 0usize;
    let mut work_items: Vec<(String, ProofCertificateV1)> = Vec::new();

    for path in &all_oven_files {
        let rel = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .display()
            .to_string();
        let src = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed to read `{rel}`: {e}"));
        let ast = proofoven_syntax::parse(&src)
            .unwrap_or_else(|e| panic!("failed to parse `{rel}`: {e:?}"));
        let compiled = lower_and_check(ast);
        if compiled.ir.level != Level::L3 {
            continue;
        }
        l3_file_count += 1;

        let report = prove_ir(
            &compiled.ir,
            &ProverConfig {
                strict_l3: true,
                ..ProverConfig::default()
            },
        );
        let certs = emit_certcheck_v1(&compiled.ir, &report, true);
        for (idx, cert) in certs.into_iter().enumerate() {
            let label = format!("{rel}::cert[{idx}]({})", cert.theorem_name);
            work_items.push((label, cert));
        }
    }

    assert!(
        l3_file_count >= 50,
        "expected >= 50 L3 .oven files across the 4 corpus directories, found {l3_file_count}"
    );
    assert!(
        work_items.len() >= l3_file_count,
        "expected at least one emitted certificate per L3 file (files={l3_file_count}, certs={})",
        work_items.len()
    );

    let total_certs = work_items.len();
    let lean_dir = lean_root();
    let queue = Arc::new(Mutex::new(work_items.into_iter().enumerate().collect::<Vec<_>>()));
    let results: Arc<Mutex<Vec<(usize, String, DifferentialCertReport)>>> =
        Arc::new(Mutex::new(Vec::with_capacity(total_certs)));

    let workers = std::thread::available_parallelism()
        .map(|n| n.get().clamp(2, 8))
        .unwrap_or(4);

    let t0 = Instant::now();
    std::thread::scope(|scope| {
        for _ in 0..workers {
            let q = Arc::clone(&queue);
            let out = Arc::clone(&results);
            let ldir = lean_dir.clone();
            scope.spawn(move || loop {
                let next = {
                    let mut guard = q.lock().unwrap();
                    guard.pop()
                };
                let Some((idx, (label, cert))) = next else {
                    break;
                };
                let binding = proofoven_certcheck::VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3)
                    .unwrap_or_else(|e| panic!("{label}: invalid typed_ir_blake3: {e:?}"));
                let diff = verify_with_certcheck_and_lean_bound(&cert, &ldir, Some(&binding))
                    .unwrap_or_else(|e| {
                        panic!("{label}: verify_with_certcheck_and_lean_bound failed: {e}")
                    });
                if !diff.agreed {
                    let lean_src = emit_lean_from_cert_v1(&cert);
                    panic!(
                        "CORPUS DIFFERENTIAL DIVERGENCE on `{label}`!\n\
                         rust_ok={}, lean_ok={}, agreed={}\n\
                         rust_reasons={:?}\n\
                         lean_stderr:\n{}\n\
                         emitted Lean:\n{}",
                        diff.rust_ok,
                        diff.lean_ok,
                        diff.agreed,
                        diff.rust_reasons,
                        diff.lean_stderr,
                        lean_src
                    );
                }
                out.lock().unwrap().push((idx, label, diff));
            });
        }
    });
    let wall_ms = t0.elapsed().as_millis();

    let mut collected = Arc::try_unwrap(results).unwrap().into_inner().unwrap();
    collected.sort_by_key(|(idx, _, _)| *idx);

    let mut accepted_both = 0usize;
    let mut rejected_both = 0usize;
    let mut divergences = 0usize;
    let mut total_rust_us = 0u64;
    let mut total_lean_ms = 0u64;

    for (_, _, diff) in &collected {
        total_rust_us += diff.rust_elapsed_us;
        total_lean_ms += diff.lean_elapsed_ms;
        if !diff.agreed {
            divergences += 1;
        } else if diff.rust_ok && diff.lean_ok {
            accepted_both += 1;
        } else {
            rejected_both += 1;
        }
    }

    println!(
        "\n=== Phase 7 Full L3 Corpus Live Differential Check ===\n\
         L3 `.oven` Files    : {l3_file_count}\n\
         Emitted Certs       : {total_certs}\n\
         Accepted by BOTH    : {accepted_both}\n\
         Rejected by BOTH    : {rejected_both}\n\
         Divergences         : {divergences}\n\
         Total Rust Time     : {total_rust_us} us\n\
         Sum Lean CPU Time   : {total_lean_ms} ms\n\
         Wall-Clock Elapsed  : {wall_ms} ms ({workers} parallel workers)\n"
    );

    assert_eq!(divergences, 0, "Corpus differential parity had divergences!");
    assert_eq!(accepted_both + rejected_both, total_certs);
}
