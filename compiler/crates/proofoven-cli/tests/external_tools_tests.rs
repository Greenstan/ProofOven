use proofoven_cryptanalysis::smt_z3::{
    find_z3_binary, smt_check_bound_violation, smt_check_replay, SmtOutcome,
};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn find_bin(name: &str, subdirs: &[&str]) -> Option<PathBuf> {
    if let Ok(out) = Command::new(name).arg("--version").output() {
        if out.status.success() {
            return Some(PathBuf::from(name));
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
        for d in subdirs {
            let cand = h.join(d).join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

#[test]
fn live_lean4_kernel_build_axioms_and_eval_differential() {
    let lake = find_bin("lake", &[".elan/bin"]).expect("lake binary must be installed");
    let lean_dir = repo_root().join("lean");

    let build = Command::new(&lake)
        .current_dir(&lean_dir)
        .arg("build")
        .output()
        .expect("failed to invoke lake build");
    assert!(
        build.status.success(),
        "lake build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    // Run #print axioms audit & #eval differential check against proofoven-eval
    let script = r#"
import ProofOven.Kernel
open ProofOven.Kernel
#print axioms CostExpr.add_assoc
#print axioms ResourceGrade.seq_assoc
#print axioms sim_secure_of_ssp_realizes
#print axioms Alpha26.encode_decode_id
#print axioms Alpha26.decode_encode_id
#eval Alpha26.encode "HELLO"
#eval CostExpr.eval (fun _ => 16) (CostExpr.add (CostExpr.sqrt (.var "n")) (.const 3))
"#;
    let mut child = Command::new(&lake)
        .current_dir(&lean_dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn lake env lean");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "lean --stdin failed:\n{stdout}\n{stderr}");
    assert!(!stdout.contains("sorryAx"), "forbidden sorryAx found:\n{stdout}");
    assert!(
        stdout.contains("some [7, 4, 11, 11, 14]"),
        "expected Lean Alpha26.encode HELLO:\n{stdout}"
    );
    assert!(stdout.contains("\n7\n") || stdout.trim_end().ends_with("7"));

    // Differential match against proofoven-eval on Alpha26("HELLO")
    let expr = proofoven_syntax::parse_expr(r#"Alpha26("HELLO")"#).unwrap();
    let eval_rep = proofoven_eval::eval_expr(None, &expr, proofoven_eval::EvalOptions::default()).unwrap();
    assert_eq!(eval_rep.last_value.to_display_string(), "[7, 4, 11, 11, 14]");
}

#[test]
fn live_tectonic_compiles_oven_cook_latex_to_pdf() {
    let tectonic = find_bin("tectonic", &[".local/bin"]).expect("tectonic binary must be installed");
    let oven = env!("CARGO_BIN_EXE_oven");
    let tmp = std::env::temp_dir().join(format!("proofoven_tectonic_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let tmp_str = tmp.to_string_lossy().to_string();

    for file in [
        "benchmarks/i-psi-ca/ipsica_e.oven",
        "tests/phase01/algorithms/schnorr_and_ot.oven",
    ] {
        let cook = Command::new(oven)
            .current_dir(repo_root())
            .args(["cook", file, "--to", "latex", "--bib", "--out", &tmp_str, "--format", "plain"])
            .output()
            .unwrap();
        assert!(
            cook.status.success(),
            "oven cook failed on {file}: {}",
            String::from_utf8_lossy(&cook.stderr)
        );
    }

    let driver = r#"\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{booktabs}
\usepackage{tikz}
\usetikzlibrary{arrows.meta,positioning,fit,backgrounds}
\usepackage[n,operators,advantage,sets,adversary,landau,probability,notions,logic,ff,mm,primitives,events,complexity,asymptotics,keys]{cryptocode}
\providecommand{\PODraft}{\textbf{[DRAFT]}}
\begin{document}
\input{ipsica_e.tex}
\input{ipsica_e.tikz.tex}
\input{ipsica_e_bigo.tex}
\input{schnorr_and_ot.tex}
\input{schnorr_and_ot.tikz.tex}
\end{document}
"#;
    let paper_tex = tmp.join("paper.tex");
    std::fs::write(&paper_tex, driver).unwrap();

    let pdf_run = Command::new(&tectonic)
        .current_dir(&tmp)
        .arg(&paper_tex)
        .output()
        .expect("failed to run tectonic");
    assert!(
        pdf_run.status.success(),
        "tectonic failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&pdf_run.stdout),
        String::from_utf8_lossy(&pdf_run.stderr)
    );
    let pdf_bytes = std::fs::read(tmp.join("paper.pdf")).expect("paper.pdf not created");
    assert!(pdf_bytes.len() > 10_000, "PDF unexpectedly small: {} bytes", pdf_bytes.len());
    assert!(pdf_bytes.starts_with(b"%PDF-"), "invalid PDF header");
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn live_z3_smt_bounded_replay_reduction_and_doctor_probe() {
    assert!(find_z3_binary().is_some(), "z3 binary must be installed");

    // Unguarded multi-round protocol: Z3 proves SAT (replay accepted!)
    let unguarded = smt_check_replay(false).expect("z3 replay check failed");
    assert!(
        matches!(unguarded, SmtOutcome::Sat(_)),
        "expected Z3 SAT for unguarded replay, got {unguarded:?}"
    );

    // Guarded protocol (r2 == last_round_1 + 1): Z3 proves UNSAT (replay blocked!)
    let guarded = smt_check_replay(true).expect("z3 guarded replay check failed");
    assert_eq!(guarded, SmtOutcome::Unsat);

    // Exact rational reduction falsifier: 1/4 > 0 -> SAT; 0 > 1/4 -> UNSAT
    let quarter_gt_zero = smt_check_bound_violation(1, 4, 0, 1).expect("z3 LRA check failed");
    assert!(matches!(quarter_gt_zero, SmtOutcome::Sat(_)));
    let zero_gt_quarter = smt_check_bound_violation(0, 1, 1, 4).expect("z3 LRA check failed");
    assert_eq!(zero_gt_quarter, SmtOutcome::Unsat);

    // Verify `oven doctor --format json` detects live lean, z3, tectonic, and ProofOven.kitchen
    let oven = env!("CARGO_BIN_EXE_oven");
    let doc = Command::new(oven)
        .current_dir(repo_root())
        .args(["doctor", "--format", "json"])
        .output()
        .unwrap();
    assert!(doc.status.success());
    let json: serde_json::Value = serde_json::from_slice(&doc.stdout).unwrap();
    assert!(json["solvers"]["lean"].as_str().is_some_and(|s| s.contains("4.16")));
    assert!(json["solvers"]["z3"].as_str().is_some_and(|s| s.contains("Z3")));
    assert!(json["latex"]["tectonic"].as_str().is_some_and(|s| s.contains("Tectonic")));
    assert!(json["project"]["proofoven_kitchen"].as_str().is_some());
}
