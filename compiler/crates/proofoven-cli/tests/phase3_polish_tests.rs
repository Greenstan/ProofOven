use crossterm::event::KeyCode;
use proofoven_cli::tui_attack::{AttackFocusPane, AttackTuiApp};
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_cryptanalysis::run_l1_falsifier;
use proofoven_cryptanalysis::symmetric_trails::{
    analyze_sbox, certify_aes_4round_active_sboxes, AES_SBOX,
};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;
use ratatui::backend::TestBackend;
use ratatui::Terminal;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn make_temp_dir(label: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "oven_phase3_polish_{label}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn buffer_text(terminal: &Terminal<TestBackend>) -> String {
    let buf = terminal.backend().buffer();
    let mut out = String::new();
    for y in 0..buf.area.height {
        for x in 0..buf.area.width {
            out.push_str(buf[(x, y)].symbol());
        }
        out.push('\n');
    }
    out
}

#[test]
fn attack_tui_headless_symmetric_findings_heatmap_witness_and_key_navigation() {
    let src = r#"@allow(legacy_primitive)
level L1
import std.legacy.AES_ECB

fn aes_ecb_encrypt(pt, key):
  return AES_ECB.encrypt(pt, key)

fn caesar_encrypt(pt, k):
  return [ (pt[i] + 7) % 26 | i in 0..len(pt) ]
"#;
    let ast = parse(src).expect("parse symmetric fixture");
    let lower = lower_and_check(ast);
    let report = run_l1_falsifier(&lower.ir);
    assert!(
        report.witnesses.len() >= 2,
        "expected >= 2 real L1 witnesses (AES_ECB + Caesar), got {}",
        report.witnesses.len()
    );

    let sbox = analyze_sbox("AES", &AES_SBOX);
    let cert = certify_aes_4round_active_sboxes();

    let mut app = AttackTuiApp::from_attack_outputs(
        "symmetric_broken.oven",
        "sym",
        Some(&report),
        None,
        Some((&sbox, &cert)),
    );
    assert_eq!(app.status_badge(), "ATTACK FOUND");
    assert!(app.findings.len() >= 2);
    assert_eq!(app.selected_finding, 0);
    assert_eq!(app.focus, AttackFocusPane::Findings);
    assert!(app.show_horizon);

    let backend = TestBackend::new(136, 40);
    let mut terminal = Terminal::new(backend).expect("create TestBackend terminal");

    // 1. Initial render: header, findings list, active S-box heatmap, witness + horizon, footer
    terminal.draw(|f| app.render(f)).unwrap();
    let frame1 = buffer_text(&terminal);
    assert!(frame1.contains("ProofOven Attack Explorer"), "{frame1}");
    assert!(frame1.contains("symmetric_broken.oven"), "{frame1}");
    assert!(frame1.contains("ATTACK FOUND"), "{frame1}");
    assert!(frame1.contains("Active S-Box / Differential Trail Heatmap"), "{frame1}");
    assert!(frame1.contains("min_active=25"), "{frame1}");
    assert!(frame1.contains("R01"), "{frame1}");
    assert!(frame1.contains("R04"), "{frame1}");
    assert!(frame1.contains("active=16"), "{frame1}");
    assert!(frame1.contains("■"), "{frame1}");
    assert!(frame1.contains("Witness :"), "{frame1}");
    assert!(frame1.contains("Repair  :"), "{frame1}");
    assert!(frame1.contains("Epistemic Horizon Receipt"), "{frame1}");
    assert!(frame1.contains("Unmodeled"), "{frame1}");
    assert!(
        frame1.contains("j/k: navigate · Tab: focus · h: toggle horizon · q: quit"),
        "{frame1}"
    );

    let first_target = app.findings[0].target.clone();
    let second_target = app.findings[1].target.clone();
    assert!(frame1.contains(&first_target), "{frame1}");

    // 2. Navigate down with 'j' -> selects finding #1
    assert!(!app.handle_key(KeyCode::Char('j')));
    assert_eq!(app.selected_finding, 1);
    terminal.draw(|f| app.render(f)).unwrap();
    let frame2 = buffer_text(&terminal);
    assert!(frame2.contains(&second_target), "{frame2}");

    // 3. Navigate back up with 'k' -> selects finding #0
    assert!(!app.handle_key(KeyCode::Char('k')));
    assert_eq!(app.selected_finding, 0);

    // 4. Cycle focus panes with Tab: Findings -> Heatmap -> WitnessDetail -> Findings
    assert!(!app.handle_key(KeyCode::Tab));
    assert_eq!(app.focus, AttackFocusPane::Heatmap);
    terminal.draw(|f| app.render(f)).unwrap();
    let frame_tab1 = buffer_text(&terminal);
    assert!(frame_tab1.contains("Focus: Heatmap"), "{frame_tab1}");

    assert!(!app.handle_key(KeyCode::Tab));
    assert_eq!(app.focus, AttackFocusPane::WitnessDetail);
    terminal.draw(|f| app.render(f)).unwrap();
    let frame_tab2 = buffer_text(&terminal);
    assert!(frame_tab2.contains("Focus: Witness & Horizon"), "{frame_tab2}");

    assert!(!app.handle_key(KeyCode::Tab));
    assert_eq!(app.focus, AttackFocusPane::Findings);

    // 5. Toggle Epistemic Horizon with 'h'
    assert!(!app.handle_key(KeyCode::Char('h')));
    assert!(!app.show_horizon);
    terminal.draw(|f| app.render(f)).unwrap();
    let frame_collapsed = buffer_text(&terminal);
    assert!(frame_collapsed.contains("Horizon: HIDDEN"), "{frame_collapsed}");
    assert!(frame_collapsed.contains("collapsed (press 'h' to show)"), "{frame_collapsed}");

    // Re-expand with 'h'
    assert!(!app.handle_key(KeyCode::Char('h')));
    assert!(app.show_horizon);

    // 6. Quit with 'q'
    assert!(app.handle_key(KeyCode::Char('q')));
    assert!(app.should_quit);
}

#[test]
fn attack_tui_headless_zk_under_constrained_and_clean_circuits() {
    // (a) Under-constrained ZK circuit -> ATTACK FOUND + ZK Circuit Matrix
    let leaky_src = r#"
zk_tx LeakyTransfer(root: Field, nullifier: Field, recipient: Field)
  private: (sk: Field, amount: Field, unused_salt: Field)
  require:
    nullifier == Poseidon2(sk, amount + 1)
"#;
    let ast_leaky = parse(leaky_src).expect("parse leaky zk_tx");
    let ir_leaky = lower_and_check(ast_leaky.clone()).ir;
    let registry = DetectorRegistry::with_builtins();
    let plugin_report_leaky = registry.run_filtered(&ast_leaky, &ir_leaky, Some("zk"), None);
    assert!(
        plugin_report_leaky
            .findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS"),
        "expected E_ZK_UNCONSTRAINED_WITNESS, got: {:?}",
        plugin_report_leaky.findings
    );

    let app_leaky = AttackTuiApp::from_attack_outputs(
        "leaky_zk.oven",
        "zk",
        None,
        Some(&plugin_report_leaky),
        None,
    );
    assert_eq!(app_leaky.status_badge(), "ATTACK FOUND");

    let backend = TestBackend::new(136, 38);
    let mut terminal = Terminal::new(backend).expect("create TestBackend");
    terminal.draw(|f| app_leaky.render(f)).unwrap();
    let frame_leaky = buffer_text(&terminal);
    assert!(frame_leaky.contains("ATTACK FOUND"), "{frame_leaky}");
    assert!(frame_leaky.contains("E_ZK_UNCONSTRAINED_WITNESS"), "{frame_leaky}");
    assert!(
        frame_leaky.contains("ZK Circuit Constraint & Witness Matrix"),
        "{frame_leaky}"
    );
    assert!(frame_leaky.contains("▲ LEAK"), "{frame_leaky}");
    assert!(frame_leaky.contains("Epistemic Horizon Receipt"), "{frame_leaky}");
    assert!(frame_leaky.contains("Repair  :"), "{frame_leaky}");

    // (b) Clean ZK circuit -> NO ATTACK FOUND
    let clean_src = r#"
zk_tx SafeShieldedTransfer(root: Field, nullifier: Field, new_commit: Field, recipient: Field)
  private: (sk: Field, amount: Field, path: MerklePath)
  require:
    merkle_verify(root, commit(sk, amount), path)
    nullifier == Poseidon2(sk, amount)
    new_commit == commit(amount - 1, recipient)
    0 <= amount
    amount < 1000000
"#;
    let ast_clean = parse(clean_src).expect("parse clean zk_tx");
    let ir_clean = lower_and_check(ast_clean.clone()).ir;
    let plugin_report_clean = registry.run_filtered(&ast_clean, &ir_clean, Some("zk"), None);
    assert!(plugin_report_clean.findings.is_empty());

    let app_clean = AttackTuiApp::from_attack_outputs(
        "clean_zk.oven",
        "zk",
        None,
        Some(&plugin_report_clean),
        None,
    );
    assert_eq!(app_clean.status_badge(), "NO ATTACK FOUND");

    terminal.draw(|f| app_clean.render(f)).unwrap();
    let frame_clean = buffer_text(&terminal);
    assert!(frame_clean.contains("NO ATTACK FOUND"), "{frame_clean}");
    assert!(frame_clean.contains("unconstrained=0"), "{frame_clean}");
    // R4-UI-04: never fabricate passing `■ OK` baseline rows when no findings were emitted.
    assert!(!frame_clean.contains("■ OK"), "{frame_clean}");
    assert!(
        frame_clean.contains("no ZK circuits analyzed"),
        "{frame_clean}"
    );
}

#[test]
fn estimate_family_ml_kem_plot_exports_valid_svg_and_pgfplots() {
    let tmp = make_temp_dir("estimate_exports");
    let svg_path = tmp.join("ml_kem_curve.svg");
    let tex_path = tmp.join("ml_kem_curve.tex");

    let out = Command::new(oven_bin())
        .current_dir(repo_root())
        .args([
            "estimate",
            "--family",
            "ml-kem",
            "--plot",
            "--export-svg",
            svg_path.to_str().unwrap(),
            "--export-pgfplots",
            tex_path.to_str().unwrap(),
        ])
        .output()
        .expect("execute oven estimate --family ml-kem");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "oven estimate failed (code={:?})\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status.code()
    );
    assert!(stdout.contains("Exported SVG plot"), "stdout:\n{stdout}");
    assert!(stdout.contains("Exported PGFPlots LaTeX"), "stdout:\n{stdout}");

    assert!(svg_path.exists(), "SVG file was not created");
    assert!(tex_path.exists(), "PGFPlots .tex file was not created");

    let svg = fs::read_to_string(&svg_path).expect("read exported SVG");
    assert!(!svg.is_empty());
    assert!(
        svg.starts_with("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 720 420\""),
        "invalid SVG header:\n{svg}"
    );
    assert!(svg.contains("<polyline"), "SVG missing <polyline:\n{svg}");
    assert!(svg.contains("<circle"), "SVG missing <circle:\n{svg}");
    assert!(svg.ends_with("</svg>\n"), "SVG missing closing </svg>:\n{svg}");

    let tex = fs::read_to_string(&tex_path).expect("read exported PGFPlots .tex");
    assert!(!tex.is_empty());
    assert!(tex.contains(r"\begin{tikzpicture}"), "PGFPlots missing tikzpicture:\n{tex}");
    assert!(tex.contains(r"\begin{axis}["), "PGFPlots missing axis:\n{tex}");
    assert!(tex.contains(r"\addplot+"), "PGFPlots missing \\addplot:\n{tex}");
    assert!(tex.contains("coordinates {"), "PGFPlots missing coordinates:\n{tex}");
    assert!(tex.contains(r"\addlegendentry{"), "PGFPlots missing legend entry:\n{tex}");
    assert!(tex.contains(r"\end{axis}"), "PGFPlots missing \\end{{axis}}:\n{tex}");
    assert!(tex.contains(r"\end{tikzpicture}"), "PGFPlots missing \\end{{tikzpicture}}:\n{tex}");

    for forbidden in ["NaN", "Inf", "-inf", " inf", "(inf", ",inf", "\"inf"] {
        assert!(
            !svg.contains(forbidden),
            "SVG must not contain `{forbidden}`:\n{svg}"
        );
        assert!(
            !tex.contains(forbidden),
            "PGFPlots must not contain `{forbidden}`:\n{tex}"
        );
    }

    // Also verify `--scheme ml-kem-768` with `--export-svg` & `--export-pgfplots` in JSON mode
    let svg2 = tmp.join("scheme_curve.svg");
    let tex2 = tmp.join("scheme_curve.tex");
    let out2 = Command::new(oven_bin())
        .current_dir(repo_root())
        .args([
            "estimate",
            "--scheme",
            "ml-kem-768",
            "--export-svg",
            svg2.to_str().unwrap(),
            "--export-pgfplots",
            tex2.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .expect("execute oven estimate --scheme ml-kem-768");
    assert!(out2.status.success(), "stderr={}", String::from_utf8_lossy(&out2.stderr));
    let json: serde_json::Value =
        serde_json::from_slice(&out2.stdout).expect("valid JSON output");
    assert_eq!(json["exported_svg"], svg2.to_str().unwrap());
    assert_eq!(json["exported_pgfplots"], tex2.to_str().unwrap());
    assert!(svg2.exists());
    assert!(tex2.exists());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn cli_help_exposes_attack_tui_and_estimate_plot_export_flags_and_non_tty_fallback() {
    let atk_help = Command::new(oven_bin())
        .args(["attack", "--help"])
        .output()
        .expect("oven attack --help");
    assert!(atk_help.status.success());
    let atk_text = String::from_utf8_lossy(&atk_help.stdout);
    assert!(
        atk_text.contains("--tui"),
        "expected `--tui` in `oven attack --help`, got:\n{atk_text}"
    );

    let est_help = Command::new(oven_bin())
        .args(["estimate", "--help"])
        .output()
        .expect("oven estimate --help");
    assert!(est_help.status.success());
    let est_text = String::from_utf8_lossy(&est_help.stdout);
    for flag in ["--export-svg", "--export-pgfplots", "--family", "--plot"] {
        assert!(
            est_text.contains(flag),
            "expected `{flag}` in `oven estimate --help`, got:\n{est_text}"
        );
    }

    // Running `oven attack --pillar sym --tui` in a non-TTY subprocess must fall back cleanly
    let non_tty = Command::new(oven_bin())
        .current_dir(repo_root())
        .args(["attack", "--pillar", "sym", "--tui", "--format", "plain"])
        .output()
        .expect("oven attack --pillar sym --tui");
    assert!(
        non_tty.status.success(),
        "non-TTY `--tui` fallback should exit 0; stderr={}\nstdout={}",
        String::from_utf8_lossy(&non_tty.stderr),
        String::from_utf8_lossy(&non_tty.stdout)
    );
    let stdout = String::from_utf8_lossy(&non_tty.stdout);
    assert!(
        stdout.contains("ProofOven Attack"),
        "expected fallback attack card output, got:\n{stdout}"
    );
}
