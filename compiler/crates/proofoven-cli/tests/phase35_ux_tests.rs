use proofoven_cli::render::deduplicate_witnesses;
use proofoven_cryptanalysis::run_l1_falsifier;
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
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
        "oven_phase35_ux_{label}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

const CAESAR_DEDUP_SRC: &str = r#"level L1

fn shift_char(c: Z_26, k: Z_26) -> Z_26:
  (c + k) % 26

fn caesar_enc(pt: Z_26[*], k: Z_26) -> Z_26[*]:
  [ shift_char(c, k) | c in pt ]

fn caesar_rot13(pt: Z_26[*]) -> Z_26[*]:
  [ (c + 13) % 26 | c in pt ]

fn caesar_dec(ct: Z_26[*], k: Z_26) -> Z_26[*]:
  [ ((c - k) + 26) % 26 | c in ct ]
"#;

#[test]
fn caesar_deduplication_and_grouped_repairs() {
    let dir = make_temp_dir("caesar_dedup");
    let file = dir.join("caesar_dedup.oven");
    fs::write(&file, CAESAR_DEDUP_SRC).expect("write caesar fixture");

    // 1. Honest evaluator-backed L1 falsifier skips decrypt helper `caesar_dec` and scalar helper
    //    `shift_char`, emitting 2 verified BRK-19 witnesses (`caesar_enc` and `caesar_rot13`).
    let ast = parse(CAESAR_DEDUP_SRC).expect("parse caesar fixture");
    let lower = lower_and_check(ast);
    let report = run_l1_falsifier(&lower.ir);
    assert_eq!(
        report.witnesses.len(),
        2,
        "expected 2 verified BRK-19 witnesses (caesar_enc, caesar_rot13), got: {:?}",
        report
            .witnesses
            .iter()
            .map(|w| (&w.attack_id, &w.target_name, &w.recovered_secret))
            .collect::<Vec<_>>()
    );
    let dedup = deduplicate_witnesses(&report.witnesses);
    assert_eq!(
        dedup.items.len(),
        2,
        "expected 2 primary defect cards (caesar_enc and caesar_rot13)"
    );
    assert_eq!(
        dedup.grouped_repairs.len(),
        1,
        "identical BRK-19 repair recipes must be grouped once"
    );

    // Also verify inverse-helper folding directly on a synthetic zero-key `caesar_dec` witness.
    let mut with_inv = report.witnesses.clone();
    let mut inv_w = report.witnesses[0].clone();
    inv_w.target_name = "caesar_dec".to_string();
    inv_w.recovered_secret = Some("shift=0".to_string());
    with_inv.push(inv_w);
    let dedup_inv = deduplicate_witnesses(&with_inv);
    assert_eq!(dedup_inv.folded_count, 1, "expected caesar_dec (shift=0) to fold into caesar_enc");
    let enc_item = dedup_inv
        .items
        .iter()
        .find(|it| it.primary.target_name == "caesar_enc")
        .expect("caesar_enc must remain a primary witness");
    assert_eq!(enc_item.also_affected, vec!["caesar_dec".to_string()]);

    // 2. CLI end-to-end verification via `oven attack`
    let out = Command::new(oven_bin())
        .current_dir(repo_root())
        .env_remove("NO_COLOR")
        .args(["attack", file.to_str().unwrap(), "--format", "plain"])
        .output()
        .expect("run oven attack");

    assert_eq!(
        out.status.code(),
        Some(5),
        "expected exit code 5 (BURNT), got {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("BRK-19"), "stdout:\n{stdout}");
    assert!(stdout.contains("VERIFIED (re-executed)"), "stdout:\n{stdout}");
    assert!(stdout.contains("Goal:"), "stdout:\n{stdout}");
    assert!(stdout.contains("Access:"), "stdout:\n{stdout}");
    assert!(stdout.contains("Queries:"), "stdout:\n{stdout}");
    assert!(stdout.contains("Grouped Repair Recipe"), "stdout:\n{stdout}");
    assert!(
        stdout.contains("Epistemic Horizon Receipt"),
        "stdout:\n{stdout}"
    );

    // Identical repair bullet must appear exactly ONCE (grouped, not repeated)
    let repair_bullet = "Replace Caesar shift cipher with an IND-CPA / AEAD scheme";
    assert_eq!(
        stdout.matches(repair_bullet).count(),
        1,
        "expected grouped repair bullet to appear exactly once, got {} times:\n{stdout}",
        stdout.matches(repair_bullet).count()
    );
    assert!(
        !stdout.contains("Defect #3"),
        "caesar_dec should not spawn Defect #3:\n{stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rich_ansi_vs_plain_and_no_color_hygiene() {
    let dir = make_temp_dir("color_hygiene");
    let file = dir.join("caesar_color.oven");
    fs::write(&file, CAESAR_DEDUP_SRC).expect("write caesar fixture");

    // 1. `--format rich --color always` (NO_COLOR unset): rounded borders + ANSI escapes
    let rich_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .env_remove("NO_COLOR")
        .args([
            "attack",
            file.to_str().unwrap(),
            "--format",
            "rich",
            "--color",
            "always",
        ])
        .output()
        .expect("run oven attack rich");
    assert_eq!(rich_out.status.code(), Some(5));
    let rich_stdout = String::from_utf8_lossy(&rich_out.stdout);
    assert!(
        rich_stdout.contains("╭─"),
        "expected rounded border `╭─` in rich mode:\n{rich_stdout}"
    );
    assert!(
        rich_stdout.contains("\x1b["),
        "expected ANSI escapes in rich --color always mode:\n{rich_stdout}"
    );
    assert!(
        rich_stdout.contains("ProofOven Attack"),
        "expected title in rich mode:\n{rich_stdout}"
    );

    // 2. `--format plain`: zero ANSI escapes and `== ProofOven Attack` header
    let plain_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .env_remove("NO_COLOR")
        .args(["attack", file.to_str().unwrap(), "--format", "plain"])
        .output()
        .expect("run oven attack plain");
    assert_eq!(plain_out.status.code(), Some(5));
    let plain_stdout = String::from_utf8_lossy(&plain_out.stdout);
    assert!(
        !plain_stdout.contains("\x1b["),
        "plain format must contain zero ANSI escapes:\n{plain_stdout:?}"
    );
    assert!(
        plain_stdout.contains("== ProofOven Attack"),
        "plain format must use `== ProofOven Attack` header:\n{plain_stdout}"
    );

    // 3. `NO_COLOR=1 --format rich --color always`: zero ANSI escapes!
    let nocolor_out = Command::new(oven_bin())
        .current_dir(repo_root())
        .env("NO_COLOR", "1")
        .args([
            "attack",
            file.to_str().unwrap(),
            "--format",
            "rich",
            "--color",
            "always",
        ])
        .output()
        .expect("run oven attack NO_COLOR=1");
    assert_eq!(nocolor_out.status.code(), Some(5));
    let nocolor_stdout = String::from_utf8_lossy(&nocolor_out.stdout);
    assert!(
        !nocolor_stdout.contains("\x1b["),
        "NO_COLOR=1 must suppress all ANSI escapes even with --color always:\n{nocolor_stdout:?}"
    );
    assert!(
        nocolor_stdout.contains("╭─"),
        "NO_COLOR=1 rich mode should retain Unicode box borders:\n{nocolor_stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn repl_attack_and_help_render_rich_cards_not_raw_summary() {
    let dir = make_temp_dir("repl_cards");
    let file = dir.join("caesar_repl.oven");
    fs::write(&file, CAESAR_DEDUP_SRC).expect("write caesar repl fixture");

    // 1. Rich mode with `--color always`
    let mut child_rich = Command::new(oven_bin())
        .current_dir(repo_root())
        .env_remove("NO_COLOR")
        .args([
            "--format",
            "rich",
            "--color",
            "always",
            "repl",
            file.to_str().unwrap(),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn rich repl");
    {
        let mut stdin = child_rich.stdin.take().unwrap();
        writeln!(stdin, ":help").unwrap();
        writeln!(stdin, ":attack").unwrap();
        writeln!(stdin, ":time 1 + 2").unwrap();
        writeln!(stdin, ":q").unwrap();
    }
    let out_rich = child_rich.wait_with_output().expect("wait rich repl");
    assert!(
        out_rich.status.success(),
        "repl rich failed: stderr={}",
        String::from_utf8_lossy(&out_rich.stderr)
    );
    let stdout_rich = String::from_utf8_lossy(&out_rich.stdout);
    assert!(stdout_rich.contains("╭─"), "expected card border:\n{stdout_rich}");
    assert!(
        stdout_rich.contains("\x1b["),
        "expected ANSI styling in rich repl:\n{stdout_rich}"
    );
    assert!(
        stdout_rich.contains("ProofOven REPL Help"),
        "expected styled help card:\n{stdout_rich}"
    );
    assert!(
        stdout_rich.contains(":attack"),
        "expected :attack documented in :help:\n{stdout_rich}"
    );
    assert!(
        stdout_rich.contains("ProofOven REPL Audit"),
        "expected structured REPL audit card:\n{stdout_rich}"
    );
    assert!(
        stdout_rich.contains("Grouped Repair Recipe"),
        "expected grouped repair recipe in REPL audit:\n{stdout_rich}"
    );
    assert!(
        stdout_rich.contains("Epistemic Horizon Receipt"),
        "expected horizon footer in REPL audit:\n{stdout_rich}"
    );
    assert!(
        !stdout_rich.contains("Verified Attack Witnesses:"),
        "REPL must not dump raw attack_summary():\n{stdout_rich}"
    );
    assert!(
        !stdout_rich.contains("reexecuted_verified="),
        "REPL must not dump raw attack_summary():\n{stdout_rich}"
    );

    // 2. Plain mode: structured plain cards, zero ANSI escapes
    let mut child_plain = Command::new(oven_bin())
        .current_dir(repo_root())
        .env_remove("NO_COLOR")
        .args(["--format", "plain", "repl", file.to_str().unwrap()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn plain repl");
    {
        let mut stdin = child_plain.stdin.take().unwrap();
        writeln!(stdin, ":help").unwrap();
        writeln!(stdin, ":attack").unwrap();
        writeln!(stdin, ":q").unwrap();
    }
    let out_plain = child_plain.wait_with_output().expect("wait plain repl");
    assert!(
        out_plain.status.success(),
        "repl plain failed: stderr={}",
        String::from_utf8_lossy(&out_plain.stderr)
    );
    let stdout_plain = String::from_utf8_lossy(&out_plain.stdout);
    assert!(
        !stdout_plain.contains("\x1b["),
        "plain repl must have zero ANSI escapes:\n{stdout_plain:?}"
    );
    assert!(
        stdout_plain.contains("== ProofOven REPL Help"),
        "expected plain help card header:\n{stdout_plain}"
    );
    assert!(
        stdout_plain.contains("== ProofOven REPL Audit"),
        "expected plain audit card header:\n{stdout_plain}"
    );
    assert!(
        stdout_plain.contains("Grouped Repair Recipe"),
        "expected grouped repair in plain repl:\n{stdout_plain}"
    );
    assert!(
        stdout_plain.contains("Epistemic Horizon Receipt"),
        "expected horizon receipt in plain repl:\n{stdout_plain}"
    );
    assert!(
        !stdout_plain.contains("Verified Attack Witnesses:"),
        "plain repl must not emit raw attack_summary():\n{stdout_plain}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn all_core_cli_commands_honor_no_color_and_consistent_cards() {
    let cases: &[(&[&str], &str)] = &[
        (
            &["compile", "tests/phase01/algorithms/aes128.oven"],
            "ProofOven Compile",
        ),
        (
            &["roast", "tests/phase01/algorithms/math_crt_ec.oven"],
            "ProofOven Roast",
        ),
        (
            &["bigo", "tests/phase01/algorithms/psi_ca.oven"],
            "ProofOven Big-O",
        ),
        (&["doctor"], "ProofOven Doctor"),
        (&["workers", "status"], "ProofOven Workers Status"),
    ];

    for (base_args, expected_title) in cases {
        // 1. NO_COLOR=1 + --format rich --color always -> zero ANSI escapes, rounded card header
        let mut nocolor_args = vec!["--format", "rich", "--color", "always"];
        nocolor_args.extend_from_slice(base_args);
        let nocolor = Command::new(oven_bin())
            .current_dir(repo_root())
            .env("NO_COLOR", "1")
            .args(&nocolor_args)
            .output()
            .unwrap_or_else(|e| panic!("failed to run `{base_args:?}` under NO_COLOR=1: {e}"));
        let nc_stdout = String::from_utf8_lossy(&nocolor.stdout);
        let nc_stderr = String::from_utf8_lossy(&nocolor.stderr);
        assert!(
            nocolor.status.success(),
            "`{base_args:?}` failed under NO_COLOR=1\nstdout:\n{nc_stdout}\nstderr:\n{nc_stderr}"
        );
        assert!(
            !nc_stdout.contains("\x1b["),
            "`{base_args:?}` leaked ANSI escape in stdout under NO_COLOR=1:\n{nc_stdout:?}"
        );
        assert!(
            !nc_stderr.contains("\x1b["),
            "`{base_args:?}` leaked ANSI escape in stderr under NO_COLOR=1:\n{nc_stderr:?}"
        );
        assert!(
            nc_stdout.contains("╭─") && nc_stdout.contains(expected_title),
            "`{base_args:?}` missing consistent card header `{expected_title}`:\n{nc_stdout}"
        );

        // 2. --format rich --color always (NO_COLOR unset) -> ANSI escapes + rounded card header
        let rich = Command::new(oven_bin())
            .current_dir(repo_root())
            .env_remove("NO_COLOR")
            .args(&nocolor_args)
            .output()
            .unwrap_or_else(|e| panic!("failed to run `{base_args:?}` in rich mode: {e}"));
        let r_stdout = String::from_utf8_lossy(&rich.stdout);
        let r_stderr = String::from_utf8_lossy(&rich.stderr);
        assert!(
            rich.status.success(),
            "`{base_args:?}` failed in rich mode\nstdout:\n{r_stdout}\nstderr:\n{r_stderr}"
        );
        assert!(
            r_stdout.contains("\x1b["),
            "`{base_args:?}` missing ANSI styling in --format rich --color always:\n{r_stdout}"
        );
        assert!(
            r_stdout.contains("╭─") && r_stdout.contains(expected_title),
            "`{base_args:?}` missing rounded card header `{expected_title}` in rich mode:\n{r_stdout}"
        );
    }
}
