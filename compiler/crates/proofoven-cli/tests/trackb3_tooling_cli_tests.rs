use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn temp_dir(label: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "proofoven_trackb3_{label}_{}_{}",
        std::process::id(),
        n
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

#[test]
fn tool15_estimate_file_plots_estimated_family_not_mlwe_fallback() {
    let dir = temp_dir("estimate_ddh_plot");
    let src = dir.join("ddh_estimate.oven");
    let svg = dir.join("ddh.svg");
    let tex = dir.join("ddh.tex");
    fs::write(
        &src,
        r#"level L2
module DDHTest(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  theorem ddh_estimate
    assuming DDH(G)
    claim: Real ~=_c Ideal
    bound: Adv(DDH(G))
  proof:
    Real ~> Ideal by reduce DDH(G) using RedT | loss: Adv(DDH(G))
"#,
    )
    .expect("write DDH fixture");

    let out = run_oven(&[
        "estimate",
        src.to_str().unwrap(),
        "--plot",
        "--export-svg",
        svg.to_str().unwrap(),
        "--export-pgfplots",
        tex.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert!(
        out.status.success(),
        "estimate failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let val: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid estimate JSON");
    let plot = val["plot"].as_str().expect("braille plot");
    assert!(
        plot.contains("DDH") && !plot.contains("MLWE"),
        "expected DDH plot, got:\n{plot}"
    );
    let svg_text = fs::read_to_string(&svg).expect("read SVG");
    assert!(
        svg_text.contains("DDH"),
        "expected SVG plot to identify DDH family, got:\n{svg_text}"
    );
    assert!(
        !svg_text.contains("MLWE"),
        "DDH estimate must not fall back to MLWE:\n{svg_text}"
    );
    let tex_text = fs::read_to_string(&tex).expect("read PGFPlots");
    assert!(tex_text.contains("DDH"), "expected PGFPlots DDH title: {tex_text}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn tool17_bench_bigo_errors_for_unmeasurable_target() {
    let dir = temp_dir("bench_bigo_bad");
    let src = dir.join("bad_bigo.oven");
    fs::write(
        &src,
        r#"level L1
bench "fabricated":
  bigo(does_not_exist, vary = (n: 1..16))
"#,
    )
    .expect("write bigo fixture");
    let out = run_oven(&["bench", src.to_str().unwrap(), "--format", "json"]);
    assert!(
        !out.status.success(),
        "bench with unmeasurable bigo target must fail:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        combined.contains("does_not_exist")
            && (combined.contains("failed to measure") || combined.contains("E_NAME_UNDEFINED")),
        "expected measurement or undefined-name error, got:\n{combined}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn tool05_sweep_cli_requires_bool_true_and_target() {
    let dir = temp_dir("sweep_bool");
    let src = dir.join("sweep.oven");
    fs::write(
        &src,
        r#"level L1
fn inc(x: Int) -> Int:
  return x + 1
test "t":
  assert(inc(1) == 2)
"#,
    )
    .expect("write sweep fixture");

    let false_out = run_oven(&[
        "sweep",
        src.to_str().unwrap(),
        "--expr",
        "1 == 2",
        "--runs",
        "5",
        "--format",
        "json",
    ]);
    assert!(!false_out.status.success(), "false predicate sweep must fail");
    let val: serde_json::Value =
        serde_json::from_slice(&false_out.stdout).expect("valid sweep JSON");
    assert_eq!(val["report"]["passed"], 0);
    assert_eq!(val["report"]["failed"], 5);

    let non_bool = run_oven(&[
        "sweep",
        src.to_str().unwrap(),
        "--expr",
        "1 + 1",
        "--runs",
        "3",
    ]);
    assert!(!non_bool.status.success(), "non-Bool --expr must error");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&non_bool.stdout),
        String::from_utf8_lossy(&non_bool.stderr)
    );
    assert!(combined.contains("must evaluate to Bool"), "got:\n{combined}");

    let no_target = run_oven(&["sweep", src.to_str().unwrap(), "--runs", "3"]);
    assert!(!no_target.status.success(), "targetless sweep must error");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&no_target.stdout),
        String::from_utf8_lossy(&no_target.stderr)
    );
    assert!(combined.contains("requires a target"), "got:\n{combined}");

    let _ = fs::remove_dir_all(&dir);
}
