/// Validate that CLI flags apply to the requested `--to` target (Spec 14 TOOL-08).
#[allow(clippy::too_many_arguments)]
pub fn validate_cook_options(
    to: &str,
    has_entry: bool,
    verify_lean: bool,
    certify: bool,
    verify_aeneas: bool,
    has_style: bool,
    bib: bool,
    check: bool,
    strict_camera_ready: bool,
) -> Result<(), String> {
    let target = match to.to_ascii_lowercase().as_str() {
        "latex" | "tex" => "latex",
        "lean" => "lean",
        "ir" => "ir",
        "rust" | "rs" => "rust",
        "bin" => "bin",
        other => {
            return Err(format!(
                "invalid --to target `{other}` (expected latex|lean|ir|rust|bin)"
            ));
        }
    };

    let mut bad: Vec<&str> = Vec::new();
    let mut add = |flag: bool, name: &'static str| {
        if flag {
            bad.push(name);
        }
    };
    match target {
        "latex" => {
            add(has_entry, "--entry");
            add(verify_lean, "--verify");
            add(certify, "--certify");
            add(verify_aeneas, "--verify-aeneas");
        }
        "lean" => {
            add(has_entry, "--entry");
            add(certify, "--certify");
            add(verify_aeneas, "--verify-aeneas");
            add(has_style, "--style");
            add(bib, "--bib");
            add(check, "--check");
            add(strict_camera_ready, "--strict-camera-ready");
        }
        "ir" => {
            add(has_entry, "--entry");
            add(verify_lean, "--verify");
            add(certify, "--certify");
            add(verify_aeneas, "--verify-aeneas");
            add(has_style, "--style");
            add(bib, "--bib");
            add(check, "--check");
            add(strict_camera_ready, "--strict-camera-ready");
        }
        "rust" => {
            add(has_entry, "--entry");
            add(has_style, "--style");
            add(bib, "--bib");
            add(check, "--check");
            add(strict_camera_ready, "--strict-camera-ready");
            if verify_lean && !certify {
                bad.push("--verify (requires --certify with --to rust)");
            }
        }
        "bin" => {
            add(verify_lean, "--verify");
            add(certify, "--certify");
            add(verify_aeneas, "--verify-aeneas");
            add(has_style, "--style");
            add(bib, "--bib");
            add(check, "--check");
            add(strict_camera_ready, "--strict-camera-ready");
        }
        _ => {}
    }
    if bad.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "flags not applicable to `--to {target}`: {}",
            bad.join(", ")
        ))
    }
}

pub(super) fn cook_verdict_rank(v: proofoven_ir::OvenVerdict) -> u8 {
    use proofoven_ir::OvenVerdict;
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::NoClaims => 2,
        OvenVerdict::ParBaked => 3,
        OvenVerdict::BurntWeak => 4,
        OvenVerdict::Underbaked => 5,
        OvenVerdict::Burnt => 6,
        OvenVerdict::Raw => 7,
    }
}

