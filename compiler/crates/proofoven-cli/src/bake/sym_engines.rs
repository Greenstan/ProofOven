use crate::render::RenderConfig;
use proofoven_cryptanalysis::AnalysisReport;
use proofoven_cryptanalysis::symmetric_trails::{
    AES_SBOX,
    BoomerangBctReport,
    BoomerangCipher,
    DivisionCipher,
    DivisionPropertyReport,
    ImpossibleDiffCipher,
    ImpossibleDifferentialReport,
    PRESENT_SBOX,
    RotationalXorReport,
    RxArxCipher,
    SBoxReport,
    analyze_boomerang_bct,
    find_impossible_differential,
    search_division_property,
    search_rotational_xor_arx,
};
use proofoven_cryptanalysis::witness::{INCONCLUSIVE_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};

pub(super) fn filter_sym_l1_report(mut report: AnalysisReport, file_path: &str) -> AnalysisReport {
    report.witnesses.retain(|w| w.attack_id.starts_with("BRK-"));
    let mut diags: Vec<DiagnosticEnvelope> = report
        .witnesses
        .iter()
        .map(|w| w.diagnostic.clone())
        .collect();
    for d in report.diagnostics {
        if d.code == "W_ATTACK_INCONCLUSIVE"
            && !diags
                .iter()
                .any(|existing| existing.code == d.code && existing.message == d.message)
        {
            diags.push(d);
        }
    }
    let has_inconclusive = diags.iter().any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    report.diagnostics = diags;
    if report.witnesses.is_empty() {
        if has_inconclusive {
            report.verdict = OvenVerdict::Underbaked;
            report.horizon.verdict_label = INCONCLUSIVE_VERDICT_LABEL.to_string();
        } else {
            report.verdict = OvenVerdict::Baked;
            report.horizon.verdict_label = NO_ATTACK_VERDICT_LABEL.to_string();
            report.horizon.horizon_bounds = format!("no concrete sym targets found in {file_path}");
        }
    } else {
        let has_burnt = report
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt);
        report.verdict = if has_burnt {
            OvenVerdict::Burnt
        } else {
            OvenVerdict::BurntWeak
        };
    }
    report
}

pub(super) fn run_user_sym_engines(
    mode: &str,
    user_sboxes: &[(String, Vec<u8>)],
) -> Result<Option<SymEnginesReport>, String> {
    if user_sboxes.is_empty() {
        return Ok(None);
    }
    let mut impossible_diffs = Vec::new();
    let mut boomerangs = Vec::new();
    let rotational_xors = Vec::new();
    let mut division_properties = Vec::new();

    let run_impossible = matches!(mode, "impossible" | "impossible-diff" | "all");
    let run_boomerang = matches!(mode, "boomerang" | "bct" | "all");
    let run_division = matches!(mode, "division" | "integral" | "all");

    for (name, table) in user_sboxes {
        if table.as_slice() == AES_SBOX.as_slice() {
            if run_impossible {
                impossible_diffs.push(find_impossible_differential(ImpossibleDiffCipher::Aes {
                    rounds: 4,
                })?);
            }
            if run_boomerang {
                boomerangs.push(analyze_boomerang_bct(BoomerangCipher::Aes {
                    upper_rounds: 2,
                    lower_rounds: 2,
                })?);
            }
            if run_division {
                division_properties.push(search_division_property(DivisionCipher::Aes {
                    rounds: 3,
                    active_bytes: 1,
                })?);
            }
        } else if table.len() == 16 && run_boomerang {
            boomerangs.push(analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
                name: name.clone(),
                sbox: table.clone(),
                upper_rounds: 1,
                lower_rounds: 1,
            })?);
        }
    }

    if impossible_diffs.is_empty()
        && boomerangs.is_empty()
        && rotational_xors.is_empty()
        && division_properties.is_empty()
    {
        return Ok(None);
    }

    Ok(Some(SymEnginesReport {
        mode: mode.to_string(),
        impossible_diffs,
        boomerangs,
        rotational_xors,
        division_properties,
    }))
}

pub(super) fn format_user_sbox_lines(sboxes: &[SBoxReport], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "User-Declared S-Box Analysis ({})",
        sboxes.len()
    ))];
    for sbox in sboxes {
        lines.push(format!(
            "  S-Box      : {} ({}-bit, {} entries, bijective={})",
            cfg.cyan(&sbox.name),
            sbox.bits,
            sbox.size,
            sbox.is_bijective
        ));
        lines.push(format!(
            "  Metrics    : max_DDT={}  ·  max_LAT={}  ·  max_BCT={}  ·  alg_degree={}",
            sbox.max_ddt, sbox.max_lat, sbox.max_bct, sbox.algebraic_degree_est
        ));
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
pub(super) struct SymEnginesReport {
    pub(super) mode: String,
    pub(super) impossible_diffs: Vec<ImpossibleDifferentialReport>,
    pub(super) boomerangs: Vec<BoomerangBctReport>,
    pub(super) rotational_xors: Vec<RotationalXorReport>,
    pub(super) division_properties: Vec<DivisionPropertyReport>,
}

pub(super) fn run_sym_engines(mode: &str) -> Result<SymEnginesReport, String> {
    let mut impossible_diffs = Vec::new();
    let mut boomerangs = Vec::new();
    let mut rotational_xors = Vec::new();
    let mut division_properties = Vec::new();

    let run_impossible = matches!(mode, "impossible" | "impossible-diff" | "all");
    let run_boomerang = matches!(mode, "boomerang" | "bct" | "all");
    let run_rot_xor = matches!(mode, "rot-xor" | "rx" | "all");
    let run_division = matches!(mode, "division" | "integral" | "all");

    if run_impossible {
        impossible_diffs.push(find_impossible_differential(ImpossibleDiffCipher::Aes {
            rounds: 4,
        })?);
        impossible_diffs.push(find_impossible_differential(ImpossibleDiffCipher::Feistel {
            rounds: 5,
            sbox: None,
        })?);
    }
    if run_boomerang {
        boomerangs.push(analyze_boomerang_bct(BoomerangCipher::Aes {
            upper_rounds: 2,
            lower_rounds: 2,
        })?);
        boomerangs.push(analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
            name: "PRESENT-16".to_string(),
            sbox: PRESENT_SBOX.to_vec(),
            upper_rounds: 1,
            lower_rounds: 1,
        })?);
    }
    if run_rot_xor {
        rotational_xors.push(search_rotational_xor_arx(RxArxCipher::Speck32 {
            rounds: 3,
            rot: 1,
        })?);
        rotational_xors.push(search_rotational_xor_arx(RxArxCipher::ChaChaQuarterRound {
            rounds: 1,
            rot: 1,
        })?);
    }
    if run_division {
        division_properties.push(search_division_property(DivisionCipher::Aes {
            rounds: 3,
            active_bytes: 1,
        })?);
        division_properties.push(search_division_property(DivisionCipher::Present {
            rounds: 2,
            active_nibbles: 1,
        })?);
    }

    Ok(SymEnginesReport {
        mode: mode.to_string(),
        impossible_diffs,
        boomerangs,
        rotational_xors,
        division_properties,
    })
}

pub(super) fn format_sym_engines_lines(rep: &SymEnginesReport, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Pillar 6.4c Symmetric Cryptanalysis Engines (mode: {})",
        rep.mode
    ))];
    for imp in &rep.impossible_diffs {
        lines.push(format!(
            "  [Impossible-Diff] {} ({}r) -> found={} lrat_verified={} ({} steps) concrete={}/{}",
            cfg.cyan(&imp.cipher),
            imp.rounds,
            imp.impossible_found,
            imp.lrat_verified,
            imp.lrat_proof_steps,
            imp.concrete_hits,
            imp.concrete_trials
        ));
        lines.push(format!("    {}", imp.summary));
    }
    for boom in &rep.boomerangs {
        lines.push(format!(
            "  [Boomerang/BCT]   {} ({}+{}r) -> max_BCT={} weight={:.2} prob={:.3e} quartets={}/{} verified={}",
            cfg.cyan(&boom.cipher),
            boom.upper_rounds,
            boom.lower_rounds,
            boom.max_bct,
            boom.total_boomerang_weight,
            boom.predicted_boomerang_prob,
            boom.quartet_hits,
            boom.quartet_trials,
            boom.verified
        ));
        lines.push(format!("    {}", boom.summary));
    }
    for rx in &rep.rotational_xors {
        lines.push(format!(
            "  [Rotational-XOR]  {} ({}r, rot={}) -> pred={:.5} empirical={}/{} ({:.5}) verified={}",
            cfg.cyan(&rx.cipher),
            rx.rounds,
            rx.rotation,
            rx.predicted_rx_prob,
            rx.empirical_hits,
            rx.empirical_trials,
            rx.empirical_prob,
            rx.verified
        ));
        lines.push(format!("    {}", rx.summary));
    }
    for div in &rep.division_properties {
        lines.push(format!(
            "  [Division-Prop]   {} ({}r) -> integral_found={} balanced_count={} lrat_verified={} xor_sum_zero={} verified={}",
            cfg.cyan(&div.cipher),
            div.rounds,
            div.integral_distinguisher_found,
            div.balanced_outputs.len(),
            div.lrat_verified,
            div.concrete_xor_sum_zero,
            div.verified
        ));
        lines.push(format!("    {}", div.summary));
    }
    lines
}
