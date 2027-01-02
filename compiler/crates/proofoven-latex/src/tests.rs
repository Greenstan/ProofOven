#![cfg(test)]

use super::*;

use proofoven_ir::{BigOEstimate, ProtoItem, TheoremItem, TypedIr};
use proofoven_syntax::ast::{
    BinOp, CallArg, Expr, Level, Param, Pattern, ProtoStmt, SourceFile, Span, Spanned, Stmt,
    TopDecl,
};

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::new(node, Span::default())
}

fn ident(name: &str) -> Spanned<Expr> {
    sp(Expr::Ident(name.to_string()))
}

fn build_sample_psi_ca_ir(level: Level, digest: &str) -> TypedIr {
    let proto = TopDecl::Protocol {
        attrs: Vec::new(),
        name: "PSI_CA".to_string(),
        params: vec![
            Param {
                name: "delta".to_string(),
                ty: None,
                default: None,
                is_secparam: false,
                is_const: false,
                attrs: Vec::new(),
            },
            Param {
                name: "lambda".to_string(),
                ty: None,
                default: None,
                is_secparam: true,
                is_const: false,
                attrs: Vec::new(),
            },
        ],
        realizes: Some(ident("F_PSI_CA")),
        parties: vec!["L".to_string(), "S".to_string()],
        requires: vec![ident("Schnorr"), ident("ElGamal")],
        assuming: vec![ident("DDH"), ident("ML_KEM")],
        threat: Some("Malicious(L), SemiHonest(S)".to_string()),
        oracles: Vec::new(),
        channels: Vec::new(),
        cohorts: Vec::new(),
        body: vec![
            sp(ProtoStmt::ManualRound {
                round_num: 1,
                body: vec![
                    sp(ProtoStmt::PartyBlock {
                        party: "L".to_string(),
                        body: vec![
                            sp(Stmt::Sample {
                                pattern: Pattern::Ident("r".to_string()),
                                ty: None,
                                dist: ident("Z_p_star"),
                            }),
                            sp(Stmt::Assign {
                                pattern: Pattern::Ident("mask".to_string()),
                                ty: None,
                                value: sp(Expr::Binary {
                                    op: BinOp::Xor,
                                    lhs: Box::new(ident("x")),
                                    rhs: Box::new(ident("r")),
                                }),
                            }),
                        ],
                    }),
                    sp(ProtoStmt::SendArrow {
                        from: "L".to_string(),
                        to: "S".to_string(),
                        msg: sp(Expr::Tuple(vec![ident("mask"), ident("pi")])),
                    }),
                ],
            }),
            sp(ProtoStmt::LoopRound {
                var: "t".to_string(),
                range: sp(Expr::Range {
                    start: Box::new(sp(Expr::Int(1))),
                    end: Box::new(ident("delta")),
                    inclusive: true,
                }),
                body: vec![
                    sp(ProtoStmt::PartyBlock {
                        party: "S".to_string(),
                        body: vec![
                            sp(Stmt::Assign {
                                pattern: Pattern::Ident("common".to_string()),
                                ty: None,
                                value: sp(Expr::Binary {
                                    op: BinOp::Inter,
                                    lhs: Box::new(ident("X")),
                                    rhs: Box::new(ident("Y")),
                                }),
                            }),
                            sp(Stmt::Verify {
                                cond: sp(Expr::Binary {
                                    op: BinOp::Le,
                                    lhs: Box::new(sp(Expr::Card(Box::new(ident("common"))))),
                                    rhs: Box::new(ident("delta")),
                                }),
                                abort_msg: Some("bound exceeded".to_string()),
                            }),
                        ],
                    }),
                    sp(ProtoStmt::SendArrow {
                        from: "S".to_string(),
                        to: "L".to_string(),
                        msg: sp(Expr::Call {
                            callee: Box::new(ident("AES_Enc")),
                            using: Vec::new(),
                            args: vec![CallArg {
                                name: None,
                                value: ident("common"),
                            }],
                        }),
                    }),
                ],
            }),
        ],
    };

    TypedIr {
        blake3_digest: digest.to_string(),
        proof_pure_digest: format!("pure-{digest}"),
        level,
        bitword_items: Vec::new(),
        alglatq_items: Vec::new(),
        proto_items: vec![ProtoItem {
            name: "PSI_CA".to_string(),
            realizes: Some("F_PSI_CA".to_string()),
            declared_parties: vec!["L".to_string(), "S".to_string()],
            parties: vec!["L".to_string(), "S".to_string()],
            rounds_expr: "delta + 1".to_string(),
            stateful: true,
            requires: vec!["Shamir".to_string(), "Katz-Lindell".to_string()],
            assuming: vec!["DDH".to_string(), "Boneh-Shoup".to_string()],
            threat: Some("Malicious(L)".to_string()),
            has_verify: true,
            has_replay_guard: true,
            span: Span::default(),
        }],
        zktx_items: Vec::new(),
        theorem_items: vec![TheoremItem {
            name: "psi_ca_malicious_sim".to_string(),
            claim: Some("Sim_Secure".to_string()),
            bound: Some("delta * Adv_DDH + 2^(-lambda)".to_string()),
            assuming: vec!["DDH".to_string()],
            requires: vec!["Schnorr".to_string()],
            threat: Some("Malicious(L)".to_string()),
            hop_count: 3,
            admit_count: 0,
            span: Span::default(),
        }],
        effects: Vec::new(),
        bigo_estimates: vec![BigOEstimate {
            target: "PSI_CA".to_string(),
            time: "O(delta * n)".to_string(),
            rounds: "O(delta)".to_string(),
            queries: "O(delta * n)".to_string(),
            space: "O(n * lambda)".to_string(),
            declared_cost: Some("O(delta * n)".to_string()),
            matches_declared: true,
        }],
        schemes: Vec::new(),
        stripped_non_semantic_count: 0,
        ast: SourceFile {
            items: vec![sp(proto)],
            source: "// PSI-CA FIPS-197 FIPS-203".to_string(),
        },
    }
}

#[test]
fn provenance_header_and_drift_check_pass_and_fail() {
    let ir = build_sample_psi_ca_ir(Level::L2, "abcdef0123456789");
    let bundle = export_latex(&ir, LatexStyle::Cryptocode, true).expect("export L2 succeeds");

    assert!(
        bundle
            .provenance_header
            .contains("% proofoven-ir-blake3: abcdef0123456789")
    );
    assert!(bundle.tex.starts_with(&bundle.provenance_header));
    assert!(check_drift(&bundle.tex, &ir).is_ok());

    // Mutated IR digest must trigger drift failure.
    let drifted_ir = build_sample_psi_ca_ir(Level::L2, "deadbeef99999999");
    let err = check_drift(&bundle.tex, &drifted_ir).unwrap_err();
    assert!(err.contains("drift detected"));

    // Missing header must also fail.
    let missing_err = check_drift("\\procedure{Foo}{x \\gets 1}", &ir).unwrap_err();
    assert!(missing_err.contains("missing"));
}

#[test]
fn ascii_and_ast_operators_translate_to_textbook_latex() {
    // String-level ASCII translation.
    let converted = cryptocode::ascii_to_latex_text(
        "k <-$ G; c = m xor k; A -> B; S1 inter S2 union S3; x <= delta; y >= lambda",
    );
    assert!(converted.contains(r"\sample"), "got: {converted}");
    assert!(converted.contains(r"\oplus"), "got: {converted}");
    assert!(converted.contains(r"\rightarrow"), "got: {converted}");
    assert!(converted.contains(r"\cap"), "got: {converted}");
    assert!(converted.contains(r"\cup"), "got: {converted}");
    assert!(converted.contains(r"\le"), "got: {converted}");
    assert!(converted.contains(r"\ge"), "got: {converted}");
    assert!(converted.contains(r"\delta"), "got: {converted}");
    assert!(converted.contains(r"\lambda"), "got: {converted}");

    // AST-level cryptocode translation.
    let ir = build_sample_psi_ca_ir(Level::L2, "hash1234");
    let bundle = export_latex(&ir, LatexStyle::Cryptocode, false).unwrap();
    assert!(bundle.tex.contains(r"\sample"), "tex: {}", bundle.tex);
    assert!(bundle.tex.contains(r"\oplus"), "tex: {}", bundle.tex);
    assert!(bundle.tex.contains(r"\cap"), "tex: {}", bundle.tex);
    assert!(bundle.tex.contains(r"\le"), "tex: {}", bundle.tex);
    assert!(bundle.tex.contains(r"\delta"), "tex: {}", bundle.tex);
    assert!(bundle.tex.contains(r"\lambda"), "tex: {}", bundle.tex);
    assert!(bundle.tex.contains(r"\sendmessageright*"));
    assert!(bundle.tex.contains(r"\sendmessageleft*"));
    assert!(bundle.tex.contains(r"\pcfor"));
    assert!(bundle.tex.contains(r"\pcendfor"));
    assert!(bundle.tex.contains("Round 1"));
}

#[test]
fn strict_camera_ready_rejects_l0_draft_and_non_strict_tags_podraft() {
    let l0_ir = build_sample_psi_ca_ir(Level::L0, "l0digest");

    // Strict mode rejects L0 drafts.
    let err = export_latex(&l0_ir, LatexStyle::Cryptocode, true).unwrap_err();
    assert!(err.contains("L0"));
    assert!(err.contains(r"\PODraft"));

    // Non-strict mode emits `\PODraft` tag.
    let bundle = export_latex(&l0_ir, LatexStyle::Cryptocode, false).unwrap();
    assert!(bundle.tex.contains(r"\PODraft"));
    assert!(bundle.tikz.contains(r"\PODraft"));
    assert!(bundle.bigo_table.contains(r"\PODraft"));
}

#[test]
fn tikz_sequence_diagram_renders_multi_round_arrows() {
    let ir = build_sample_psi_ca_ir(Level::L2, "tikzhash");
    let bundle = export_latex(&ir, LatexStyle::Tikz, true).unwrap();

    assert!(bundle.tikz.contains(r"\begin{tikzpicture}"));
    assert!(bundle.tikz.contains(r"\end{tikzpicture}"));
    assert!(bundle.tikz.contains("Round 1"));
    assert!(bundle.tikz.contains(r"Loop $t \in 1, \dots, \delta$"));
    assert!(bundle.tikz.contains(r"\draw[msgarrow]"));
    assert!(bundle.tikz.contains(r"\draw[loopbox]"));
    assert!(bundle.tikz.contains("(P0)"));
    assert!(bundle.tikz.contains("(P1)"));
    assert_eq!(bundle.tex, bundle.tikz);
}

#[test]
fn bigo_table_and_bibtex_generation_cover_all_references() {
    let ir = build_sample_psi_ca_ir(Level::L2, "tablehash");
    let bundle = export_latex(&ir, LatexStyle::Algorithm2e, true).unwrap();

    // Algorithm2e output check.
    assert!(bundle.tex.contains(r"\begin{algorithm}[t]"));
    assert!(bundle.tex.contains(r"\rightarrow"));

    // Big-O booktabs table check.
    assert!(bundle.bigo_table.contains(r"\toprule"));
    assert!(bundle.bigo_table.contains(r"\midrule"));
    assert!(bundle.bigo_table.contains(r"\bottomrule"));
    assert!(bundle.bigo_table.contains(r"O(\delta * n)"));
    assert!(bundle.bigo_table.contains(r"O(n * \lambda)"));
    assert!(bundle.bigo_table.contains(r"\checkmark"));

    // BibTeX coverage for all canonical cryptographic references.
    for key in [
        "boneh1998ddh",
        "nist2001fips197",
        "nist2024fips203",
        "psi_ca_protocol",
        "schnorr1991efficient",
        "shamir1979share",
        "elgamal1985public",
        "katz2020introduction",
        "boneh2023graduate",
    ] {
        assert!(
            bundle.bibtex.contains(key),
            "expected BibTeX entry `{key}` in:\n{}",
            bundle.bibtex
        );
    }
}

#[test]
fn strict_camera_ready_rejects_unresolved_admits_and_renders_three_party_tikz() {
    let mut ir = build_sample_psi_ca_ir(Level::L2, "admitcheck");
    ir.theorem_items[0].admit_count = 2;
    let err = export_latex(&ir, LatexStyle::Cryptocode, true).unwrap_err();
    assert!(err.contains("2 unresolved admit"));

    // Verify 3-party TikZ sequence diagram generation (L -> S -> R).
    let three_party = TopDecl::Protocol {
        attrs: Vec::new(),
        name: "TriPartyRelay".to_string(),
        params: Vec::new(),
        parties: vec!["L".to_string(), "S".to_string(), "R".to_string()],
        realizes: None,
        requires: Vec::new(),
        assuming: Vec::new(),
        threat: None,
        oracles: Vec::new(),
        channels: Vec::new(),
        cohorts: Vec::new(),
        body: vec![
            sp(ProtoStmt::SendArrow {
                from: "L".to_string(),
                to: "S".to_string(),
                msg: ident("m_1"),
            }),
            sp(ProtoStmt::SendArrow {
                from: "S".to_string(),
                to: "R".to_string(),
                msg: ident("m_2"),
            }),
        ],
    };
    let ir3 = TypedIr {
        blake3_digest: "triparty123".to_string(),
        proof_pure_digest: "triparty123".to_string(),
        level: Level::L3,
        bitword_items: Vec::new(),
        alglatq_items: Vec::new(),
        proto_items: Vec::new(),
        zktx_items: Vec::new(),
        theorem_items: Vec::new(),
        effects: Vec::new(),
        bigo_estimates: Vec::new(),
        schemes: Vec::new(),
        stripped_non_semantic_count: 0,
        ast: SourceFile {
            items: vec![sp(three_party)],
            source: String::new(),
        },
    };
    let bundle = export_latex(&ir3, LatexStyle::Cryptocode, true).unwrap();
    assert!(bundle.tikz.contains("(P0)"));
    assert!(bundle.tikz.contains("(P1)"));
    assert!(bundle.tikz.contains("(P2)"));
    assert!(bundle.tex.contains(r"\rightarrow"));
}

#[test]
fn plot_svg_and_pgfplots_multi_series_and_escaping() {
    let spec = PlotSpec {
        title: "ML-KEM <Core-SVP> & 100% Target_Bits".to_string(),
        x_label: "Dimension n & param_k".to_string(),
        y_label: "Security (bits) #1 $cost".to_string(),
        series: vec![
            PlotSeries {
                label: "Classical <BDGL16> & 50%".to_string(),
                points: vec![(512.0, 118.4), (768.0, 183.7), (1024.0, 256.2)],
                color_hex: Some("#2563eb".to_string()),
            },
            PlotSeries {
                label: "Quantum_Laarhoven".to_string(),
                points: vec![(512.0, 107.2), (768.0, 166.1), (1024.0, 232.0)],
                color_hex: Some("#dc2626".to_string()),
            },
        ],
    };

    let svg = render_plot_svg(&spec);
    assert!(svg.starts_with("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 720 420\""));
    assert!(svg.ends_with("</svg>\n"));
    assert!(svg.contains("<polyline"));
    assert!(svg.contains("<circle"));
    assert!(svg.contains("ML-KEM &lt;Core-SVP&gt; &amp; 100% Target_Bits"));
    assert!(svg.contains("Classical &lt;BDGL16&gt; &amp; 50%"));
    assert!(svg.contains("#2563EB"));
    assert!(svg.contains("#DC2626"));
    assert!(!svg.contains("NaN"));
    assert!(!svg.contains("inf"));

    let tex = render_plot_pgfplots(&spec);
    assert!(tex.contains(r"\begin{tikzpicture}"));
    assert!(tex.contains(r"\begin{axis}["));
    assert!(tex.contains("grid=major"));
    assert!(tex.contains("legend pos=north west"));
    assert!(tex.contains(r"ML-KEM <Core-SVP> \& 100\% Target\_Bits"));
    assert!(tex.contains(r"Dimension n \& param\_k"));
    assert!(tex.contains(r"Security (bits) \#1 \$cost"));
    assert!(tex.contains(r"\addplot+[mark=*, color=poSeries0, thick] coordinates { (512, 118.4) (768, 183.7) (1024, 256.2) };"));
    assert!(tex.contains(r"\addlegendentry{Classical <BDGL16> \& 50\%}"));
    assert!(tex.contains(r"\addlegendentry{Quantum\_Laarhoven}"));
    assert!(tex.contains(r"\end{axis}"));
    assert!(tex.contains(r"\end{tikzpicture}"));
    assert!(!tex.contains("NaN"));
    assert!(!tex.contains("inf"));
}

#[test]
fn plot_handles_empty_single_point_flat_y_and_non_finite_without_nan() {
    let cases = vec![
        PlotSpec {
            title: "Empty".to_string(),
            x_label: "x".to_string(),
            y_label: "y".to_string(),
            series: vec![],
        },
        PlotSpec {
            title: "Empty Series".to_string(),
            x_label: "x".to_string(),
            y_label: "y".to_string(),
            series: vec![PlotSeries {
                label: "none".to_string(),
                points: vec![],
                color_hex: None,
            }],
        },
        PlotSpec {
            title: "Single Point".to_string(),
            x_label: "n".to_string(),
            y_label: "bits".to_string(),
            series: vec![PlotSeries {
                label: "only".to_string(),
                points: vec![(768.0, 183.0)],
                color_hex: Some("#abc".to_string()),
            }],
        },
        PlotSpec {
            title: "Constant Flat Y".to_string(),
            x_label: "rounds".to_string(),
            y_label: "bits".to_string(),
            series: vec![PlotSeries {
                label: "flat".to_string(),
                points: vec![(1.0, 128.0), (2.0, 128.0), (3.0, 128.0)],
                color_hex: None,
            }],
        },
        PlotSpec {
            title: "Non-Finite Filter".to_string(),
            x_label: "x".to_string(),
            y_label: "y".to_string(),
            series: vec![PlotSeries {
                label: "filtered".to_string(),
                points: vec![
                    (f64::NAN, 10.0),
                    (1.0, f64::INFINITY),
                    (2.0, f64::NEG_INFINITY),
                    (3.0, 64.0),
                ],
                color_hex: Some("invalid-color".to_string()),
            }],
        },
    ];

    for spec in &cases {
        let svg = render_plot_svg(spec);
        let tex = render_plot_pgfplots(spec);
        assert!(svg.starts_with("<svg "), "failed for {}", spec.title);
        assert!(svg.ends_with("</svg>\n"), "failed for {}", spec.title);
        assert!(tex.contains(r"\begin{axis}"), "failed for {}", spec.title);
        assert!(tex.contains(r"\end{axis}"), "failed for {}", spec.title);
        for forbidden in ["NaN", "Inf", "-inf", " inf", "(inf", ",inf", "\"inf"] {
            assert!(
                !svg.contains(forbidden),
                "SVG for `{}` contained `{forbidden}`:\n{svg}",
                spec.title
            );
            assert!(
                !tex.contains(forbidden),
                "PGFPlots for `{}` contained `{forbidden}`:\n{tex}",
                spec.title
            );
        }
    }
}
