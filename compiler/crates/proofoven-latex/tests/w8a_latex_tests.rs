#![forbid(unsafe_code)]

use proofoven_ir::{lower_and_check, BigOEstimate, ProtoItem};
use proofoven_latex::cryptocode::{
    ascii_to_latex_math, ascii_to_latex_text, escape_latex_text, render_ident, sanitize_latex_label,
};
use proofoven_latex::{export_latex, LatexStyle};
use proofoven_syntax::ast::Span;
use proofoven_syntax::parse;

fn compile_tex(src: &str, style: LatexStyle) -> (String, String, String) {
    let ast = parse(src).expect("parse .oven source");
    let compiled = lower_and_check(ast);
    let bundle = export_latex(&compiled.ir, style, false).expect("export latex");
    (bundle.tex, bundle.tikz, bundle.bigo_table)
}

#[test]
fn w8_06_preserves_theorem_admit_threat_and_game_base() {
    let src = r#"
level L2

game G0:
  k <-$ Bits(128)
  c = m xor k
  return c

game H1 = G0 with:
  replace c with r

theorem t_admit
  threat malicious active (PPT)
  claim: G0 ~=_s H1
  bound: 0
proof:
  G0 ~> H1 by admit("missing reduction")
"#;

    for style in [LatexStyle::Cryptocode, LatexStyle::Algorithm2e] {
        let (tex, _, _) = compile_tex(src, style);
        assert!(
            tex.contains("t\\_admit") || tex.contains("t_admit") || tex.contains("t-admit"),
            "missing theorem name for {style:?}:\n{tex}"
        );
        assert!(
            tex.contains(r"\POAdmit{"),
            "admit() must emit \\POAdmit for {style:?}:\n{tex}"
        );
        assert!(
            tex.contains(r"\PODraft{1 unresolved admit(s)}"),
            "unresolved admit count must emit \\PODraft for {style:?}:\n{tex}"
        );
        assert!(
            tex.contains("malicious active (PPT)"),
            "threat model header must be preserved for {style:?}:\n{tex}"
        );
        assert!(
            tex.contains(r"\approx_s"),
            "statistical indistinguishability ~=_s must render as \\approx_s for {style:?}:\n{tex}"
        );
        assert!(
            !tex.contains(r"\approx_c_s"),
            "must never mangle ~=_s into \\approx_c_s for {style:?}:\n{tex}"
        );
        assert!(
            tex.contains(r"\text{from }") && tex.contains("G0")
                || tex.contains(r"(from $\mathsf{G0}$)"),
            "game inheritance `= G0 with:` must be preserved for {style:?}:\n{tex}"
        );
        assert!(
            tex.contains(r"\providecommand{\POAdmit}"),
            "missing \\POAdmit definition for {style:?}:\n{tex}"
        );
        assert!(
            tex.contains(r"\providecommand{\PODraft}"),
            "missing \\PODraft definition for {style:?}:\n{tex}"
        );
    }
}

#[test]
fn emits_lemma_reduction_simulator_assumption_and_protocol_headers() {
    let src = r#"
level L2

protocol MyProto
  threat active_mitm (PPT)
  requires n >= 1
  assuming DDH
:
  parties: Alice, Bob
  round 1:
    Alice -> Bob: x

assumption MyAssump(n: Int):
  game Real:
    return 0
  game Ideal = Real with:
    replace x with y

reduction MyRed(A) for MyAssump:
  return 1

simulator MySim for MyProto realizing MyIdeal:
  return 0

lemma HelperLemma
  threat passive_eavesdropper
  claim: G0 ~=_c G1
proof:
  G0 ~> G1 by admit("todo lemma")
"#;

    for style in [LatexStyle::Cryptocode, LatexStyle::Algorithm2e] {
        let (tex, _, _) = compile_tex(src, style);
        assert!(tex.contains("MyProto"), "missing protocol for {style:?}:\n{tex}");
        assert!(
            tex.contains("active\\_mitm"),
            "protocol threat label missing/unescaped for {style:?}:\n{tex}"
        );
        assert!(tex.contains("Requires:"), "protocol requires missing for {style:?}:\n{tex}");
        assert!(tex.contains("Assuming:"), "protocol assuming missing for {style:?}:\n{tex}");
        assert!(tex.contains("MyAssump"), "assumption dropped for {style:?}:\n{tex}");
        assert!(tex.contains("MyRed"), "reduction dropped for {style:?}:\n{tex}");
        assert!(tex.contains("MySim"), "simulator dropped for {style:?}:\n{tex}");
        assert!(tex.contains("HelperLemma"), "lemma dropped for {style:?}:\n{tex}");
        assert!(tex.contains(r"\POAdmit{"), "lemma admit dropped for {style:?}:\n{tex}");
    }
}

#[test]
fn ascii_to_latex_text_longest_match_and_injection_escaping() {
    assert_eq!(ascii_to_latex_text("G0 ~=_s G1"), r"G0 \approx_s G1");
    assert_eq!(ascii_to_latex_text("G0 ~=_c G1"), r"G0 \approx_c G1");
    assert_eq!(ascii_to_latex_text("G0 ~=_p G1"), r"G0 \equiv G1");
    assert_eq!(ascii_to_latex_text("G0 ~= G1"), r"G0 \approx_c G1");
    assert_eq!(ascii_to_latex_text("k <-$ Bits"), r"k \sample Bits");

    let payload = r#"\input{/etc/passwd} {a} $x$ %cmt #1 &2 _3 ~4 ^5"#;
    let escaped = ascii_to_latex_text(payload);
    assert!(escaped.contains(r"\textbackslash{}"), "got: {escaped}");
    assert!(!escaped.contains(r"\input"), "raw \\input leaked: {escaped}");
    assert!(escaped.contains(r"\{"), "got: {escaped}");
    assert!(escaped.contains(r"\}"), "got: {escaped}");
    assert!(escaped.contains(r"\$"), "got: {escaped}");
    assert!(escaped.contains(r"\%"), "got: {escaped}");
    assert!(escaped.contains(r"\#"), "got: {escaped}");
    assert!(escaped.contains(r"\&"), "got: {escaped}");
    assert!(escaped.contains(r"\_"), "got: {escaped}");
    assert!(escaped.contains(r"\textasciitilde{}"), "got: {escaped}");
    assert!(escaped.contains(r"\textasciicircum{}"), "got: {escaped}");

    // Inside quoted string literals, operators must NOT expand and `\` must be escaped.
    let quoted = r#""a -> b \write18{id} $x %y""#;
    let escaped_q = ascii_to_latex_text(quoted);
    assert!(!escaped_q.contains(r"\rightarrow"), "got: {escaped_q}");
    assert!(!escaped_q.contains(r"\write18"), "got: {escaped_q}");
    assert!(escaped_q.contains(r"\textbackslash{}"), "got: {escaped_q}");
    assert!(escaped_q.contains(r"\$"), "got: {escaped_q}");
    assert!(escaped_q.contains(r"\%"), "got: {escaped_q}");

    // Pure prose escape and label sanitization.
    let plain = escape_latex_text(r"\textbf{x}$%_#&~^");
    assert!(!plain.contains(r"\textbf"), "got: {plain}");
    assert!(plain.contains(r"\textbackslash{}"), "got: {plain}");
    let ident = render_ident("$");
    assert_eq!(ident, r"\$");
    assert_eq!(
        sanitize_latex_label(r"Foo_Bar} \input{evil}"),
        "foo-bar-inputevil"
    );
}

#[test]
fn protocol_annotations_and_tikz_escape_untrusted_text() {
    let src = r#"
level L2

protocol Esc_Proto
  threat "active \\input{secret} $100% #tag & co"
:
  parties: A, B
  round 1:
    A -> B: "\\write18{pwn} $x %y"
"#;

    let (tex, tikz, _bigo) = compile_tex(src, LatexStyle::Cryptocode);
    assert!(!tex.contains(r"\input{"), "raw \\input in tex:\n{tex}");
    assert!(!tex.contains(r"\write18"), "raw \\write18 in tex:\n{tex}");
    assert!(tex.contains(r"\textbackslash{}"), "escaped backslash missing in tex:\n{tex}");
    assert!(!tikz.contains(r"\write18"), "raw \\write18 in tikz:\n{tikz}");
    assert!(tikz.contains(r"\textbackslash{}"), "escaped backslash missing in tikz:\n{tikz}");
    assert!(tikz.contains(r"\label{fig:tikz-esc-proto}"), "label not sanitized:\n{tikz}");
}

#[test]
fn ascii_to_latex_math_preserves_math_ops_and_escapes_injection() {
    assert_eq!(ascii_to_latex_math("O(n^2)"), "O(n^2)");
    assert_eq!(ascii_to_latex_math("O(n^{2}) + x_1"), "O(n^{2}) + x_1");
    assert_eq!(
        ascii_to_latex_math("O(2^lambda)"),
        r"O(2^\lambda)"
    );
    assert_eq!(ascii_to_latex_math("G0 ~=_s G1"), r"G0 \approx_s G1");

    // Dangerous characters remain escaped in math mode, and unbalanced braces are escaped.
    let payload = r#"O(n^2) \input{/etc/passwd} %cmt #1 &2 $x$ ~4 }unbal"#;
    let escaped = ascii_to_latex_math(payload);
    assert!(escaped.contains("O(n^2)"), "got: {escaped}");
    assert!(!escaped.contains(r"\textasciicircum{}"), "got: {escaped}");
    assert!(!escaped.contains(r"\input"), "raw \\input leaked: {escaped}");
    assert!(escaped.contains(r"\textbackslash{}"), "got: {escaped}");
    assert!(escaped.contains(r"\%"), "got: {escaped}");
    assert!(escaped.contains(r"\#"), "got: {escaped}");
    assert!(escaped.contains(r"\&"), "got: {escaped}");
    assert!(escaped.contains(r"\$"), "got: {escaped}");
    assert!(escaped.contains(r"\textasciitilde{}"), "got: {escaped}");
    assert!(escaped.contains(r"\}"), "unbalanced brace not escaped: {escaped}");

    // Inside quoted string literals, `^`, `_`, `{`, `}` and commands are all escaped verbatim.
    let quoted = r#""O(n^2) x_1 \write18{id} % # $""#;
    let escaped_q = ascii_to_latex_math(quoted);
    assert!(escaped_q.contains(r"\textasciicircum{}"), "got: {escaped_q}");
    assert!(escaped_q.contains(r"\_"), "got: {escaped_q}");
    assert!(escaped_q.contains(r"\{"), "got: {escaped_q}");
    assert!(escaped_q.contains(r"\textbackslash{}"), "got: {escaped_q}");

    // End-to-end check on Big-O table and fallback protocol/tikz rounds_expr.
    let ast = parse("level L2\n").expect("parse");
    let mut compiled = lower_and_check(ast);
    compiled.ir.bigo_estimates.push(BigOEstimate {
        target: "QuadProto".to_string(),
        time: "O(n^2)".to_string(),
        rounds: "O(n_1)".to_string(),
        queries: r"O(n^2) \input{secret}".to_string(),
        space: "O(2^{lambda})".to_string(),
        declared_cost: Some("O(n^2)".to_string()),
        matches_declared: true,
    });
    compiled.ir.proto_items.push(ProtoItem {
        name: "QuadProto".to_string(),
        realizes: None,
        declared_parties: vec!["A".to_string(), "B".to_string()],
        parties: vec!["A".to_string(), "B".to_string()],
        rounds_expr: "n^2 + 1".to_string(),
        stateful: false,
        requires: Vec::new(),
        assuming: Vec::new(),
        threat: None,
        has_verify: false,
        has_replay_guard: false,
        span: Span::default(),
    });
    let bundle = export_latex(&compiled.ir, LatexStyle::Cryptocode, false).expect("export");
    assert!(bundle.bigo_table.contains("$O(n^2)$"), "bigo:\n{}", bundle.bigo_table);
    assert!(
        !bundle.bigo_table.contains(r"\textasciicircum{}"),
        "bigo mangled ^:\n{}",
        bundle.bigo_table
    );
    assert!(!bundle.bigo_table.contains(r"\input{"), "bigo leaked \\input:\n{}", bundle.bigo_table);
    assert!(bundle.tex.contains("$n^2 + 1$"), "tex:\n{}", bundle.tex);
    assert!(bundle.tikz.contains("$n^2 + 1$"), "tikz:\n{}", bundle.tikz);
}
