#![cfg(test)]

use std::fs;
use std::path::{Path, PathBuf};

use proofoven_ir::threat::parse_structured_threat;
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, Severity};
use proofoven_syntax::parse;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf()
}

fn read_w6_fixture(name: &str) -> String {
    let p = repo_root()
        .join("specs/17-verified-reliability/oracles/fixtures/w6")
        .join(name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("failed reading {}: {e}", p.display()))
}

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    lower_and_check(ast).diagnostics
}

fn has_code(diags: &[DiagnosticEnvelope], code: &str) -> bool {
    diags.iter().any(|d| d.code == code)
}

fn has_error_code(diags: &[DiagnosticEnvelope], code: &str) -> bool {
    diags
        .iter()
        .any(|d| d.severity == Severity::Error && d.code == code)
}

// ---------------------------------------------------------------------------
// Item 1 (RT #11): protocol `threat unbounded` + computational assumption
// ---------------------------------------------------------------------------

#[test]
fn rt11_protocol_unbounded_with_computational_assumption_rejected() {
    let src = r#"
level L2
protocol P
  parties: A, B
  threat unbounded
  assuming DDH(P256)
:
  round 1:
    A -> B: 1
"#;
    let diags = check_src(src);
    assert!(
        has_error_code(&diags, "E_THREAT_INVALID"),
        "expected E_THREAT_INVALID on unbounded protocol with DDH assumption: {diags:?}"
    );
}

// ---------------------------------------------------------------------------
// Item 2 (RT #12): QPT + quantum-broken assumption in oven check (Gate 3)
// ---------------------------------------------------------------------------

#[test]
fn rt12_qpt_quantum_broken_assumptions_and_pq_guards() {
    let proto_bad = r#"
level L2
protocol P
  parties: A, B
  threat malicious (QPT)
  assuming DDH(P256)
:
  round 1:
    A -> B: 1
"#;
    assert!(
        has_error_code(&check_src(proto_bad), "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
        "expected E_ADEQ_QUANTUM_BROKEN_ASSUMP on QPT protocol assuming DDH"
    );

    for assump in [
        "DDH(P256)",
        "CDH(G)",
        "DLOG(G)",
        "RSA(2048)",
        "Factoring(N)",
        "ECDSA(P256)",
        "DSA(p)",
        "Schnorr(G)",
        "BDH(G)",
        "Paillier(N)",
        "ElGamal(G)",
        "BLS(G)",
        "Rabin(N)",
        "GM(N)",
        "KZG(G)",
    ] {
        let thm = format!(
            r#"
level L2
game G0:
  k <-$ Bits(128)
  return k
theorem T
  threat malicious (QPT)
  assuming {assump}
  claim: G0 ~=_c G0
  bound: Adv({assump})
proof:
  G0 ~> G0 by egg | loss: 0
"#
        );
        let diags = check_src(&thm);
        assert!(
            has_error_code(&diags, "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
            "expected E_ADEQ_QUANTUM_BROKEN_ASSUMP for QPT theorem assuming {assump}: {diags:?}"
        );
    }

    let lemma_bad = r#"
level L2
game G0:
  k <-$ Bits(128)
  return k
lemma L
  threat malicious (QPT)
  assuming RSA(2048)
  claim: G0 ~=_c G0
  bound: Adv(RSA(2048))
proof:
  G0 ~> G0 by egg | loss: 0
"#;
    assert!(
        has_error_code(&check_src(lemma_bad), "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
        "expected E_ADEQ_QUANTUM_BROKEN_ASSUMP on QPT lemma assuming RSA"
    );

    // PQ disjunction guard must suppress E_ADEQ_QUANTUM_BROKEN_ASSUMP.
    let hybrid_ok = r#"
level L2
game G0:
  k <-$ Bits(128)
  return k
theorem T_hybrid
  threat malicious (QPT)
  assuming DDH(P256) | MLWE(k)
  claim: G0 ~=_c G0
  bound: Adv(DDH(P256)) + Adv(MLWE(k))
proof:
  G0 ~> G0 by egg | loss: 0
"#;
    let d_hyb = check_src(hybrid_ok);
    assert!(
        !has_code(&d_hyb, "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
        "PQ disjunction DDH | MLWE must not trigger E_ADEQ_QUANTUM_BROKEN_ASSUMP: {d_hyb:?}"
    );

    // Fake PQ disjunct must NOT guard a Shor-broken assumption.
    let fake_pq = r#"
level L2
game G0:
  k <-$ Bits(128)
  return k
theorem T_fake
  threat malicious (QPT)
  assuming DDH(P256) | FakePQ(k)
  claim: G0 ~=_c G0
  bound: Adv(DDH(P256))
proof:
  G0 ~> G0 by egg | loss: 0
"#;
    assert!(
        has_error_code(&check_src(fake_pq), "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
        "non-catalog FakePQ must not guard DDH"
    );

    // w6_10 (`label "non-quantum classical model"`) must remain completely clean.
    let d10 = check_src(&read_w6_fixture("w6_10_r4ir07_threat_label_nonquantum.oven"));
    assert!(!has_code(&d10, "E_ADEQ_QUANTUM_BROKEN_ASSUMP"), "{d10:?}");
    assert!(!has_code(&d10, "E_ADEQ_QUANTUM_RO_MISMATCH"), "{d10:?}");
}

// ---------------------------------------------------------------------------
// Item 3 (Rev #7): Param.attrs validation & @roles checks
// ---------------------------------------------------------------------------

#[test]
fn rev7_param_attrs_validated_and_roles_out_rejected() {
    let ok_src = r#"
level L1
fn leaky(x: Bits(128) [secret], y: Bits(128) [ct, secret]) -> Int:
  return 0
"#;
    let d_ok = check_src(ok_src);
    assert!(
        !d_ok.iter().any(|d| d.code.starts_with("E_UNKNOWN_ATTR")
            || d.code.starts_with("E_ATTR_")),
        "valid param attrs [secret], [ct, secret] must pass: {d_ok:?}"
    );

    let unknown_fn = r#"
level L1
fn bad(x: Int [bogus_attr]) -> Int:
  return x
"#;
    assert!(has_error_code(&check_src(unknown_fn), "E_UNKNOWN_ATTR"));

    let bad_target = r#"
level L1
fn bad(x: Int [one_way]) -> Int:
  return x
"#;
    assert!(has_error_code(
        &check_src(bad_target),
        "E_ATTR_INVALID_TARGET"
    ));

    let non_fn_decls = [
        "level L2\nmodule M(x: Int [bogus_attr]):\n  const c = 1\n",
        "level L2\nprotocol P(x: Int [one_way])\n  parties: A, B\n  threat malicious (PPT)\n:\n  round 1:\n    A -> B: 1\n",
        "level L2\noracle O(x: Int [bogus_attr]):\n  return x\n",
        "level L2\ngame G(x: Int [bogus_attr]):\n  return x\n",
    ];
    for snippet in non_fn_decls {
        let diags = check_src(snippet);
        assert!(
            has_error_code(&diags, "E_UNKNOWN_ATTR")
                || has_error_code(&diags, "E_ATTR_INVALID_TARGET"),
            "expected param attr error in:\n{snippet}\ngot: {diags:?}"
        );
    }

    let bad_role = r#"
level L1
@roles(out = "x")
fn enc(x: Int) -> Int:
  return x
"#;
    assert!(has_error_code(&check_src(bad_role), "E_ATTR_INVALID_ARG"));

    let bad_scheme_ct = r#"
level L1
scheme S is SymEnc:
  @roles(key = "k", ct = "typo")
  fn decrypt(k, c): return c
"#;
    assert!(
        has_error_code(&check_src(bad_scheme_ct), "E_ATTR_INVALID_ARG"),
        "expected E_ATTR_INVALID_ARG for typo in scheme decrypt @roles(ct = \"typo\")"
    );

    let bad_scheme_pk = r#"
level L1
scheme P is PKE:
  @roles(pk = "typo", msg = "m")
  fn encrypt(pk_real, m): return m
"#;
    assert!(
        has_error_code(&check_src(bad_scheme_pk), "E_ATTR_INVALID_ARG"),
        "expected E_ATTR_INVALID_ARG for typo in scheme encrypt @roles(pk = \"typo\")"
    );
}

// ---------------------------------------------------------------------------
// Item 5 (Rev #9): QROM query_list scan coverage, no RO fallback, scoped fns
// ---------------------------------------------------------------------------

#[test]
fn rev9_qrom_scan_coverage_no_ro_fallback_and_scoped_fns() {
    let sim_bodies = [
        "print(H.query_list)",
        "log(H.query_list)",
        "leak(H.query_list)",
        "send H.query_list to A",
        "deliver(A, H.query_list)",
        "r <- H.query_list",
        "output (H.query_list, 1)",
        "output [H.query_list]",
        "output {H.query_list}",
        "output {\"k\": H.query_list}",
        "f = (z) => H.query_list\n  output f(0)",
        "output [H.query_list | z in 0..1]",
        "output {H.query_list | z in 0..1}",
        "output xs[0..H.query_list]",
        "output 0..H.query_list",
        "output <-$ H.query_list",
        "output f(using O = H.query_list)",
    ];
    for body in sim_bodies {
        let src = format!(
            r#"
level L2
functionality F:
  parties: A, B
  on input(A, Go(x)):
    deliver(A, x)
protocol P
  realizes F
  parties: A, B
  threat malicious (QPT) in QROM(H)
  oracles H: QROM("tag/h")
:
  round 1:
    A -> B: 1
simulator Sim for P realizing F:
  {body}
"#
        );
        let diags = check_src(&src);
        assert!(
            has_error_code(&diags, "E_ADEQ_QROM_CLASSICAL_INSPECT"),
            "expected E_ADEQ_QROM_CLASSICAL_INSPECT for `{body}`: {diags:?}"
        );
    }

    // Hardcoded `id == "RO"` fallback is removed: when QROM declares `H`, `RO.query_list` is ignored.
    let no_fallback = r#"
level L2
functionality F:
  parties: A, B
  on input(A, Go(x)):
    deliver(A, x)
protocol P
  realizes F
  parties: A, B
  threat malicious (QPT) in QROM(H)
  oracles H: QROM("tag/h")
:
  round 1:
    A -> B: 1
simulator Sim for P realizing F:
  output RO.query_list
"#;
    let d_no_fb = check_src(no_fallback);
    assert!(
        !has_code(&d_no_fb, "E_ADEQ_QROM_CLASSICAL_INSPECT"),
        "undeclared RO.query_list must not match QROM(H): {d_no_fb:?}"
    );

    // Cross-module helper functions with identical bare names must not collide.
    let scoped_src = r#"
level L2
functionality F:
  parties: A, B
  on input(A, Go(x)):
    deliver(A, x)
module M1:
  fn helper(ch):
    return ch
  protocol P1
    realizes F
    parties: A, B
    requires ZKP.soundness
    threat malicious (PPT)
  :
    round 1:
      A -> B: 1
  simulator Sim_M1 for P1 realizing F:
    output helper(1)
module M2:
  fn helper(ch):
    return ZKP.extract(ch)
  protocol P2
    realizes F
    parties: A, B
    requires ZKP.soundness
    threat malicious (PPT)
  :
    round 1:
      A -> B: 1
  simulator Sim_M2 for P2 realizing F:
    output helper(1)
"#;
    let d_scoped = check_src(scoped_src);
    let weak_diags: Vec<_> = d_scoped
        .iter()
        .filter(|d| d.code == "E_ADEQ_WEAK_PRIMITIVE")
        .collect();
    assert_eq!(
        weak_diags.len(),
        1,
        "only M2's helper should trigger E_ADEQ_WEAK_PRIMITIVE: {weak_diags:?}"
    );
    assert!(
        weak_diags[0].message.contains("Sim_M2"),
        "expected Sim_M2 to trigger E_ADEQ_WEAK_PRIMITIVE, got: {:?}",
        weak_diags[0]
    );
}

// ---------------------------------------------------------------------------
// Item 7 (Rev #14): ParsedThreat::subsumes model direction
// ---------------------------------------------------------------------------

#[test]
fn rev14_threat_subsumes_model_direction() {
    let std_model = parse_structured_threat("malicious (PPT)").expect("parse std");
    let rom = parse_structured_threat("malicious (PPT) in ROM(H)").expect("parse ROM");
    let rom_agm =
        parse_structured_threat("malicious (PPT) in ROM(H), AGM(G)").expect("parse ROM+AGM");

    assert!(
        std_model.subsumes(&rom),
        "standard model must subsume ROM"
    );
    assert!(
        !rom.subsumes(&std_model),
        "ROM must not subsume standard model"
    );
    assert!(
        rom.subsumes(&rom_agm),
        "ROM-only must subsume ROM+AGM"
    );
    assert!(
        !rom_agm.subsumes(&rom),
        "ROM+AGM must not subsume ROM-only"
    );
}

// ---------------------------------------------------------------------------
// Item 8 (Rev #15): Gate 4 assump_matches preserves module qualification
// ---------------------------------------------------------------------------

#[test]
fn rev15_gate4_assump_matches_respects_module_qualifiers() {
    let mismatch = r#"
level L2
game Real:
  x <-$ Z_q
  return x
game Ideal:
  y <-$ Z_q
  return y
theorem diff_modules
  assuming M1.Foo(G)
  claim: Real ~=_c Ideal
  bound: Adv(M1.Foo(G))
proof:
  Real ~> Ideal by reduce M2.Foo(G) | loss: Adv(M2.Foo(G))
"#;
    assert!(
        has_error_code(&check_src(mismatch), "E_ADEQ_UNDECLARED_ASSUMPTION"),
        "M1.Foo(G) must not match M2.Foo(G)"
    );

    let qual_to_unqual = r#"
level L2
game Real:
  x <-$ Z_q
  return x
game Ideal:
  y <-$ Z_q
  return y
theorem qual_matches_unqual
  assuming std.assump.DDH(G)
  claim: Real ~=_c Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) | loss: Adv(DDH(G))
"#;
    let d_ok = check_src(qual_to_unqual);
    assert!(
        !has_code(&d_ok, "E_ADEQ_UNDECLARED_ASSUMPTION"),
        "std.assump.DDH(G) must still match unqualified DDH(G): {d_ok:?}"
    );
}
