use proofoven_ir::{lower_and_check, lower_protocol_irs, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{parse, Expr, ProtoStmt, Stmt, TopDecl};

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|e| panic!("expected parse ok, got: {e:?}\nsrc:\n{src}"))
}

fn parse_err(src: &str) -> Vec<proofoven_syntax::ParseError> {
    match parse(src) {
        Ok(_) => panic!("expected parse error\nsrc:\n{src}"),
        Err(e) => e,
    }
}

fn check_codes(src: &str) -> Vec<(String, OvenVerdict)> {
    let ast = parse_ok(src);
    lower_and_check(ast)
        .diagnostics
        .into_iter()
        .map(|d| (d.code, d.verdict_impact))
        .collect()
}

fn has_code(diags: &[(String, OvenVerdict)], code: &str) -> bool {
    diags.iter().any(|(c, _)| c == code)
}

fn diag_codes(diags: &[DiagnosticEnvelope]) -> Vec<&str> {
    diags.iter().map(|d| d.code.as_str()).collect()
}

// ---- PRO-03: protocol header clauses validated ----

#[test]
fn pro03_protocol_header_clauses_validate_capabilities_assumptions_oracles_and_parties() {
    let src = r#"
level L2

protocol P
  parties: [A, A]
  requires TotallyMadeUpCapability
  assuming FAKE_ASSUMPTION(G)
  oracles H: NOTAMODEL("x")
:
  round 1:
    A -> A: 1
"#;
    let diags = check_codes(src);
    assert!(has_code(&diags, "E_DUPLICATE_DECL"), "expected duplicate party error: {diags:?}");
    assert!(has_code(&diags, "E_PROVER_UNKNOWN_ASSUMPTION"), "expected unknown header assumption: {diags:?}");
    assert!(has_code(&diags, "E_SYN_UNEXPECTED_TOKEN"), "expected unknown oracle model: {diags:?}");

    // Valid capabilities/assumptions/oracle models still pass cleanly.
    let ok = r#"
level L2
protocol Good
  parties: A, B
  realizes F
  requires ZKP.KnowledgeSoundness, DDH(G)
  assuming DDH(G)
  oracles H: ROM("good/tag")
:
  round 1:
    A -> B: 1
functionality F:
  parties: A, B
  on input(A, Go(x)):
    deliver(B, Ok)
"#;
    let ok_diags = check_codes(ok);
    assert!(
        !has_code(&ok_diags, "E_PROVER_UNKNOWN_ASSUMPTION")
            && !has_code(&ok_diags, "E_SYN_UNEXPECTED_TOKEN")
            && !has_code(&ok_diags, "E_DUPLICATE_DECL"),
        "valid protocol header should not fail header validation: {ok_diags:?}"
    );

    // Unknown assumption argument is reported with E_PROVER_UNKNOWN_ASSUMPTION_ARG.
    let bad_arg = r#"
level L2
protocol ArgBad
  parties: A
  assuming DDH(NotARealCurveOrPrimitive)
:
  A: output 1
"#;
    let arg_diags = check_codes(bad_arg);
    assert!(
        has_code(&arg_diags, "E_PROVER_UNKNOWN_ASSUMPTION_ARG"),
        "expected unknown assumption arg: {arg_diags:?}"
    );
}

// ---- PRO-06: inherited parties propagated into IR ----

#[test]
fn pro06_inherited_functionality_parties_are_propagated_into_ir() {
    let src = r#"
level L2
functionality F:
  parties: A, B
  on input(A, Go(x)):
    deliver(B, Done)
protocol P
  realizes F
:
  state: c = 0
"#;
    let ast = parse_ok(src);
    let protocol_irs = lower_protocol_irs(&ast);
    assert_eq!(protocol_irs.len(), 1);
    assert_eq!(protocol_irs[0].parties, vec!["A".to_string(), "B".to_string()]);
    assert_eq!(protocol_irs[0].declared_parties, Vec::<String>::new());

    let res = lower_and_check(ast);
    let proto = res.ir.protocol("P").expect("protocol P lowered");
    assert_eq!(proto.parties, vec!["A".to_string(), "B".to_string()]);
    assert_eq!(
        res.ir.proto_items[0].parties,
        vec!["A".to_string(), "B".to_string()]
    );
}

// ---- PRO-11: output (a, b) is a statement, not a call ----

#[test]
fn pro11_output_tuple_parses_as_output_statement() {
    let src = r#"
level L2
protocol P
  parties: A
:
  A: output (1, 2)
"#;
    let ast = parse_ok(src);
    let TopDecl::Protocol { body, .. } = &ast.items[1].node else {
        panic!("expected protocol");
    };
    let ProtoStmt::PartyBlock { body: stmts, .. } = &body[0].node else {
        panic!("expected party block, got {:?}", body[0].node);
    };
    assert_eq!(stmts.len(), 1);
    match &stmts[0].node {
        Stmt::Output(expr) => assert!(
            matches!(expr.node, Expr::Tuple(_)),
            "expected tuple output, got {:?}",
            expr.node
        ),
        other => panic!("expected Stmt::Output for `output (1, 2)`, got {other:?}"),
    }
}

// ---- PRO-19: discarded protocol/functionality clauses ----

#[test]
fn pro19_abort_message_party_params_channels_and_functionality_typos_are_rejected() {
    // Non-string abort message is a parse error.
    let errs = parse_err(r#"
fn f():
  abort(some_expr)
"#);
    assert!(
        errs.iter().any(|e| e.message.contains("abort message must be a string literal")),
        "unexpected abort errors: {errs:?}"
    );

    // party P(params) is rejected rather than silently discarding params.
    let errs = parse_err(r#"
protocol P
  parties: A
:
  party A(a, b):
    x = 1
"#);
    assert!(
        errs.iter().any(|e| e.message.contains("parameters on `party A(...)` are not supported")),
        "unexpected party-param errors: {errs:?}"
    );

    // Misspelled functionality clause cannot silently become a PartyBlock/statement.
    let errs = parse_err(r#"
functionality F:
  partis: A
  on input(A, x):
    y = x
"#);
    assert!(
        errs.iter().any(|e| e.message.contains("unexpected statement or party block in functionality body")),
        "unexpected functionality-typo errors: {errs:?}"
    );

    // channels is parsed (so other header diagnostics still run) and rejected by check.
    let channels_src = r#"
level L1
protocol P
  parties: A
  channels: anything goes here
:
  A: output 1
"#;
    let ast = parse_ok(channels_src);
    let TopDecl::Protocol { channels, .. } = &ast.items[1].node else {
        panic!("expected protocol");
    };
    assert_eq!(channels.len(), 1);
    let diags = check_codes(channels_src);
    assert!(has_code(&diags, "E_SYN_UNEXPECTED_TOKEN"), "expected channels rejection: {diags:?}");
}

// ---- PRO-20: duplicate protocol names/header clauses/party labels ----

#[test]
fn pro20_duplicate_protocol_names_header_clauses_and_parties_rejected() {
    let dup_header = r#"
level L1
protocol P
  parties: A
  parties: B
  realizes F
  realizes F
:
  A: output 1
"#;
    let errs = parse_err(dup_header);
    assert!(
        errs.iter().any(|e| e.message.contains("duplicate `parties` clause")),
        "expected duplicate parties clause parse error: {errs:?}"
    );
    assert!(
        errs.iter().any(|e| e.message.contains("duplicate `realizes` clause")),
        "expected duplicate realizes clause parse error: {errs:?}"
    );

    let dup_proto = r#"
level L1
protocol P
  parties: A
:
  A: output 1
protocol P
  parties: A
:
  A: output 2
"#;
    let diags = check_codes(dup_proto);
    assert!(has_code(&diags, "E_DUPLICATE_DECL"), "expected duplicate protocol name: {diags:?}");

    let dup_parties = r#"
level L2
protocol P
  parties: A, A
:
  A: output 1
"#;
    let diags = check_codes(dup_parties);
    assert!(has_code(&diags, "E_DUPLICATE_DECL"), "expected duplicate party label: {diags:?}");

    let dup_oracles = r#"
level L2
protocol P
  parties: A
  oracles H: ROM("a"), H: ROM("b")
:
  A: output 1
"#;
    let diags = check_codes(dup_oracles);
    assert!(has_code(&diags, "E_DUPLICATE_DECL"), "expected duplicate oracle name: {diags:?}");
}

// ---- PRO-21: dedicated cohort AST node ----

#[test]
fn pro21_cohort_uses_dedicated_ast_node_and_threshold_rule() {
    let src = r#"
level L2
protocol ProactiveSS
  threat: Mobile(threshold: 2)
:
  cohort Validators(7, threshold: 7)
  cohort Observers(n)
  on_heal(v):
    r <-$ Z_q
"#;
    let ast = parse_ok(src);
    let TopDecl::Protocol { body, cohorts, .. } = &ast.items[1].node else {
        panic!("expected protocol");
    };
    assert_eq!(cohorts.len(), 2);
    assert_eq!(cohorts[0].node.name, "Validators");
    assert_eq!(cohorts[0].node.size.node, Expr::Int(7));
    assert_eq!(
        cohorts[0].node.threshold.as_ref().map(|t| &t.node),
        Some(&Expr::Int(7))
    );
    assert_eq!(cohorts[1].node.name, "Observers");
    assert!(cohorts[1].node.threshold.is_none());
    assert!(
        body.iter().all(|s| !matches!(&s.node, ProtoStmt::OnHandler { trigger, .. } if trigger == "cohort")),
        "cohort must not be encoded as OnHandler in body"
    );

    let res = lower_and_check(ast);
    let proto = res.ir.protocol("ProactiveSS").expect("lowered protocol");
    assert_eq!(proto.cohorts.len(), 2);
    assert_eq!(proto.cohorts[0].name, "Validators");
    assert_eq!(proto.cohorts[0].threshold_const, Some(7));
    assert!(
        diag_codes(&res.diagnostics).contains(&"E_COHORT_THRESHOLD_EXCEEDS_SIZE"),
        "expected threshold >= size error, got: {:?}",
        res.diagnostics
    );
}

// ---- PRO-26: closed handler trigger set ----

#[test]
fn pro26_unknown_on_handler_trigger_rejected() {
    let errs = parse_err(r#"
level L1
protocol P
  parties: A
:
  on bogus_trigger(whatever):
    y = 2
"#);
    assert!(
        errs.iter().any(|e| e.message.contains("unknown handler trigger `bogus_trigger`")),
        "unexpected trigger errors: {errs:?}"
    );
    let ast = parse_ok(r#"
level L1
protocol P
  parties: A, B
:
  round 1:
    A -> B: 1
  on input(A, Go(x)):
    deliver(B, Done)
  on recv(ch, (x, y)):
    output x
  on corrupt(A):
    output 0
  on heal(B):
    r <-$ Z_q
  on query H(r, y):
    output 0
"#);
    assert_eq!(ast.items.len(), 2);
}

// ---- DCL-14: impl where clause preserved (sbox where region intentionally untouched) ----

#[test]
fn dcl14_impl_where_clause_parsed_and_preserved() {
    let src = r#"
level L1
scheme E:
  fn encrypt(x: Int) -> Int:
    return x
impl E where x == 5:
  fn helper(): return 1
"#;
    let ast = parse_ok(src);
    let TopDecl::Impl { where_clause, .. } = &ast.items[2].node else {
        panic!("expected impl");
    };
    let wc = where_clause.as_ref().expect("impl where clause must be preserved");
    assert!(format!("{wc:?}").contains("Eq") || matches!(wc.node, Expr::Binary { .. }));
}

// ---- DCL-18: closed stub constraint tags ----

#[test]
fn dcl18_stub_constraint_tags_are_validated() {
    let src = r#"
level L1
stub Bad : Bits(8) -> Bits(8) as RandomOracle:
  properties: [totally_made_up_tag]
  view: [not_a_view]
  forbid: [also_fake]
  threat: banana
"#;
    let diags = check_codes(src);
    let count = diags
        .iter()
        .filter(|(c, _)| c == "E_SYN_UNEXPECTED_TOKEN")
        .count();
    assert_eq!(count, 4, "expected four unknown stub-tag errors: {diags:?}");

    let ok = r#"
level L1
stub Good : AEAD:
  properties: [AEAD, IND_CCA2, CONSTANT_TIME]
  view: [stateless, public_nonce]
  forbid: [QUANTUM_BROKEN]
  threat: QPT
"#;
    let ok_diags = check_codes(ok);
    assert!(!has_code(&ok_diags, "E_SYN_UNEXPECTED_TOKEN"), "valid stub tags rejected: {ok_diags:?}");
}

// ---- DCL-21: structured CostSpec parse errors ----

#[test]
fn dcl21_cost_annotation_is_structured_and_malformed_rejected() {
    let errs = parse_err("level L1\nfn f(x: Int) -> Int @ Cost blah:\n  return x\n");
    assert!(
        errs.iter().any(|e| e.message.contains("expected `{` after `@ Cost`")),
        "unexpected malformed cost errors: {errs:?}"
    );
    let errs = parse_err("level L1\nfn f(x: Int) -> Int @ Cost { tme: O(1) }:\n  return x\n");
    assert!(
        errs.iter().any(|e| e.message.contains("unknown cost axis `tme`")),
        "unexpected unknown cost axis errors: {errs:?}"
    );
    let ast = parse_ok("level L1\nfn f(x: Int) -> Int @ Cost { time: O(1), rounds: O(1) }:\n  return x\n");
    let TopDecl::Fn { cost, .. } = &ast.items[1].node else {
        panic!("expected fn");
    };
    let spec = cost.as_ref().expect("cost spec");
    assert!(spec.time.is_some());
    assert!(spec.rounds.is_some());
    assert!(spec.space.is_none());
}

// ---- DCL-23: sketch cannot be called ----

#[test]
fn dcl23_calling_sketch_is_always_an_error() {
    let src = r#"
level L1
sketch todo_thing(x: Int) -> Int
test "sketch":
  assert(todo_thing(1) == 1)
"#;
    let diags = check_codes(src);
    assert!(has_code(&diags, "E_CALL_NON_CALLABLE"), "expected sketch call error: {diags:?}");

    let l3 = src.replace("level L1", "level L3");
    let diags = check_codes(&l3);
    assert!(has_code(&diags, "E_CALL_NON_CALLABLE"), "expected sketch call error at L3: {diags:?}");
}

// ---- DCL-27: duplicate / bare secparam rejected ----

#[test]
fn dcl27_duplicate_and_bare_secparam_rejected() {
    let errs = parse_err("level L1\nsecparam lambda\n");
    assert!(
        errs.iter().any(|e| e.message.contains("requires an explicit default value")),
        "expected bare secparam error: {errs:?}"
    );
    let errs = parse_err("level L1\nmodule M(secparam lambda):\n  const X = 1\n");
    assert!(
        errs.iter().any(|e| e.message.contains("requires an explicit default value")),
        "expected bare module secparam param error: {errs:?}"
    );

    let dup = check_codes("level L1\nsecparam lambda = 64\nsecparam lambda = 128\n");
    assert!(has_code(&dup, "E_DUPLICATE_DECL"), "expected duplicate secparam decl: {dup:?}");

    let dup_mod = check_codes("level L1\nmodule M(secparam lambda = 64, secparam lambda = 128):\n  const X = 1\n");
    assert!(has_code(&dup_mod, "E_DUPLICATE_DECL"), "expected duplicate module param: {dup_mod:?}");

    let ast = parse_ok("level L1\nsecparam lambda = 128\n");
    let TopDecl::SecParam { name, default } = &ast.items[1].node else {
        panic!("expected secparam");
    };
    assert_eq!(name, "lambda");
    assert!(default.is_some());
}
