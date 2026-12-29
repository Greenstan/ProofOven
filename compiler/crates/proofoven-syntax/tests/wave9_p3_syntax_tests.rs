use proofoven_syntax::ast::{BinOp, Expr, Stmt, TopDecl};
use proofoven_syntax::lexer::{tokenize, TokenKind};
use proofoven_syntax::parse;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed for:\n{src}\n{e:#?}"))
}

fn parse_errs(src: &str) -> Vec<proofoven_syntax::ParseError> {
    parse(src).err().unwrap_or_else(|| panic!("expected parse error for:\n{src}"))
}

#[test]
fn syn09_intersection_binds_tighter_than_union_and_concat() {
    let sf = parse_ok("x = {1} union {2} inter {2}\n");
    let TopDecl::Stmt(Stmt::Assign { value, .. }) = &sf.items[0].node else {
        panic!("expected assignment");
    };
    match &value.node {
        Expr::Binary {
            op: BinOp::Union,
            lhs,
            rhs,
        } => {
            assert!(matches!(lhs.node, Expr::Set(_)));
            assert!(matches!(
                &rhs.node,
                Expr::Binary {
                    op: BinOp::Inter,
                    ..
                }
            ));
        }
        other => panic!("expected Union(Set, Inter(Set, Set)), got {other:?}"),
    }
}

#[test]
fn syn14_numeric_and_string_lexer_edge_cases() {
    let toks = tokenize("x = .5 + 1. + 1.5").expect("leading/bare-dot floats lex");
    let floats: Vec<f64> = toks
        .iter()
        .filter_map(|t| match t.kind {
            TokenKind::Float { value, .. } => Some(value),
            _ => None,
        })
        .collect();
    assert_eq!(floats, vec![0.5, 1.0, 1.5]);

    let tuple_toks = tokenize("t.0.1").expect("nested tuple field tokens lex");
    assert!(
        tuple_toks
            .iter()
            .all(|t| !matches!(t.kind, TokenKind::Float { .. })),
        "t.0.1 must not lex 0.1 as a float: {tuple_toks:?}"
    );
    let sf = parse_ok("test \"nested\":\n  t = (1, (2, 3))\n  assert(t.0.1 == 2)\n");
    assert_eq!(sf.items.len(), 1);

    let raw_nl = parse_errs("x = \"a\nb\"\n");
    assert!(
        raw_nl
            .iter()
            .any(|e| e.code == "E_SYN_INVALID_LITERAL" && e.message.contains("raw newline")),
        "expected raw-newline string error, got {raw_nl:#?}"
    );

    let inf = parse_errs("x = 1e999\n");
    assert!(
        inf.iter()
            .any(|e| e.code == "E_SYN_INVALID_LITERAL" && e.message.contains("out of range")),
        "expected out-of-range float error, got {inf:#?}"
    );
}

#[test]
fn syn19_multiple_generators_are_rejected_and_single_generator_still_works() {
    let errs = parse_errs("xs = [x + y | x in 0..2 | y in 0..2]\n");
    assert!(
        errs.iter()
            .any(|e| e.code == "E_SYN_UNEXPECTED_TOKEN" && e.message.contains("multiple generators")),
        "expected multiple-generator diagnostic, got {errs:#?}"
    );
    let errs_set = parse_errs("s = {x + y | x in 0..2 | y in 0..2}\n");
    assert!(
        errs_set
            .iter()
            .any(|e| e.message.contains("multiple generators")),
        "expected multiple-generator diagnostic for set comp, got {errs_set:#?}"
    );

    // Both the canonical `if` filter and the legacy comma filter still parse.
    let sf = parse_ok("a = [x | x in 0..3 if x > 0]\nb = [x | x in 0..3, x > 0]\n");
    assert_eq!(sf.items.len(), 2);
}

#[test]
fn syn20_duplicate_and_misplaced_call_arguments_are_rejected() {
    let dup = parse_errs("x = f(a = 1, a = 2)\n");
    assert!(
        dup.iter()
            .any(|e| e.message.contains("duplicate named argument `a`")),
        "expected duplicate named argument error, got {dup:#?}"
    );
    let dup_using = parse_errs("x = f(using H = SHA256, H = SHA1)\n");
    assert!(
        dup_using
            .iter()
            .any(|e| e.message.contains("duplicate `using` override `H`")),
        "expected duplicate using error, got {dup_using:#?}"
    );
    let mixed = parse_errs("x = f(using H = SHA256, 1)\n");
    assert!(
        mixed
            .iter()
            .any(|e| e.message.contains("cannot be combined with arguments")),
        "expected using+args error, got {mixed:#?}"
    );
    let late = parse_errs("x = f(1, using H = SHA256)\n");
    assert!(
        late.iter()
            .any(|e| e.message.contains("must appear at the start")),
        "expected late-using error, got {late:#?}"
    );
    // Two-parenthesis `using` form remains valid.
    parse_ok("x = f(using H = SHA256)(a = 1)\n");
}

#[test]
fn syn22_quantum_binding_forms_are_rejected_explicitly() {
    for (src, kw) in [
        ("fn f():\n  x <- measure\n", "measure"),
        ("fn f(q):\n  x <- measure q\n", "measure"),
        ("fn f(q):\n  x <- query H(q)\n", "query"),
        ("fn f(q):\n  (a, b) <- measure_proj q in M\n", "measure_proj"),
        ("fn f(q):\n  let x <- measure q\n", "measure"),
    ] {
        let errs = parse_errs(src);
        assert!(
            errs.iter().any(|e| {
                e.message.contains("unsupported quantum binding")
                    && e.message.contains(kw)
                    && e.hint.as_deref().is_some_and(|h| h.contains("q_measure"))
            }),
            "expected explicit unsupported quantum binding error for `{src}`, got {errs:#?}"
        );
    }
    // Implemented q_measure(...) function calls still parse.
    parse_ok("test \"m\":\n  x = q_measure(q)\n");
}

#[test]
fn red06_caret_caret_is_rejected_in_favor_of_xor() {
    let errs = parse_errs("x = a ^^ b\n");
    assert!(!errs.is_empty(), "`^^` should no longer parse as bitwise XOR");
    parse_ok("x = a xor b\n");
}
