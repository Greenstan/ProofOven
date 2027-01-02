#![cfg(test)]
//! Regression tests for Spec 17 Wave W6-A2 (AST + Expr/Pattern/Stmt/Types Parser).

use proofoven_syntax::ast::{
    BinOp, Expr, LambdaBody, Pattern, PlaceStep, Stmt, TopDecl, TypeExpr,
};
use proofoven_syntax::{parse, parse_expr, ParseError, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("expected parse OK for:\n{src}\ngot: {e:#?}"))
}

fn parse_err(src: &str) -> Vec<ParseError> {
    parse(src)
        .err()
        .unwrap_or_else(|| panic!("expected parse error for:\n{src}"))
}

fn expr_ok(src: &str) -> Expr {
    parse_expr(src)
        .unwrap_or_else(|e| panic!("expected expr parse OK for `{src}`, got: {e:#?}"))
        .node
}

// ------------------------------------------------------------------
// 1. R5-CALC-01: Expr::Slice inclusive flag
// ------------------------------------------------------------------

#[test]
fn r5_calc_01_inclusive_slice_ast() {
    match expr_ok("xs[1..=2]") {
        Expr::Slice {
            start: Some(s),
            end: Some(e),
            inclusive,
            ..
        } => {
            assert!(inclusive);
            assert_eq!(s.node, Expr::Int(1));
            assert_eq!(e.node, Expr::Int(2));
        }
        other => panic!("expected inclusive Slice, got {other:?}"),
    }
    match expr_ok("xs[..=2]") {
        Expr::Slice {
            start: None,
            end: Some(e),
            inclusive,
            ..
        } => {
            assert!(inclusive);
            assert_eq!(e.node, Expr::Int(2));
        }
        other => panic!("expected leading inclusive Slice, got {other:?}"),
    }
    for (src, has_start, has_end) in [
        ("xs[1..2]", true, true),
        ("xs[..2]", false, true),
        ("xs[1..]", true, false),
        ("xs[..]", false, false),
    ] {
        match expr_ok(src) {
            Expr::Slice {
                start,
                end,
                inclusive,
                ..
            } => {
                assert!(!inclusive, "{src} must be exclusive");
                assert_eq!(start.is_some(), has_start, "{src} start mismatch");
                assert_eq!(end.is_some(), has_end, "{src} end mismatch");
            }
            other => panic!("expected Slice for {src}, got {other:?}"),
        }
    }
}

// ------------------------------------------------------------------
// 2. DS:EXT-GW5-225: Stmt::Sample / Stmt::Recv preserve `ty`
// ------------------------------------------------------------------

#[test]
fn ds_ext_gw5_225_sample_and_recv_preserve_ty() {
    let src = r#"
level L1
fn f(ch: Int) -> Bits(8):
  let p: Bits(8) <-$ Bits(128)
  let q: Bits(16) <- recv ch
  let r: Int <- ch
  u <-$ Bits(8)
  x: Bits(8) <-$ Bits(128)
  y: Bits(16) <- recv ch
  return p
"#;
    let sf = parse_ok(src);
    let TopDecl::Fn { body, .. } = &sf.items[1].node else {
        panic!("expected fn f");
    };
    assert!(matches!(
        &body[0].node,
        Stmt::Sample { ty: Some(TypeExpr::Bits(Some(w))), .. } if w.node == Expr::Int(8)
    ));
    assert!(matches!(
        &body[1].node,
        Stmt::Recv { ty: Some(TypeExpr::Bits(Some(w))), from_recv: true, .. } if w.node == Expr::Int(16)
    ));
    assert!(matches!(
        &body[2].node,
        Stmt::Recv { ty: Some(TypeExpr::Named { path, .. }), from_recv: false, .. } if path == &vec!["Int".to_string()]
    ));
    assert!(matches!(&body[3].node, Stmt::Sample { ty: None, .. }));
    assert!(matches!(
        &body[4].node,
        Stmt::Sample { ty: Some(TypeExpr::Bits(Some(w))), .. } if w.node == Expr::Int(8)
    ));
    assert!(matches!(
        &body[5].node,
        Stmt::Recv { ty: Some(TypeExpr::Bits(Some(w))), from_recv: true, .. } if w.node == Expr::Int(16)
    ));
}

// ------------------------------------------------------------------
// 3. AUD-SYN-01 / DS:EXT-GW5-207: structured Pattern::Place
// ------------------------------------------------------------------

#[test]
fn aud_syn_01_nested_place_targets() {
    let src = r#"
level L1
fn f(a: List, o: Int, i: Int, v: Int, c: Int, r: Int, m: List):
  a[0][1] = 7
  a[i].field = v
  o.inner.x = v
  m[c][r] += 1
  a[0] = 7
  o.f = v
  let b[0][1] = 7
  let d[i].f = v
"#;
    let sf = parse_ok(src);
    let TopDecl::Fn { body, .. } = &sf.items[1].node else {
        panic!("expected fn f");
    };
    assert!(matches!(
        &body[0].node,
        Stmt::Assign {
            pattern: Pattern::Place { root, steps },
            ..
        } if root == "a" && steps.len() == 2
            && matches!(&steps[0], PlaceStep::Index(e) if e.node == Expr::Int(0))
            && matches!(&steps[1], PlaceStep::Index(e) if e.node == Expr::Int(1))
    ));
    assert!(matches!(
        &body[1].node,
        Stmt::Assign {
            pattern: Pattern::Place { root, steps },
            ..
        } if root == "a" && steps.len() == 2
            && matches!(&steps[0], PlaceStep::Index(e) if e.node == Expr::Ident("i".to_string()))
            && matches!(&steps[1], PlaceStep::Field(f) if f == "field")
    ));
    assert!(matches!(
        &body[2].node,
        Stmt::Assign {
            pattern: Pattern::Place { root, steps },
            ..
        } if root == "o" && steps.len() == 2
            && matches!(&steps[0], PlaceStep::Field(f) if f == "inner")
            && matches!(&steps[1], PlaceStep::Field(f) if f == "x")
    ));
    assert!(matches!(
        &body[3].node,
        Stmt::Assign {
            pattern: Pattern::Place { root, steps },
            ..
        } if root == "m" && steps.len() == 2
    ));
    assert!(matches!(
        &body[4].node,
        Stmt::Assign {
            pattern: Pattern::Index { base, .. },
            ..
        } if base == "a"
    ));
    assert!(matches!(
        &body[5].node,
        Stmt::Assign {
            pattern: Pattern::Field { base, field },
            ..
        } if base == "o" && field == "f"
    ));
    assert!(matches!(
        &body[6].node,
        Stmt::Assign {
            pattern: Pattern::Place { root, steps },
            ..
        } if root == "b" && steps.len() == 2
    ));
    assert!(matches!(
        &body[7].node,
        Stmt::Assign {
            pattern: Pattern::Place { root, steps },
            ..
        } if root == "d" && steps.len() == 2
            && matches!(&steps[0], PlaceStep::Index(_))
            && matches!(&steps[1], PlaceStep::Field(f) if f == "f")
    ));
}

// ------------------------------------------------------------------
// 4. R2-CMP-01 / DS:EXT-GW5-208: qualified enum patterns
// ------------------------------------------------------------------

#[test]
fn r2_cmp_01_qualified_enum_patterns() {
    let src = r#"
level L1
fn f(e: Int) -> Int:
  match e:
    E.A(x, y) => x + y
    M.E.A(a, b) => a + b
    Auth.Deny => 0
    M.E.B => 1
"#;
    let sf = parse_ok(src);
    let TopDecl::Fn { body, .. } = &sf.items[1].node else {
        panic!("expected fn f");
    };
    let Stmt::Match { arms, .. } = &body[0].node else {
        panic!("expected match");
    };
    assert!(matches!(&arms[0].0, Pattern::Constructor { name, args } if name == "E.A" && args.len() == 2));
    assert!(matches!(&arms[1].0, Pattern::Constructor { name, args } if name == "M.E.A" && args.len() == 2));
    assert!(matches!(&arms[2].0, Pattern::Field { base, field } if base == "Auth" && field == "Deny"));
    assert!(matches!(&arms[3].0, Pattern::Field { base, field } if base == "M.E" && field == "B"));
}

// ------------------------------------------------------------------
// 5. DEEP-SYN-05: Param attrs preserved
// ------------------------------------------------------------------

#[test]
fn deep_syn_05_param_attrs_preserved() {
    let src = r#"
level L1
fn leaky(x: Bits(128) [secret], y: Bits(128) [ct, secret]) -> Int:
  return 0
"#;
    let sf = parse_ok(src);
    let TopDecl::Fn { params, .. } = &sf.items[1].node else {
        panic!("expected fn leaky");
    };
    assert_eq!(params[0].attrs.len(), 1);
    assert_eq!(params[0].attrs[0].name, "secret");
    assert_eq!(params[1].attrs.len(), 2);
    assert_eq!(params[1].attrs[0].name, "ct");
    assert_eq!(params[1].attrs[1].name, "secret");
}

// ------------------------------------------------------------------
// 6. DEEP-SYN-11: parenthesized bit literal index & no-space map literals
// ------------------------------------------------------------------

#[test]
fn deep_syn_11_bit_literal_index_and_map_literals() {
    for src in ["m[(0x3:4)]", "m[((0x3:4))]", "m[(0:8)]"] {
        match expr_ok(src) {
            Expr::Index { index, .. } => {
                assert!(
                    matches!(index.node, Expr::Bits { width: Some(_), .. }),
                    "expected Bits index for `{src}`, got {:?}",
                    index.node
                );
            }
            other => panic!("expected Index (not __bit_slice) for `{src}`, got {other:?}"),
        }
    }

    for src in [r#"hex"0102"[0:8]"#, "x[16:4]", "x[8:0]"] {
        match expr_ok(src) {
            Expr::Call { callee, args, .. } => {
                assert_eq!(callee.node, Expr::Ident("__bit_slice".to_string()), "{src}");
                assert_eq!(args.len(), 3, "{src}");
            }
            other => panic!("expected __bit_slice call for `{src}`, got {other:?}"),
        }
    }

    match expr_ok("{ 256:8, 1:0 }") {
        Expr::Map(pairs) => {
            assert_eq!(pairs.len(), 2);
            assert_eq!(pairs[0].0.node, Expr::Int(256));
            assert_eq!(pairs[0].1.node, Expr::Int(8));
            assert_eq!(pairs[1].0.node, Expr::Int(1));
            assert_eq!(pairs[1].1.node, Expr::Int(0));
        }
        other => panic!("expected Map for `{{ 256:8, 1:0 }}`, got {other:?}"),
    }

    match expr_ok("{ 0x3:4: 99 }") {
        Expr::Map(pairs) => {
            assert_eq!(pairs.len(), 1);
            assert!(matches!(
                &pairs[0].0.node,
                Expr::Bits { raw, width: Some(4) } if raw == "0x3"
            ));
            assert_eq!(pairs[0].1.node, Expr::Int(99));
        }
        other => panic!("expected Map with bit-literal key, got {other:?}"),
    }
}

// ------------------------------------------------------------------
// 7. AUD-SYN-02: multiline expressions inside braced blocks
// ------------------------------------------------------------------

#[test]
fn aud_syn_02_braced_multiline_expressions() {
    let src = r#"
level L1
fn f(a: List, s: Int) -> Int {
  x = [
    1,
    2
  ]
  y = {
    1: 2,
    3: 4
  }
  z = foo(
    1,
    2
  ).bar()
  w = a[
    1
    + 2
  ]
  u = Point {
    x:
      1
  }
  return (1
    + 2) + 3
}
"#;
    let sf = parse_ok(src);
    let TopDecl::Fn { body, .. } = &sf.items[1].node else {
        panic!("expected fn f");
    };
    assert_eq!(body.len(), 6);
}

// ------------------------------------------------------------------
// 8. AUD-SYN-03: contextual `using` call argument
// ------------------------------------------------------------------

#[test]
fn aud_syn_03_contextual_using_arg() {
    for src in ["f(using)", "f(using, 1)", "f(1, using)", "f(using + 1)"] {
        assert!(matches!(expr_ok(src), Expr::Call { using, .. } if using.is_empty()), "{src}");
    }
    match expr_ok("f(using = 1)") {
        Expr::Call { using, args, .. } => {
            assert!(using.is_empty());
            assert_eq!(args.len(), 1);
            assert_eq!(args[0].name.as_deref(), Some("using"));
        }
        other => panic!("expected named arg `using = 1`, got {other:?}"),
    }
    match expr_ok("f(using H = SHA256)(x = 1)") {
        Expr::Call { using, args, .. } => {
            assert_eq!(using.len(), 1);
            assert_eq!(args.len(), 1);
        }
        other => panic!("expected `using` override call, got {other:?}"),
    }
    assert!(parse_expr("f(1, using H = SHA256)").is_err());
}

// ------------------------------------------------------------------
// 9. AUD-SYN-71, AUD-SYN-72, R5-SYN-05, R5-SYN-06
// ------------------------------------------------------------------

#[test]
fn aud_syn_71_index_accepts_low_precedence_expressions() {
    assert!(matches!(
        expr_ok("m[x < y]"),
        Expr::Index { index, .. } if matches!(index.node, Expr::Binary { op: BinOp::Lt, .. })
    ));
    assert!(matches!(
        expr_ok("m[a and b]"),
        Expr::Index { index, .. } if matches!(index.node, Expr::Binary { op: BinOp::And, .. })
    ));
    assert!(matches!(
        expr_ok("m[if c then 0 else 1]"),
        Expr::Index { index, .. } if matches!(index.node, Expr::IfExpr { .. })
    ));
    assert!(matches!(
        expr_ok("m[{0: 1}]"),
        Expr::Index { index, .. } if matches!(index.node, Expr::Map(_))
    ));
    assert!(matches!(
        expr_ok("m[a[0..2]]"),
        Expr::Index { index, .. } if matches!(index.node, Expr::Slice { inclusive: false, .. })
    ));
}

#[test]
fn aud_syn_72_and_r5_syn_05_pipe_precedence() {
    // 3 |> dbl + 1 => (3 |> dbl) + 1
    assert!(matches!(
        expr_ok("3 |> dbl + 1"),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } if matches!(&lhs.node, Expr::Call { callee, args, .. } if callee.node == Expr::Ident("dbl".to_string()) && args.len() == 1)
            && rhs.node == Expr::Int(1)
    ));
    // 3 |> dbl(2) + 1 => (3 |> dbl(2)) + 1
    assert!(matches!(
        expr_ok("3 |> dbl(2) + 1"),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } if matches!(&lhs.node, Expr::Call { callee, args, .. } if callee.node == Expr::Ident("dbl".to_string()) && args.len() == 2)
            && rhs.node == Expr::Int(1)
    ));
    // x |> f(a) == y => (x |> f(a)) == y
    assert!(matches!(
        expr_ok("x |> f(a) == y"),
        Expr::Binary { op: BinOp::Eq, lhs, .. } if matches!(&lhs.node, Expr::Call { .. })
    ));
    // a |> f |> g => g(f(a))
    assert!(matches!(
        expr_ok("a |> f |> g"),
        Expr::Call { callee, args, .. }
            if callee.node == Expr::Ident("g".to_string())
                && matches!(&args[0].value.node, Expr::Call { callee: inner, .. } if inner.node == Expr::Ident("f".to_string()))
    ));
    // x |> xor(k) * m => x xor (k * m)
    assert!(matches!(
        expr_ok("x |> xor(k) * m"),
        Expr::Binary { op: BinOp::Xor, lhs, rhs }
            if lhs.node == Expr::Ident("x".to_string())
                && matches!(&rhs.node, Expr::Binary { op: BinOp::Mul, .. })
    ));
    // x |> xor(k) == y => (x xor k) == y
    assert!(matches!(
        expr_ok("x |> xor(k) == y"),
        Expr::Binary { op: BinOp::Eq, lhs, .. }
            if matches!(&lhs.node, Expr::Binary { op: BinOp::Xor, .. })
    ));
    // x |> xor(k) |> f => f(x xor k)
    assert!(matches!(
        expr_ok("x |> xor(k) |> f"),
        Expr::Call { callee, args, .. }
            if callee.node == Expr::Ident("f".to_string())
                && matches!(&args[0].value.node, Expr::Binary { op: BinOp::Xor, .. })
    ));
}

#[test]
fn r5_syn_06_match_and_lambda_braces() {
    let match_src = r#"
level L1
fn f(x: Int) -> Int:
  match x:
    0 => {0: 1, 2: 3}
    1 => {1, 2, 3}
    2 => {1}
    _ => { return 9 }
"#;
    let sf = parse_ok(match_src);
    let TopDecl::Fn { body, .. } = &sf.items[1].node else {
        panic!("expected fn f");
    };
    let Stmt::Match { arms, .. } = &body[0].node else {
        panic!("expected match");
    };
    assert!(matches!(&arms[0].1[0].node, Stmt::Expr(e) if matches!(&e.node, Expr::Map(_))));
    assert!(matches!(&arms[1].1[0].node, Stmt::Expr(e) if matches!(&e.node, Expr::Set(v) if v.len() == 3)));
    assert!(matches!(&arms[2].1[0].node, Stmt::Expr(e) if matches!(&e.node, Expr::Set(v) if v.len() == 1)));
    assert!(matches!(&arms[3].1[0].node, Stmt::Return(Some(_))));

    assert!(matches!(
        expr_ok("(n) => { if n > 0: return 1 else: return 0 }"),
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } if stmts.len() == 1
    ));
    assert!(matches!(
        expr_ok("(n) => { for i in 0..n: print(i) }"),
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } if stmts.len() == 1
    ));
    assert!(matches!(
        expr_ok("(n) => { n }"),
        Expr::Lambda { body: LambdaBody::Expr(e), .. } if matches!(&e.node, Expr::Set(v) if v.len() == 1)
    ));
    assert!(matches!(
        expr_ok("(n) => { if n > 0 then 1 else 0 }"),
        Expr::Lambda { body: LambdaBody::Expr(e), .. } if matches!(&e.node, Expr::Set(v) if v.len() == 1)
    ));
    assert!(matches!(
        expr_ok("(k, m) => { y = m xor k; return y }"),
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } if stmts.len() == 2
    ));
    assert!(matches!(
        expr_ok("(n) => {}"),
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } if stmts.is_empty()
    ));
}

// ------------------------------------------------------------------
// 10. R2-SEC-06: deep nesting emits E_SYN_NESTING_LIMIT without stack overflow
// ------------------------------------------------------------------

#[test]
fn r2_sec_06_deep_nesting_guards() {
    let n = 10_000;
    let cases = [
        format!("{}1{}", "(".repeat(n), ")".repeat(n)),
        format!("{}1{}", "[".repeat(n), "]".repeat(n)),
        format!("{}1", "-".repeat(n)),
        format!("{}1{}", "{".repeat(n), "}".repeat(n)),
    ];
    for expr_src in &cases {
        let errs = parse_expr(expr_src).expect_err("deep expr must hit nesting limit");
        assert!(
            errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
            "expected E_SYN_NESTING_LIMIT, got {errs:#?}"
        );
    }

    let mut elif_src = String::from("level L1\nfn f(x: Bool) -> Int:\n  if x: return 0\n");
    for _ in 0..400 {
        elif_src.push_str("  else if x: return 1\n");
    }
    let errs = parse_err(&elif_src);
    assert!(
        errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for else-if chain, got {errs:#?}"
    );

    let ty_src = format!(
        "level L1\nfn f(x: {}Int{}) -> Int:\n  return 0\n",
        "(".repeat(400),
        ")".repeat(400)
    );
    let ty_errs = parse_err(&ty_src);
    assert!(
        ty_errs.iter().any(|e| e.code == "E_SYN_NESTING_LIMIT"),
        "expected E_SYN_NESTING_LIMIT for deep type, got {ty_errs:#?}"
    );
}
