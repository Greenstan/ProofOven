use proofoven_syntax::ast::{BinOp, CallArg, Expr, Pattern, Spanned, Stmt, TopDecl, UnaryOp};
use proofoven_syntax::{format_source, parse, parse_expr};

/// Helper to compare two expressions structurally ignoring spans.
fn expr_eq_ignoring_spans(a: &Spanned<Expr>, b: &Spanned<Expr>) -> bool {
    match (&a.node, &b.node) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::BigInt(x), Expr::BigInt(y)) => x == y,
        (Expr::Float(x), Expr::Float(y)) => x == y,
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Str(x), Expr::Str(y)) => x == y,
        (
            Expr::Bits { raw: r1, width: w1 },
            Expr::Bits { raw: r2, width: w2 },
        ) => r1 == r2 && w1 == w2,
        (Expr::Ident(x), Expr::Ident(y)) => x == y,
        (
            Expr::Unary { op: op1, expr: e1 },
            Expr::Unary { op: op2, expr: e2 },
        ) => op1 == op2 && expr_eq_ignoring_spans(e1, e2),
        (
            Expr::Binary {
                op: op1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: op2,
                lhs: l2,
                rhs: r2,
            },
        ) => op1 == op2 && expr_eq_ignoring_spans(l1, l2) && expr_eq_ignoring_spans(r1, r2),
        (
            Expr::Call {
                callee: c1,
                using: u1,
                args: a1,
            },
            Expr::Call {
                callee: c2,
                using: u2,
                args: a2,
            },
        ) => {
            expr_eq_ignoring_spans(c1, c2)
                && u1.len() == u2.len()
                && u1
                    .iter()
                    .zip(u2)
                    .all(|((k1, v1), (k2, v2))| k1 == k2 && expr_eq_ignoring_spans(v1, v2))
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| {
                    x.name == y.name && expr_eq_ignoring_spans(&x.value, &y.value)
                })
        }
        (
            Expr::Field { base: b1, field: f1 },
            Expr::Field { base: b2, field: f2 },
        ) => f1 == f2 && expr_eq_ignoring_spans(b1, b2),
        (
            Expr::Index { base: b1, index: i1 },
            Expr::Index { base: b2, index: i2 },
        ) => expr_eq_ignoring_spans(b1, b2) && expr_eq_ignoring_spans(i1, i2),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 1. Scheme declarations: `is Kind`, shorthand methods, aliases, members
// ---------------------------------------------------------------------------

#[test]
fn scheme_is_kind_shorthand_methods_aliases_and_all_members() {
    let src = r#"
scheme MyShift is SymEnc:
  const ALPHABET = 26
  type Letter = Z_26

  keygen() -> Z_26:
    k <-$ Z_26
    return k

  @roles(msg = "pt", key = "k")
  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return [ (c + k) % ALPHABET | c in pt ]

  @one_way
  decrypt = encrypt^-1

  fn helper(x: Int) -> Int:
    return x + 1

  test "basic shift":
    assert(encrypt([0, 1], 3) == [3, 4])

  property "roundtrip"(trials = 64):
    k <-$ Z_26
    assert(k == k)
"#;

    let sf = parse(src).expect("MyShift scheme must parse cleanly");
    assert_eq!(sf.items.len(), 1);
    match &sf.items[0].node {
        TopDecl::Scheme {
            name,
            params,
            kinds,
            bounds,
            body,
            ..
        } => {
            assert_eq!(name, "MyShift");
            assert!(params.is_empty());
            assert_eq!(kinds, &vec!["SymEnc".to_string()]);
            assert!(bounds.is_empty());
            assert_eq!(body.len(), 8);

            assert!(matches!(&body[0].node, TopDecl::Const { name, .. } if name == "ALPHABET"));
            assert!(matches!(&body[1].node, TopDecl::TypeAlias { name, .. } if name == "Letter"));

            // Shorthand `keygen() -> Z_26:` desugars to TopDecl::Fn
            match &body[2].node {
                TopDecl::Fn {
                    name,
                    params,
                    ret,
                    decreases,
                    body,
                    ..
                } => {
                    assert_eq!(name, "keygen");
                    assert!(params.is_empty());
                    assert!(ret.is_some());
                    assert!(decreases.is_none());
                    assert_eq!(body.len(), 2);
                }
                other => panic!("expected desugared Fn for keygen, got {other:?}"),
            }

            // Shorthand `encrypt(...)` with leading `@roles(...)`
            match &body[3].node {
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    ret,
                    ..
                } => {
                    assert_eq!(name, "encrypt");
                    assert_eq!(attrs.len(), 1);
                    assert_eq!(attrs[0].name, "roles");
                    assert_eq!(params.len(), 2);
                    assert!(ret.is_some());
                }
                other => panic!("expected desugared Fn for encrypt, got {other:?}"),
            }

            // Alias `decrypt = encrypt^-1` with leading `@one_way`
            match &body[4].node {
                TopDecl::SchemeAlias { attrs, name, value } => {
                    assert_eq!(attrs.len(), 1);
                    assert_eq!(attrs[0].name, "one_way");
                    assert_eq!(name, "decrypt");
                    match &value.node {
                        Expr::Unary {
                            op: UnaryOp::Inv,
                            expr,
                        } => assert_eq!(expr.node, Expr::Ident("encrypt".to_string())),
                        other => panic!("expected Unary(Inv, Ident(encrypt)), got {other:?}"),
                    }
                }
                other => panic!("expected SchemeAlias for decrypt, got {other:?}"),
            }

            assert!(matches!(&body[5].node, TopDecl::Fn { name, .. } if name == "helper"));
            assert!(matches!(&body[6].node, TopDecl::Test { name, .. } if name == "basic shift"));
            assert!(
                matches!(&body[7].node, TopDecl::Property { name, trials: 64, .. } if name == "roundtrip")
            );
        }
        other => panic!("expected TopDecl::Scheme, got {other:?}"),
    }
}

#[test]
fn scheme_braced_shorthand_and_multi_kind_is_symenc_plus_aead() {
    let src = r#"
scheme MyAead(tag_len: Int = 16) is SymEnc + Aead {
  const NONCE_LEN = 12
  keygen() -> Bits(128) {
    k <-$ Bits(128)
    return k
  }
  encrypt(pt: Bits(128), k: Bits(128), nonce: Bits(96)) -> Bits(128) {
    return pt xor k
  }
  decrypt = encrypt^-1
}

scheme MyUpperAead is SymEnc + AEAD:
  encrypt(m, k): return m
  decrypt = encrypt^-1

scheme MisspelledMethodNameIsStillValidShorthand:
  encrpyt(x: Int) -> Int:
    return x
"#;

    let sf = parse(src).expect("braced multi-kind scheme must parse cleanly");
    assert_eq!(sf.items.len(), 3);

    match &sf.items[0].node {
        TopDecl::Scheme {
            name,
            params,
            kinds,
            bounds,
            body,
            ..
        } => {
            assert_eq!(name, "MyAead");
            assert_eq!(params.len(), 1);
            assert_eq!(kinds, &vec!["SymEnc".to_string(), "Aead".to_string()]);
            assert!(bounds.is_empty());
            assert_eq!(body.len(), 4);
            assert!(matches!(&body[0].node, TopDecl::Const { name, .. } if name == "NONCE_LEN"));
            assert!(matches!(&body[1].node, TopDecl::Fn { name, .. } if name == "keygen"));
            assert!(matches!(&body[2].node, TopDecl::Fn { name, .. } if name == "encrypt"));
            assert!(matches!(&body[3].node, TopDecl::SchemeAlias { name, .. } if name == "decrypt"));
        }
        other => panic!("expected TopDecl::Scheme, got {other:?}"),
    }

    match &sf.items[1].node {
        TopDecl::Scheme { kinds, .. } => {
            assert_eq!(kinds, &vec!["SymEnc".to_string(), "AEAD".to_string()]);
        }
        other => panic!("expected TopDecl::Scheme, got {other:?}"),
    }

    match &sf.items[2].node {
        TopDecl::Scheme { body, .. } => {
            assert_eq!(body.len(), 1);
            assert!(matches!(&body[0].node, TopDecl::Fn { name, .. } if name == "encrpyt"));
        }
        other => panic!("expected TopDecl::Scheme, got {other:?}"),
    }
}

#[test]
fn scheme_all_builtin_kinds_and_legacy_colon_bounds() {
    let src = r#"
scheme S1 is SymEnc:
  encrypt(m, k): return m
scheme S2 is PKE:
  keygen(): return (0, 0)
scheme S3 is KEM:
  keygen(): return (0, 0)
scheme S4 is Sig:
  sign(sk, m): return m
scheme S5 is MAC:
  tag(k, m): return m
scheme S6 is Hash:
  hash(m): return m
scheme S7 is Codec:
  encode(x): return x
scheme LegacySym: SymEnc:
  fn encrypt(m, k): return m
scheme LegacyMulti: SymEnc + AEAD:
  fn encrypt(m, k): return m
"#;

    let sf = parse(src).expect("all built-in scheme kinds and legacy bounds must parse");
    assert_eq!(sf.items.len(), 9);

    match &sf.items[7].node {
        TopDecl::Scheme {
            name,
            kinds,
            bounds,
            ..
        } => {
            assert_eq!(name, "LegacySym");
            assert!(kinds.is_empty());
            assert_eq!(bounds, &vec!["SymEnc".to_string()]);
        }
        other => panic!("expected legacy Scheme, got {other:?}"),
    }
    match &sf.items[8].node {
        TopDecl::Scheme {
            name,
            kinds,
            bounds,
            ..
        } => {
            assert_eq!(name, "LegacyMulti");
            assert!(kinds.is_empty());
            assert_eq!(bounds, &vec!["SymEnc".to_string(), "AEAD".to_string()]);
        }
        other => panic!("expected legacy multi-bound Scheme, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 2. Contextual `is` stays usable as an ordinary identifier everywhere else
// ---------------------------------------------------------------------------

#[test]
fn contextual_is_remains_normal_identifier_outside_scheme_heads() {
    let src = r#"
is = 42
fn check(is: Int, obj) -> Int:
  y = is + 1
  z = obj.is
  return y + z
fn is(x: Int) -> Int:
  return x * 2
scheme S:
  is(x: Int) -> Int:
    return x
  val = is(1)
"#;

    let sf = parse(src).expect("contextual `is` must work as ordinary identifier");
    assert_eq!(sf.items.len(), 4);
    assert!(matches!(
        &sf.items[0].node,
        TopDecl::Stmt(Stmt::Assign {
            pattern: Pattern::Ident(name),
            ..
        }) if name == "is"
    ));
    assert!(matches!(&sf.items[2].node, TopDecl::Fn { name, .. } if name == "is"));
}

// ---------------------------------------------------------------------------
// 3. Unknown scheme kinds -> E_SCHEME_UNKNOWN_KIND + Levenshtein did-you-mean
// ---------------------------------------------------------------------------

#[test]
fn unknown_scheme_kind_emits_error_with_did_you_mean_and_recovers() {
    // Typo `SymEn` -> suggests `SymEnc`
    let src_typo = "scheme Bad is SymEn:\n  encrypt(m, k): return m\n";
    let errs = parse(src_typo).expect_err("unknown kind `SymEn` must fail");
    assert_eq!(errs.len(), 1, "expected clean single error, got: {errs:#?}");
    assert_eq!(errs[0].code, "E_SCHEME_UNKNOWN_KIND");
    assert_eq!(errs[0].span.start, src_typo.find("SymEn").unwrap());
    assert_eq!(errs[0].span.end, src_typo.find("SymEn").unwrap() + "SymEn".len());
    let hint = errs[0].hint.as_deref().unwrap_or("");
    assert!(
        hint.contains("did you mean 'SymEnc'"),
        "expected did-you-mean 'SymEnc', got: {hint:?}"
    );

    // Lowercase `symenc` -> suggests `SymEnc`
    let errs_case = parse("scheme Bad is symenc:\n  encrypt(m, k): return m\n")
        .expect_err("lowercase `symenc` must fail");
    assert_eq!(errs_case[0].code, "E_SCHEME_UNKNOWN_KIND");
    assert!(
        errs_case[0]
            .hint
            .as_deref()
            .unwrap_or("")
            .contains("did you mean 'SymEnc'")
    );

    // Typo `Hsh` -> suggests `Hash`
    let errs_hsh = parse("scheme Bad is Hsh:\n  hash(m): return m\n")
        .expect_err("`Hsh` must fail");
    assert_eq!(errs_hsh[0].code, "E_SCHEME_UNKNOWN_KIND");
    assert!(
        errs_hsh[0]
            .hint
            .as_deref()
            .unwrap_or("")
            .contains("did you mean 'Hash'")
    );

    // Unrelated `Foo` -> E_SCHEME_UNKNOWN_KIND listing valid kinds
    let src_foo = "scheme Bad is Foo:\n  encrypt(m, k): return m\n";
    let errs_foo = parse(src_foo).expect_err("`Foo` must fail");
    assert_eq!(errs_foo.len(), 1);
    assert_eq!(errs_foo[0].code, "E_SCHEME_UNKNOWN_KIND");
    assert_eq!(errs_foo[0].span.start, src_foo.find("Foo").unwrap());
    assert_eq!(errs_foo[0].span.end, src_foo.find("Foo").unwrap() + 3);
    assert!(
        errs_foo[0]
            .hint
            .as_deref()
            .unwrap_or("")
            .contains("SymEnc")
    );

    // Legacy `: PrimeOrderGroup(lambda):` -> E_SCHEME_UNKNOWN_KIND at kind span
    let src_legacy = "scheme Bad : PrimeOrderGroup(lambda):\n  fn bar() -> Int:\n    return 1\n";
    let errs_legacy = parse(src_legacy).expect_err("legacy unknown bound must fail");
    assert_eq!(errs_legacy.len(), 1, "expected clean recovery, got: {errs_legacy:#?}");
    assert_eq!(errs_legacy[0].code, "E_SCHEME_UNKNOWN_KIND");
    assert_eq!(
        errs_legacy[0].span.start,
        src_legacy.find("PrimeOrderGroup(lambda)").unwrap()
    );
    assert_eq!(
        errs_legacy[0].span.end,
        src_legacy.find("PrimeOrderGroup(lambda)").unwrap() + "PrimeOrderGroup(lambda)".len()
    );

    // Multi-kind with one valid and one invalid kind
    let errs_multi = parse("scheme Bad is SymEnc + Code:\n  encrypt(m, k): return m\n")
        .expect_err("second invalid kind must fail");
    assert_eq!(errs_multi.len(), 1);
    assert_eq!(errs_multi[0].code, "E_SCHEME_UNKNOWN_KIND");
    assert!(
        errs_multi[0]
            .hint
            .as_deref()
            .unwrap_or("")
            .contains("did you mean 'Codec'")
    );
}

// ---------------------------------------------------------------------------
// 4. Invalid scheme members -> E_SCHEME_INVALID_MEMBER & clean recovery
// ---------------------------------------------------------------------------

#[test]
fn invalid_scheme_members_emit_e_scheme_invalid_member_without_hanging() {
    let cases = [
        // Non-member declaration inside scheme
        "scheme S:\n  protocol P:\n    party A:\n      x = 1\n  fn ok(x): return x\n",
        "scheme S:\n  game G:\n    x = 1\n  fn ok(x): return x\n",
        // Non-identifier LHS before `=`
        "scheme S:\n  a.b = 1\n  fn ok(x): return x\n",
        "scheme S:\n  a[0] = 1\n  fn ok(x): return x\n",
        "scheme S:\n  (a, b) = c\n  fn ok(x): return x\n",
        // Bare expressions and statements
        "scheme S:\n  x + 1\n  fn ok(x): return x\n",
        "scheme S:\n  foo(1, 2)\n  fn ok(x): return x\n",
        "scheme S:\n  return 1\n  fn ok(x): return x\n",
        // Two members on one line without `;`
        "scheme S:\n  a = 1 b = 2\n  fn ok(x): return x\n",
        "scheme S { a = 1 b = 2 }\n",
        "scheme S: a = 1 b = 2\n",
        // Braced invalid member followed by valid member
        "scheme S {\n  protocol P { x = 1 }\n  encrypt(m, k) { return m + k }\n}\n",
    ];

    for src in cases {
        let errs = parse(src)
            .expect_err(&format!("expected E_SCHEME_INVALID_MEMBER for:\n{src}"));
        assert!(
            errs.iter().any(|e| e.code == "E_SCHEME_INVALID_MEMBER"),
            "expected E_SCHEME_INVALID_MEMBER for:\n{src}\ngot: {errs:#?}"
        );
    }

    // Semicolon-separated members on one line ARE valid
    let sf = parse("scheme S { a = 1; b = 2 }\n").expect("semicolon-separated members are valid");
    match &sf.items[0].node {
        TopDecl::Scheme { body, .. } => assert_eq!(body.len(), 2),
        other => panic!("expected Scheme, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 5. Postfix `^-1` (SYN-23 / D7) golden AST precedence tests
// ---------------------------------------------------------------------------

#[test]
fn postfix_inverse_golden_ast_and_precedence() {
    // f^-1(x) == (f^-1)(x) -> Call { callee: Unary(Inv, Ident("f")), args: [x] }
    let e_call = parse_expr("f^-1(x)").expect("f^-1(x) must parse");
    let e_paren_call = parse_expr("(f^-1)(x)").expect("(f^-1)(x) must parse");
    assert!(
        expr_eq_ignoring_spans(&e_call, &e_paren_call),
        "f^-1(x) and (f^-1)(x) must produce identical ASTs:\n  left:  {e_call:#?}\n  right: {e_paren_call:#?}"
    );
    match &e_call.node {
        Expr::Call { callee, args, .. } => {
            assert!(matches!(
                &callee.node,
                Expr::Unary {
                    op: UnaryOp::Inv,
                    expr
                } if matches!(&expr.node, Expr::Ident(s) if s == "f")
            ));
            assert_eq!(args.len(), 1);
            assert!(matches!(
                args[0],
                CallArg {
                    name: None,
                    value: Spanned {
                        node: Expr::Ident(ref s),
                        ..
                    }
                } if s == "x"
            ));
        }
        other => panic!("expected Call(Inv(f), [x]), got {other:#?}"),
    }

    // x^-1 * y -> Binary(Mul, Unary(Inv, Ident("x")), Ident("y"))
    let e_mul = parse_expr("x^-1 * y").expect("x^-1 * y must parse");
    match &e_mul.node {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            assert!(matches!(
                &lhs.node,
                Expr::Unary {
                    op: UnaryOp::Inv,
                    expr
                } if matches!(&expr.node, Expr::Ident(s) if s == "x")
            ));
            assert_eq!(rhs.node, Expr::Ident("y".to_string()));
        }
        other => panic!("expected Mul(Inv(x), y), got {other:#?}"),
    }

    // -x^-1 -> Unary(Neg, Unary(Inv, Ident("x")))
    let e_neg = parse_expr("-x^-1").expect("-x^-1 must parse");
    match &e_neg.node {
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => match &expr.node {
            Expr::Unary {
                op: UnaryOp::Inv,
                expr: inner,
            } => assert_eq!(inner.node, Expr::Ident("x".to_string())),
            other => panic!("expected inner Inv(x), got {other:#?}"),
        },
        other => panic!("expected Neg(Inv(x)), got {other:#?}"),
    }

    // (-x)^-1 -> Unary(Inv, Unary(Neg, Ident("x")))
    let e_paren_neg = parse_expr("(-x)^-1").expect("(-x)^-1 must parse");
    assert!(matches!(
        &e_paren_neg.node,
        Expr::Unary {
            op: UnaryOp::Inv,
            expr
        } if matches!(
            &expr.node,
            Expr::Unary {
                op: UnaryOp::Neg,
                expr: inner
            } if matches!(&inner.node, Expr::Ident(s) if s == "x")
        )
    ));

    // x ^ -2 -> Binary(Pow, Ident("x"), Unary(Neg, Int(2)))
    let e_pow2 = parse_expr("x ^ -2").expect("x ^ -2 must parse");
    match &e_pow2.node {
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            assert_eq!(lhs.node, Expr::Ident("x".to_string()));
            assert!(matches!(
                &rhs.node,
                Expr::Unary {
                    op: UnaryOp::Neg,
                    expr
                } if expr.node == Expr::Int(2)
            ));
        }
        other => panic!("expected Pow(x, Neg(2)), got {other:#?}"),
    }

    // 2^-128 -> Binary(Pow, Int(2), Unary(Neg, Int(128)))
    let e_pow128 = parse_expr("2^-128").expect("2^-128 must parse");
    assert!(matches!(
        &e_pow128.node,
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs
        } if lhs.node == Expr::Int(2)
            && matches!(&rhs.node, Expr::Unary { op: UnaryOp::Neg, expr } if expr.node == Expr::Int(128))
    ));

    // x^-1:8 (bit-width literal) -> Binary(Pow, Ident("x"), Unary(Neg, Bits("1", Some(8))))
    let e_bits = parse_expr("x^-1:8").expect("x^-1:8 must parse as Pow with bit literal");
    assert!(matches!(
        &e_bits.node,
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs
        } if lhs.node == Expr::Ident("x".to_string())
            && matches!(
                &rhs.node,
                Expr::Unary { op: UnaryOp::Neg, expr }
                    if matches!(&expr.node, Expr::Bits { raw, width: Some(8) } if raw == "1")
            )
    ));

    // (c1 ^ sk)^-1 -> Unary(Inv, Binary(Pow, c1, sk))
    let e_elgamal = parse_expr("(c1 ^ sk)^-1").expect("(c1 ^ sk)^-1 must parse");
    match &e_elgamal.node {
        Expr::Unary {
            op: UnaryOp::Inv,
            expr,
        } => match &expr.node {
            Expr::Binary {
                op: BinOp::Pow,
                lhs,
                rhs,
            } => {
                assert_eq!(lhs.node, Expr::Ident("c1".to_string()));
                assert_eq!(rhs.node, Expr::Ident("sk".to_string()));
            }
            other => panic!("expected Pow(c1, sk), got {other:#?}"),
        },
        other => panic!("expected Inv(Pow(c1, sk)), got {other:#?}"),
    }

    // MyShift.encrypt^-1(ct, k) -> Call { callee: Unary(Inv, Field(MyShift, "encrypt")), args: [ct, k] }
    let e_method =
        parse_expr("MyShift.encrypt^-1(ct, k)").expect("MyShift.encrypt^-1(ct, k) must parse");
    match &e_method.node {
        Expr::Call { callee, args, .. } => {
            match &callee.node {
                Expr::Unary {
                    op: UnaryOp::Inv,
                    expr,
                } => match &expr.node {
                    Expr::Field { base, field } => {
                        assert_eq!(base.node, Expr::Ident("MyShift".to_string()));
                        assert_eq!(field, "encrypt");
                    }
                    other => panic!("expected Field(MyShift, encrypt), got {other:#?}"),
                },
                other => panic!("expected Inv(Field(..)), got {other:#?}"),
            }
            assert_eq!(args.len(), 2);
            assert_eq!(args[0].value.node, Expr::Ident("ct".to_string()));
            assert_eq!(args[1].value.node, Expr::Ident("k".to_string()));
        }
        other => panic!("expected Call, got {other:#?}"),
    }

    // Spacing equivalence: `a^-1`, `a ^ -1`, `a ^ - 1`
    let e_tight = parse_expr("a^-1").expect("a^-1 must parse");
    let e_spaced = parse_expr("a ^ -1").expect("a ^ -1 must parse");
    let e_wide = parse_expr("a ^ - 1").expect("a ^ - 1 must parse");
    assert!(expr_eq_ignoring_spans(&e_tight, &e_spaced));
    assert!(expr_eq_ignoring_spans(&e_tight, &e_wide));

    // Double inverse `a^-1^-1` and right-assoc `2 ^ 3 ^ -1`
    let e_double = parse_expr("a^-1^-1").expect("a^-1^-1 must parse");
    assert!(matches!(
        &e_double.node,
        Expr::Unary {
            op: UnaryOp::Inv,
            expr
        } if matches!(&expr.node, Expr::Unary { op: UnaryOp::Inv, .. })
    ));

    let e_rassoc = parse_expr("2 ^ 3 ^ -1").expect("2 ^ 3 ^ -1 must parse");
    assert!(matches!(
        &e_rassoc.node,
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs
        } if lhs.node == Expr::Int(2)
            && matches!(&rhs.node, Expr::Unary { op: UnaryOp::Inv, expr } if expr.node == Expr::Int(3))
    ));

    // Map literal with `a^-1` key followed by `: 2`
    let e_map = parse_expr("{ a^-1: 2 }").expect("map literal with a^-1 key must parse");
    assert!(matches!(&e_map.node, Expr::Map(entries) if entries.len() == 1));
}

// ---------------------------------------------------------------------------
// 6. Token-based `fmt.rs` rewrite of legacy `scheme X: Kind:` -> `scheme X is Kind:`
// ---------------------------------------------------------------------------

#[test]
fn fmt_rewrites_legacy_scheme_headers_via_tokens_and_preserves_styles_comments_strings() {
    let src = r#"// scheme CommentOnly: SymEnc:
/* scheme BlockComment: PKE: */
const DOC = "scheme InString: SymEnc:"

scheme LegacyFn: SymEnc:
  fn encrypt(pt: Int, k: Int) -> Int:
    return pt + k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct - k

scheme LegacyParams(n: Int = 26) : SymEnc + Aead:
  keygen() -> Z_26:
    k <-$ Z_26
    return k
  encrypt(pt: Z_26, k: Z_26) -> Z_26:
    return (pt + k) % n
  decrypt = encrypt^-1

module Nested:
  scheme Braced: Codec {
    encode(x: Int) -> Int { return x }
    decode = encode^-1
  }

scheme CommentBetween /* c1 */ : /* c2 */ Hash:
  hash(m): return m

fn untouched_param(scheme: Int) -> Int:
  return scheme
"#;

    let formatted = format_source(src).expect("format_source must succeed");

    // Comments and string literals are completely untouched!
    assert!(formatted.contains("// scheme CommentOnly: SymEnc:"));
    assert!(formatted.contains("/* scheme BlockComment: PKE: */"));
    assert!(formatted.contains("const DOC = \"scheme InString: SymEnc:\""));

    // Legacy headers rewritten to `is`
    assert!(formatted.contains("scheme LegacyFn is SymEnc:"));
    assert!(formatted.contains("scheme LegacyParams(n: Int = 26) is SymEnc + Aead:"));
    assert!(formatted.contains("scheme Braced is Codec {"));
    assert!(formatted.contains("scheme CommentBetween /* c1 */ is /* c2 */ Hash:"));

    // Both `fn` style and shorthand style are preserved verbatim!
    assert!(formatted.contains("  fn encrypt(pt: Int, k: Int) -> Int:"));
    assert!(formatted.contains("  keygen() -> Z_26:"));
    assert!(formatted.contains("  encrypt(pt: Z_26, k: Z_26) -> Z_26:"));
    assert!(formatted.contains("  decrypt = encrypt^-1"));
    assert!(formatted.contains("    encode(x: Int) -> Int { return x }"));

    // Parameter named `scheme` is untouched
    assert!(formatted.contains("fn untouched_param(scheme: Int) -> Int:"));

    // Formatted output parses cleanly and formatting is idempotent
    let _ = parse(&formatted).expect("formatted output must parse cleanly");
    let formatted_twice = format_source(&formatted).expect("second format must succeed");
    assert_eq!(formatted, formatted_twice, "format_source must be idempotent");
}

// ---------------------------------------------------------------------------
// 7. Corpus check: all legitimate .oven files parse cleanly
// ---------------------------------------------------------------------------

#[test]
fn corpus_oven_files_parse_cleanly_with_wave3_scheme_and_inv() {
    use std::path::{Path, PathBuf};

    fn collect_oven_files(dir: &Path, exclude_audit: bool, out: &mut Vec<PathBuf>) {
        if !dir.exists() {
            return;
        }
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                if exclude_audit
                    && matches!(
                        path.file_name().and_then(|n| n.to_str()),
                        Some("audit" | "must_fail" | "negative" | "invalid")
                    )
                {
                    continue;
                }
                collect_oven_files(&path, exclude_audit, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("oven") {
                out.push(path);
            }
        }
    }

    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .expect("repo root");

    let mut files = Vec::new();
    collect_oven_files(&repo_root.join("tests"), true, &mut files);
    collect_oven_files(&repo_root.join("benchmarks"), false, &mut files);
    collect_oven_files(
        &repo_root.join("compiler/crates/proofoven-eval/stdlib"),
        false,
        &mut files,
    );
    files.sort();
    assert!(!files.is_empty(), "expected corpus .oven files");

    let mut failures = Vec::new();
    for path in &files {
        let src = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        if let Err(errs) = parse(&src) {
            let rel = path.strip_prefix(repo_root).unwrap_or(path);
            failures.push((rel.display().to_string(), errs));
        }
    }

    if !failures.is_empty() {
        let mut report = format!(
            "{} / {} corpus .oven files failed parsing:\n",
            failures.len(),
            files.len()
        );
        for (rel, errs) in &failures {
            report.push_str(&format!("\n--- {rel} ({} errors) ---\n", errs.len()));
            for e in errs.iter().take(5) {
                report.push_str(&format!(
                    "  [{}] line {}:{} — {}\n",
                    e.code, e.span.line, e.span.col, e.message
                ));
            }
        }
        panic!("{report}");
    }
}
