use proofoven_ir::{lower_and_check, DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_syntax::{
    BinOp, CallArg, Expr, Level, Param, SourceFile, Span, Spanned, Stmt, TopDecl, TypeExpr, UnaryOp,
};

fn check_src(src: &str) -> proofoven_ir::CompileResult {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|e| panic!("failed to parse test snippet:\n{src}\nerrors: {e:?}"));
    lower_and_check(ast)
}

fn diag_codes(diags: &[DiagnosticEnvelope]) -> Vec<&str> {
    diags.iter().map(|d| d.code.as_str()).collect()
}

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::new(node, Span::default())
}

// ---------------------------------------------------------------------------
// 1. Two colliding schemes: distinct lowered items + scoped name resolution
// ---------------------------------------------------------------------------

#[test]
fn colliding_schemes_lower_with_distinct_display_names_and_do_not_leak_bare_names() {
    let src = r#"
level L1

scheme MyShift:
  fn encrypt(pt: Int, k: Int) -> Int:
    return (pt + k) % 26
  fn decrypt(ct: Int, k: Int) -> Int:
    return (ct - k + 26) % 26

scheme MyRot:
  fn encrypt(pt: Int, k: Int) -> Int:
    return (pt + 1) % 26

test "qualified calls resolve":
  c1 = MyShift.encrypt(10, 3)
  c2 = MyRot.encrypt(10, 3)
  assert(c1 != c2)
"#;

    let res = check_src(src);
    let alglatq_names: Vec<&str> = res
        .ir
        .alglatq_items
        .iter()
        .map(|i| i.name.as_str())
        .collect();
    assert!(
        alglatq_names.contains(&"MyShift.encrypt"),
        "expected MyShift.encrypt in alglatq_items, got: {alglatq_names:?}"
    );
    assert!(
        alglatq_names.contains(&"MyShift.decrypt"),
        "expected MyShift.decrypt in alglatq_items, got: {alglatq_names:?}"
    );
    assert!(
        alglatq_names.contains(&"MyRot.encrypt"),
        "expected MyRot.encrypt in alglatq_items, got: {alglatq_names:?}"
    );
    assert!(
        alglatq_names.iter().all(|n| !n.contains("__q__")),
        "user-facing IR names must never expose raw __q__ mangling: {alglatq_names:?}"
    );

    let undef: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_NAME_UNDEFINED")
        .collect();
    assert!(
        undef.is_empty(),
        "qualified MyShift.encrypt / MyRot.encrypt must not produce E_NAME_UNDEFINED, got: {undef:?}"
    );

    // Calling bare `encrypt` at top-level or in a test must emit E_NAME_UNDEFINED at L1+.
    let leaky_src = r#"
level L1

scheme MyShift:
  fn encrypt(pt: Int, k: Int) -> Int:
    return (pt + k) % 26

x = encrypt(10, 3)
"#;
    let leaky_res = check_src(leaky_src);
    assert!(
        leaky_res
            .diagnostics
            .iter()
            .any(|d| d.code == "E_NAME_UNDEFINED" && d.message.contains("encrypt")),
        "bare `encrypt` at top-level must emit E_NAME_UNDEFINED, got: {:?}",
        leaky_res.diagnostics
    );
}

#[test]
fn bitword_items_in_schemes_and_modules_use_qualified_display_names() {
    let src = r#"
level L1

module CryptoMod:
  scheme S1:
    @constant_time
    fn encrypt(x: Bits(8), k: Bits(8)) -> Bits(8):
      return x xor k
  scheme S2:
    @constant_time
    fn encrypt(x: Bits(8), k: Bits(8)) -> Bits(8):
      return x xor k
"#;
    let res = check_src(src);
    let bw_names: Vec<&str> = res
        .ir
        .bitword_items
        .iter()
        .map(|i| i.name.as_str())
        .collect();
    assert!(
        bw_names.contains(&"CryptoMod.S1.encrypt"),
        "expected CryptoMod.S1.encrypt in bitword_items, got: {bw_names:?}"
    );
    assert!(
        bw_names.contains(&"CryptoMod.S2.encrypt"),
        "expected CryptoMod.S2.encrypt in bitword_items, got: {bw_names:?}"
    );
    assert!(
        bw_names.iter().all(|n| !n.contains("__q__")),
        "bitword_items must use clean dotted display names, got: {bw_names:?}"
    );
}

// ---------------------------------------------------------------------------
// 2. Two colliding modules: distinct lowered items + scoped name isolation
// ---------------------------------------------------------------------------

#[test]
fn colliding_modules_lower_distinctly_and_do_not_leak_members() {
    let src = r#"
level L1

module M1:
  fn helper(x: Int) -> Int:
    return x + 1
  fn only_in_m1(x: Int) -> Int:
    return helper(x)

module M2:
  fn helper(x: Int) -> Int:
    return x + 2
  fn use_m1(x: Int) -> Int:
    return M1.helper(x) + helper(x)

test "qualified module calls":
  assert(M1.helper(1) == 2)
  assert(M2.helper(1) == 3)
"#;
    let res = check_src(src);
    let alglatq_names: Vec<&str> = res
        .ir
        .alglatq_items
        .iter()
        .map(|i| i.name.as_str())
        .collect();
    assert!(
        alglatq_names.contains(&"M1.helper"),
        "expected M1.helper in alglatq_items, got: {alglatq_names:?}"
    );
    assert!(
        alglatq_names.contains(&"M2.helper"),
        "expected M2.helper in alglatq_items, got: {alglatq_names:?}"
    );
    assert!(
        !res.diagnostics.iter().any(|d| d.code == "E_NAME_UNDEFINED"),
        "qualified cross-module and intra-module calls should resolve cleanly, got: {:?}",
        res.diagnostics
    );

    // M1's private member must not leak into M2 or top-level scope.
    let cross_leak = r#"
level L1

module M1:
  fn only_in_m1(x: Int) -> Int:
    return x + 1

module M2:
  fn bad(x: Int) -> Int:
    return only_in_m1(x)
"#;
    let leak_res = check_src(cross_leak);
    assert!(
        leak_res
            .diagnostics
            .iter()
            .any(|d| d.code == "E_NAME_UNDEFINED" && d.message.contains("only_in_m1")),
        "M1 member must not leak into M2, got: {:?}",
        leak_res.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 3. D1 `impl`: emits W_IMPL_IGNORED and produces zero lowered functions / Big-O
// ---------------------------------------------------------------------------

#[test]
fn impl_emits_w_impl_ignored_and_produces_zero_lowered_items_or_bigo_targets() {
    let src = r#"
level L1

impl MyTrait for Int:
  fn leaked_fn(x: Int) -> Int:
    y = MD5(x)
    return y + undefined_var
"#;
    let res = check_src(src);
    let impl_warn = res
        .diagnostics
        .iter()
        .find(|d| d.code == "W_IMPL_IGNORED")
        .unwrap_or_else(|| panic!("expected W_IMPL_IGNORED, got: {:?}", res.diagnostics));
    assert_eq!(impl_warn.severity, Severity::Warning);
    assert_eq!(impl_warn.verdict_impact, OvenVerdict::NoClaims);

    assert!(
        res.ir.alglatq_items.is_empty(),
        "impl must produce zero alglatq_items, got: {:?}",
        res.ir.alglatq_items
    );
    assert!(
        res.ir.bitword_items.is_empty(),
        "impl must produce zero bitword_items, got: {:?}",
        res.ir.bitword_items
    );
    assert!(
        res.ir.bigo_estimates.is_empty(),
        "impl must produce zero Big-O targets, got: {:?}",
        res.ir.bigo_estimates
    );
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == "W_BROKEN_PRIMITIVE" || d.code == "W_LEGACY_PRIMITIVE"),
        "impl body must not trigger primitive warnings as active lowered code, got: {:?}",
        res.diagnostics
    );
    assert!(
        !res.diagnostics.iter().any(|d| d.code == "E_NAME_UNDEFINED"),
        "impl body must not be name-checked or typechecked, got: {:?}",
        res.diagnostics
    );

    // Adding an ignored `impl` block must not perturb proof_pure_digest.
    let clean = check_src("level L1\nfn keep(x: Int) -> Int:\n  return x\n");
    let with_impl = check_src(
        "level L1\nfn keep(x: Int) -> Int:\n  return x\nimpl Foo:\n  fn bar(x: Int) -> Int:\n    return x\n",
    );
    assert_eq!(
        clean.ir.proof_pure_digest, with_impl.ir.proof_pure_digest,
        "ignored impl block must not change proof_pure_digest"
    );
}

// ---------------------------------------------------------------------------
// 4. W_SCHEME_SHADOWS_STDLIB + suppression of W_LEGACY_PRIMITIVE / W_BROKEN_PRIMITIVE
// ---------------------------------------------------------------------------

#[test]
fn user_scheme_shadowing_stdlib_emits_w_scheme_shadows_stdlib_not_broken_primitive() {
    let src = r#"
level L1

scheme Caesar:
  fn encrypt(pt: Int, k: Int) -> Int:
    return (pt + k) % 26
  fn decrypt(ct: Int, k: Int) -> Int:
    return (ct - k + 26) % 26

test "shadowed Caesar":
  ct = Caesar.encrypt(5, 3)
  assert(Caesar.decrypt(ct, 3) == 5)
"#;
    let res = check_src(src);
    let shadow_warn = res
        .diagnostics
        .iter()
        .find(|d| d.code == "W_SCHEME_SHADOWS_STDLIB")
        .unwrap_or_else(|| {
            panic!(
                "expected W_SCHEME_SHADOWS_STDLIB for `scheme Caesar`, got: {:?}",
                res.diagnostics
            )
        });
    assert_eq!(shadow_warn.severity, Severity::Warning);
    assert_eq!(shadow_warn.verdict_impact, OvenVerdict::NoClaims);

    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == "W_BROKEN_PRIMITIVE" || d.code == "W_LEGACY_PRIMITIVE"),
        "user scheme Caesar must shadow stdlib Caesar and suppress W_BROKEN_PRIMITIVE/W_LEGACY_PRIMITIVE, got: {:?}",
        res.diagnostics
    );

    // Also verify legacy hash primitive shadowing (`scheme MD5:`).
    let md5_src = r#"
level L1

scheme MD5:
  fn hash(x: Int) -> Int:
    return x

test "shadowed MD5":
  assert(MD5.hash(1) == 1)
"#;
    let md5_res = check_src(md5_src);
    assert!(
        md5_res
            .diagnostics
            .iter()
            .any(|d| d.code == "W_SCHEME_SHADOWS_STDLIB"),
        "expected W_SCHEME_SHADOWS_STDLIB for `scheme MD5`, got: {:?}",
        md5_res.diagnostics
    );
    assert!(
        !md5_res
            .diagnostics
            .iter()
            .any(|d| d.code == "W_BROKEN_PRIMITIVE" || d.code == "W_LEGACY_PRIMITIVE"),
        "user scheme MD5 must suppress W_BROKEN_PRIMITIVE/W_LEGACY_PRIMITIVE, got: {:?}",
        md5_res.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 5. E_SCHEME_DUPLICATE_METHOD (exact duplicates + role synonym clashes)
// ---------------------------------------------------------------------------

#[test]
fn duplicate_scheme_members_and_synonym_clashes_emit_e_scheme_duplicate_method() {
    let dup_exact = r#"
level L1

scheme BadDup:
  fn encrypt(x: Int) -> Int:
    return x
  fn encrypt(x: Int) -> Int:
    return x + 1
"#;
    let res = check_src(dup_exact);
    let err = res
        .diagnostics
        .iter()
        .find(|d| d.code == "E_SCHEME_DUPLICATE_METHOD")
        .unwrap_or_else(|| {
            panic!(
                "expected E_SCHEME_DUPLICATE_METHOD for duplicate encrypt, got: {:?}",
                res.diagnostics
            )
        });
    assert_eq!(err.severity, Severity::Error);
    assert_eq!(err.verdict_impact, OvenVerdict::Raw);
    assert!(
        !res.diagnostics.iter().any(|d| d.code == "E_DUPLICATE_DECL"),
        "duplicate scheme method must emit E_SCHEME_DUPLICATE_METHOD instead of E_DUPLICATE_DECL, got: {:?}",
        res.diagnostics
    );

    // Synonym clashes across all 6 canonical synonym pairs.
    let synonym_pairs = [
        ("enc", "encrypt"),
        ("dec", "decrypt"),
        ("gen", "keygen"),
        ("encaps", "encapsulate"),
        ("decaps", "decapsulate"),
        ("mac", "tag"),
    ];
    for (a, b) in synonym_pairs {
        let syn_src = format!(
            "level L1\nscheme Clash:\n  fn {a}(x: Int) -> Int:\n    return x\n  fn {b}(x: Int) -> Int:\n    return x\n"
        );
        let syn_res = check_src(&syn_src);
        assert!(
            syn_res
                .diagnostics
                .iter()
                .any(|d| d.code == "E_SCHEME_DUPLICATE_METHOD"),
            "expected E_SCHEME_DUPLICATE_METHOD for synonym clash `{a}` + `{b}`, got: {:?}",
            syn_res.diagnostics
        );
    }

    // Duplicate across const + fn inside scheme.
    let cross_kind = r#"
level L1

scheme CrossDup:
  const k = 42
  fn k() -> Int:
    return 1
"#;
    let cross_res = check_src(cross_kind);
    assert!(
        cross_res
            .diagnostics
            .iter()
            .any(|d| d.code == "E_SCHEME_DUPLICATE_METHOD"),
        "expected E_SCHEME_DUPLICATE_METHOD for const + fn collision in scheme, got: {:?}",
        cross_res.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 6. E_SCHEME_UNKNOWN_KIND (programmatic AST + parsed)
// ---------------------------------------------------------------------------

#[test]
fn unknown_scheme_kind_emits_e_scheme_unknown_kind_with_suggestion() {
    // Programmatic AST test covering both `kinds` (`is SymEncc` / `is Foo`) and legacy `bounds`.
    let ast = SourceFile {
        items: vec![
            sp(TopDecl::Level(Level::L1)),
            sp(TopDecl::Scheme {
                attrs: Vec::new(),
                name: "TypoScheme".to_string(),
                params: Vec::new(),
                kinds: vec!["SymEncc".to_string()],
                bounds: Vec::new(),
                body: Vec::new(),
            }),
            sp(TopDecl::Scheme {
                attrs: Vec::new(),
                name: "LegacyBad".to_string(),
                params: Vec::new(),
                kinds: Vec::new(),
                bounds: vec!["PrimeOrderGroup(lambda)".to_string()],
                body: Vec::new(),
            }),
            sp(TopDecl::Scheme {
                attrs: Vec::new(),
                name: "ValidAead".to_string(),
                params: Vec::new(),
                kinds: vec!["SymEnc".to_string(), "Aead".to_string()],
                bounds: Vec::new(),
                body: Vec::new(),
            }),
        ],
        source: String::new(),
    };
    let res = lower_and_check(ast);
    let unknown_diags: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_SCHEME_UNKNOWN_KIND")
        .collect();
    assert_eq!(
        unknown_diags.len(),
        2,
        "expected 2 E_SCHEME_UNKNOWN_KIND diagnostics (TypoScheme + LegacyBad, not ValidAead), got: {unknown_diags:?}"
    );
    assert!(
        unknown_diags
            .iter()
            .any(|d| d.message.contains("SymEncc") && d.message.contains("SymEnc")),
        "expected did-you-mean suggestion SymEnc for SymEncc, got: {unknown_diags:?}"
    );
    assert!(
        unknown_diags
            .iter()
            .all(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw),
        "E_SCHEME_UNKNOWN_KIND must be Error + Raw"
    );
}

// ---------------------------------------------------------------------------
// 7. E_SCHEME_INSTANTIATION_UNSUPPORTED & E_MODULE_INSTANTIATION_UNSUPPORTED
// ---------------------------------------------------------------------------

#[test]
fn calling_declared_scheme_or_module_emits_instantiation_unsupported() {
    let src = r#"
level L1

scheme Shift(n: Nat = 26):
  fn encrypt(x: Int) -> Int:
    return x % n

module M(secparam lambda = 128):
  fn foo() -> Int:
    return lambda

fn shadowed_ok(M: Int) -> Int:
  return M

test "instantiation errors":
  a = Shift(13).encrypt(5)
  b = M(128).foo()
  assert(a == b)
"#;
    let res = check_src(src);
    let scheme_err = res
        .diagnostics
        .iter()
        .find(|d| d.code == "E_SCHEME_INSTANTIATION_UNSUPPORTED")
        .unwrap_or_else(|| {
            panic!(
                "expected E_SCHEME_INSTANTIATION_UNSUPPORTED for Shift(13), got: {:?}",
                res.diagnostics
            )
        });
    assert_eq!(scheme_err.severity, Severity::Error);
    assert_eq!(scheme_err.verdict_impact, OvenVerdict::Raw);

    let mod_err = res
        .diagnostics
        .iter()
        .find(|d| d.code == "E_MODULE_INSTANTIATION_UNSUPPORTED")
        .unwrap_or_else(|| {
            panic!(
                "expected E_MODULE_INSTANTIATION_UNSUPPORTED for M(128), got: {:?}",
                res.diagnostics
            )
        });
    assert_eq!(mod_err.severity, Severity::Error);
    assert_eq!(mod_err.verdict_impact, OvenVerdict::Raw);

    // Local parameter shadowing a module name must NOT trigger E_MODULE_INSTANTIATION_UNSUPPORTED.
    let shadowed_src = r#"
level L1

module M:
  fn foo() -> Int:
    return 1

fn call_param(M: Int) -> Int:
  return M(2)
"#;
    let shadowed_res = check_src(shadowed_src);
    assert!(
        !shadowed_res
            .diagnostics
            .iter()
            .any(|d| d.code == "E_MODULE_INSTANTIATION_UNSUPPORTED"),
        "local parameter shadowing module name must not trigger E_MODULE_INSTANTIATION_UNSUPPORTED, got: {:?}",
        shadowed_res.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 8. E_CALL_NON_CALLABLE for literal callees
// ---------------------------------------------------------------------------

#[test]
fn calling_non_callable_literals_emits_e_call_non_callable() {
    let src = r#"
level L1

test "non-callable literals":
  a = 1(2)
  b = "abc"()
  c = true()
  d = [1, 2](0)
  assert(a == b)
  assert(c == d)
"#;
    let res = check_src(src);
    let non_callable: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_CALL_NON_CALLABLE")
        .collect();
    assert_eq!(
        non_callable.len(),
        4,
        "expected 4 E_CALL_NON_CALLABLE errors for 1(2), \"abc\"(), true(), [1, 2](0), got: {non_callable:?}"
    );
    assert!(
        non_callable
            .iter()
            .all(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw),
        "E_CALL_NON_CALLABLE must be Error + Raw"
    );

    // Also test remaining literal variants (BigInt, Float, Bits, HexBytes, Set, Tuple, Map) via AST.
    let literal_callees = vec![
        Expr::BigInt("99999999999999999999999999999".to_string()),
        Expr::Float(3.14),
        Expr::Bits {
            raw: "1010".to_string(),
            width: Some(4),
        },
        Expr::HexBytes(vec![0xde, 0xad, 0xbe, 0xef]),
        Expr::Set(vec![sp(Expr::Int(1))]),
        Expr::Tuple(vec![sp(Expr::Int(1)), sp(Expr::Int(2))]),
        Expr::Map(vec![(sp(Expr::Str("k".to_string())), sp(Expr::Int(1)))]),
    ];
    let stmts: Vec<_> = literal_callees
        .into_iter()
        .map(|lit| {
            sp(Stmt::Expr(sp(Expr::Call {
                callee: Box::new(sp(lit)),
                using: Vec::new(),
                args: vec![CallArg {
                    name: None,
                    value: sp(Expr::Int(0)),
                }],
            })))
        })
        .collect();
    let ast = SourceFile {
        items: vec![
            sp(TopDecl::Level(Level::L1)),
            sp(TopDecl::Test {
                attrs: Vec::new(),
                name: "all_literals".to_string(),
                body: stmts,
            }),
        ],
        source: String::new(),
    };
    let lit_res = lower_and_check(ast);
    let lit_count = lit_res
        .diagnostics
        .iter()
        .filter(|d| d.code == "E_CALL_NON_CALLABLE")
        .count();
    assert_eq!(
        lit_count, 7,
        "expected 7 E_CALL_NON_CALLABLE errors for all remaining literal callee variants, got: {:?}",
        lit_res.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 9. Scheme parameter defaults & 10. SchemeAlias sibling resolution
// ---------------------------------------------------------------------------

#[test]
fn scheme_param_defaults_and_scheme_alias_resolve_siblings_cleanly() {
    let src = r#"
level L1

scheme Shift(n: Nat = 26):
  const OFFSET = 1
  fn encrypt(pt: Int, k: Int) -> Int:
    return (pt + k + OFFSET) % n
  fn helper(x: Int) -> Int:
    return encrypt(x, OFFSET)

test "param defaults":
  assert(Shift.encrypt(1, 2) == 4)
  assert(Shift.helper(1) == 3)
"#;
    let res = check_src(src);
    let bad_codes: Vec<_> = diag_codes(&res.diagnostics)
        .into_iter()
        .filter(|c| *c == "E_NAME_UNDEFINED" || *c == "E_TYPE_MISMATCH")
        .collect();
    assert!(
        bad_codes.is_empty(),
        "scheme param default `n` and sibling `OFFSET`/`encrypt` must resolve cleanly, got: {:?}",
        res.diagnostics
    );

    // Programmatic AST for `SchemeAlias` (`decrypt = encrypt^-1` vs `bad = missing_fn^-1`).
    let alias_ok_ast = SourceFile {
        items: vec![
            sp(TopDecl::Level(Level::L1)),
            sp(TopDecl::Scheme {
                attrs: Vec::new(),
                name: "InvShift".to_string(),
                params: vec![Param {
                    name: "n".to_string(),
                    ty: Some(TypeExpr::Named {
                        path: vec!["Nat".to_string()],
                        args: Vec::new(),
                    }),
                    default: Some(sp(Expr::Int(26))),
                    is_secparam: false,
                    is_const: false,
                    attrs: Vec::new(),
                }],
                kinds: vec!["SymEnc".to_string()],
                bounds: Vec::new(),
                body: vec![
                    sp(TopDecl::Fn {
                        attrs: Vec::new(),
                        name: "encrypt".to_string(),
                        params: vec![
                            Param {
                                name: "pt".to_string(),
                                ty: Some(TypeExpr::Named {
                                    path: vec!["Int".to_string()],
                                    args: Vec::new(),
                                }),
                                default: None,
                                is_secparam: false,
                                is_const: false,
                                attrs: Vec::new(),
                            },
                            Param {
                                name: "k".to_string(),
                                ty: Some(TypeExpr::Named {
                                    path: vec!["Int".to_string()],
                                    args: Vec::new(),
                                }),
                                default: None,
                                is_secparam: false,
                                is_const: false,
                                attrs: Vec::new(),
                            },
                        ],
                        ret: Some(TypeExpr::Named {
                            path: vec!["Int".to_string()],
                            args: Vec::new(),
                        }),
                        cost: None,
                        decreases: None,
                        body: vec![sp(Stmt::Return(Some(sp(Expr::Binary {
                            op: BinOp::Mod,
                            lhs: Box::new(sp(Expr::Binary {
                                op: BinOp::Add,
                                lhs: Box::new(sp(Expr::Ident("pt".to_string()))),
                                rhs: Box::new(sp(Expr::Ident("k".to_string()))),
                            })),
                            rhs: Box::new(sp(Expr::Ident("n".to_string()))),
                        }))))],
                    }),
                    sp(TopDecl::SchemeAlias {
                        attrs: Vec::new(),
                        name: "decrypt".to_string(),
                        value: sp(Expr::Unary {
                            op: UnaryOp::Inv,
                            expr: Box::new(sp(Expr::Ident("encrypt".to_string()))),
                        }),
                    }),
                ],
            }),
        ],
        source: String::new(),
    };
    let alias_ok_res = lower_and_check(alias_ok_ast);
    assert!(
        !alias_ok_res
            .diagnostics
            .iter()
            .any(|d| d.code == "E_NAME_UNDEFINED" || d.code == "E_TYPE_MISMATCH"),
        "SchemeAlias `decrypt = encrypt^-1` must resolve sibling `encrypt` cleanly, got: {:?}",
        alias_ok_res.diagnostics
    );

    // Undefined sibling inside SchemeAlias must emit E_NAME_UNDEFINED.
    let alias_bad_ast = SourceFile {
        items: vec![
            sp(TopDecl::Level(Level::L1)),
            sp(TopDecl::Scheme {
                attrs: Vec::new(),
                name: "BrokenAlias".to_string(),
                params: Vec::new(),
                kinds: Vec::new(),
                bounds: Vec::new(),
                body: vec![sp(TopDecl::SchemeAlias {
                    attrs: Vec::new(),
                    name: "decrypt".to_string(),
                    value: sp(Expr::Unary {
                        op: UnaryOp::Inv,
                        expr: Box::new(sp(Expr::Ident("missing_encrypt".to_string()))),
                    }),
                })],
            }),
        ],
        source: String::new(),
    };
    let alias_bad_res = lower_and_check(alias_bad_ast);
    assert!(
        alias_bad_res
            .diagnostics
            .iter()
            .any(|d| d.code == "E_NAME_UNDEFINED" && d.message.contains("missing_encrypt")),
        "SchemeAlias referencing undefined sibling must emit E_NAME_UNDEFINED, got: {:?}",
        alias_bad_res.diagnostics
    );

    // Parsed shorthand method + `decrypt = encrypt^-1` end-to-end check.
    let parsed_alias_src = r#"
level L1

scheme MyShift(n: Nat = 26) is SymEnc:
  encrypt(pt: Int, k: Int) -> Int:
    return (pt + k) % n
  decrypt = encrypt^-1

test "call derived alias":
  ct = MyShift.encrypt(10, 3)
  assert(MyShift.decrypt(ct, 3) == 10)
"#;
    let parsed_alias_res = check_src(parsed_alias_src);
    assert!(
        !parsed_alias_res.diagnostics.iter().any(|d| matches!(
            d.code.as_str(),
            "E_NAME_UNDEFINED" | "E_TYPE_MISMATCH" | "E_SCHEME_UNKNOWN_KIND"
        )),
        "parsed shorthand + SchemeAlias `decrypt = encrypt^-1` must resolve cleanly, got: {:?}",
        parsed_alias_res.diagnostics
    );
}
