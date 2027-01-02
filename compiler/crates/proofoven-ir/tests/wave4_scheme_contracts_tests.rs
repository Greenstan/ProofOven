use proofoven_ir::schemes::{
    analyze_all_schemes, is_expr_probabilistic, is_stmts_probabilistic, SchemeKind,
};
use proofoven_ir::{lower_and_check, CompileResult, Severity};
use proofoven_syntax::{
    parse, Expr, Level, Param, SourceFile, Span, Spanned, Stmt, TopDecl, TypeExpr,
};
use std::collections::BTreeSet;
use std::path::PathBuf;

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::new(node, Span::default())
}

fn named_ty(name: &str) -> TypeExpr {
    TypeExpr::Named {
        path: vec![name.to_string()],
        args: Vec::new(),
    }
}

fn byte_array_ty(n: i128) -> TypeExpr {
    TypeExpr::Array {
        elem: Box::new(named_ty("Byte")),
        len: Some(Box::new(sp(Expr::Int(n)))),
    }
}

fn make_param(name: &str, ty: TypeExpr) -> Param {
    Param {
        name: name.to_string(),
        ty: Some(ty),
        default: None,
        is_secparam: false,
        is_const: false,
        attrs: Vec::new(),
    }
}

fn make_fn_decl(
    name: &str,
    params: Vec<Param>,
    ret: Option<TypeExpr>,
    body: Vec<Spanned<Stmt>>,
) -> Spanned<TopDecl> {
    sp(TopDecl::Fn {
        attrs: Vec::new(),
        name: name.to_string(),
        params,
        ret,
        cost: None,
        decreases: None,
        body,
    })
}

fn make_scheme_file(name: &str, kinds: Vec<&str>, body: Vec<Spanned<TopDecl>>) -> CompileResult {
    let ast = SourceFile {
        items: vec![
            sp(TopDecl::Level(Level::L1)),
            sp(TopDecl::Scheme {
                attrs: Vec::new(),
                name: name.to_string(),
                params: Vec::new(),
                kinds: kinds.into_iter().map(String::from).collect(),
                bounds: Vec::new(),
                body,
            }),
        ],
        source: String::new(),
    };
    lower_and_check(ast)
}

fn compile_src(src: &str) -> CompileResult {
    let ast = parse(src).unwrap_or_else(|errs| {
        panic!("expected clean parse, got errors: {errs:#?}\nsource:\n{src}");
    });
    lower_and_check(ast)
}

fn error_codes(res: &CompileResult) -> Vec<&str> {
    res.diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str())
        .collect()
}

fn warning_codes(res: &CompileResult) -> Vec<&str> {
    res.diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .map(|d| d.code.as_str())
        .collect()
}

// ===========================================================================
// 1. Applicable Notions & Kind Contract Table (Spec 15 §3.3)
// ===========================================================================

#[test]
fn scheme_kind_parse_notions_and_contracts_match_spec() {
    assert_eq!(SchemeKind::parse("SymEnc"), Some(SchemeKind::SymEnc));
    assert_eq!(SchemeKind::parse("Aead"), Some(SchemeKind::SymEnc));
    assert_eq!(SchemeKind::parse("AEAD"), Some(SchemeKind::SymEnc));
    assert_eq!(SchemeKind::parse("PKE"), Some(SchemeKind::PKE));
    assert_eq!(SchemeKind::parse("KEM"), Some(SchemeKind::KEM));
    assert_eq!(SchemeKind::parse("Sig"), Some(SchemeKind::Sig));
    assert_eq!(SchemeKind::parse("MAC"), Some(SchemeKind::MAC));
    assert_eq!(SchemeKind::parse("Hash"), Some(SchemeKind::Hash));
    assert_eq!(SchemeKind::parse("Codec"), Some(SchemeKind::Codec));
    assert_eq!(
        SchemeKind::parse("BlockCipher"),
        Some(SchemeKind::BlockCipher)
    );
    assert_eq!(SchemeKind::parse("Unknown"), None);

    assert_eq!(
        SchemeKind::SymEnc.applicable_notions(),
        &["IND_CPA", "IND_CCA2", "INT_CTXT"]
    );
    assert_eq!(
        SchemeKind::Commitment.applicable_notions(),
        &["Hiding", "Binding"]
    );
    assert_eq!(SchemeKind::parse("Commitment"), Some(SchemeKind::Commitment));
    assert_eq!(SchemeKind::parse("Commit"), Some(SchemeKind::Commitment));
    assert_eq!(SchemeKind::Commitment.contract().required.len(), 2);
    assert_eq!(SchemeKind::Commitment.contract().optional.len(), 1);
    assert_eq!(
        SchemeKind::PKE.applicable_notions(),
        &["IND_CPA", "IND_CCA2", "OW_CPA"]
    );
    assert_eq!(
        SchemeKind::KEM.applicable_notions(),
        &["KEM_IND_CPA", "KEM_IND_CCA"]
    );
    assert_eq!(
        SchemeKind::Sig.applicable_notions(),
        &["EUF_CMA", "sUF_CMA"]
    );
    assert_eq!(
        SchemeKind::MAC.applicable_notions(),
        &["EUF_CMA", "sUF_CMA"]
    );
    assert_eq!(SchemeKind::Hash.applicable_notions(), &["CR"]);
    assert_eq!(SchemeKind::BlockCipher.applicable_notions(), &["PRP", "SPRP"]);
    assert_eq!(SchemeKind::Codec.applicable_notions(), &[] as &[&str]);

    assert_eq!(SchemeKind::SymEnc.contract().required.len(), 2);
    assert_eq!(SchemeKind::SymEnc.contract().optional.len(), 1);
    assert_eq!(SchemeKind::PKE.contract().required.len(), 3);
    assert!(SchemeKind::PKE.contract().keygen_returns_pair);
    assert_eq!(SchemeKind::KEM.contract().required.len(), 3);
    assert!(SchemeKind::Sig.contract().verify_returns_bool);
    assert!(SchemeKind::MAC.contract().verify_returns_bool);
    assert!(SchemeKind::Hash.contract().deterministic_required);
}

// ===========================================================================
// 2. Positive & Negative Tests for All 8 Kinds + Aead
// ===========================================================================

#[test]
fn positive_contracts_for_all_eight_kinds_plus_aead() {
    let src = r#"
level L1

scheme GoodSym is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], nonce: Byte[12], m: Bytes) -> Bytes:
    return xor_bytes(m, k || nonce)
  decrypt(k: Byte[16], nonce: Byte[12], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k || nonce)

scheme GoodAead is SymEnc + Aead:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], nonce: Byte[12], aad: Bytes, m: Bytes) -> (Bytes, Byte[16]):
    c = xor_bytes(m, k || nonce || aad)
    t = k
    return (c, t)
  decrypt(k: Byte[16], nonce: Byte[12], aad: Bytes, c: Bytes, t: Byte[16]) -> Bytes:
    return xor_bytes(c, k || nonce || aad || t)

scheme GoodPke is PKE:
  keygen() -> (Int, Int):
    sk <-$ uniform(Int)
    return (sk + 1, sk)
  encrypt(pk: Int, m: Int) -> (Int, Int):
    r <-$ uniform(Int)
    return (r, m + pk + r)
  decrypt(sk: Int, c1: Int, c2: Int) -> Int:
    return c2 - c1 - (sk + 1)

scheme GoodKem is KEM:
  keygen() -> (Byte[32], Byte[32]):
    sk <-$ uniform(Byte[32])
    return (sk, sk)
  encaps(pk: Byte[32]) -> (Byte[32], Byte[32]):
    r <-$ uniform(Byte[32])
    return (xor_bytes(pk, r), r)
  decaps(sk: Byte[32], ct: Byte[32]) -> Byte[32]:
    return xor_bytes(ct, sk)

scheme GoodHash is Hash:
  hash(x: Bytes) -> Bytes:
    return x

scheme GoodCodec is Codec:
  encode(x: Int) -> Bytes:
    return to_bytes_be(x, 8)
  decode(b: Bytes) -> Int:
    return from_bytes_be(b)

scheme GoodBlock is BlockCipher:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], block: Byte[16]) -> Byte[16]:
    return xor_bytes(block, k)
  decrypt(k: Byte[16], block_out: Byte[16]) -> Byte[16]:
    return xor_bytes(block_out, k)
"#;

    let res = compile_src(src);
    assert!(
        error_codes(&res).is_empty(),
        "valid parsed schemes must produce 0 errors, got: {:?}",
        res.diagnostics
    );
    assert_eq!(res.ir.schemes.len(), 7);

    let by_name = |n: &str| res.ir.schemes.iter().find(|s| s.name == n).unwrap();

    let sym = by_name("GoodSym");
    assert_eq!(sym.effective_kind, Some(SchemeKind::SymEnc));
    assert!(sym.strict_contract);
    assert_eq!(sym.applicable_notions, vec!["IND_CPA", "IND_CCA2", "INT_CTXT"]);
    assert_eq!(
        sym.roles.as_ref().and_then(|r| r.key.as_deref()),
        Some("k")
    );
    assert_eq!(
        sym.roles.as_ref().and_then(|r| r.nonce.as_deref()),
        Some("nonce")
    );
    assert_eq!(
        sym.roles.as_ref().and_then(|r| r.msg.as_deref()),
        Some("m")
    );
    assert_eq!(sym.roles.as_ref().unwrap().ct, vec!["ct"]);

    let aead = by_name("GoodAead");
    assert_eq!(aead.effective_kind, Some(SchemeKind::SymEnc));
    assert!(aead.is_aead);
    assert_eq!(aead.roles.as_ref().unwrap().ct, vec!["c", "t"]);
    assert_eq!(
        aead.roles.as_ref().and_then(|r| r.aad.as_deref()),
        Some("aad")
    );

    let pke = by_name("GoodPke");
    assert_eq!(pke.effective_kind, Some(SchemeKind::PKE));
    assert_eq!(pke.inferred_kind, Some(SchemeKind::PKE));
    assert!(pke.probabilistic_encrypt);
    assert_eq!(pke.applicable_notions, vec!["IND_CPA", "IND_CCA2", "OW_CPA"]);
    assert_eq!(pke.roles.as_ref().unwrap().ct, vec!["c1", "c2"]);

    let kem = by_name("GoodKem");
    assert_eq!(kem.effective_kind, Some(SchemeKind::KEM));
    assert_eq!(kem.applicable_notions, vec!["KEM_IND_CPA", "KEM_IND_CCA"]);

    let hash = by_name("GoodHash");
    assert_eq!(hash.effective_kind, Some(SchemeKind::Hash));
    assert_eq!(hash.applicable_notions, vec!["CR"]);

    let codec = by_name("GoodCodec");
    assert_eq!(codec.effective_kind, Some(SchemeKind::Codec));
    assert!(codec.applicable_notions.is_empty());

    let bc = by_name("GoodBlock");
    assert_eq!(bc.effective_kind, Some(SchemeKind::BlockCipher));
    assert_eq!(bc.applicable_notions, vec!["PRP", "SPRP"]);
    // BlockCipher is intentionally deterministic — must NOT emit W_SCHEME_DETERMINISTIC_ENCRYPT!
    assert!(
        !bc.body_warnings
            .iter()
            .any(|w| w.code == "W_SCHEME_DETERMINISTIC_ENCRYPT"),
        "BlockCipher must not warn W_SCHEME_DETERMINISTIC_ENCRYPT, got: {:?}",
        bc.body_warnings
    );

    // Standalone `analyze_all_schemes(&ast)` matches `ir.schemes` 1-to-1!
    let standalone = analyze_all_schemes(&res.ir.ast);
    assert_eq!(standalone, res.ir.schemes);

    // Positive Sig & MAC schemes (AST-constructed because `verify` is currently a hard keyword
    // in `proofoven-syntax::parser` for fn/method heads).
    let sig_res = make_scheme_file(
        "GoodSig",
        vec!["Sig"],
        vec![
            make_fn_decl(
                "keygen",
                vec![],
                Some(TypeExpr::Tuple(vec![named_ty("Int"), named_ty("Int")])),
                vec![
                    sp(Stmt::Sample {
                        pattern: proofoven_syntax::Pattern::Ident("sk".to_string()),
                        ty: None,
                        dist: sp(Expr::Ident("Int".to_string())),
                    }),
                    sp(Stmt::Return(Some(sp(Expr::Tuple(vec![
                        sp(Expr::Ident("sk".to_string())),
                        sp(Expr::Ident("sk".to_string())),
                    ]))))),
                ],
            ),
            make_fn_decl(
                "sign",
                vec![
                    make_param("sk", named_ty("Int")),
                    make_param("m", named_ty("Bytes")),
                ],
                Some(named_ty("Int")),
                vec![sp(Stmt::Return(Some(sp(Expr::Ident("sk".to_string())))))],
            ),
            make_fn_decl(
                "verify",
                vec![
                    make_param("pk", named_ty("Int")),
                    make_param("m", named_ty("Bytes")),
                    make_param("s", named_ty("Int")),
                ],
                Some(named_ty("Bool")),
                vec![sp(Stmt::Return(Some(sp(Expr::Binary {
                    op: proofoven_syntax::BinOp::Eq,
                    lhs: Box::new(sp(Expr::Ident("pk".to_string()))),
                    rhs: Box::new(sp(Expr::Ident("s".to_string()))),
                }))))],
            ),
        ],
    );
    assert!(
        error_codes(&sig_res).is_empty(),
        "valid Sig scheme must produce 0 errors, got: {:?}",
        sig_res.diagnostics
    );
    let sig = &sig_res.ir.schemes[0];
    assert_eq!(sig.effective_kind, Some(SchemeKind::Sig));
    assert_eq!(sig.applicable_notions, vec!["EUF_CMA", "sUF_CMA"]);
    assert_eq!(sig.roles.as_ref().and_then(|r| r.pk.as_deref()), Some("pk"));
    assert_eq!(sig.roles.as_ref().and_then(|r| r.sk.as_deref()), Some("sk"));
    assert_eq!(sig.roles.as_ref().and_then(|r| r.sig.as_deref()), Some("s"));

    let mac_res = make_scheme_file(
        "GoodMac",
        vec!["MAC"],
        vec![
            make_fn_decl(
                "keygen",
                vec![],
                Some(byte_array_ty(16)),
                vec![
                    sp(Stmt::Sample {
                        pattern: proofoven_syntax::Pattern::Ident("k".to_string()),
                        ty: None,
                        dist: sp(Expr::Ident("Bytes".to_string())),
                    }),
                    sp(Stmt::Return(Some(sp(Expr::Ident("k".to_string()))))),
                ],
            ),
            make_fn_decl(
                "mac",
                vec![
                    make_param("k", byte_array_ty(16)),
                    make_param("m", named_ty("Bytes")),
                ],
                Some(named_ty("Bytes")),
                vec![sp(Stmt::Return(Some(sp(Expr::Ident("k".to_string())))))],
            ),
            make_fn_decl(
                "verify",
                vec![
                    make_param("k", byte_array_ty(16)),
                    make_param("m", named_ty("Bytes")),
                    make_param("t", named_ty("Bytes")),
                ],
                Some(named_ty("Bool")),
                vec![sp(Stmt::Return(Some(sp(Expr::Binary {
                    op: proofoven_syntax::BinOp::Eq,
                    lhs: Box::new(sp(Expr::Ident("t".to_string()))),
                    rhs: Box::new(sp(Expr::Ident("k".to_string()))),
                }))))],
            ),
        ],
    );
    assert!(
        error_codes(&mac_res).is_empty(),
        "valid MAC scheme must produce 0 errors, got: {:?}",
        mac_res.diagnostics
    );
    let mac = &mac_res.ir.schemes[0];
    assert_eq!(mac.effective_kind, Some(SchemeKind::MAC));
    assert_eq!(mac.applicable_notions, vec!["EUF_CMA", "sUF_CMA"]);
    assert_eq!(mac.roles.as_ref().and_then(|r| r.key.as_deref()), Some("k"));
    assert_eq!(mac.roles.as_ref().and_then(|r| r.tag.as_deref()), Some("t"));
}

#[test]
fn negative_contracts_for_all_kinds() {
    // PKE missing keygen -> E_SCHEME_KIND_MISMATCH
    let pke_no_kg = compile_src(
        r#"
level L1
scheme BadPke is PKE:
  encrypt(pk: Int, m: Int) -> Int:
    return pk + m
  decrypt(sk: Int, c: Int) -> Int:
    return c - sk
"#,
    );
    assert!(error_codes(&pke_no_kg).contains(&"E_SCHEME_KIND_MISMATCH"));

    // KEM with wrong encaps return shape (non-2-tuple) -> E_SCHEME_SHAPE_MISMATCH
    let bad_kem = compile_src(
        r#"
level L1
scheme BadKem is KEM:
  keygen() -> (Byte[32], Byte[32]):
    sk <-$ uniform(Byte[32])
    return (sk, sk)
  encapsulate(pk: Byte[32]) -> Byte[32]:
    return pk
  decapsulate(sk: Byte[32], ct: Byte[32]) -> Byte[32]:
    return xor_bytes(sk, ct)
"#,
    );
    assert!(error_codes(&bad_kem).contains(&"E_SCHEME_SHAPE_MISMATCH"));

    // Sig with non-Bool verify return -> E_SCHEME_CONTRACT_TYPE_MISMATCH
    let bad_sig = make_scheme_file(
        "BadSig",
        vec!["Sig"],
        vec![
            make_fn_decl(
                "keygen",
                vec![],
                Some(TypeExpr::Tuple(vec![named_ty("Int"), named_ty("Int")])),
                vec![sp(Stmt::Return(Some(sp(Expr::Tuple(vec![
                    sp(Expr::Int(1)),
                    sp(Expr::Int(1)),
                ])))))],
            ),
            make_fn_decl(
                "sign",
                vec![
                    make_param("sk", named_ty("Int")),
                    make_param("m", named_ty("Int")),
                ],
                Some(named_ty("Int")),
                vec![sp(Stmt::Return(Some(sp(Expr::Ident("sk".to_string())))))],
            ),
            make_fn_decl(
                "verify",
                vec![
                    make_param("pk", named_ty("Int")),
                    make_param("m", named_ty("Int")),
                    make_param("s", named_ty("Int")),
                ],
                Some(named_ty("Int")),
                vec![sp(Stmt::Return(Some(sp(Expr::Ident("pk".to_string())))))],
            ),
        ],
    );
    assert!(error_codes(&bad_sig).contains(&"E_SCHEME_CONTRACT_TYPE_MISMATCH"));

    // MAC with non-Bool verify return and mismatched tag shape -> errors
    let bad_mac = make_scheme_file(
        "BadMac",
        vec!["MAC"],
        vec![
            make_fn_decl(
                "tag",
                vec![
                    make_param("k", byte_array_ty(16)),
                    make_param("m", named_ty("Bytes")),
                ],
                Some(named_ty("Bytes")),
                vec![sp(Stmt::Return(Some(sp(Expr::Ident("k".to_string())))))],
            ),
            make_fn_decl(
                "verify",
                vec![
                    make_param("k", byte_array_ty(16)),
                    make_param("m", named_ty("Bytes")),
                    make_param("t", named_ty("Int")),
                ],
                Some(named_ty("Int")),
                vec![sp(Stmt::Return(Some(sp(Expr::Ident("t".to_string())))))],
            ),
        ],
    );
    let mac_errs = error_codes(&bad_mac);
    assert!(mac_errs.contains(&"E_SCHEME_CONTRACT_TYPE_MISMATCH"));
    assert!(mac_errs.contains(&"E_SCHEME_SHAPE_MISMATCH"));

    // Codec with mismatched decode param type -> E_SCHEME_SHAPE_MISMATCH
    let bad_codec = compile_src(
        r#"
level L1
scheme BadCodec is Codec:
  encode(x: Int) -> Bytes:
    return to_bytes_be(x, 8)
  decode(b: Str) -> Int:
    return len(b)
"#,
    );
    assert!(error_codes(&bad_codec).contains(&"E_SCHEME_SHAPE_MISMATCH"));

    // BlockCipher missing decrypt -> E_SCHEME_KIND_MISMATCH
    let bad_bc = compile_src(
        r#"
level L1
scheme BadBc is BlockCipher:
  encrypt(k: Byte[16], b: Byte[16]) -> Byte[16]:
    return xor_bytes(k, b)
"#,
    );
    assert!(error_codes(&bad_bc).contains(&"E_SCHEME_KIND_MISMATCH"));

    // Declared `is SymEnc` with `sign`/`verify` methods -> E_SCHEME_KIND_MISMATCH
    let wrong_kind = make_scheme_file(
        "WrongKind",
        vec!["SymEnc"],
        vec![
            make_fn_decl(
                "keygen",
                vec![],
                Some(TypeExpr::Tuple(vec![named_ty("Int"), named_ty("Int")])),
                vec![sp(Stmt::Return(Some(sp(Expr::Tuple(vec![
                    sp(Expr::Int(1)),
                    sp(Expr::Int(1)),
                ])))))],
            ),
            make_fn_decl(
                "sign",
                vec![
                    make_param("sk", named_ty("Int")),
                    make_param("m", named_ty("Int")),
                ],
                Some(named_ty("Int")),
                vec![sp(Stmt::Return(Some(sp(Expr::Ident("sk".to_string())))))],
            ),
            make_fn_decl(
                "verify",
                vec![
                    make_param("pk", named_ty("Int")),
                    make_param("m", named_ty("Int")),
                    make_param("s", named_ty("Int")),
                ],
                Some(named_ty("Bool")),
                vec![sp(Stmt::Return(Some(sp(Expr::Bool(true)))))],
            ),
        ],
    );
    assert!(error_codes(&wrong_kind).contains(&"E_SCHEME_KIND_MISMATCH"));
}

// ===========================================================================
// 3. Inferred vs Declared `is` Severity Upgrade & Legacy `: Bound` Non-Strict
// ===========================================================================

#[test]
fn inferred_yields_warnings_only_while_declared_is_upgrades_to_errors() {
    // (a) Missing decrypt
    let missing_dec_inferred = compile_src(
        r#"
level L1
scheme S:
  encrypt(k: Byte[16], pt: Bytes) -> Bytes:
    return xor_bytes(pt, k)
"#,
    );
    assert!(error_codes(&missing_dec_inferred).is_empty());
    assert!(warning_codes(&missing_dec_inferred).contains(&"W_SCHEME_MISSING_DECRYPT"));

    let missing_dec_strict = compile_src(
        r#"
level L1
scheme S is SymEnc:
  encrypt(k: Byte[16], pt: Bytes) -> Bytes:
    return xor_bytes(pt, k)
"#,
    );
    assert!(error_codes(&missing_dec_strict).contains(&"E_SCHEME_KIND_MISMATCH"));

    // (b) Missing shared param `k` in decrypt
    let missing_param_inferred = compile_src(
        r#"
level L1
scheme S:
  encrypt(k: Byte[16], pt: Bytes) -> Bytes:
    return xor_bytes(pt, k)
  decrypt(ct: Bytes) -> Bytes:
    return ct
"#,
    );
    assert!(error_codes(&missing_param_inferred).is_empty());
    assert!(warning_codes(&missing_param_inferred).contains(&"W_SCHEME_CONTRACT_MISSING_PARAM"));

    let missing_param_strict = compile_src(
        r#"
level L1
scheme S is SymEnc:
  encrypt(k: Byte[16], pt: Bytes) -> Bytes:
    return xor_bytes(pt, k)
  decrypt(ct: Bytes) -> Bytes:
    return ct
"#,
    );
    assert!(error_codes(&missing_param_strict).contains(&"E_SCHEME_CONTRACT_MISSING_PARAM"));

    // (c) Shared parameter canonical type mismatch (`Byte[16]` vs `Byte[32]`)
    let type_mismatch_inferred = compile_src(
        r#"
level L1
scheme S:
  encrypt(k: Byte[16], pt: Bytes) -> Bytes:
    return xor_bytes(pt, k)
  decrypt(k: Byte[32], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k)
"#,
    );
    assert!(error_codes(&type_mismatch_inferred).is_empty());
    assert!(warning_codes(&type_mismatch_inferred).contains(&"W_SCHEME_CONTRACT_TYPE_MISMATCH"));

    let type_mismatch_strict = compile_src(
        r#"
level L1
scheme S is SymEnc:
  encrypt(k: Byte[16], pt: Bytes) -> Bytes:
    return xor_bytes(pt, k)
  decrypt(k: Byte[32], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k)
"#,
    );
    assert!(error_codes(&type_mismatch_strict).contains(&"E_SCHEME_CONTRACT_TYPE_MISMATCH"));

    // (d) Shape mismatch (`encrypt -> Bytes` vs `decrypt(k, ct: Bool)`)
    let shape_inferred = compile_src(
        r#"
level L1
scheme S:
  encrypt(k: Byte[16], pt: Bytes) -> Bytes:
    return xor_bytes(pt, k)
  decrypt(k: Byte[16], ct: Bool) -> Bytes:
    return k
"#,
    );
    assert!(error_codes(&shape_inferred).is_empty());
    assert!(warning_codes(&shape_inferred).contains(&"W_SCHEME_SHAPE_MISMATCH"));

    let shape_strict = compile_src(
        r#"
level L1
scheme S is SymEnc:
  encrypt(k: Byte[16], pt: Bytes) -> Bytes:
    return xor_bytes(pt, k)
  decrypt(k: Byte[16], ct: Bool) -> Bytes:
    return k
"#,
    );
    assert!(error_codes(&shape_strict).contains(&"E_SCHEME_SHAPE_MISMATCH"));

    // (e) Ambiguous roles (two unshared non-context params in `encrypt`)
    let ambig_inferred = compile_src(
        r#"
level L1
scheme S:
  encrypt(k: Byte[16], a: Bytes, b: Bytes) -> Bytes:
    return xor_bytes(a || b, k)
  decrypt(k: Byte[16], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k)
"#,
    );
    assert!(error_codes(&ambig_inferred).is_empty());
    assert!(warning_codes(&ambig_inferred).contains(&"W_SCHEME_ROLE_AMBIGUOUS"));

    let ambig_strict = compile_src(
        r#"
level L1
scheme S is SymEnc:
  encrypt(k: Byte[16], a: Bytes, b: Bytes) -> Bytes:
    return xor_bytes(a || b, k)
  decrypt(k: Byte[16], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k)
"#,
    );
    assert!(error_codes(&ambig_strict).contains(&"E_SCHEME_ROLE_AMBIGUOUS"));

    // (f) Legacy `: Bound` stays non-strict (warnings only, zero errors) — preserves pre-Phase-11 fixtures!
    let legacy_aead = compile_src(
        r#"
level L3
import std.crypto.AES_GCM

scheme CleanAead: AEAD:
  fn enc(k: Bytes, n: Bytes, aad: Bytes, pt: Bytes):
    return AES_GCM.encrypt(k, n, aad, pt)
"#,
    );
    assert!(
        error_codes(&legacy_aead).is_empty(),
        "legacy `: AEAD` must remain non-strict (0 errors), got: {:?}",
        legacy_aead.diagnostics
    );
    assert!(!legacy_aead.ir.schemes[0].strict_contract);
    assert!(legacy_aead.ir.schemes[0].is_aead);
    assert_eq!(
        legacy_aead.ir.schemes[0].legacy_bounds,
        vec![SchemeKind::SymEnc]
    );
    assert!(warning_codes(&legacy_aead).contains(&"W_SCHEME_MISSING_DECRYPT"));
}

#[test]
fn inferred_missing_partner_warnings_for_decrypt_verify_decaps() {
    let res = compile_src(
        r#"
level L1

scheme OnlyDec:
  decrypt(k: Byte[16], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k)

scheme OnlySign:
  sign(sk: Int, m: Bytes) -> Int:
    return sk + len(m)

scheme OnlyTag:
  tag(k: Byte[16], m: Bytes) -> Bytes:
    return k || m

scheme OnlyEncaps:
  encapsulate(pk: Byte[32]) -> (Byte[32], Byte[32]):
    r <-$ uniform(Byte[32])
    return (xor_bytes(pk, r), r)
"#,
    );
    assert!(error_codes(&res).is_empty());
    let warns = warning_codes(&res);
    assert!(warns.contains(&"W_SCHEME_MISSING_ENCRYPT"));
    assert_eq!(
        warns.iter().filter(|&&c| c == "W_SCHEME_MISSING_VERIFY").count(),
        2
    );
    assert!(warns.contains(&"W_SCHEME_MISSING_DECAPS"));
}

// ===========================================================================
// 4. `@one_way` and `@allow(scheme_missing_inverse)` Suppression
// ===========================================================================

#[test]
fn one_way_and_allow_suppress_missing_decrypt_warning() {
    let one_way_res = compile_src(
        r#"
level L1
@one_way
scheme Trapdoor:
  encrypt(k: Byte[16], m: Bytes) -> Bytes:
    return xor_bytes(m, k)
"#,
    );
    assert!(one_way_res.ir.schemes[0].one_way);
    assert!(!warning_codes(&one_way_res).contains(&"W_SCHEME_MISSING_DECRYPT"));

    let allow_res = compile_src(
        r#"
level L1
@allow(scheme_missing_inverse)
scheme PartialEnc:
  encrypt(k: Byte[16], m: Bytes) -> Bytes:
    return xor_bytes(m, k)
"#,
    );
    assert!(allow_res.ir.schemes[0].allow_missing_inverse);
    assert!(!warning_codes(&allow_res).contains(&"W_SCHEME_MISSING_DECRYPT"));
}

// ===========================================================================
// 5. Shared Randomness Detector (J.7-8) & Deterministic Hash Enforcement
// ===========================================================================

#[test]
fn hash_with_randomness_direct_or_transitive_fails_is_hash() {
    // Direct `<-$` in `hash`
    let sample_hash = compile_src(
        r#"
level L1
scheme BadHash1 is Hash:
  hash(x: Bytes) -> Bytes:
    r <-$ uniform(Byte[16])
    return x || r
"#,
    );
    assert!(error_codes(&sample_hash).contains(&"E_SCHEME_KIND_MISMATCH"));
    assert!(sample_hash.ir.schemes[0].methods[0].probabilistic);

    // Direct `cbd(2)` call in `hash`
    let cbd_hash = compile_src(
        r#"
level L1
scheme BadHash2 is Hash:
  hash(x: Int) -> Int:
    return x + cbd(2)
"#,
    );
    assert!(error_codes(&cbd_hash).contains(&"E_SCHEME_KIND_MISMATCH"));
    assert!(cbd_hash.ir.schemes[0].methods[0].probabilistic);

    // Transitive sibling helper using `bernoulli`
    let transitive_hash = compile_src(
        r#"
level L1
scheme BadHash3 is Hash:
  noise() -> Int:
    return bernoulli(1)
  hash(x: Int) -> Int:
    return x + noise()
"#,
    );
    assert!(error_codes(&transitive_hash).contains(&"E_SCHEME_KIND_MISMATCH"));

    // Transitive call to randomized stdlib method (`ElGamal.encrypt`, `MLKEM.encapsulate`)
    let stdlib_rand_hash = compile_src(
        r#"
level L1
import std.crypto.ElGamal

scheme BadHash4 is Hash:
  hash(pk: Int, m: Int) -> Int:
    c = ElGamal.encrypt(pk, m)
    return len(c)
"#,
    );
    assert!(error_codes(&stdlib_rand_hash).contains(&"E_SCHEME_KIND_MISMATCH"));

    // Direct unit checks of `is_expr_probabilistic` / `is_stmts_probabilistic`
    let ast = parse(
        r#"
level L1
fn f(x: Int) -> Int:
  y = laplace(x)
  return y
fn g(x: Int) -> Int:
  return x + 1
"#,
    )
    .unwrap();
    let empty = BTreeSet::new();
    let proofoven_syntax::TopDecl::Fn { body: f_body, .. } = &ast.items[1].node else {
        panic!("expected fn f");
    };
    let proofoven_syntax::TopDecl::Fn { body: g_body, .. } = &ast.items[2].node else {
        panic!("expected fn g");
    };
    assert!(is_stmts_probabilistic(f_body, &empty));
    assert!(!is_stmts_probabilistic(g_body, &empty));
    if let proofoven_syntax::Stmt::Assign { value, .. } = &f_body[0].node {
        assert!(is_expr_probabilistic(&value.node, &empty));
    }
}

// ===========================================================================
// 6. Canonical Type Equivalence (`type Alpha = Z_26`, `Byte`≡`Bits(8)`, `Byte[*]`≡`Bytes`)
// ===========================================================================

#[test]
fn canonical_type_equivalence_passes_and_modulus_mismatch_fails() {
    let equiv_ok = compile_src(
        r#"
level L1
type Alpha = Z_26

scheme CanonShift is SymEnc:
  keygen() -> Alpha:
    k <-$ uniform(Z_26)
    return k
  encrypt(k: Z(26), nonce: Bits(8), m: Byte[*]) -> Byte[*]:
    return m
  decrypt(k: Alpha, nonce: Byte, ct: Bytes) -> Bytes:
    return ct
"#,
    );
    assert!(
        error_codes(&equiv_ok).is_empty(),
        "canonical equivalences (`Alpha`==`Z(26)`, `Byte`==`Bits(8)`, `Byte[*]`==`Bytes`) must pass with 0 errors, got: {:?}",
        equiv_ok.diagnostics
    );

    // Distinct moduli `Z_26` vs `Z_27` must fail contract check under `is SymEnc`!
    let mod_mismatch = compile_src(
        r#"
level L1
scheme ModMismatch is SymEnc:
  encrypt(k: Z_26, m: Z_26) -> Z_26:
    return m + k
  decrypt(k: Z_27, c: Z_26) -> Z_26:
    return c - k
"#,
    );
    assert!(error_codes(&mod_mismatch).contains(&"E_SCHEME_CONTRACT_TYPE_MISMATCH"));
}

// ===========================================================================
// 7. Tuple Destructuring, Defaulted Params, `@roles(...)`, and `SchemeAlias`
// ===========================================================================

#[test]
fn tuple_destructuring_roles_and_scheme_alias_work_cleanly() {
    let src = r#"
level L1

scheme DestructPke is PKE:
  keygen() -> (Int, Int):
    sk <-$ uniform(Int)
    return (sk + 1, sk)
  encrypt(pk: Int, m: Int) -> (Int, Int):
    r <-$ uniform(Int)
    return (r, m + pk + r)
  decrypt(sk: Int, c1: Int, c2: Int, max_m: Int = 65536) -> Int:
    return (c2 - c1 - (sk + 1)) % max_m

scheme ExplicitRoles is PKE:
  keygen() -> (Int, Int):
    sk <-$ uniform(Int)
    return (sk + 1, sk)
  @roles(pk = "pub", msg = "plain")
  encrypt(pub: Int, plain: Int) -> (Int, Int):
    r <-$ uniform(Int)
    return (r, plain + pub + r)
  @roles(sk = "sec", ct = ["u", "v"])
  decrypt(sec: Int, u: Int, v: Int, bound: Int) -> Int:
    return (v - u - (sec + 1)) % bound

scheme AliasShift(n: Nat = 26) is SymEnc:
  encrypt(pt: Int, k: Int) -> Int:
    return (pt + k) % n
  decrypt = encrypt^-1
"#;

    let res = compile_src(src);
    assert!(
        error_codes(&res).is_empty(),
        "tuple destructuring, @roles, and SchemeAlias must pass with 0 errors, got: {:?}",
        res.diagnostics
    );

    let destruct = res.ir.schemes.iter().find(|s| s.name == "DestructPke").unwrap();
    assert_eq!(destruct.roles.as_ref().unwrap().ct, vec!["c1", "c2"]);

    let explicit = res
        .ir
        .schemes
        .iter()
        .find(|s| s.name == "ExplicitRoles")
        .unwrap();
    let er = explicit.roles.as_ref().unwrap();
    assert_eq!(er.pk.as_deref(), Some("pub"));
    assert_eq!(er.sk.as_deref(), Some("sec"));
    assert_eq!(er.msg.as_deref(), Some("plain"));
    assert_eq!(er.ct, vec!["u", "v"]);

    let alias_scheme = res
        .ir
        .schemes
        .iter()
        .find(|s| s.name == "AliasShift")
        .unwrap();
    assert!(alias_scheme.methods.iter().any(|m| m.name == "decrypt" && m.is_alias));
    assert!(
        !alias_scheme
            .body_warnings
            .iter()
            .any(|w| w.code == "W_SCHEME_UNUSED_PARAM"),
        "alias methods must not trigger W_SCHEME_UNUSED_PARAM"
    );
}

// ===========================================================================
// 8. Body-Level Warnings Stay Warnings Even Under `is SymEnc`
// ===========================================================================

#[test]
fn body_warnings_stay_warnings_even_under_strict_is_symenc() {
    let res = compile_src(
        r#"
level L1

scheme UnusedAndDet is SymEnc:
  encrypt(k: Byte[16], m: Bytes) -> Bytes:
    return m
  decrypt(k: Byte[16], ct: Bytes) -> Bytes:
    return ct

scheme WeakKey is SymEnc:
  keygen() -> Bits(128):
    k <-$ uniform(Bits(128))
    return k
  encrypt(k: Int, m: Int) -> Int:
    r <-$ uniform(Int)
    return m + k + r
  decrypt(k: Int, ct: Int) -> Int:
    return ct - k
"#,
    );

    // CHK-07 makes `Bits(128)` and `Int` distinct, so the `WeakKey` keygen/key-param
    // mismatch is now a contract error; all body warnings still remain warnings.
    let errs = error_codes(&res);
    assert_eq!(
        errs,
        vec!["E_SCHEME_CONTRACT_TYPE_MISMATCH"],
        "only the strict Bits/Int scheme contract mismatch may be an error, got: {:?}",
        res.diagnostics
    );

    let warns = warning_codes(&res);
    assert!(warns.contains(&"W_SCHEME_UNUSED_PARAM"));
    assert!(warns.contains(&"W_SCHEME_NO_KEYGEN"));
    assert!(warns.contains(&"W_SCHEME_DETERMINISTIC_ENCRYPT"));
    assert!(warns.contains(&"W_SCHEME_WEAK_KEY_TYPE"));
}

// ===========================================================================
// 9. `@correctness(delta = ...)`, `@auto_test(trials = ...)`, `@no_auto_test`
// ===========================================================================

#[test]
fn scheme_attributes_populate_scheme_info_metadata() {
    let res = compile_src(
        r#"
level L1

@correctness(delta = 2^-128)
@auto_test(trials = 1000)
scheme LatticeToy is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], nonce: Byte[12], m: Bytes) -> Bytes:
    return xor_bytes(m, k || nonce)
  decrypt(k: Byte[16], nonce: Byte[12], ct: Bytes) -> Bytes:
    return xor_bytes(ct, k || nonce)

@no_auto_test
scheme SkipMe is Hash:
  hash(x: Bytes) -> Bytes:
    return x
"#,
    );
    assert!(error_codes(&res).is_empty());

    let lat = &res.ir.schemes[0];
    assert_eq!(lat.auto_test_trials, Some(1000));
    assert!(!lat.no_auto_test);
    assert_eq!(
        lat.correctness_delta,
        Some((
            "1".to_string(),
            "340282366920938463463374607431768211456".to_string()
        ))
    );
    let delta_f64 = lat.correctness_delta_f64().expect("delta f64");
    let expected = 2.0_f64.powi(-128);
    assert!((delta_f64 - expected).abs() / expected < 1e-12);

    let skip = &res.ir.schemes[1];
    assert!(skip.no_auto_test);
    assert_eq!(skip.auto_test_trials, None);
    assert_eq!(skip.correctness_delta, None);
}

// ===========================================================================
// 10. Spec 15 Slice 1 Canonical Fixture: `elgamal_ind_cpa_v3.oven`
// ===========================================================================

#[test]
fn elgamal_ind_cpa_v3_passes_pass_21_with_zero_errors() {
    let fixture_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../tests/phase11_slice1/elgamal_ind_cpa_v3.oven");
    let src = std::fs::read_to_string(&fixture_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", fixture_path.display()));
    let res = compile_src(&src);

    assert!(
        error_codes(&res).is_empty(),
        "elgamal_ind_cpa_v3.oven must pass with 0 errors, got: {:?}",
        res.diagnostics
    );

    assert_eq!(res.ir.schemes.len(), 1);
    let elg = &res.ir.schemes[0];
    assert_eq!(elg.name, "MyElGamal");
    assert_eq!(elg.qualified_name, "ElGamalDemo.MyElGamal");
    assert_eq!(elg.inferred_kind, Some(SchemeKind::PKE));
    assert_eq!(elg.declared_kinds, vec![SchemeKind::PKE]);
    assert_eq!(elg.effective_kind, Some(SchemeKind::PKE));
    assert!(elg.strict_contract);
    assert!(elg.probabilistic_encrypt);
    assert_eq!(elg.applicable_notions, vec!["IND_CPA", "IND_CCA2", "OW_CPA"]);
    assert!(elg.contract_diags.is_empty());
    assert!(elg.body_warnings.is_empty());

    let roles = elg.roles.as_ref().expect("inferred roles for MyElGamal");
    assert_eq!(roles.pk.as_deref(), Some("pk"));
    assert_eq!(roles.sk.as_deref(), Some("sk"));
    assert_eq!(roles.msg.as_deref(), Some("m"));
    assert_eq!(roles.ct, vec!["c"]);
}

#[test]
fn rt_w14_11_short_nonce_warning_unified_across_scheme_kinds() {
    let src = r#"
level L1

scheme WeakSig is Sig:
  fn keygen() -> (Bits(128), Bits(128)):
    sk <-$ Bits(128)
    return (sk, sk)
  fn sign(m: Bits(128), sk: Bits(128)) -> (Bits(8), Bits(128)):
    k <-$ Bits(8)
    return (k, m xor sk)
  fn verify(m: Bits(128), sig: (Bits(8), Bits(128)), pk: Bits(128)) -> Bool:
    (k, s) = sig
    return (s xor pk) == m

scheme StrongSig is Sig:
  fn keygen() -> (Bits(128), Bits(128)):
    sk <-$ Bits(128)
    return (sk, sk)
  fn sign(m: Bits(128), sk: Bits(128)) -> (Bits(128), Bits(128)):
    k <-$ Bits(128)
    return (k, m xor sk)
  fn verify(m: Bits(128), sig: (Bits(128), Bits(128)), pk: Bits(128)) -> Bool:
    (k, s) = sig
    return (s xor pk) == m

scheme WeakPke is PKE:
  fn keygen() -> (Bits(128), Bits(128)):
    sk <-$ Bits(128)
    return (sk, sk)
  fn encrypt(pt: Bits(128), pk: Bits(128)) -> (Bits(16), Bits(128)):
    r <-$ Bits(16)
    return (r, pt xor pk)
  fn decrypt(ct: (Bits(16), Bits(128)), sk: Bits(128)) -> Bits(128):
    (r, c) = ct
    return c xor sk

scheme WeakKem is KEM:
  fn keygen() -> (Bits(128), Bits(128)):
    sk <-$ Bits(128)
    return (sk, sk)
  fn encaps(pk: Bits(128)) -> (Bits(128), Bits(128)):
    r <-$ Bits(16)
    ss <-$ Bits(128)
    return (ss xor pk, ss)
  fn decaps(ct: Bits(128), sk: Bits(128)) -> Bits(128):
    return ct xor sk

scheme WeakKemOnlyShort is KEM:
  fn keygen() -> (Bits(128), Bits(128)):
    sk <-$ Bits(128)
    return (sk, sk)
  fn encaps(pk: Bits(128)) -> (Bits(16), Bits(16)):
    r <-$ Bits(16)
    return (r, r)
  fn decaps(ct: Bits(16), sk: Bits(128)) -> Bits(16):
    return ct

scheme WeakAead is AEAD:
  fn keygen() -> Bits(128):
    return <-$ Bits(128)
  fn encrypt(pt: Bits(128), key: Bits(128), nonce: Bits(32), aad: Bits(64)) -> (Bits(128), Bits(32)):
    return (pt xor key, nonce)
  fn decrypt(ct: (Bits(128), Bits(32)), key: Bits(128), nonce: Bits(32), aad: Bits(64)) -> Bits(128):
    (c, t) = ct
    return c xor key

scheme StrongAead is AEAD:
  fn keygen() -> Bits(128):
    return <-$ Bits(128)
  fn encrypt(pt: Bits(128), key: Bits(128), nonce: Bits(96), aad: Bits(64)) -> (Bits(128), Bits(96)):
    b <-$ Bool
    return (pt xor key, nonce)
  fn decrypt(ct: (Bits(128), Bits(96)), key: Bits(128), nonce: Bits(96), aad: Bits(64)) -> Bits(128):
    (c, n) = ct
    return c xor key
"#;
    let res = compile_src(src);
    let short_nonce_msgs: Vec<String> = res
        .ir
        .schemes
        .iter()
        .flat_map(|s| s.body_warnings.iter())
        .filter(|w| w.code == "W_SCHEME_SHORT_NONCE")
        .map(|w| w.message.clone())
        .collect();

    assert!(
        short_nonce_msgs.iter().any(|m| m.contains("WeakSig")),
        "WeakSig (k <-$ Bits(8)) must emit W_SCHEME_SHORT_NONCE: {short_nonce_msgs:?}"
    );
    assert!(
        short_nonce_msgs.iter().any(|m| m.contains("WeakPke")),
        "WeakPke (r <-$ Bits(16)) must emit W_SCHEME_SHORT_NONCE: {short_nonce_msgs:?}"
    );
    assert!(
        short_nonce_msgs.iter().any(|m| m.contains("WeakKemOnlyShort")),
        "WeakKemOnlyShort (r <-$ Bits(16)) must emit W_SCHEME_SHORT_NONCE: {short_nonce_msgs:?}"
    );
    assert!(
        short_nonce_msgs.iter().any(|m| m.contains("WeakAead")),
        "WeakAead (nonce: Bits(32)) must emit W_SCHEME_SHORT_NONCE: {short_nonce_msgs:?}"
    );
    assert!(
        !short_nonce_msgs.iter().any(|m| m.contains("StrongSig")),
        "StrongSig (k <-$ Bits(128)) must not emit W_SCHEME_SHORT_NONCE: {short_nonce_msgs:?}"
    );
    assert!(
        !short_nonce_msgs.iter().any(|m| m.contains("WeakKem'")),
        "WeakKem with 128-bit ss sample must not emit W_SCHEME_SHORT_NONCE: {short_nonce_msgs:?}"
    );
    assert!(
        !short_nonce_msgs.iter().any(|m| m.contains("StrongAead")),
        "StrongAead with 96-bit nonce flowing to output must not emit W_SCHEME_SHORT_NONCE: {short_nonce_msgs:?}"
    );
}
