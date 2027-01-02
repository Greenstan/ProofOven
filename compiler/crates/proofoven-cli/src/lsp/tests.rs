#![cfg(test)]

use super::hover::build_scheme_member_hover_markdown;
use super::position::qualified_ident_at_position;
use super::symbols::{collect_document_symbols, SYMBOL_INTERFACE, SYMBOL_METHOD};
use proofoven_syntax::{Expr, Param, SourceFile, Span, Spanned, TopDecl, TypeExpr, UnaryOp};
use serde_json::Value;

fn assert_valid_symbol_ranges(sym: &Value) {
    let rs = (
        sym["range"]["start"]["line"].as_u64().unwrap(),
        sym["range"]["start"]["character"].as_u64().unwrap(),
    );
    let re = (
        sym["range"]["end"]["line"].as_u64().unwrap(),
        sym["range"]["end"]["character"].as_u64().unwrap(),
    );
    let ss = (
        sym["selectionRange"]["start"]["line"].as_u64().unwrap(),
        sym["selectionRange"]["start"]["character"]
            .as_u64()
            .unwrap(),
    );
    let se = (
        sym["selectionRange"]["end"]["line"].as_u64().unwrap(),
        sym["selectionRange"]["end"]["character"].as_u64().unwrap(),
    );
    assert!(rs <= re, "inverted range on {}: {rs:?} > {re:?}", sym["name"]);
    assert!(
        ss <= se,
        "inverted selectionRange on {}: {ss:?} > {se:?}",
        sym["name"]
    );
    assert!(
        rs <= ss && se <= re,
        "selectionRange {ss:?}..{se:?} not contained in range {rs:?}..{re:?} for {}",
        sym["name"]
    );
    if let Some(children) = sym["children"].as_array() {
        for child in children {
            assert_valid_symbol_ranges(child);
        }
    }
}

#[test]
fn document_symbol_handles_scheme_kinds_and_scheme_alias_ast() {
    let src = "\
scheme MyShift is SymEnc + MAC:
  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return pt
  decrypt = encrypt^-1
";
    let scheme_span = Span::new(0, src.len(), 1, 1);
    let enc_start = src.find("encrypt(").unwrap();
    let enc_end = src.find("  decrypt").unwrap();
    let dec_start = src.find("decrypt").unwrap();
    let rhs_start = src.find("encrypt^-1").unwrap();
    let rhs_end = rhs_start + "encrypt^-1".len();

    let ast = SourceFile {
        source: src.to_string(),
        items: vec![Spanned::new(
            TopDecl::Scheme {
                attrs: Vec::new(),
                name: "MyShift".to_string(),
                params: Vec::new(),
                kinds: vec!["SymEnc".to_string(), "MAC".to_string()],
                bounds: Vec::new(),
                body: vec![
                    Spanned::new(
                        TopDecl::Fn {
                            attrs: Vec::new(),
                            name: "encrypt".to_string(),
                            params: vec![
                                Param {
                                    name: "pt".to_string(),
                                    ty: Some(TypeExpr::Array {
                                        elem: Box::new(TypeExpr::Named {
                                            path: vec!["Z_26".to_string()],
                                            args: Vec::new(),
                                        }),
                                        len: None,
                                    }),
                                    default: None,
                                    is_secparam: false,
                                    is_const: false,
                                    attrs: Vec::new(),
                                },
                                Param {
                                    name: "k".to_string(),
                                    ty: Some(TypeExpr::Named {
                                        path: vec!["Z_26".to_string()],
                                        args: Vec::new(),
                                    }),
                                    default: None,
                                    is_secparam: false,
                                    is_const: false,
                                    attrs: Vec::new(),
                                },
                            ],
                            ret: Some(TypeExpr::Array {
                                elem: Box::new(TypeExpr::Named {
                                    path: vec!["Z_26".to_string()],
                                    args: Vec::new(),
                                }),
                                len: None,
                            }),
                            cost: None,
                            decreases: None,
                            body: Vec::new(),
                        },
                        Span::new(enc_start, enc_end, 2, 3),
                    ),
                    Spanned::new(
                        TopDecl::SchemeAlias {
                            attrs: Vec::new(),
                            name: "decrypt".to_string(),
                            value: Spanned::new(
                                Expr::Unary {
                                    op: UnaryOp::Inv,
                                    expr: Box::new(Spanned::new(
                                        Expr::Ident("encrypt".to_string()),
                                        Span::new(rhs_start, rhs_start + "encrypt".len(), 4, 13),
                                    )),
                                },
                                Span::new(rhs_start, rhs_end, 4, 13),
                            ),
                        },
                        Span::new(dec_start, rhs_end, 4, 3),
                    ),
                ],
            },
            scheme_span,
        )],
    };

    let syms = collect_document_symbols(src, &ast);
    assert_eq!(syms.len(), 1);
    let scheme = &syms[0];
    assert_eq!(scheme["name"], "MyShift");
    assert_eq!(scheme["kind"], SYMBOL_INTERFACE);
    assert_eq!(scheme["detail"], "is SymEnc + MAC");
    assert_valid_symbol_ranges(scheme);

    let children = scheme["children"].as_array().unwrap();
    assert_eq!(children.len(), 2);
    assert_eq!(children[0]["name"], "encrypt");
    assert_eq!(children[0]["kind"], SYMBOL_METHOD);
    assert_eq!(children[0]["detail"], "(pt: Z_26[*], k: Z_26) -> Z_26[*]");
    assert_eq!(children[1]["name"], "decrypt");
    assert_eq!(children[1]["kind"], SYMBOL_METHOD);
    assert_eq!(children[1]["detail"], "= encrypt^-1");

    // Qualified hover on MyShift.encrypt and MyShift.decrypt
    let enc_md = build_scheme_member_hover_markdown(
        &ast,
        src,
        0,
        0,
        Some("MyShift"),
        "encrypt",
    )
    .expect("encrypt hover");
    assert!(
        enc_md.contains("```oven\nMyShift.encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]\n```"),
        "unexpected hover: {enc_md}"
    );

    let dec_md = build_scheme_member_hover_markdown(
        &ast,
        src,
        0,
        0,
        Some("MyShift"),
        "decrypt",
    )
    .expect("decrypt hover");
    assert!(
        dec_md.contains("```oven\nMyShift.decrypt = encrypt^-1\n```"),
        "unexpected hover: {dec_md}"
    );

    // Hover inside scheme block over `encrypt` on line 1
    let inside_md =
        build_scheme_member_hover_markdown(&ast, src, 1, 4, None, "encrypt").expect("inside hover");
    assert!(inside_md.contains("MyShift.encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]"));
}

#[test]
fn qualified_ident_extracts_scheme_and_member() {
    let src = "ct = MyShift.encrypt(pt, k)\npt = MyShift.decrypt(ct, k)\n";
    assert_eq!(
        qualified_ident_at_position(src, 0, 15),
        Some((Some("MyShift".to_string()), "encrypt".to_string()))
    );
    assert_eq!(
        qualified_ident_at_position(src, 1, 16),
        Some((Some("MyShift".to_string()), "decrypt".to_string()))
    );
    assert_eq!(
        qualified_ident_at_position(src, 0, 7),
        Some((None, "MyShift".to_string()))
    );
}
