#![cfg(test)]

use super::hover::build_scheme_member_hover_markdown;

#[test]
fn scheme_alias_hover_includes_tier_c_derived_source() {
    let src = "scheme Caesar is SymEnc:\n  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:\n    [ c + k | c in pt ]\n  decrypt = encrypt^-1\n";
    let ast = proofoven_syntax::parse(src).expect("parse");
    let md = build_scheme_member_hover_markdown(&ast, src, 0, 0, Some("Caesar"), "decrypt")
        .expect("decrypt hover");
    assert!(md.contains("Caesar.decrypt = encrypt^-1"), "{md}");
    assert!(md.contains("Derived inverse (Tier C)"), "{md}");
    assert!(md.contains("fn decrypt("), "{md}");
    assert!(md.contains("c - k"), "{md}");
}
