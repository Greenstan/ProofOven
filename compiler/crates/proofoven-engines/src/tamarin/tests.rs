#![cfg(test)]

use super::helpers::replace_ident_token;
use super::validate_tamarin_model;

#[test]
fn guard_917_rejects_last_in_restriction_and_raw_axiom() {
    let bad = r#"
theory Bad
begin
restriction BadLast:
  "All x #i. Foo(x)@i ==> last(#i)"
end
"#;
    assert!(validate_tamarin_model(bad).is_err());

    let bad_ws = r#"
theory BadWs
begin
restriction BadLastWs:
  "All x #i. Foo(x)@i ==> last  (#i)"
end
"#;
    assert!(validate_tamarin_model(bad_ws).is_err());

    let bad_axiom = "theory Bad\nbegin\naxiom Fake: \"All #i. Foo()@i\"\nend\n";
    assert!(validate_tamarin_model(bad_axiom).is_err());

    // Commented-out last() and clean restriction must pass!
    let good = r#"
theory Good
begin
// restriction Ignored: "All #i. last(#i)"
/* restriction AlsoIgnored: "All #i. last(#i)" */
restriction OneKeyPerAgent:
  "All A #i #j. Reg(A)@i & Reg(A)@j ==> #i = #j"
end
"#;
    assert!(validate_tamarin_model(good).is_ok());
}

#[test]
fn rt_w5_06_quote_aware_comment_strip_and_escaped_restriction_scan() {
    // Comment opener inside double-quoted string must NOT hide following `last(` or `axiom`.
    let hide_axiom = r#"
theory T
begin
rule R: [ ] --[ Note("/*") ]-> [ ]
axiom Evil: "All #i. Foo()@i"
end
"#;
    assert!(validate_tamarin_model(hide_axiom).is_err());

    // Escaped quote inside restriction formula must NOT terminate scanning before `last(#i)`.
    let escaped_last = r#"
theory T
begin
restriction R:
  "All x #i. Foo(\"bar\")@i ==> last(#i)"
end
"#;
    assert!(validate_tamarin_model(escaped_last).is_err());

    // Inline block comment must NOT fuse `axiom` with adjacent token.
    let fused_axiom = "theory T\nbegin\naxiom/*c*/Fake: \"true\"\nend\n";
    assert!(validate_tamarin_model(fused_axiom).is_err());
}

#[test]
fn rt_w5_12_replace_ident_token_respects_boundaries() {
    assert_eq!(
        replace_ident_token("In(<tag, ticket, t, $t, ~t, 't'>)", "t", "hmac(k, x)"),
        "In(<tag, ticket, hmac(k, x), $t, ~t, 't'>)"
    );
    assert_eq!(
        replace_ident_token("In(<k_ab, $A, ticket>)", "ticket", "hmac(k_bs, <k_ab, $A>)"),
        "In(<k_ab, $A, hmac(k_bs, <k_ab, $A>)>)"
    );
}
