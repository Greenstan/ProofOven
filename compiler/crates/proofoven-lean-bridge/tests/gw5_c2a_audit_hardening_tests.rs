//! Spec 17 Wave C2A-4 regression tests for `proofoven-lean-bridge::audit`:
//! - Lean 4 raw string literals (`r#"..."#`, `r##"..."##`, etc.) never cause false positives
//!   for forbidden keywords inside raw strings.
//! - Forbidden keywords (`unsafe`, `axiom`, etc.) immediately after raw strings or after raw
//!   strings containing nested quotes/hashes are always caught.
//! - Unclosed raw strings terminate cleanly without panicking or looping infinitely.

use proofoven_lean_bridge::audit::{
    contains_sorry_token, extract_declared_axioms, extract_forbidden_source_keywords,
    strip_comments_and_strings,
};

#[test]
fn c2a_raw_strings_do_not_flag_inner_forbidden_keywords() {
    let single_hash = "def msg := r#\"unsafe def x := 1\"#\n";
    assert!(
        extract_forbidden_source_keywords(single_hash).is_empty(),
        "forbidden keyword inside r#\"...\"# must not be flagged: {:?}",
        extract_forbidden_source_keywords(single_hash)
    );
    assert!(
        extract_declared_axioms(single_hash).is_empty(),
        "axiom keyword inside r#\"...\"# must not be flagged"
    );

    let double_hash = "def msg := r##\"axiom bad : False\"##\n";
    assert!(
        extract_forbidden_source_keywords(double_hash).is_empty(),
        "forbidden keyword inside r##\"...\"## must not be flagged"
    );
    assert!(
        extract_declared_axioms(double_hash).is_empty(),
        "axiom inside r##\"...\"## must not be flagged: {:?}",
        extract_declared_axioms(double_hash)
    );
    assert!(
        !contains_sorry_token("def msg := r##\"sorry admit\"##\n"),
        "sorry/admit inside r##\"...\"## must not be flagged"
    );
}

#[test]
fn c2a_forbidden_keyword_immediately_after_raw_string_is_caught() {
    let src = "let s := r#\"hello\"#; unsafe def y := 1\n";
    let hits = extract_forbidden_source_keywords(src);
    assert_eq!(
        hits,
        vec!["forbidden_kw:unsafe".to_string()],
        "expected unsafe after raw string to be caught, got: {hits:?}"
    );

    let no_space = "def s := r#\"hello\"#unsafe\n";
    assert_eq!(
        extract_forbidden_source_keywords(no_space),
        vec!["forbidden_kw:unsafe".to_string()],
        "expected unsafe immediately abutting closing \"# to be caught"
    );

    let after_interp = "def s := s!\"{r#\"hello\"#}\"; partial def loop := loop\n";
    assert_eq!(
        extract_forbidden_source_keywords(after_interp),
        vec!["forbidden_kw:partial".to_string()],
        "expected partial after interpolated raw string to be caught"
    );
}

#[test]
fn c2a_nested_quotes_and_hashes_inside_raw_string_cannot_hide_trailing_axiom() {
    let src = "def s := r##\"foo \"# bar\"## axiom evil : False\n";
    let stripped = strip_comments_and_strings(src);
    assert!(
        stripped.contains("axiom evil"),
        "expected trailing `axiom evil` to survive stripping, got: {stripped:?}"
    );
    let axioms = extract_declared_axioms(src);
    assert_eq!(
        axioms,
        vec!["evil".to_string()],
        "expected `evil` axiom after nested \"# in r##\"...\"##, got: {axioms:?}"
    );

    let kw_src = "def s := r##\"foo \"# \"bar\"## unsafe def z := 0\n";
    assert_eq!(
        extract_forbidden_source_keywords(kw_src),
        vec!["forbidden_kw:unsafe".to_string()],
        "expected `unsafe` after nested quotes/hashes in r##\"...\"## to be caught"
    );
}

#[test]
fn c2a_unclosed_raw_string_terminates_cleanly_without_panic() {
    let src = "let s := r#\"oops";
    let stripped = strip_comments_and_strings(src);
    assert!(
        !stripped.contains("oops"),
        "unclosed raw string body should be consumed cleanly, got: {stripped:?}"
    );
    assert!(extract_forbidden_source_keywords(src).is_empty());
    assert!(extract_declared_axioms(src).is_empty());

    let interp_unclosed = "let s := s!\"{r#\"oops";
    let _ = strip_comments_and_strings(interp_unclosed);
    assert!(extract_forbidden_source_keywords(interp_unclosed).is_empty());
    assert!(extract_declared_axioms(interp_unclosed).is_empty());
}

#[test]
fn d4_m5_extract_declared_axioms_handles_delimiters_and_guillemets() {
    let cases = [
        ("semicolon_no_space", "def x := 0;axiom evil : False\n"),
        ("paren_wrapped", "(axiom evil : False)\n"),
        ("guillemet_abutted", "axiom«evil» : False\n"),
        ("guillemet_spaced", "axiom «evil» : False\n"),
        ("brace_delimited", "{axiom evil : False}\n"),
        ("bracket_delimited", "[axiom evil : False]\n"),
        ("comma_delimited", "def a := 1,axiom evil : False\n"),
        ("colon_tight", "axiom evil:False\n"),
    ];
    for (tag, src) in cases {
        let axioms = extract_declared_axioms(src);
        assert_eq!(
            axioms,
            vec!["evil".to_string()],
            "[{tag}] expected extract_declared_axioms to catch `evil`, got: {axioms:?}"
        );
    }

    assert!(
        extract_declared_axioms("def «axiom» : Nat := 0\n").is_empty(),
        "guillemet-escaped identifier «axiom» must not trigger axiom detection"
    );

    let namespaced = "namespace Foo\naxiom«evil» : False\nend Foo\n";
    assert_eq!(
        extract_declared_axioms(namespaced),
        vec!["Foo.evil".to_string()]
    );
}
