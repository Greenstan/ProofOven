use proofoven_ir::lower_and_check;
use proofoven_syntax::{
    parse, StubIdealModelKind, TopDecl,
};

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"))
}

fn parse_err(src: &str) -> Vec<proofoven_syntax::ParseError> {
    match parse(src) {
        Ok(_) => panic!("expected parse error\nsrc:\n{src}"),
        Err(e) => e,
    }
}

#[test]
fn tool04_property_trials_and_args_are_validated_at_parse_time() {
    for (src, needle) in [
        ("level L1\nproperty \"p\" (trials = 0):\n  assert(true)\n", "positive integer"),
        ("level L1\nproperty \"p\" (trials = -5):\n  assert(true)\n", "positive integer literal"),
        ("level L1\nproperty \"p\" (trials = \"abc\"):\n  assert(true)\n", "positive integer literal"),
        ("level L1\nproperty \"p\" (trials = 5, bogus = 9):\n  assert(true)\n", "unknown property argument"),
        ("level L1\nproperty \"p\" (trials = 5, trials = 6):\n  assert(true)\n", "duplicate `trials`"),
        ("level L1\nproperty \"p\" (5):\n  assert(true)\n", "unexpected positional argument"),
        ("level L1\nproperty \"p\" (trials = 100000000000000000000000000000000000000000):\n  assert(true)\n", "positive integer literal"),
    ] {
        let errs = parse_err(src);
        assert!(
            errs.iter().any(|e| e.message.contains(needle)),
            "expected error containing {needle:?}, got {errs:?}"
        );
    }
    let ast = parse_ok("level L1\nproperty \"ok\" (trials = 7):\n  assert(true)\n");
    let TopDecl::Property { trials, .. } = &ast.items[1].node else {
        panic!("expected Property");
    };
    assert_eq!(*trials, 7);
}

#[test]
fn dcl19_stub_as_ideal_is_structured_not_debug_text() {
    let src = r#"
level L1
stub H : Bits(8) -> Bits(8) as RandomOracle("domain/a")
stub F : Bits(8) -> Bits(8) as IdealPRF
stub G : Bits(8) -> Bits(8) as F_OT(x, y)
"#;
    let ast = parse_ok(src);
    let TopDecl::Stub { as_ideal, .. } = &ast.items[1].node else {
        panic!("expected stub H");
    };
    let h = as_ideal.as_ref().expect("H as_ideal").node.clone();
    assert_eq!(h.kind, StubIdealModelKind::RandomOracle);
    assert_eq!(h.name, "RandomOracle");
    assert_eq!(h.args, vec!["domain/a".to_string()]);
    assert!(h.is_random_oracle());
    assert!(h.is_rom_or_fs());
    assert_eq!(h.random_oracle_tag(), Some("domain/a"));

    let TopDecl::Stub { as_ideal, .. } = &ast.items[2].node else {
        panic!("expected stub F");
    };
    let f = as_ideal.as_ref().expect("F as_ideal").node.clone();
    assert_eq!(f.kind, StubIdealModelKind::IdealPrf);
    assert!(!f.is_random_oracle());
    assert!(!f.is_rom_or_fs());

    let TopDecl::Stub { as_ideal, .. } = &ast.items[3].node else {
        panic!("expected stub G");
    };
    let g = as_ideal.as_ref().expect("G as_ideal").node.clone();
    assert_eq!(g.kind, StubIdealModelKind::Functionality);
    assert_eq!(g.args, vec!["x".to_string(), "y".to_string()]);

    // Structured random-oracle tags still feed Gate 3 domain-separation collisions.
    let dup_src = r#"
level L1
stub H1 : Bits(8) -> Bits(8) as RandomOracle("shared/tag")
stub H2 : Bits(8) -> Bits(8) as RandomOracle("shared/tag")
"#;
    let res = lower_and_check(parse_ok(dup_src));
    assert!(
        res.diagnostics.iter().any(|d| d.code == "E_ADEQ_DOMAIN_SEP_COLLISION"),
        "expected structured tag collision, got: {:?}",
        res.diagnostics
    );
}
