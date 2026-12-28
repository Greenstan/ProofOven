use proofoven_ir::names::{
    display_from_any_internal, is_import_mangled, is_internal_name, mangle_imported,
    parse_imported, ImportMangle, NamespaceMemberKind, QualifiedName, IMPORT_PREFIX,
    QUALIFIED_PREFIX,
};
use std::collections::BTreeSet;

#[test]
fn round_trip_basic_and_nested_qualified_names() {
    let cases = vec![
        QualifiedName::top_level("encrypt"),
        QualifiedName::in_scheme("MyShift", "encrypt"),
        QualifiedName::in_module(vec!["Crypto".into()], "helper"),
        QualifiedName::in_module(vec!["Outer".into(), "Inner".into(), "Deep".into()], "f"),
        QualifiedName::in_module_scheme(vec!["Mod".into()], "MyShift", "encrypt"),
        QualifiedName::in_module_scheme(
            vec!["A".into(), "B".into()],
            "ElGamal",
            "keygen",
        ),
    ];

    for qn in &cases {
        let internal = qn.internal_name();
        assert!(
            internal.starts_with(QUALIFIED_PREFIX),
            "internal name must start with {QUALIFIED_PREFIX}: {internal}"
        );
        assert!(is_internal_name(&internal));
        let parsed = QualifiedName::parse_internal(&internal)
            .unwrap_or_else(|| panic!("failed to parse internal name: {internal}"));
        assert_eq!(&parsed, qn);
        assert_eq!(parsed.internal_name(), internal);
        assert_eq!(display_from_any_internal(&internal), qn.display_name());
    }
}

#[test]
fn display_names_are_clean_dotted_paths() {
    assert_eq!(QualifiedName::top_level("foo").display_name(), "foo");
    assert_eq!(
        QualifiedName::in_scheme("MyShift", "encrypt").display_name(),
        "MyShift.encrypt"
    );
    assert_eq!(
        QualifiedName::in_module(vec!["Mod".into()], "helper").display_name(),
        "Mod.helper"
    );
    assert_eq!(
        QualifiedName::in_module_scheme(vec!["Mod".into()], "MyShift", "encrypt").display_name(),
        "Mod.MyShift.encrypt"
    );
    assert_eq!(
        QualifiedName::in_module_scheme(
            vec!["Root".into(), "Sub".into()],
            "AesGcm",
            "decrypt"
        )
        .to_string(),
        "Root.Sub.AesGcm.decrypt"
    );
}

#[test]
fn collision_freedom_for_underscores_and_tricky_identifiers() {
    let candidates = vec![
        // Classic underscore boundary collision: A_B.c vs A.B_c
        QualifiedName::in_module(vec!["A_B".into()], "c"),
        QualifiedName::in_module(vec!["A".into()], "B_c"),
        // Double underscores inside identifiers vs separate modules
        QualifiedName::in_module(vec!["A__B".into()], "c"),
        QualifiedName::in_module(vec!["A".into(), "B".into()], "c"),
        QualifiedName::in_module(vec!["A".into()], "B__c"),
        QualifiedName::top_level("A__B__c"),
        // Module named like a scheme tag vs actual scheme
        QualifiedName::in_module(vec!["s_Foo".into()], "bar"),
        QualifiedName::in_module(vec!["s3_Foo".into()], "bar"),
        QualifiedName::in_scheme("Foo", "bar"),
        QualifiedName::in_scheme("s_Foo", "bar"),
        QualifiedName::top_level("s3_Foo__3_bar"),
        // Leading, trailing, and repeated underscores
        QualifiedName::in_module(vec!["_A".into()], "B_"),
        QualifiedName::in_module(vec!["A_".into()], "_B"),
        QualifiedName::in_module(vec!["__".into()], "__"),
        QualifiedName::in_scheme("__s", "__m"),
        QualifiedName::in_module_scheme(vec!["m1_x".into()], "s1_y", "1_z"),
        // Digits in names
        QualifiedName::in_module(vec!["M1".into()], "2f"),
        QualifiedName::in_module(vec!["M".into()], "1_2f"),
        // Empty edge cases still round-trip injectively
        QualifiedName::top_level(""),
        QualifiedName::in_module(vec!["".into()], ""),
        QualifiedName::in_scheme("", ""),
        QualifiedName::in_module_scheme(vec!["".into()], "", ""),
        // Multi-byte UTF-8 safety
        QualifiedName::in_module_scheme(vec!["Mod_α".into()], "Σ_Scheme", "enc_λ"),
    ];

    let mut seen = BTreeSet::new();
    for qn in &candidates {
        let internal = qn.internal_name();
        assert!(
            seen.insert(internal.clone()),
            "collision detected for {:?}: {}",
            qn,
            internal
        );
        let round_tripped = QualifiedName::parse_internal(&internal)
            .unwrap_or_else(|| panic!("failed to round-trip {:?} ({internal})", qn));
        assert_eq!(&round_tripped, qn);
    }

    assert_ne!(
        QualifiedName::in_module(vec!["A_B".into()], "c").internal_name(),
        QualifiedName::in_module(vec!["A".into()], "B_c").internal_name()
    );
}

#[test]
fn parse_internal_rejects_malformed_and_non_canonical_inputs() {
    let invalid = [
        "",
        "encrypt",
        "__q__",
        "__q__m3_Mod",
        "__q__m3_Mod__",
        "__q__s7_MyShift",
        "__q__s7_MyShift__",
        // Non-canonical leading zeros
        "__q__01_a",
        "__q__m03_Mod__1_a",
        "__q__s01_S__1_a",
        // Out of order: module after scheme
        "__q__s1_S__m1_M__1_a",
        // Duplicate scheme
        "__q__s1_A__s1_B__1_c",
        // Truncated or oversized lengths
        "__q__10_abc",
        "__q__999999999999999999999999999_a",
        // Trailing bytes after member
        "__q__1_a_extra",
        "__q__m1_M__1_a__1_b",
        // Missing underscore after length
        "__q__3abc",
        // Negative / non-digit length
        "__q__-1_a",
        // Mid-UTF-8-char length slice ('é' is 2 bytes)
        "__q__1_é",
        // Legacy formats are not canonical __q__
        "__mdeadbeef_helper",
        "__sMyShift__encrypt",
    ];

    for bad in invalid {
        assert_eq!(
            QualifiedName::parse_internal(bad),
            None,
            "expected None for malformed input: {bad:?}"
        );
    }
}

#[test]
fn import_mangling_round_trip_and_collision_freedom() {
    let m1 = ImportMangle::new("0123456789abcdef");
    let m2 = ImportMangle::from_canonical_path("/workspace/crypto/shift.oven");
    let m2_again = ImportMangle::from_canonical_path("/workspace/crypto/shift.oven");
    assert_eq!(m2, m2_again);
    assert_eq!(m2.file_digest_prefix().len(), 16);

    let bare_mangled = m1.mangle("encrypt");
    assert!(bare_mangled.starts_with(IMPORT_PREFIX));
    assert!(is_import_mangled(&bare_mangled));
    assert!(is_internal_name(&bare_mangled));
    assert_eq!(
        ImportMangle::parse_imported(&bare_mangled),
        Some(("0123456789abcdef".to_string(), "encrypt".to_string()))
    );
    assert_eq!(display_from_any_internal(&bare_mangled), "encrypt");

    // Idempotent helper does not double-mangle already-imported names
    assert_eq!(m1.mangle_if_unmangled(&bare_mangled), bare_mangled);
    assert_eq!(
        m1.mangle_if_unmangled("__m0123456789abcdef_legacy"),
        "__m0123456789abcdef_legacy"
    );

    // Qualified scheme method inside an imported module
    let qn = QualifiedName::in_module_scheme(vec!["Cipher".into()], "MyShift", "encrypt");
    let imported_qn = m2.mangle_qualified(&qn);
    assert_eq!(
        parse_imported(&imported_qn),
        Some((m2.file_digest_prefix().to_string(), qn.internal_name()))
    );
    assert_eq!(
        display_from_any_internal(&imported_qn),
        "Cipher.MyShift.encrypt"
    );

    // Prefix underscore boundary collision freedom
    let c1 = mangle_imported("ab_cd", "ef");
    let c2 = mangle_imported("ab", "cd_ef");
    assert_ne!(c1, c2);
    assert_eq!(parse_imported(&c1), Some(("ab_cd".into(), "ef".into())));
    assert_eq!(parse_imported(&c2), Some(("ab".into(), "cd_ef".into())));
}

#[test]
fn display_from_any_internal_handles_new_and_legacy_prefixes() {
    // New canonical qualified names
    assert_eq!(
        display_from_any_internal(
            &QualifiedName::in_module_scheme(vec!["M".into()], "Shift", "enc").internal_name()
        ),
        "M.Shift.enc"
    );
    assert_eq!(
        display_from_any_internal(&QualifiedName::in_scheme("Shift", "dec").internal_name()),
        "Shift.dec"
    );

    // New canonical import-mangled names
    assert_eq!(
        display_from_any_internal(&mangle_imported("deadbeef01234567", "helper")),
        "helper"
    );
    assert_eq!(
        display_from_any_internal(&mangle_imported(
            "deadbeef01234567",
            &QualifiedName::in_scheme("MyShift", "encrypt").internal_name()
        )),
        "MyShift.encrypt"
    );

    // Legacy __m<hex>_ import prefixes
    assert_eq!(
        display_from_any_internal("__m0123456789abcdef_helper"),
        "helper"
    );
    assert_eq!(
        display_from_any_internal("__mdeadbeef_aes_128_enc"),
        "aes_128_enc"
    );
    assert_eq!(
        display_from_any_internal("__mdeadbeef___sMyShift__encrypt"),
        "MyShift.encrypt"
    );
    assert_eq!(
        display_from_any_internal(&format!(
            "__mdeadbeef_{}",
            QualifiedName::in_module(vec!["Lib".into()], "f").internal_name()
        )),
        "Lib.f"
    );

    // Legacy __s<Scheme>__<member>
    assert_eq!(
        display_from_any_internal("__sMyShift__encrypt"),
        "MyShift.encrypt"
    );

    // Plain identifiers and non-mangled lookalikes stay untouched
    assert_eq!(display_from_any_internal("encrypt"), "encrypt");
    assert_eq!(display_from_any_internal("__m_not_hex"), "__m_not_hex");
    assert_eq!(display_from_any_internal("__m1234_"), "__m1234_");
    assert_eq!(display_from_any_internal("__s__bad"), "__s__bad");
}

#[test]
fn with_module_prefix_and_member_kinds() {
    let base = QualifiedName::in_scheme("Shift", "enc");
    assert!(!base.is_top_level());
    assert!(QualifiedName::top_level("f").is_top_level());

    let nested = base.with_module_prefix("Outer");
    assert_eq!(nested.display_name(), "Outer.Shift.enc");
    assert_eq!(
        QualifiedName::parse_internal(&nested.internal_name()),
        Some(nested)
    );

    let all_kinds = [
        (NamespaceMemberKind::Fn, "fn"),
        (NamespaceMemberKind::Protocol, "protocol"),
        (NamespaceMemberKind::Const, "const"),
        (NamespaceMemberKind::TypeAlias, "type"),
        (NamespaceMemberKind::Struct, "struct"),
        (NamespaceMemberKind::Enum, "enum"),
        (NamespaceMemberKind::SBox, "sbox"),
        (NamespaceMemberKind::Stub, "stub"),
        (NamespaceMemberKind::Module, "module"),
        (NamespaceMemberKind::Scheme, "scheme"),
        (NamespaceMemberKind::Alias, "alias"),
    ];
    for (kind, label) in all_kinds {
        assert_eq!(kind.as_str(), label);
        assert_eq!(kind.to_string(), label);
    }
}
