use proofoven_eval::namespace::{
    NamespaceBuilder, NamespaceKind, NAMESPACE_NAME_KEY, NAMESPACE_TYPE_KEY,
};
use proofoven_eval::value::Value;
use proofoven_ir::names::{NamespaceMemberKind, QualifiedName};
use std::collections::BTreeMap;

fn make_enum_map(name: &str) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Enum".to_string()));
    m.insert("__name".to_string(), Value::Str(name.to_string()));
    m.insert("Ok".to_string(), Value::Int(0));
    Value::Map(m)
}

#[test]
fn module_namespace_exports_every_member_kind() {
    let inner_scheme = {
        let mut sb = NamespaceBuilder::scheme("MyShift");
        let enc_key = QualifiedName::in_module_scheme(
            vec!["CryptoMod".into()],
            "MyShift",
            "encrypt",
        )
        .internal_name();
        let dec_key = QualifiedName::in_module_scheme(
            vec!["CryptoMod".into()],
            "MyShift",
            "decrypt",
        )
        .internal_name();
        sb.insert_fn("encrypt", &enc_key)
            .insert_fn("decrypt", format!("fn:{dec_key}")) // already-prefixed key
            .insert_const("KEY_BITS", Value::Int(128))
            .insert_alias("enc", Value::BuiltinFn(format!("fn:{enc_key}")));
        sb.build()
    };

    let nested_mod = {
        let mut nb = NamespaceBuilder::module("Helpers");
        nb.insert_fn(
            "pad",
            QualifiedName::in_module(vec!["CryptoMod".into(), "Helpers".into()], "pad")
                .internal_name(),
        );
        nb.build()
    };

    let mut mb = NamespaceBuilder::new(NamespaceKind::Module, "CryptoMod");
    let helper_key = QualifiedName::in_module(vec!["CryptoMod".into()], "helper").internal_name();
    let proto_key =
        QualifiedName::in_module(vec!["CryptoMod".into()], "Handshake").internal_name();
    let struct_key = QualifiedName::in_module(vec!["CryptoMod".into()], "Header").internal_name();
    let sbox_key = QualifiedName::in_module(vec!["CryptoMod".into()], "SubByte").internal_name();
    let stub_key = QualifiedName::in_module(vec!["CryptoMod".into()], "H").internal_name();

    mb.insert_fn("helper", &helper_key)
        .insert_protocol("Handshake", &proto_key)
        .insert_const("VERSION", Value::Int(2))
        .insert_type_alias("Block", Value::Str("Bits(128)".to_string()))
        .insert_struct("Header", Value::BuiltinFn(format!("struct:{struct_key}")))
        .insert_enum("Status", make_enum_map("Status"))
        .insert_sbox("SubByte", Value::BuiltinFn(format!("sbox:{sbox_key}")))
        .insert_stub("H", Value::BuiltinFn(format!("RO:{stub_key}")))
        .insert_nested_namespace("Helpers", nested_mod)
        .insert_nested_namespace("MyShift", inner_scheme)
        .insert_alias("h_alias", Value::BuiltinFn(format!("fn:{helper_key}")));

    assert_eq!(mb.kind(), NamespaceKind::Module);
    assert_eq!(mb.name(), "CryptoMod");
    assert_eq!(mb.len(), 11);
    assert!(!mb.is_empty());
    assert!(mb.contains("helper"));
    assert!(!mb.contains(NAMESPACE_TYPE_KEY));
    assert!(!mb.contains(NAMESPACE_NAME_KEY));

    assert_eq!(
        mb.export_names(),
        vec![
            "Block",
            "H",
            "Handshake",
            "Header",
            "Helpers",
            "MyShift",
            "Status",
            "SubByte",
            "VERSION",
            "h_alias",
            "helper",
        ]
    );

    assert_eq!(mb.member_kind("helper"), Some(NamespaceMemberKind::Fn));
    assert_eq!(
        mb.member_kind("Handshake"),
        Some(NamespaceMemberKind::Protocol)
    );
    assert_eq!(mb.member_kind("VERSION"), Some(NamespaceMemberKind::Const));
    assert_eq!(
        mb.member_kind("Block"),
        Some(NamespaceMemberKind::TypeAlias)
    );
    assert_eq!(mb.member_kind("Header"), Some(NamespaceMemberKind::Struct));
    assert_eq!(mb.member_kind("Status"), Some(NamespaceMemberKind::Enum));
    assert_eq!(mb.member_kind("SubByte"), Some(NamespaceMemberKind::SBox));
    assert_eq!(mb.member_kind("H"), Some(NamespaceMemberKind::Stub));
    assert_eq!(mb.member_kind("Helpers"), Some(NamespaceMemberKind::Module));
    assert_eq!(mb.member_kind("MyShift"), Some(NamespaceMemberKind::Scheme));
    assert_eq!(mb.member_kind("h_alias"), Some(NamespaceMemberKind::Alias));

    let map = mb.build();
    assert_eq!(
        map.get(NAMESPACE_TYPE_KEY),
        Some(&Value::Str("Module".to_string()))
    );
    assert_eq!(
        map.get(NAMESPACE_NAME_KEY),
        Some(&Value::Str("CryptoMod".to_string()))
    );
    assert_eq!(
        map.get("helper"),
        Some(&Value::BuiltinFn(format!("fn:{helper_key}")))
    );
    assert_eq!(map.get("Handshake"), Some(&Value::ProtocolRef(proto_key)));
    assert_eq!(map.get("VERSION"), Some(&Value::Int(2)));

    // Verify nested scheme decrypt did not get double "fn:fn:" prefixed
    let Some(Value::Map(shift_map)) = map.get("MyShift") else {
        panic!("expected nested MyShift map");
    };
    assert_eq!(
        shift_map.get(NAMESPACE_TYPE_KEY),
        Some(&Value::Str("Scheme".to_string()))
    );
    let Some(Value::BuiltinFn(dec_tag)) = shift_map.get("decrypt") else {
        panic!("expected BuiltinFn for MyShift.decrypt");
    };
    assert!(dec_tag.starts_with("fn:__q__"));
    assert!(!dec_tag.starts_with("fn:fn:"));
}

#[test]
fn sibling_namespaces_never_collide_or_leak_bare_global_names() {
    let mut global_env: BTreeMap<String, Value> = BTreeMap::new();
    let mut fn_table: BTreeMap<String, i128> = BTreeMap::new();

    for (ns_name, ret_val) in [("M1", 10_i128), ("M2", 101_i128)] {
        let qn = QualifiedName::in_module(vec![ns_name.into()], "helper");
        let internal = qn.internal_name();
        fn_table.insert(internal.clone(), ret_val);

        let mut b = NamespaceBuilder::module(ns_name);
        b.insert_fn("helper", &internal)
            .insert_const("TAG", Value::Int(ret_val));
        global_env.insert(ns_name.to_string(), b.build_value());
    }

    // Bare member names must NOT exist in the global scope
    assert!(!global_env.contains_key("helper"));
    assert!(!global_env.contains_key("TAG"));
    assert!(!fn_table.contains_key("helper"));

    // Qualified lookups resolve to distinct mangled targets
    let lookup_ret = |ns: &str| -> i128 {
        let Value::Map(m) = global_env.get(ns).expect("namespace missing") else {
            panic!("not a map");
        };
        let Value::BuiltinFn(tag) = m.get("helper").expect("helper missing") else {
            panic!("not a fn");
        };
        let key = tag.strip_prefix("fn:").expect("missing fn: prefix");
        *fn_table.get(key).expect("mangled fn missing")
    };

    assert_eq!(lookup_ret("M1"), 10);
    assert_eq!(lookup_ret("M2"), 101);
}

#[test]
fn reserved_metadata_keys_cannot_be_overwritten_or_exported() {
    let mut b = NamespaceBuilder::scheme("SafeScheme");
    b.insert_const("__type", Value::Str("Tampered".to_string()))
        .insert_const("__name", Value::Str("Hijacked".to_string()))
        .insert_const("N", Value::Int(26));

    assert_eq!(b.export_names(), vec!["N"]);
    assert_eq!(b.len(), 1);

    let snap = b.snapshot();
    assert_eq!(
        snap.get(NAMESPACE_TYPE_KEY),
        Some(&Value::Str("Scheme".to_string()))
    );
    assert_eq!(
        snap.get(NAMESPACE_NAME_KEY),
        Some(&Value::Str("SafeScheme".to_string()))
    );

    let built = b.build();
    assert_eq!(built, snap);
}

#[test]
fn insert_exports_skips_internal_metadata_and_infers_kinds() {
    let mut raw = BTreeMap::new();
    raw.insert("__type".to_string(), Value::Str("Module".to_string()));
    raw.insert("__name".to_string(), Value::Str("Orig".to_string()));
    raw.insert("__internal".to_string(), Value::Int(999));
    raw.insert(
        "f".to_string(),
        Value::BuiltinFn("fn:__q__1_f".to_string()),
    );
    raw.insert("P".to_string(), Value::ProtocolRef("__q__1_P".to_string()));
    raw.insert(
        "S".to_string(),
        Value::BuiltinFn("sbox:__q__1_S".to_string()),
    );
    raw.insert(
        "Rec".to_string(),
        Value::BuiltinFn("struct:__q__3_Rec".to_string()),
    );
    raw.insert(
        "RO".to_string(),
        Value::BuiltinFn("RO:__q__2_RO".to_string()),
    );
    raw.insert("C".to_string(), Value::Int(42));

    let mut b = NamespaceBuilder::module("ImportedAlias");
    b.insert_exports(raw);

    assert_eq!(b.export_names(), vec!["C", "P", "RO", "Rec", "S", "f"]);
    assert_eq!(b.member_kind("f"), Some(NamespaceMemberKind::Fn));
    assert_eq!(b.member_kind("P"), Some(NamespaceMemberKind::Protocol));
    assert_eq!(b.member_kind("S"), Some(NamespaceMemberKind::SBox));
    assert_eq!(b.member_kind("Rec"), Some(NamespaceMemberKind::Struct));
    assert_eq!(b.member_kind("RO"), Some(NamespaceMemberKind::Stub));
    assert_eq!(b.member_kind("C"), Some(NamespaceMemberKind::Const));

    assert_eq!(
        NamespaceKind::from_type_tag("Module"),
        Some(NamespaceKind::Module)
    );
    assert_eq!(
        NamespaceKind::from_type_tag("Scheme"),
        Some(NamespaceKind::Scheme)
    );
    assert_eq!(NamespaceKind::from_type_tag("Other"), None);
}
