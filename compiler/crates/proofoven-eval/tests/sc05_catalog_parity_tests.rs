use proofoven_eval::stdlib::{lookup_stdlib, stdlib_entries};
use proofoven_eval::{EvalOptions, Value, roast_file};
use proofoven_ir::primitives::{
    all_primitives, lookup_primitive, lookup_primitive_meta, lookup_primitive_or_alias,
};
use proofoven_syntax::parse;

fn resolve_runtime_primitive(name: &str) -> bool {
    if let Some(_) = lookup_stdlib(name) {
        return true;
    }
    if let Some(info) = lookup_primitive_or_alias(name) {
        if let Some(meta) = lookup_primitive_meta(info.name) {
            let mut segs: Vec<&str> = meta.namespace.split('.').collect();
            if segs.first() == Some(&"std") {
                segs.remove(0);
            }
            let mut cur = lookup_stdlib("std");
            for seg in segs {
                let Some(Value::Map(map)) = cur else {
                    return false;
                };
                cur = map.get(seg);
            }
            if let Some(Value::Map(map)) = cur {
                if map.contains_key(meta.id) || map.contains_key(info.name) {
                    return true;
                }
            }
        }
    }
    false
}

#[test]
fn sc05_every_catalog_listed_runtime_primitive_has_a_live_runtime_export() {
    let entries = stdlib_entries();
    assert!(!entries.is_empty());
    for p in all_primitives() {
        if p.runtime_backed {
            assert!(
                resolve_runtime_primitive(p.name),
                "catalog lists runtime_backed primitive `{}` but proofoven-eval has no runtime export for it",
                p.name
            );
        }
    }
    // Explicit SC-05 regression: AES256 is listed and must resolve at runtime.
    assert!(lookup_primitive("AES256").is_some_and(|p| p.runtime_backed));
    assert!(resolve_runtime_primitive("AES256"));
}

#[test]
fn sc05_aes256_runtime_matches_fips197_appendix_c3() {
    let src = r#"
level L1
key = Hex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
pt  = Hex("00112233445566778899aabbccddeeff")
ct  = AES256.encrypt(key = key, pt = pt)
assert(Hex.encode(ct) == "8ea2b7ca516745bfeafc49904b496089")
dec = AES256.decrypt(key = key, ct = ct)
assert(dec == pt)
ct
"#;
    let ast = parse(src).expect("parse AES256 KAT");
    let rep = roast_file(&ast, EvalOptions::default()).expect("AES256 runtime must evaluate");
    let _ = rep;
    assert!(resolve_runtime_primitive("AES256"));
}
