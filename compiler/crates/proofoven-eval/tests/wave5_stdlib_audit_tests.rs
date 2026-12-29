#![forbid(unsafe_code)]
// @allow-deprecated-stdlib-alias: negative tests intentionally call deprecated aliases.

//! Wave 5 stdlib audit regressions: STD-22 documented namespaces, STD-30
//! duplicate-name deprecations, STD-31 opt-in frontier pack, and STD-32 set-op
//! deprecations.

use proofoven_eval::{EvalOptions, EvalSession, Value, roast_file};
use proofoven_ir::lower_and_check;
use proofoven_ir::stdlib_api::{STDLIB_ALIASES, lookup_deprecated_alias_path};
use proofoven_syntax::{parse, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}"))
}

fn eval(src: &str) -> proofoven_eval::EvalReport {
    let ast = parse_ok(src);
    roast_file(&ast, EvalOptions::default()).unwrap_or_else(|e| panic!("eval failed: {e}"))
}

#[test]
fn std22_documented_namespaces_exist_and_work() {
    // std.sym.OTP: keygen + encrypt/decrypt facade
    let otp = eval(
        r#"
level L1
key = hex"00112233445566778899aabbccddeeff"
ct = std.sym.OTP.encrypt(hex"deadbeef", key)
assert(std.sym.OTP.decrypt(ct, key) == hex"deadbeef")
pad = std.sym.OTP.keygen()
assert(pad.len == 32)
std.sym.OTP
"#,
    );
    assert!(matches!(otp.last_value, Value::Map(_)));

    // std.pq assumption aliases
    for name in ["LWE", "MLWE", "MSIS", "SIS", "NTRU"] {
        let v = eval(&format!(
            r#"
level L1
assert(std.pq.{name}.__type == "Assumption")
std.pq.{name}
"#
        ));
        let Value::Map(m) = v.last_value else {
            panic!("std.pq.{name} is not a map")
        };
        assert_eq!(m.get("name"), Some(&Value::Str(name.to_string())));
    }

    // std.mpc facades mirror std.proto entries (all are namespace records with metadata)
    for name in ["PSI", "PSI_CA", "PSI_SUM", "OT", "NSL", "TLS13"] {
        let v = eval(&format!(
            r#"
level L1
assert(std.mpc.{name}.__type == "StdProtoTemplate")
assert(std.mpc.{name}.name == "{name}")
std.mpc.{name}
"#
        ));
        assert!(matches!(v.last_value, Value::Map(_)));
    }

    // Remaining names called out by STD-22 are live too.
    for expr in [
        "std.oracle.ROM",
        "std.assump.DDH",
        "std.pk.ElGamal.keygen",
        "std.pk.Rabin.keygen",
    ] {
        let v = eval(&format!("level L1\n{expr}\n"));
        assert!(
            !matches!(v.last_value, Value::Unit),
            "{expr} resolved to unexpected Unit"
        );
    }
    let assump = eval("level L1\nassert(std.assump.DDH.__type == \"Assumption\")\nstd.assump.DDH\n");
    assert!(matches!(assump.last_value, Value::Map(_)));
}

#[test]
fn std30_duplicate_aliases_are_registered_and_canonical_paths_are_clean() {
    for (alias, canonical) in [
        ("std.crypto.SHA256", "SHA256"),
        ("std.hash.SHA256", "SHA256"),
        ("std.ec.P256", "P256"),
        ("Curve.P256", "P256"),
        ("std.lattice.ntru", "Lattice.ntru"),
        ("std.lattice.Lattice", "Lattice"),
    ] {
        let entry = lookup_deprecated_alias_path(alias)
            .unwrap_or_else(|| panic!("missing STD-30 alias entry for {alias}"));
        assert_eq!(entry.canonical, canonical, "wrong canonical for {alias}");
        assert!(entry.deprecated, "{alias} must be deprecated");
    }
    // Canonical spellings must not themselves be deprecated aliases.
    for canonical in ["SHA256", "P256", "Lattice.ntru", "Lattice"] {
        assert!(
            lookup_deprecated_alias_path(canonical).is_none(),
            "canonical {canonical} should not be deprecated"
        );
    }

    // Runtime compatibility + warning for a deprecated dotted namespace.
    let rep = eval(
        r#"
level L1
d = std.crypto.SHA256("abc")
assert(d.len == 32)
d
"#,
    );
    assert!(rep
        .warnings
        .iter()
        .any(|w| w.contains("W_DEPRECATED_ATTR") && w.contains("std.crypto.SHA256")));

    // Static warning on deprecated import + dotted call, none for canonical call.
    let deprecated = parse_ok("level L1\nimport std.hash.SHA256\nx = SHA256(\"abc\")\n");
    let diags = lower_and_check(deprecated).diagnostics;
    assert!(diags
        .iter()
        .any(|d| d.code == "W_DEPRECATED_ATTR" && d.message.contains("std.hash.SHA256")));
    let canonical = parse_ok("level L1\nx = SHA256(\"abc\")\n");
    let clean = lower_and_check(canonical).diagnostics;
    assert!(!clean
        .iter()
        .any(|d| d.code == "W_DEPRECATED_ATTR" && d.message.contains("SHA256")));

    // Curve aliases preserve member access after redirect, with warning.
    let curve = eval("level L1\nassert(Curve.P256.order() == P256.order())\nP256.order()\n");
    assert!(curve
        .warnings
        .iter()
        .any(|w| w.contains("W_DEPRECATED_ATTR") && w.contains("Curve.P256")));
    // Lattice static alias redirects to the global Lattice namespace.
    let lat = eval(
        r#"
level L1
L = std.lattice.ntru([3, 5, 7, 11], 97)
assert(L.rank == 8)
L.rank
"#,
    );
    assert_eq!(lat.last_value, Value::Int(8));
}

#[test]
fn std31_frontier_namespaces_require_explicit_std_adv_import() {
    let session = EvalSession::new(EvalOptions::default());
    for name in [
        "TraitorTracing",
        "BroadcastEnc",
        "IPFE",
        "ABE",
        "PuncturedPRF",
        "iO",
        "VDF",
        "TLP",
        "LatticeTLP",
        "PQ_TLP",
        "FROST",
        "AdaptorSig",
        "PathORAM",
    ] {
        assert!(
            session.lookup_var(name).is_none(),
            "frontier namespace {name} leaked into the default prelude"
        );
    }

    // Missing import: static error with exact fix-it.
    let missing = parse_ok("level L1\nx = FROST.keygen(2, 3)\n");
    let diags = lower_and_check(missing).diagnostics;
    let diag = diags
        .iter()
        .find(|d| d.code == "E_NAME_UNDEFINED" && d.message.contains("FROST"))
        .unwrap_or_else(|| panic!("expected FROST import error, got {diags:?}"));
    assert!(
        diag.repair_recipe
            .iter()
            .any(|r| r.contains("import std.adv.FROST")),
        "missing import repair: {:?}",
        diag.repair_recipe
    );

    // Explicit import makes the namespace available at runtime, and static check is clean.
    let imported_src = "level L1\nimport std.adv.{TLP, FROST}\nassert(TLP.__type == \"Namespace\")\nTLP\n";
    let imported_ast = parse_ok(imported_src);
    let clean = lower_and_check(parse_ok(imported_src)).diagnostics;
    assert!(!clean
        .iter()
        .any(|d| d.code == "E_NAME_UNDEFINED" && d.message.contains("TLP")));
    let rep = roast_file(&imported_ast, EvalOptions::default()).expect("imported TLP eval");
    assert!(matches!(rep.last_value, Value::Map(_)));

    // Direct std.adv.* path remains accepted without a loose top-level binding.
    let direct = eval("level L1\n(params, phi) = std.adv.TLP.setup(104729, 104743)\nassert(phi == 104729 * 104743 - 104729 - 104743 + 1)\nstd.adv.TLP\n");
    assert!(matches!(direct.last_value, Value::Map(_)));
}

#[test]
fn std32_set_op_aliases_deprecated_in_favor_of_operators() {
    for (alias, canonical) in [
        ("diff", "set_diff"),
        ("sym_diff", "xor"),
        ("is_subset", "<="),
        ("is_superset", ">="),
    ] {
        let entry = STDLIB_ALIASES
            .iter()
            .find(|a| a.alias == alias)
            .unwrap_or_else(|| panic!("missing set-op alias {alias}"));
        assert_eq!(entry.canonical, canonical);
        assert!(entry.deprecated);
    }

    let src = "level L1\nA = {1, 2}\nB = {2, 3}\nassert(sym_diff(A, B) == (A xor B))\nassert(is_subset({1}, A))\nassert(is_superset(A, {1}))\ntrue\n";
    let ast = parse_ok(src);
    let diags = lower_and_check(ast).diagnostics;
    for alias in ["sym_diff", "is_subset", "is_superset"] {
        assert!(
            diags
                .iter()
                .any(|d| d.code == "W_DEPRECATED_ATTR" && d.message.contains(alias)),
            "missing static deprecation warning for {alias}: {diags:?}"
        );
    }
    let rep = eval(src);
    assert_eq!(rep.last_value, Value::Bool(true));
    for alias in ["sym_diff", "is_subset", "is_superset"] {
        assert!(
            rep.warnings
                .iter()
                .any(|w| w.contains("W_DEPRECATED_ATTR") && w.contains(alias)),
            "missing runtime deprecation warning for {alias}: {:?}",
            rep.warnings
        );
    }
}
