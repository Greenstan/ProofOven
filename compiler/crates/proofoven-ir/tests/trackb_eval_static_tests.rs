#![forbid(unsafe_code)]

use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;

fn diag_codes(src: &str) -> Vec<String> {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    lower_and_check(ast)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

#[test]
fn pro02_zk_tx_require_static_bool_and_name_checks() {
    let non_bool = r#"
level L2
zk_tx Bad(x: F_p)
  private: (sk: F_p)
  require:
    x + 1
"#;
    assert!(
        diag_codes(non_bool).iter().any(|c| c == "E_TYPE_MISMATCH"),
        "non-Bool zk_tx require must fail typecheck: {:?}",
        diag_codes(non_bool)
    );
    let undef = r#"
level L2
zk_tx Bad(x: F_p)
  private: (sk: F_p)
  require:
    nonexistent_fn(sk) == x
"#;
    assert!(
        diag_codes(undef).iter().any(|c| c == "E_NAME_UNDEFINED"),
        "undefined call in zk_tx require must fail name resolution: {:?}",
        diag_codes(undef)
    );
    let ok = r#"
level L2
fn h(a: F_p, b: F_p) -> F_p:
  a + b
zk_tx Good(x: F_p)
  private: (sk: F_p)
  state: spent = empty_set
  require:
    x == h(sk, sk)
    not (x in spent)
"#;
    let bad: Vec<String> = diag_codes(ok)
        .into_iter()
        .filter(|c| c == "E_TYPE_MISMATCH" || c == "E_NAME_UNDEFINED")
        .collect();
    assert!(bad.is_empty(), "good zk_tx should pass: {bad:?}");
}

#[test]
fn pro25_deliver_and_leak_are_restricted_and_leakage_checked() {
    let proto_deliver = r#"
level L2
protocol P
  parties: A, B
:
  round 1:
    A -> B: 1
    deliver(B, 2)
"#;
    assert!(
        diag_codes(proto_deliver).iter().any(|c| c == "E_TYPE_MISMATCH"),
        "deliver in protocol must be rejected"
    );
    let proto_leak = r#"
level L2
protocol P
  parties: A, B
:
  round 1:
    A: leak(x = 1)
"#;
    assert!(
        diag_codes(proto_leak).iter().any(|c| c == "E_TYPE_MISMATCH"),
        "leak in protocol must be rejected"
    );
    let undeclared_leak = r#"
level L2
functionality F:
  parties: A, B
  leakage: size: Nat
  on input(A, Put(x)):
    leak(secret = x)
    deliver(B, Res(x))
"#;
    let ds = diag_codes(undeclared_leak);
    assert!(
        ds.iter().any(|c| c == "E_TYPE_MISMATCH"),
        "undeclared leak field must be rejected: {ds:?}"
    );
    let ok = r#"
level L2
functionality F:
  parties: A, B
  leakage: size: Nat
  on input(A, Put(x)):
    leak(size = |x|)
    deliver(B, Res(x))
"#;
    let ds = diag_codes(ok);
    assert!(
        !ds.iter().any(|c| c == "E_TYPE_MISMATCH"),
        "valid functionality leakage should pass: {ds:?}"
    );
}
