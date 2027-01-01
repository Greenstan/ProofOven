use super::types::is_pq_hybrid_assumption;
use std::collections::BTreeSet;

#[test]
fn m4_pq_hybrid_lowercase_prefix_and_target_membership() {
    assert!(is_pq_hybrid_assumption(
        "RSA(2048) | STD.ASSUMP.MLWE",
        &BTreeSet::new()
    ));
    let mut declared = BTreeSet::new();
    declared.insert("RSA(2048) | MLWE(768)");
    assert!(!is_pq_hybrid_assumption("DDH(P256)", &declared));
    assert!(is_pq_hybrid_assumption("RSA(2048)", &declared));
}
