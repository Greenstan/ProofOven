//! Unit tests for `targeted` report verdict serialization.
#![cfg(test)]

use super::types_report::ConcreteAuditReport;
use super::witness_helpers::horizon_for;
use proofoven_ir::OvenVerdict;

fn sample_report(verdict: OvenVerdict) -> ConcreteAuditReport {
    ConcreteAuditReport {
        verdict,
        targets: Vec::new(),
        witnesses: Vec::new(),
        diagnostics: Vec::new(),
        horizon: horizon_for(Vec::new(), Vec::new(), Vec::new(), false),
        selection: None,
    }
}

#[test]
fn concrete_audit_report_serializes_baked_as_no_attack_found() {
    let baked_json =
        serde_json::to_value(sample_report(OvenVerdict::Baked)).expect("serialize Baked");
    assert_eq!(baked_json["verdict"], "NoAttackFound");
    let roundtrip: ConcreteAuditReport =
        serde_json::from_value(baked_json).expect("deserialize NoAttackFound");
    assert_eq!(roundtrip.verdict, OvenVerdict::Baked);

    let burnt_json =
        serde_json::to_value(sample_report(OvenVerdict::Burnt)).expect("serialize Burnt");
    assert_eq!(burnt_json["verdict"], "Burnt");
    let burnt_rt: ConcreteAuditReport =
        serde_json::from_value(burnt_json).expect("deserialize Burnt");
    assert_eq!(burnt_rt.verdict, OvenVerdict::Burnt);

    let weak_json = serde_json::to_value(sample_report(OvenVerdict::BurntWeak))
        .expect("serialize BurntWeak");
    assert_eq!(weak_json["verdict"], "BurntWeak");
    let weak_rt: ConcreteAuditReport =
        serde_json::from_value(weak_json).expect("deserialize BurntWeak");
    assert_eq!(weak_rt.verdict, OvenVerdict::BurntWeak);
}
