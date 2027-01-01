#![cfg(test)]

use crate::types::SecurityRegime;

use super::*;

#[test]
fn exact_rat_pow2_256_is_strictly_positive_and_never_rounds_to_zero() {
    let tiny = parse_bound_str("1 / 2^256");
    let zero = BoundExpr::zero();
    assert!(!tiny.is_zero(), "1 / 2^256 must never round to zero");
    assert!(tiny.exact_constant.is_pos());
    assert_eq!(tiny.classify_regime(), SecurityRegime::StatisticalIT);
    assert!(
        !tiny.check_le(&zero).is_empty(),
        "1 / 2^256 <= 0 must be rejected"
    );
    let smaller = parse_bound_str("1 / 2^257");
    assert!(smaller.check_le(&tiny).is_empty());
    assert!(!tiny.check_le(&smaller).is_empty());
    let doubled = tiny.add(&tiny);
    let expected = parse_bound_str("1 / 2^255");
    assert_eq!(doubled, expected);
}
