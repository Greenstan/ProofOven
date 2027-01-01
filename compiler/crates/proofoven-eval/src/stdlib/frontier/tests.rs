#![cfg(test)]

use super::vdf_tlp::Mont128;
use num_bigint::BigInt;

#[test]
fn test_mont128_matches_bigint_squaring_and_mul() {
    let moduli: [u128; 5] = [
        3,
        15,
        (1u128 << 64) - 1,
        10_000_000_000_000_000_051u128 * 10_000_000_000_000_000_099u128,
        u128::MAX,
    ];
    for &n in &moduli {
        let n_big = BigInt::from(n);
        let mont = Mont128::from_bigint(&n_big).expect("odd modulus >= 3");
        for &g_raw in &[0u128, 1, 2, 7, n - 1, n / 2] {
            let g = g_raw % n;
            let mut cur_m = mont.to_mont(g);
            let mut cur_b = BigInt::from(g);
            for _ in 0..32 {
                cur_m = mont.sqr(cur_m);
                cur_b = (&cur_b * &cur_b) % &n_big;
                assert_eq!(BigInt::from(mont.from_mont(cur_m)), cur_b);
            }
            let g_m = mont.to_mont(g);
            let prod_m = mont.mul(cur_m, g_m);
            let prod_b = (&cur_b * BigInt::from(g)) % &n_big;
            assert_eq!(BigInt::from(mont.from_mont(prod_m)), prod_b);
        }
    }
    // Even moduli and >128-bit moduli must return None and fall back cleanly
    assert!(Mont128::from_bigint(&BigInt::from(4u32)).is_none());
    assert!(Mont128::from_bigint(&(BigInt::from(1u32) << 128 | BigInt::from(1u32))).is_none());
}
