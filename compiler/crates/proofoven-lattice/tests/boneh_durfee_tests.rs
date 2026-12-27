use num_bigint::BigInt;
use proofoven_lattice::boneh_durfee_factor;

fn bi(s: &str) -> BigInt {
    BigInt::parse_bytes(s.trim_start_matches("0x").as_bytes(), 16).unwrap()
}

#[test]
fn recovers_small_d_constructed_key() {
    let n = bi("0x10000000002a62cb00000b170d893503");
    let e = bi("0x229f0fe779fca1ca21733d8ea08d469");
    let d = bi("0x10003039");
    let mut found = None;
    for (delta, m, t) in [(0.24, 2, 0), (0.24, 3, 1), (0.24, 4, 2), (0.24, 5, 2), (0.24, 6, 3)] {
        let mut ops = 50_000_000u64;
        if let Some(w) = boneh_durfee_factor(&n, &e, delta, m, t, &mut ops) {
            found = Some(w);
            eprintln!("found with m={m} t={t} ops_left={ops}");
            break;
        }
    }
    let w = found.expect("boneh-durfee should recover factors");
    assert_eq!(&w.p * &w.q, n);
    assert_eq!(w.d, d);
}


#[test]
fn recovers_small_d_with_smaller_e() {
    // 256-bit balanced N with 66-bit d and small public exponent e (~N/16).
    let p = BigInt::parse_bytes(b"80000000000000000000123456789af5", 16).unwrap();
    let q = BigInt::parse_bytes(b"10000000000000000000098765432114d", 16).unwrap();
    let n = BigInt::parse_bytes(b"800000000000000000005e6f8091a39b800000000ad77d74336c4ed0ac6ae0b1", 16).unwrap();
    let e = BigInt::parse_bytes(b"0304756a7040788e4e4809e9940c93afd2743ff75de9a08ff6fae733e6eec529", 16).unwrap();
    let d = BigInt::parse_bytes(b"3619699cfe1988ad9", 16).unwrap();
    assert_eq!(&p * &q, n);
    let mut ops = 20_000_000u64;
    let w = proofoven_lattice::boneh_durfee_factor(&n, &e, 0.26, 2, 0, &mut ops)
        .expect("small-d lattice should recover");
    assert_eq!(w.d, d);
    assert_eq!(&w.p * &w.q, n);
    // A strong random key must not produce a false factorization.
    let strong = (BigInt::from(1u8) << 255) + BigInt::from(12345u32);
    let mut ops = 20_000_000u64;
    assert!(proofoven_lattice::boneh_durfee_factor(&strong, &e, 0.26, 2, 0, &mut ops).is_none());
}
