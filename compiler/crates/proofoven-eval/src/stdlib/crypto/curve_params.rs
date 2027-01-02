use crate::stdlib::parse_raw_bigint;
use num_bigint::BigInt;
use std::sync::OnceLock;

// ---------------------------------------------------------------------------
// Curve Parameters (Genuine NIST P-256 & Ed25519 / Ristretto255 prime subgroup)
// ---------------------------------------------------------------------------

pub(super) struct P256Params {
    pub(super) p: BigInt,
    pub(super) n: BigInt,
    pub(super) gx: BigInt,
    pub(super) gy: BigInt,
}

pub(super) fn p256_params() -> &'static P256Params {
    static PARAMS: OnceLock<P256Params> = OnceLock::new();
    PARAMS.get_or_init(|| P256Params {
        p: parse_raw_bigint("0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff")
            .unwrap_or_default(),
        n: parse_raw_bigint("0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551")
            .unwrap_or_default(),
        gx: parse_raw_bigint("0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296")
            .unwrap_or_default(),
        gy: parse_raw_bigint("0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5")
            .unwrap_or_default(),
    })
}

pub fn p256_order() -> BigInt {
    p256_params().n.clone()
}

pub(super) struct P384Params {
    pub(super) p: BigInt,
    pub(super) n: BigInt,
    pub(super) gx: BigInt,
    pub(super) gy: BigInt,
}

pub(super) fn p384_params() -> &'static P384Params {
    static PARAMS: OnceLock<P384Params> = OnceLock::new();
    PARAMS.get_or_init(|| P384Params {
        p: parse_raw_bigint("0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff")
            .unwrap_or_default(),
        n: parse_raw_bigint("0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973")
            .unwrap_or_default(),
        gx: parse_raw_bigint("0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7")
            .unwrap_or_default(),
        gy: parse_raw_bigint("0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f")
            .unwrap_or_default(),
    })
}

pub fn p384_order() -> BigInt {
    p384_params().n.clone()
}

pub fn p384_prime() -> BigInt {
    p384_params().p.clone()
}

pub(super) struct Ed25519Params {
    pub(super) p: BigInt,
    pub(super) l: BigInt,
    pub(super) bx: BigInt,
    pub(super) by: BigInt,
}

pub(super) fn ed25519_params() -> &'static Ed25519Params {
    static PARAMS: OnceLock<Ed25519Params> = OnceLock::new();
    PARAMS.get_or_init(|| {
        let p = parse_raw_bigint("0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed")
            .unwrap_or_default();
        let l = parse_raw_bigint("0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed")
            .unwrap_or_default();
        let bx =
            parse_raw_bigint("15112221349535400772501151409588531511454012693041857206046113283949847762202")
                .unwrap_or_default();
        let by =
            parse_raw_bigint("46316835694926478169428394003475163141307993866256225615783033603165251855960")
                .unwrap_or_default();
        Ed25519Params { p, l, bx, by }
    })
}

pub fn ristretto_order() -> BigInt {
    ed25519_params().l.clone()
}

pub fn bls_order() -> BigInt {
    static ORDER: OnceLock<BigInt> = OnceLock::new();
    ORDER
        .get_or_init(|| {
            parse_raw_bigint("0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001")
                .unwrap_or_default()
        })
        .clone()
}

