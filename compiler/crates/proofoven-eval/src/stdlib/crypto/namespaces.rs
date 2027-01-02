use crate::stdlib::make_builtin_fn;
use crate::stdlib::make_domain;
use crate::stdlib::make_namespace;
use crate::value::Value;
use std::collections::BTreeMap;
use super::curve_params::{bls_order, p256_order, p384_order, ristretto_order};
use super::ec_ops::{curve_generator, curve_identity};
use super::poseidon2::POSEIDON2_GOLDILOCKS_P;

// ---------------------------------------------------------------------------
// Namespaces
// ---------------------------------------------------------------------------

pub fn aes128_namespace() -> Value {
    make_namespace(
        "AES128",
        vec![
            ("encrypt", make_builtin_fn("AES128.encrypt")),
            ("decrypt", make_builtin_fn("AES128.decrypt")),
        ],
    )
}

pub fn aes256_namespace() -> Value {
    make_namespace(
        "AES256",
        vec![
            ("encrypt", make_builtin_fn("AES256.encrypt")),
            ("decrypt", make_builtin_fn("AES256.decrypt")),
        ],
    )
}

pub fn aes_gcm_namespace() -> Value {
    make_namespace(
        "AES_GCM",
        vec![
            ("encrypt", make_builtin_fn("AES_GCM.encrypt")),
            ("decrypt", make_builtin_fn("AES_GCM.decrypt")),
        ],
    )
}

pub fn chacha20_poly1305_namespace() -> Value {
    make_namespace(
        "ChaCha20_Poly1305",
        vec![
            ("encrypt", make_builtin_fn("ChaCha20_Poly1305.encrypt")),
            ("decrypt", make_builtin_fn("ChaCha20_Poly1305.decrypt")),
        ],
    )
}

pub fn aes_cmac_namespace() -> Value {
    make_namespace(
        "AES_CMAC",
        vec![
            ("mac", make_builtin_fn("AES_CMAC.mac")),
            ("verify", make_builtin_fn("AES_CMAC.verify")),
        ],
    )
}

pub fn aes_cfb_namespace() -> Value {
    make_namespace(
        "AES_CFB",
        vec![
            ("encrypt", make_builtin_fn("AES_CFB.encrypt")),
            ("decrypt", make_builtin_fn("AES_CFB.decrypt")),
        ],
    )
}

pub fn aes_ofb_namespace() -> Value {
    make_namespace(
        "AES_OFB",
        vec![
            ("encrypt", make_builtin_fn("AES_OFB.encrypt")),
            ("decrypt", make_builtin_fn("AES_OFB.decrypt")),
        ],
    )
}

pub fn aes_ctr_namespace() -> Value {
    make_namespace(
        "AES_CTR",
        vec![
            ("encrypt", make_builtin_fn("AES_CTR.encrypt")),
            ("decrypt", make_builtin_fn("AES_CTR.decrypt")),
        ],
    )
}

pub fn poseidon2_namespace() -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Namespace".to_string()));
    m.insert("__name".to_string(), Value::Str("Poseidon2".to_string()));
    m.insert("__call".to_string(), Value::Str("Poseidon2".to_string()));
    m.insert("hash".to_string(), make_builtin_fn("Poseidon2.hash"));
    m.insert("permute".to_string(), make_builtin_fn("Poseidon2.permute"));
    m.insert(
        "permute_inv".to_string(),
        make_builtin_fn("Poseidon2.permute_inv"),
    );
    m.insert("prime".to_string(), Value::Int(POSEIDON2_GOLDILOCKS_P as i128));
    Value::Map(m)
}

pub fn rabin_namespace() -> Value {
    make_namespace(
        "Rabin",
        vec![
            ("keygen", make_builtin_fn("Rabin.keygen")),
            ("eval", make_builtin_fn("Rabin.eval")),
            ("invert", make_builtin_fn("Rabin.invert")),
        ],
    )
}

pub fn goldwasser_micali_namespace() -> Value {
    make_namespace(
        "GoldwasserMicali",
        vec![
            ("keygen", make_builtin_fn("GoldwasserMicali.keygen")),
            ("encrypt", make_builtin_fn("GoldwasserMicali.encrypt")),
            ("decrypt", make_builtin_fn("GoldwasserMicali.decrypt")),
        ],
    )
}

pub fn paillier_namespace() -> Value {
    make_namespace(
        "Paillier",
        vec![
            ("keygen", make_builtin_fn("Paillier.keygen")),
            ("encrypt", make_builtin_fn("Paillier.encrypt")),
            ("decrypt", make_builtin_fn("Paillier.decrypt")),
        ],
    )
}

pub fn chacha20_namespace() -> Value {
    make_namespace(
        "ChaCha20",
        vec![
            ("encrypt", make_builtin_fn("ChaCha20.encrypt")),
            ("decrypt", make_builtin_fn("ChaCha20.decrypt")),
        ],
    )
}

pub fn mlkem_namespace() -> Value {
    make_namespace(
        "MLKEM",
        vec![
            ("keygen", make_builtin_fn("MLKEM.keygen")),
            ("encaps", make_builtin_fn("MLKEM.encaps")),
            ("decaps", make_builtin_fn("MLKEM.decaps")),
        ],
    )
}

pub fn p256_namespace() -> Value {
    let g = curve_generator("P256");
    let order = p256_order();
    make_namespace(
        "P256",
        vec![
            ("G", g.clone()),
            ("g", g),
            ("O", curve_identity("P256")),
            ("Scalar", make_domain("P256.Scalar", Some(order.clone()))),
            ("order", make_builtin_fn("P256.order")),
            ("generator", make_builtin_fn("P256.generator")),
            ("is_on_curve", make_builtin_fn("P256.is_on_curve")),
            ("identity", make_builtin_fn("P256.identity")),
        ],
    )
}

pub fn p384_namespace() -> Value {
    let g = curve_generator("P384");
    let order = p384_order();
    make_namespace(
        "P384",
        vec![
            ("G", g.clone()),
            ("g", g),
            ("O", curve_identity("P384")),
            ("Scalar", make_domain("P384.Scalar", Some(order))),
            ("order", make_builtin_fn("P384.order")),
            ("prime", make_builtin_fn("P384.prime")),
            ("generator", make_builtin_fn("P384.generator")),
            ("identity", make_builtin_fn("P384.identity")),
            ("add", make_builtin_fn("P384.add")),
            ("mul", make_builtin_fn("P384.mul")),
            ("scalar_mul", make_builtin_fn("P384.scalar_mul")),
            ("neg", make_builtin_fn("P384.neg")),
            ("is_on_curve", make_builtin_fn("P384.is_on_curve")),
            ("to_bytes", make_builtin_fn("P384.to_bytes")),
            ("from_bytes", make_builtin_fn("P384.from_bytes")),
        ],
    )
}

pub fn ristretto255_namespace() -> Value {
    let g = curve_generator("Ristretto255");
    let order = ristretto_order();
    make_namespace(
        "Ristretto255",
        vec![
            ("G", g.clone()),
            ("g", g),
            ("O", curve_identity("Ristretto255")),
            ("Scalar", make_domain("Ristretto255.Scalar", Some(order))),
            ("order", make_builtin_fn("Ristretto255.order")),
            ("generator", make_builtin_fn("Ristretto255.generator")),
            ("is_on_curve", make_builtin_fn("Ristretto255.is_on_curve")),
            ("identity", make_builtin_fn("Ristretto255.identity")),
            ("to_bytes", make_builtin_fn("Ristretto255.to_bytes")),
            ("from_bytes", make_builtin_fn("Ristretto255.from_bytes")),
            ("encode", make_builtin_fn("Ristretto255.encode")),
            ("decode", make_builtin_fn("Ristretto255.decode")),
            ("to_hex", make_builtin_fn("Ristretto255.to_hex")),
            ("from_hex", make_builtin_fn("Ristretto255.from_hex")),
        ],
    )
}

pub fn bls12_381_namespace() -> Value {
    let order = bls_order();
    make_namespace(
        "BLS12_381",
        vec![
            ("G1", curve_generator("BLS12_381_G1")),
            ("G2", curve_generator("BLS12_381_G2")),
            ("GT", curve_generator("BLS12_381_GT")),
            ("Scalar", make_domain("BLS12_381.Scalar", Some(order))),
            ("g1", make_builtin_fn("BLS12_381.g1")),
            ("generator_g1", make_builtin_fn("BLS12_381.generator_g1")),
            ("g2", make_builtin_fn("BLS12_381.g2")),
            ("generator_g2", make_builtin_fn("BLS12_381.generator_g2")),
            ("identity_g1", make_builtin_fn("BLS12_381.identity_g1")),
            ("identity_g2", make_builtin_fn("BLS12_381.identity_g2")),
            ("gt_identity", make_builtin_fn("BLS12_381.gt_identity")),
            ("is_gt_identity", make_builtin_fn("BLS12_381.is_gt_identity")),
            ("scalar_mul_g1", make_builtin_fn("BLS12_381.scalar_mul_g1")),
            ("scalar_mul_g2", make_builtin_fn("BLS12_381.scalar_mul_g2")),
            ("add_g1", make_builtin_fn("BLS12_381.add_g1")),
            ("add_g2", make_builtin_fn("BLS12_381.add_g2")),
            ("pair", make_builtin_fn("BLS12_381.pair")),
            ("pairing", make_builtin_fn("BLS12_381.pairing")),
            ("pairing_check", make_builtin_fn("BLS12_381.pairing_check")),
            ("gt_pow", make_builtin_fn("BLS12_381.gt_pow")),
            ("gt_mul", make_builtin_fn("BLS12_381.gt_mul")),
            ("hash_to_g1", make_builtin_fn("BLS12_381.hash_to_g1")),
            ("sign", make_builtin_fn("BLS12_381.sign")),
            ("verify", make_builtin_fn("BLS12_381.verify")),
            ("is_on_curve", make_builtin_fn("BLS12_381.is_on_curve")),
            ("order", make_builtin_fn("BLS12_381.order")),
        ],
    )
}

pub fn shamir_namespace() -> Value {
    make_namespace(
        "Shamir",
        vec![
            ("split", make_builtin_fn("Shamir.split")),
            ("reconstruct", make_builtin_fn("Shamir.reconstruct")),
        ],
    )
}

pub fn zkp_namespace() -> Value {
    make_namespace(
        "ZKP",
        vec![
            ("prove", make_builtin_fn("ZKP.prove")),
            ("verify", make_builtin_fn("ZKP.verify")),
            ("extract", make_builtin_fn("ZKP.extract")),
            ("sim_prove", make_builtin_fn("ZKP.sim_prove")),
            ("pedersen_commit", make_builtin_fn("SigmaBullets.pedersen_commit")),
            ("prove_ipa", make_builtin_fn("SigmaBullets.prove_ipa")),
            ("verify_ipa", make_builtin_fn("SigmaBullets.verify_ipa")),
        ],
    )
}

pub fn sigma_bullets_namespace() -> Value {
    let zkp = zkp_namespace();
    make_namespace(
        "SigmaBullets",
        vec![
            ("Default", zkp),
            ("prove", make_builtin_fn("SigmaBullets.prove")),
            ("verify", make_builtin_fn("SigmaBullets.verify")),
            ("pedersen_commit", make_builtin_fn("SigmaBullets.pedersen_commit")),
            ("prove_ipa", make_builtin_fn("SigmaBullets.prove_ipa")),
            ("verify_ipa", make_builtin_fn("SigmaBullets.verify_ipa")),
        ],
    )
}

