use super::convert::{
    alias_namespace_value, default_field_prime, make_builtin_fn, make_domain, make_namespace,
};
use super::install_std::std_root_namespace;
use super::{crypto, lattice, math, pk_sym_extra, self_hosted, text_bytes};
use crate::value::Value;
use num_bigint::BigInt;
use std::collections::BTreeMap;
use std::sync::OnceLock;

static STDLIB_GLOBALS: OnceLock<BTreeMap<String, Value>> = OnceLock::new();

/// Lazily initialized global stdlib table shared across all `EvalSession` instances.
pub fn stdlib_entries() -> &'static BTreeMap<String, Value> {
    STDLIB_GLOBALS.get_or_init(|| {
        let mut env = BTreeMap::new();
        install_stdlib(&mut env);
        env
    })
}

/// O(log N) zero-allocation lookup into the global lazy stdlib table.
#[inline]
pub fn lookup_stdlib(name: &str) -> Option<&'static Value> {
    stdlib_entries().get(name)
}

/// Install all built-in stdlib globals and namespaces into a fresh `EvalSession`.
pub fn install_stdlib(env: &mut BTreeMap<String, Value>) {
    // Formal GF(2)[X] polynomial indeterminate default (X = 2 => X^8+X^4+X^3+X+1 == 0x11b)
    env.insert("X".to_string(), Value::Int(2));
    // Standard absent/empty sentinel value (`None == ()`)
    env.insert("None".to_string(), Value::Unit);

    // Codec namespaces (callable directly AND have `.encode`/`.decode`/`.lossy`)
    env.insert("Alpha26".to_string(), text_bytes::alpha26_namespace());
    env.insert("Hex".to_string(), text_bytes::hex_namespace());
    env.insert("Utf8".to_string(), text_bytes::utf8_namespace());

    // Text/byte functions
    for name in [
        "to_bytes_be",
        "to_bytes_le",
        "from_bytes_be",
        "from_bytes_le",
        "to_bits",
        "from_bits",
        "chunks",
        "reshape",
        "flatten",
        "rotl",
        "rotr",
        "pad_pkcs7",
        "unpad_pkcs7",
        "pad_10star",
        "transcript_encode",
        "xor_bytes",
        "__bit_slice",
        "reversed",
    ] {
        env.insert(name.to_string(), make_builtin_fn(name));
    }

    // Math, linalg, poly functions
    for name in [
        "crt",
        "egcd",
        "mod_inv",
        "mod_pow",
        "is_prime",
        "gcd",
        "lcm",
        "totient",
        "is_primitive_root",
        "find_generator",
        "sum",
        "prod",
        "zip",
        "len",
        "map",
        "map2d",
        "map_deep",
        "filter",
        "fold",
        "range",
        "abs",
        "min",
        "max",
        "GF",
        "Z",
        "Matrix",
        "gf_mul",
        "transpose",
        "mat_mul",
        "det",
        "inv",
        "rref",
        "poly_eval",
        "lagrange_interp",
        "ntt",
        "intt",
        "batch_ec_mul",
        "push",
        "append",
        "reverse",
        "sort",
        "keys",
        "values",
        "str",
        "int",
        "float",
        "bytes",
        "bits",
        "set",
        "list",
        "diff",
        "set_diff",
        "is_subset",
        "is_superset",
        "sym_diff",
    ] {
        env.insert(name.to_string(), make_builtin_fn(name));
    }
    env.insert("empty_set".to_string(), Value::Set(Vec::new()));
    env.insert("Lattice".to_string(), lattice::lattice_namespace());

    // Distributions
    for name in [
        "uniform",
        "bernoulli",
        "cbd",
        "discrete_gauss",
        "laplace",
        "choose",
        "tvd",
        "shannon_entropy",
        "entropy",
        "min_entropy",
        "hist",
    ] {
        env.insert(name.to_string(), make_builtin_fn(name));
    }

    // Crypto primitives & namespaces (Layer-1 self-hosted `.oven` modules wired via `self_hosted`)
    env.insert("SHA256".to_string(), make_builtin_fn("SHA256"));
    env.insert("SHA3_256".to_string(), make_builtin_fn("SHA3_256"));
    env.insert(
        "HMAC_SHA256".to_string(),
        self_hosted::make_layer1_fn("HMAC_SHA256"),
    );
    env.insert("BLAKE3".to_string(), make_builtin_fn("BLAKE3"));
    env.insert("Poseidon2".to_string(), crypto::poseidon2_namespace());
    env.insert("RandomOracle".to_string(), make_builtin_fn("RandomOracle"));
    env.insert("ROM".to_string(), make_builtin_fn("RandomOracle"));
    env.insert("QROM".to_string(), make_builtin_fn("RandomOracle"));
    env.insert("SHA256_trace".to_string(), make_builtin_fn("SHA256_trace"));
    env.insert("AES128_trace".to_string(), make_builtin_fn("AES128_trace"));
    env.insert(
        "ChaCha20_trace".to_string(),
        make_builtin_fn("ChaCha20_trace"),
    );
    env.insert("NTT_trace".to_string(), make_builtin_fn("NTT_trace"));
    env.insert("AES128".to_string(), crypto::aes128_namespace());
    env.insert("AES256".to_string(), crypto::aes256_namespace());
    env.insert("AES_GCM".to_string(), crypto::aes_gcm_namespace());
    env.insert(
        "ChaCha20_Poly1305".to_string(),
        crypto::chacha20_poly1305_namespace(),
    );
    env.insert("AES_CMAC".to_string(), self_hosted::aes_cmac_namespace());
    env.insert("AES_CFB".to_string(), self_hosted::aes_cfb_namespace());
    env.insert("AES_OFB".to_string(), self_hosted::aes_ofb_namespace());
    env.insert("AES_CTR".to_string(), self_hosted::aes_ctr_namespace());
    env.insert("ChaCha20".to_string(), crypto::chacha20_namespace());
    env.insert("MLKEM".to_string(), crypto::mlkem_namespace());
    env.insert("P256".to_string(), crypto::p256_namespace());
    env.insert("P384".to_string(), crypto::p384_namespace());
    env.insert("Ristretto255".to_string(), crypto::ristretto255_namespace());
    env.insert("BLS12_381".to_string(), crypto::bls12_381_namespace());
    env.insert("PrimeOrderGroup".to_string(), crypto::p256_namespace());
    env.insert("Shamir".to_string(), self_hosted::shamir_namespace());
    env.insert("ElGamal".to_string(), self_hosted::elgamal_namespace());
    env.insert("Rabin".to_string(), self_hosted::rabin_namespace());
    env.insert(
        "GoldwasserMicali".to_string(),
        self_hosted::goldwasser_micali_namespace(),
    );
    env.insert("Paillier".to_string(), self_hosted::paillier_namespace());
    env.insert(
        "merkle_root".to_string(),
        self_hosted::make_layer1_fn("merkle_root"),
    );
    env.insert(
        "goldreich_levin_bit".to_string(),
        self_hosted::make_layer1_fn("goldreich_levin_bit"),
    );
    env.insert("ZKP".to_string(), self_hosted::zkp_namespace());
    env.insert(
        "SigmaBullets".to_string(),
        self_hosted::sigma_bullets_namespace(),
    );
    env.insert("RSA_OAEP".to_string(), self_hosted::rsa_oaep_namespace());
    env.insert("RSA_PSS".to_string(), self_hosted::rsa_pss_namespace());
    env.insert("SPECK".to_string(), pk_sym_extra::speck_namespace());
    env.insert("Ascon".to_string(), pk_sym_extra::ascon_namespace());

    // Frontier / Advanced cryptographic namespaces are opt-in via `import std.adv.*`;
    // they are intentionally not installed in the default prelude (STD-31).
    env.insert("pairing".to_string(), make_builtin_fn("BLS12_381.pairing"));
    env.insert("Curve".to_string(), make_namespace("Curve", vec![
        ("P256", alias_namespace_value("Curve.P256", crypto::p256_namespace())),
        ("P384", alias_namespace_value("Curve.P384", crypto::p384_namespace())),
        (
            "Ristretto255",
            alias_namespace_value("Curve.Ristretto255", crypto::ristretto255_namespace()),
        ),
        (
            "BLS12_381",
            alias_namespace_value("Curve.BLS12_381", crypto::bls12_381_namespace()),
        ),
    ]));

    // Type/Domain descriptors used as arguments to `uniform(...)`
    env.insert("Z_26".to_string(), math::make_mod_ring(BigInt::from(26)));
    env.insert("Z_q".to_string(), make_domain("Z_q", Some(crypto::ristretto_order())));
    env.insert("Z_p".to_string(), make_domain("Z_p", Some(default_field_prime())));
    env.insert("F_p".to_string(), make_domain("F_p", Some(default_field_prime())));
    let mut byte_dom = BTreeMap::new();
    byte_dom.insert("__type".to_string(), Value::Str("Domain".to_string()));
    byte_dom.insert("kind".to_string(), Value::Str("Byte".to_string()));
    byte_dom.insert("modulus".to_string(), Value::Int(256));
    byte_dom.insert("__call".to_string(), Value::Str("Byte".to_string()));
    env.insert("Byte".to_string(), Value::Map(byte_dom));
    env.insert("Bits".to_string(), make_builtin_fn("BitsType"));
    env.insert("Bytes".to_string(), make_builtin_fn("BytesType"));
    env.insert("Set".to_string(), make_builtin_fn("SetType"));
    env.insert("Elem".to_string(), make_domain("Elem", None));
    env.insert("Nat".to_string(), make_domain("Nat", None));
    env.insert("Int".to_string(), make_domain("Int", None));
    env.insert("Bool".to_string(), make_domain("Bool", Some(BigInt::from(2))));

    // IO namespace (sandboxed by opts.allow_io)
    env.insert("io".to_string(), text_bytes::io_namespace());

    env.insert("std".to_string(), std_root_namespace());
}
