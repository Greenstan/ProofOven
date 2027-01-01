use super::convert::{
    alias_namespace_value, make_assumption_descriptor, make_builtin_fn, make_namespace,
};
use super::{crypto, lattice, pk_sym_extra, self_hosted, text_bytes};
use crate::value::Value;
use std::collections::BTreeMap;

pub(super) fn std_root_namespace() -> Value {
    // `std` root namespace
    let std_ns = make_namespace(
        "std",
        vec![
            (
                "sym",
                make_namespace(
                    "std.sym",
                    vec![("OTP", self_hosted::otp_namespace())],
                ),
            ),
            (
                "pq",
                make_namespace(
                    "std.pq",
                    vec![
                        ("LWE", make_assumption_descriptor("LWE")),
                        ("MLWE", make_assumption_descriptor("MLWE")),
                        ("MSIS", make_assumption_descriptor("MSIS")),
                        ("SIS", make_assumption_descriptor("SIS")),
                        ("NTRU", make_assumption_descriptor("NTRU")),
                    ],
                ),
            ),
            (
                "mpc",
                {
                    let proto = self_hosted::std_proto_namespace();
                    let mut entries = Vec::new();
                    if let Value::Map(m) = &proto {
                        for name in ["PSI", "PSI_CA", "PSI_SUM", "OT", "NSL", "TLS13"] {
                            if let Some(v) = m.get(name) {
                                entries.push((name, v.clone()));
                            }
                        }
                    }
                    make_namespace("std.mpc", entries)
                },
            ),
            (
                "text",
                make_namespace(
                    "std.text",
                    vec![
                        ("Alpha26", text_bytes::alpha26_namespace()),
                        ("Hex", text_bytes::hex_namespace()),
                        ("Utf8", text_bytes::utf8_namespace()),
                    ],
                ),
            ),
            (
                "bytes",
                make_namespace(
                    "std.bytes",
                    vec![
                        ("to_bytes_be", make_builtin_fn("to_bytes_be")),
                        ("to_bytes_le", make_builtin_fn("to_bytes_le")),
                        ("from_bytes_be", make_builtin_fn("from_bytes_be")),
                        ("from_bytes_le", make_builtin_fn("from_bytes_le")),
                        ("to_bits", make_builtin_fn("to_bits")),
                        ("from_bits", make_builtin_fn("from_bits")),
                        ("chunks", make_builtin_fn("chunks")),
                        ("reshape", make_builtin_fn("reshape")),
                        ("flatten", make_builtin_fn("flatten")),
                        ("rotl", make_builtin_fn("rotl")),
                        ("rotr", make_builtin_fn("rotr")),
                        ("pad_pkcs7", make_builtin_fn("pad_pkcs7")),
                        ("unpad_pkcs7", make_builtin_fn("unpad_pkcs7")),
                        ("pad_10star", make_builtin_fn("pad_10star")),
                        ("transcript_encode", make_builtin_fn("transcript_encode")),
                        ("xor_bytes", make_builtin_fn("xor_bytes")),
                    ],
                ),
            ),
            (
                "math",
                make_namespace(
                    "std.math",
                    vec![
                        ("crt", make_builtin_fn("crt")),
                        ("egcd", make_builtin_fn("egcd")),
                        ("mod_inv", make_builtin_fn("mod_inv")),
                        ("mod_pow", make_builtin_fn("mod_pow")),
                        ("is_prime", make_builtin_fn("is_prime")),
                        ("gcd", make_builtin_fn("gcd")),
                        ("lcm", make_builtin_fn("lcm")),
                        ("totient", make_builtin_fn("totient")),
                        ("is_primitive_root", make_builtin_fn("is_primitive_root")),
                        ("find_generator", make_builtin_fn("find_generator")),
                        ("sum", make_builtin_fn("sum")),
                        ("prod", make_builtin_fn("prod")),
                        ("zip", make_builtin_fn("zip")),
                        ("len", make_builtin_fn("len")),
                        ("abs", make_builtin_fn("abs")),
                        ("min", make_builtin_fn("min")),
                        ("max", make_builtin_fn("max")),
                        ("gf_mul", make_builtin_fn("gf_mul")),
                        ("GF", make_builtin_fn("GF")),
                        ("Z", make_builtin_fn("Z")),
                        ("rotl", make_builtin_fn("rotl")),
                        ("rotr", make_builtin_fn("rotr")),
                        ("map2d", make_builtin_fn("map2d")),
                        ("map_deep", make_builtin_fn("map_deep")),
                        ("diff", make_builtin_fn("diff")),
                        ("set_diff", make_builtin_fn("set_diff")),
                        ("is_subset", make_builtin_fn("is_subset")),
                        ("is_superset", make_builtin_fn("is_superset")),
                        ("sym_diff", make_builtin_fn("sym_diff")),
                    ],
                ),
            ),
            (
                "linalg",
                make_namespace(
                    "std.linalg",
                    vec![
                        ("Matrix", make_builtin_fn("Matrix")),
                        ("transpose", make_builtin_fn("transpose")),
                        ("mat_mul", make_builtin_fn("mat_mul")),
                        ("det", make_builtin_fn("det")),
                        ("inv", make_builtin_fn("inv")),
                        ("rref", make_builtin_fn("rref")),
                    ],
                ),
            ),
            (
                "poly",
                make_namespace(
                    "std.poly",
                    vec![
                        ("poly_eval", make_builtin_fn("poly_eval")),
                        ("lagrange_interp", make_builtin_fn("lagrange_interp")),
                        ("ntt", make_builtin_fn("ntt")),
                        ("intt", make_builtin_fn("intt")),
                        ("NTT_trace", make_builtin_fn("NTT_trace")),
                    ],
                ),
            ),
            (
                "dist",
                make_namespace(
                    "std.dist",
                    vec![
                        ("uniform", make_builtin_fn("uniform")),
                        ("bernoulli", make_builtin_fn("bernoulli")),
                        ("cbd", make_builtin_fn("cbd")),
                        ("discrete_gauss", make_builtin_fn("discrete_gauss")),
                        ("laplace", make_builtin_fn("laplace")),
                        ("choose", make_builtin_fn("choose")),
                        ("tvd", make_builtin_fn("tvd")),
                        ("shannon_entropy", make_builtin_fn("shannon_entropy")),
                        ("entropy", make_builtin_fn("entropy")),
                        ("min_entropy", make_builtin_fn("min_entropy")),
                        ("hist", make_builtin_fn("hist")),
                    ],
                ),
            ),
            (
                "crypto",
                make_namespace(
                    "std.crypto",
                    vec![
                        ("SHA256", make_builtin_fn("std.crypto.SHA256")),
                        ("SHA3_256", make_builtin_fn("std.crypto.SHA3_256")),
                        ("HMAC_SHA256", self_hosted::make_layer1_fn("std.crypto.HMAC_SHA256")),
                        ("BLAKE3", make_builtin_fn("std.crypto.BLAKE3")),
                        (
                            "Poseidon2",
                            alias_namespace_value("std.crypto.Poseidon2", crypto::poseidon2_namespace()),
                        ),
                        ("SHA256_trace", make_builtin_fn("SHA256_trace")),
                        ("AES128_trace", make_builtin_fn("AES128_trace")),
                        ("ChaCha20_trace", make_builtin_fn("ChaCha20_trace")),
                        ("NTT_trace", make_builtin_fn("NTT_trace")),
                        ("AES128", crypto::aes128_namespace()),
                        ("AES256", crypto::aes256_namespace()),
                        ("AES_GCM", crypto::aes_gcm_namespace()),
                        ("ChaCha20_Poly1305", crypto::chacha20_poly1305_namespace()),
                        ("AES_CMAC", self_hosted::aes_cmac_namespace()),
                        ("AES_CFB", self_hosted::aes_cfb_namespace()),
                        ("AES_OFB", self_hosted::aes_ofb_namespace()),
                        ("AES_CTR", self_hosted::aes_ctr_namespace()),
                        ("ChaCha20", crypto::chacha20_namespace()),
                        ("MLKEM", crypto::mlkem_namespace()),
                        ("Shamir", self_hosted::shamir_namespace()),
                        ("ElGamal", self_hosted::elgamal_namespace()),
                        ("Rabin", self_hosted::rabin_namespace()),
                        ("GoldwasserMicali", self_hosted::goldwasser_micali_namespace()),
                        ("Paillier", self_hosted::paillier_namespace()),
                        (
                            "goldreich_levin_bit",
                            self_hosted::make_layer1_fn("goldreich_levin_bit"),
                        ),
                        ("ZKP", self_hosted::zkp_namespace()),
                        ("SPECK", pk_sym_extra::speck_namespace()),
                        ("Ascon", pk_sym_extra::ascon_namespace()),
                        ("RandomOracle", make_builtin_fn("RandomOracle")),
                        ("merkle_root", self_hosted::make_layer1_fn("merkle_root")),
                    ],
                ),
            ),
            (
                "pk",
                make_namespace(
                    "std.pk",
                    vec![
                        ("ElGamal", self_hosted::elgamal_namespace()),
                        ("RSA_OAEP", self_hosted::rsa_oaep_namespace()),
                        ("RSA_PSS", self_hosted::rsa_pss_namespace()),
                        ("Rabin", self_hosted::rabin_namespace()),
                        ("GoldwasserMicali", self_hosted::goldwasser_micali_namespace()),
                        ("Paillier", self_hosted::paillier_namespace()),
                        ("MLKEM", crypto::mlkem_namespace()),
                        ("LatticeTLP", self_hosted::lattice_tlp_namespace()),
                        ("TLP", self_hosted::tlp_namespace()),
                    ],
                ),
            ),
            (
                "oracle",
                make_namespace(
                    "std.oracle",
                    vec![
                        ("ROM", make_builtin_fn("RandomOracle")),
                        ("QROM", make_builtin_fn("RandomOracle")),
                        ("RandomOracle", make_builtin_fn("RandomOracle")),
                    ],
                ),
            ),
            (
                "notions",
                make_namespace(
                    "std.notions",
                    [
                        "IND_CPA",
                        "IND_CCA",
                        "IND_CCA2",
                        "OW_CPA",
                        "EUF_CMA",
                        "sUF_CMA",
                        "SUF_CMA",
                        "PRF",
                        "PRP",
                        "SPRP",
                        "CR",
                        "CRHF",
                        "KEM_IND_CPA",
                        "KEM_IND_CCA",
                        "Hiding",
                        "Binding",
                        "ZK",
                        "HVZK",
                        "Soundness",
                        "KnowledgeSoundness",
                    ]
                    .into_iter()
                    .map(|name| {
                        let mut m = BTreeMap::new();
                        m.insert("__type".to_string(), Value::Str("Notion".to_string()));
                        m.insert("name".to_string(), Value::Str(name.to_string()));
                        (name, Value::Map(m))
                    })
                    .collect(),
                ),
            ),
            (
                "assump",
                make_namespace(
                    "std.assump",
                    [
                        "DDH",
                        "CDH",
                        "DLOG",
                        "RSA",
                        "Factoring",
                        "LWE",
                        "MLWE",
                        "MSIS",
                        "SIS",
                        "NTRU",
                        "PRF",
                        "PRP",
                        "SPRP",
                        "CRHF",
                        "IND_CPA",
                        "IND_CCA",
                        "IND_CCA2",
                        "INT_CTXT",
                        "EUF_CMA",
                        "sUF_CMA",
                        "SUF_CMA",
                        "ROM",
                        "QROM",
                        "AGM",
                        "GGM",
                        "KnowledgeSoundness",
                        "HVZK",
                        "ZeroKnowledge",
                        "Soundness",
                        "RSW",
                        "AdaptiveRoot",
                        "SXDH",
                        "BDH",
                        "DBDH",
                        "q_SDH",
                        "iO",
                        "iO_Security",
                        "CircSmallSecretLWE",
                        "NTCF_HardcoreBit",
                        "WeakPRF",
                        "OTP",
                        "Shamir",
                        "Binding",
                        "Hiding",
                        "QR",
                        "DCR",
                        "Paillier",
                        "Rabin",
                        "OWF",
                        "TDP",
                        "OWP",
                        "PRG",
                        "PRG_Sec",
                        "PuncturedPRF_Sec",
                        "VDF",
                        "TLP",
                        "LatticeTLP",
                        "PQ_TLP",
                        "NoCloning",
                        "CosetMonogamy",
                        "TsirelsonCHSH",
                        "HiddenSubspace",
                        "LowOrder",
                    ]
                    .into_iter()
                    .map(|a| (a, make_assumption_descriptor(a)))
                    .collect(),
                ),
            ),
            (
                "ec",
                make_namespace(
                    "std.ec",
                    vec![
                        ("P256", alias_namespace_value("std.ec.P256", crypto::p256_namespace())),
                        ("P384", alias_namespace_value("std.ec.P384", crypto::p384_namespace())),
                        (
                            "Ristretto255",
                            alias_namespace_value("std.ec.Ristretto255", crypto::ristretto255_namespace()),
                        ),
                        (
                            "BLS12_381",
                            alias_namespace_value("std.ec.BLS12_381", crypto::bls12_381_namespace()),
                        ),
                        ("batch_ec_mul", make_builtin_fn("std.ec.batch_ec_mul")),
                    ],
                ),
            ),
            (
                "hash",
                make_namespace(
                    "std.hash",
                    vec![
                        ("SHA256", make_builtin_fn("std.hash.SHA256")),
                        ("SHA3_256", make_builtin_fn("std.hash.SHA3_256")),
                        ("HMAC_SHA256", self_hosted::make_layer1_fn("std.hash.HMAC_SHA256")),
                        ("BLAKE3", make_builtin_fn("std.hash.BLAKE3")),
                        (
                            "Poseidon2",
                            alias_namespace_value("std.hash.Poseidon2", crypto::poseidon2_namespace()),
                        ),
                    ],
                ),
            ),
            (
                "zk",
                make_namespace(
                    "std.zk",
                    vec![
                        ("SigmaBullets", self_hosted::sigma_bullets_namespace()),
                        ("ZKP", self_hosted::zkp_namespace()),
                    ],
                ),
            ),
            (
                "adv",
                make_namespace(
                    "std.adv",
                    vec![
                        ("TraitorTracing", self_hosted::traitor_tracing_namespace()),
                        ("BroadcastEnc", self_hosted::broadcast_enc_namespace()),
                        ("IPFE", self_hosted::ipfe_namespace()),
                        ("ABE", self_hosted::abe_namespace()),
                        ("PuncturedPRF", self_hosted::punctured_prf_namespace()),
                        ("iO", self_hosted::io_namespace()),
                        ("VDF", self_hosted::vdf_namespace()),
                        ("TLP", self_hosted::tlp_namespace()),
                        ("LatticeTLP", self_hosted::lattice_tlp_namespace()),
                        ("PQ_TLP", self_hosted::lattice_tlp_namespace()),
                        ("FROST", self_hosted::frost_namespace()),
                        ("AdaptorSig", self_hosted::adaptor_sig_namespace()),
                        ("PathORAM", self_hosted::path_oram_namespace()),
                    ],
                ),
            ),
            ("proto", self_hosted::std_proto_namespace()),
            ("lattice", lattice::std_lattice_namespace()),
            ("classical", self_hosted::classical_namespace()),
            ("legacy", self_hosted::legacy_namespace()),
            ("io", text_bytes::io_namespace()),
        ],
    );
    std_ns
}
