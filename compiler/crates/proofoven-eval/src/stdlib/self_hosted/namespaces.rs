use crate::stdlib::{make_builtin_fn, make_namespace};
use crate::value::Value;
use std::collections::BTreeMap;

use super::registry::SRC_PROTOCOLS;
use super::scheme_tables::scheme_member_targets;

fn generated_scheme_namespace(
    tag: &str,
    scheme_name: &str,
    canonical_prefix: &str,
    extras: Vec<(&str, Value)>,
) -> Value {
    let mut members: BTreeMap<String, Value> = BTreeMap::new();
    for (name, target) in scheme_member_targets(scheme_name, canonical_prefix) {
        members.insert((*name).to_string(), make_layer1_fn(target));
    }
    for (k, v) in extras {
        members.insert(k.to_string(), v);
    }
    members.insert("__type".to_string(), Value::Str("Namespace".to_string()));
    members.insert("__name".to_string(), Value::Str(tag.to_string()));
    Value::Map(members)
}

// ===========================================================================
// Namespace Constructors (`self_hosted:<canonical>` prevents VM bypass!)
// ===========================================================================

#[inline]
pub fn make_layer1_fn(canonical: &str) -> Value {
    Value::BuiltinFn(format!("self_hosted:{canonical}"))
}

pub fn aes_ctr_namespace() -> Value {
    generated_scheme_namespace("AES_CTR", "AES_CTR", "AES_CTR", Vec::new())
}

pub fn aes_ofb_namespace() -> Value {
    generated_scheme_namespace("AES_OFB", "AES_OFB", "AES_OFB", Vec::new())
}

pub fn aes_cfb_namespace() -> Value {
    generated_scheme_namespace("AES_CFB", "AES_CFB", "AES_CFB", Vec::new())
}

pub fn aes_cmac_namespace() -> Value {
    generated_scheme_namespace("AES_CMAC", "AES_CMAC", "AES_CMAC", Vec::new())
}

pub fn shamir_namespace() -> Value {
    generated_scheme_namespace("Shamir", "Shamir", "Shamir", Vec::new())
}

pub fn elgamal_namespace() -> Value {
    generated_scheme_namespace(
        "ElGamal",
        "ElGamal",
        "ElGamal",
        // ThresholdExp remains in Layer 0.
        vec![("ThresholdExp", make_builtin_fn("ElGamal.ThresholdExp"))],
    )
}

pub fn rabin_namespace() -> Value {
    generated_scheme_namespace("Rabin", "Rabin", "Rabin", Vec::new())
}

pub fn goldwasser_micali_namespace() -> Value {
    generated_scheme_namespace(
        "GoldwasserMicali",
        "GoldwasserMicali",
        "GoldwasserMicali",
        Vec::new(),
    )
}

pub fn paillier_namespace() -> Value {
    generated_scheme_namespace("Paillier", "Paillier", "Paillier", Vec::new())
}

pub fn rsa_oaep_namespace() -> Value {
    generated_scheme_namespace(
        "RSA_OAEP",
        "RSA_OAEP",
        "RSA_OAEP",
        vec![("keygen", make_builtin_fn("RSA_OAEP.keygen"))],
    )
}

pub fn rsa_pss_namespace() -> Value {
    generated_scheme_namespace(
        "RSA_PSS",
        "RSA_PSS",
        "RSA_PSS",
        vec![("keygen", make_builtin_fn("RSA_PSS.keygen"))],
    )
}

pub fn vdf_namespace() -> Value {
    generated_scheme_namespace("VDF", "VDF", "VDF", Vec::new())
}

pub fn tlp_namespace() -> Value {
    generated_scheme_namespace("TLP", "TLP", "TLP", Vec::new())
}

pub fn lattice_tlp_namespace() -> Value {
    generated_scheme_namespace("LatticeTLP", "LatticeTLP", "LatticeTLP", Vec::new())
}

pub fn adaptor_sig_namespace() -> Value {
    generated_scheme_namespace("AdaptorSig", "AdaptorSig", "AdaptorSig", Vec::new())
}

pub fn broadcast_enc_namespace() -> Value {
    generated_scheme_namespace("BroadcastEnc", "BroadcastEnc", "BroadcastEnc", Vec::new())
}

pub fn traitor_tracing_namespace() -> Value {
    generated_scheme_namespace(
        "TraitorTracing",
        "TraitorTracing",
        "TraitorTracing",
        Vec::new(),
    )
}

pub fn frost_namespace() -> Value {
    generated_scheme_namespace("FROST", "FROST", "FROST", Vec::new())
}

pub fn ipfe_namespace() -> Value {
    generated_scheme_namespace("IPFE", "IPFE", "IPFE", Vec::new())
}

pub fn abe_namespace() -> Value {
    generated_scheme_namespace("ABE", "ABE", "ABE", Vec::new())
}

pub fn punctured_prf_namespace() -> Value {
    generated_scheme_namespace("PuncturedPRF", "PuncturedPRF", "PuncturedPRF", Vec::new())
}

pub fn io_namespace() -> Value {
    generated_scheme_namespace("iO", "iO", "iO", Vec::new())
}

pub fn path_oram_namespace() -> Value {
    generated_scheme_namespace("PathORAM", "PathORAM", "PathORAM", Vec::new())
}

pub fn zkp_namespace() -> Value {
    generated_scheme_namespace(
        "ZKP",
        "ZKP",
        "ZKP",
        vec![
            ("extract", make_builtin_fn("ZKP.extract")),
            ("sim_prove", make_layer1_fn("ZKP.sim_prove")),
        ],
    )
}

pub fn sigma_bullets_namespace() -> Value {
    generated_scheme_namespace(
        "SigmaBullets",
        "SigmaBullets",
        "SigmaBullets",
        vec![("Default", zkp_namespace())],
    )
}

pub fn otp_namespace() -> Value {
    generated_scheme_namespace(
        "std.sym.OTP",
        "OTP",
        "std.classical.OTP",
        Vec::new(),
    )
}

pub fn classical_namespace() -> Value {
    make_namespace(
        "std.classical",
        vec![
            (
                "Caesar",
                generated_scheme_namespace(
                    "std.classical.Caesar",
                    "Caesar",
                    "std.classical.Caesar",
                    Vec::new(),
                ),
            ),
            (
                "Vigenere",
                generated_scheme_namespace(
                    "std.classical.Vigenere",
                    "Vigenere",
                    "std.classical.Vigenere",
                    Vec::new(),
                ),
            ),
            (
                "Affine",
                generated_scheme_namespace(
                    "std.classical.Affine",
                    "Affine",
                    "std.classical.Affine",
                    Vec::new(),
                ),
            ),
            (
                "Substitution",
                generated_scheme_namespace(
                    "std.classical.Substitution",
                    "Substitution",
                    "std.classical.Substitution",
                    Vec::new(),
                ),
            ),
            (
                "Hill",
                generated_scheme_namespace(
                    "std.classical.Hill",
                    "Hill",
                    "std.classical.Hill",
                    Vec::new(),
                ),
            ),
            ("OTP", otp_namespace()),
            (
                "RailFence",
                generated_scheme_namespace(
                    "std.classical.RailFence",
                    "RailFence",
                    "std.classical.RailFence",
                    Vec::new(),
                ),
            ),
        ],
    )
}

pub fn legacy_namespace() -> Value {
    make_namespace(
        "std.legacy",
        vec![
            // Layer-0 legacy primitives (DES block, RC4, MD5, SHA1, CRC32)
            (
                "DES",
                make_namespace(
                    "std.legacy.DES",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.DES.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.DES.decrypt")),
                    ],
                ),
            ),
            // Layer-1 self-hosted legacy wrappers (generated from scheme declarations)
            (
                "TripleDES",
                generated_scheme_namespace(
                    "std.legacy.TripleDES",
                    "TripleDES",
                    "std.legacy.TripleDES",
                    Vec::new(),
                ),
            ),
            (
                "DoubleDES",
                generated_scheme_namespace(
                    "std.legacy.DoubleDES",
                    "DoubleDES",
                    "std.legacy.DoubleDES",
                    Vec::new(),
                ),
            ),
            (
                "RC4",
                make_namespace(
                    "std.legacy.RC4",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.RC4.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.RC4.decrypt")),
                    ],
                ),
            ),
            ("MD5", make_builtin_fn("std.legacy.MD5")),
            ("SHA1", make_builtin_fn("std.legacy.SHA1")),
            ("CRC32", make_builtin_fn("std.legacy.CRC32")),
            (
                "AES_ECB",
                generated_scheme_namespace(
                    "std.legacy.AES_ECB",
                    "AES_ECB",
                    "std.legacy.AES_ECB",
                    Vec::new(),
                ),
            ),
            (
                "AES_CBC_NoMAC",
                generated_scheme_namespace(
                    "std.legacy.AES_CBC_NoMAC",
                    "AES_CBC_NoMAC",
                    "std.legacy.AES_CBC_NoMAC",
                    Vec::new(),
                ),
            ),
            (
                "TextbookRSA",
                generated_scheme_namespace(
                    "std.legacy.TextbookRSA",
                    "TextbookRSA",
                    "std.legacy.TextbookRSA",
                    Vec::new(),
                ),
            ),
            (
                "CBC_MAC",
                generated_scheme_namespace(
                    "std.legacy.CBC_MAC",
                    "CBC_MAC",
                    "std.legacy.CBC_MAC",
                    Vec::new(),
                ),
            ),
        ],
    )
}

/// Self-hosted protocol templates namespace `std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}`.
pub fn std_proto_namespace() -> Value {
    let make_proto_entry = |name: &str, theorem: &str, assumptions: &str| {
        let mut m = BTreeMap::new();
        m.insert(
            "__type".to_string(),
            Value::Str("StdProtoTemplate".to_string()),
        );
        m.insert("name".to_string(), Value::Str(name.to_string()));
        m.insert(
            "module".to_string(),
            Value::Str("protocols.oven".to_string()),
        );
        m.insert("theorem".to_string(), Value::Str(theorem.to_string()));
        m.insert(
            "assumptions".to_string(),
            Value::Str(assumptions.to_string()),
        );
        m.insert("source".to_string(), Value::Str(SRC_PROTOCOLS.to_string()));
        Value::Map(m)
    };
    make_namespace(
        "std.proto",
        vec![
            (
                "PSI",
                make_proto_entry("PSI", "std_proto_psi_security", "DDH(G)"),
            ),
            (
                "PSI_CA",
                make_proto_entry("PSI_CA", "std_proto_psi_ca_security", "DDH(G)"),
            ),
            (
                "PSI_SUM",
                make_proto_entry("PSI_SUM", "std_proto_psi_sum_security", "DDH(G), DCR(N)"),
            ),
            (
                "OT",
                make_proto_entry("OT", "std_proto_ot_security", "CDH(G)"),
            ),
            (
                "NSL",
                make_proto_entry("NSL", "std_proto_nsl_security", "IND_CCA2(PKE)"),
            ),
            (
                "TLS13",
                make_proto_entry("TLS13", "std_proto_tls13_security", "DDH(G), PRF(SHA256)"),
            ),
        ],
    )
}
