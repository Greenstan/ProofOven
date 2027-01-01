use crate::stdlib::{make_builtin_fn, make_namespace};
use crate::value::Value;

pub fn rsa_oaep_namespace() -> Value {
    make_namespace(
        "RSA_OAEP",
        vec![
            ("keygen", make_builtin_fn("RSA_OAEP.keygen")),
            ("encrypt", make_builtin_fn("RSA_OAEP.encrypt")),
            ("decrypt", make_builtin_fn("RSA_OAEP.decrypt")),
        ],
    )
}

pub fn rsa_pss_namespace() -> Value {
    make_namespace(
        "RSA_PSS",
        vec![
            ("keygen", make_builtin_fn("RSA_PSS.keygen")),
            ("sign", make_builtin_fn("RSA_PSS.sign")),
            ("verify", make_builtin_fn("RSA_PSS.verify")),
        ],
    )
}

pub fn speck_namespace() -> Value {
    make_namespace(
        "SPECK",
        vec![
            ("encrypt", make_builtin_fn("SPECK.encrypt")),
            ("decrypt", make_builtin_fn("SPECK.decrypt")),
            ("encrypt_32_64", make_builtin_fn("SPECK.encrypt_32_64")),
            ("decrypt_32_64", make_builtin_fn("SPECK.decrypt_32_64")),
            ("encrypt_64_128", make_builtin_fn("SPECK.encrypt_64_128")),
            ("decrypt_64_128", make_builtin_fn("SPECK.decrypt_64_128")),
            ("encrypt_128_128", make_builtin_fn("SPECK.encrypt_128_128")),
            ("decrypt_128_128", make_builtin_fn("SPECK.decrypt_128_128")),
            ("encrypt_round", make_builtin_fn("SPECK.encrypt_round")),
        ],
    )
}

pub fn ascon_namespace() -> Value {
    make_namespace(
        "Ascon",
        vec![
            ("encrypt", make_builtin_fn("Ascon.encrypt")),
            ("decrypt", make_builtin_fn("Ascon.decrypt")),
            ("seal", make_builtin_fn("Ascon.seal")),
            ("open", make_builtin_fn("Ascon.open")),
            ("hash", make_builtin_fn("Ascon.hash")),
        ],
    )
}
