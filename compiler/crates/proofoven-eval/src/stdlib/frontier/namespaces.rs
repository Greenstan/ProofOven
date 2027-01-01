use crate::stdlib::{make_builtin_fn, make_namespace};
use crate::value::Value;

// ===========================================================================
// Namespace Constructors (`std.adv.*` and top-level globals)
// ===========================================================================

pub fn traitor_tracing_namespace() -> Value {
    make_namespace(
        "TraitorTracing",
        vec![
            ("setup", make_builtin_fn("TraitorTracing.setup")),
            ("keygen", make_builtin_fn("TraitorTracing.keygen")),
            ("encrypt", make_builtin_fn("TraitorTracing.encrypt")),
            ("encrypt_index", make_builtin_fn("TraitorTracing.encrypt_index")),
            ("decrypt", make_builtin_fn("TraitorTracing.decrypt")),
            ("trace_keys", make_builtin_fn("TraitorTracing.trace_keys")),
        ],
    )
}

pub fn broadcast_enc_namespace() -> Value {
    make_namespace(
        "BroadcastEnc",
        vec![
            ("setup", make_builtin_fn("BroadcastEnc.setup")),
            ("keygen", make_builtin_fn("BroadcastEnc.keygen")),
            ("encrypt", make_builtin_fn("BroadcastEnc.encrypt")),
            ("decrypt", make_builtin_fn("BroadcastEnc.decrypt")),
        ],
    )
}

pub fn ipfe_namespace() -> Value {
    make_namespace(
        "IPFE",
        vec![
            ("setup", make_builtin_fn("IPFE.setup")),
            ("keygen", make_builtin_fn("IPFE.keygen")),
            ("encrypt", make_builtin_fn("IPFE.encrypt")),
            ("decrypt", make_builtin_fn("IPFE.decrypt")),
        ],
    )
}

pub fn abe_namespace() -> Value {
    make_namespace(
        "ABE",
        vec![
            ("setup", make_builtin_fn("ABE.setup")),
            ("keygen", make_builtin_fn("ABE.keygen")),
            ("encrypt", make_builtin_fn("ABE.encrypt")),
            ("decrypt", make_builtin_fn("ABE.decrypt")),
        ],
    )
}

pub fn punctured_prf_namespace() -> Value {
    make_namespace(
        "PuncturedPRF",
        vec![
            ("keygen", make_builtin_fn("PuncturedPRF.keygen")),
            ("eval", make_builtin_fn("PuncturedPRF.eval")),
            ("puncture", make_builtin_fn("PuncturedPRF.puncture")),
            ("eval_punctured", make_builtin_fn("PuncturedPRF.eval_punctured")),
        ],
    )
}

pub fn io_namespace() -> Value {
    make_namespace(
        "iO",
        vec![
            ("obfuscate", make_builtin_fn("iO.obfuscate")),
            ("eval", make_builtin_fn("iO.eval")),
            ("check_equiv", make_builtin_fn("iO.check_equiv")),
            ("sw_pke_keygen", make_builtin_fn("iO.sw_pke_keygen")),
            ("sw_pke_encrypt", make_builtin_fn("iO.sw_pke_encrypt")),
            ("sw_pke_decrypt", make_builtin_fn("iO.sw_pke_decrypt")),
        ],
    )
}

pub fn vdf_namespace() -> Value {
    make_namespace(
        "VDF",
        vec![
            ("eval", make_builtin_fn("VDF.eval")),
            ("verify", make_builtin_fn("VDF.verify")),
            ("challenge_prime", make_builtin_fn("VDF.challenge_prime")),
        ],
    )
}

pub fn tlp_namespace() -> Value {
    make_namespace(
        "TLP",
        vec![
            ("setup", make_builtin_fn("TLP.setup")),
            ("lock", make_builtin_fn("TLP.lock")),
            ("unlock", make_builtin_fn("TLP.unlock")),
            ("trapdoor_unlock", make_builtin_fn("TLP.trapdoor_unlock")),
        ],
    )
}

pub fn frost_namespace() -> Value {
    make_namespace(
        "FROST",
        vec![
            ("keygen", make_builtin_fn("FROST.keygen")),
            ("nonce_commit", make_builtin_fn("FROST.nonce_commit")),
            ("sign_share", make_builtin_fn("FROST.sign_share")),
            ("aggregate", make_builtin_fn("FROST.aggregate")),
            ("verify", make_builtin_fn("FROST.verify")),
        ],
    )
}

pub fn adaptor_sig_namespace() -> Value {
    make_namespace(
        "AdaptorSig",
        vec![
            ("keygen", make_builtin_fn("AdaptorSig.keygen")),
            ("gen_statement", make_builtin_fn("AdaptorSig.gen_statement")),
            ("pre_sign", make_builtin_fn("AdaptorSig.pre_sign")),
            ("pre_verify", make_builtin_fn("AdaptorSig.pre_verify")),
            ("adapt", make_builtin_fn("AdaptorSig.adapt")),
            ("verify", make_builtin_fn("AdaptorSig.verify")),
            ("extract", make_builtin_fn("AdaptorSig.extract")),
        ],
    )
}

pub fn path_oram_namespace() -> Value {
    make_namespace(
        "PathORAM",
        vec![
            ("init", make_builtin_fn("PathORAM.init")),
            ("access", make_builtin_fn("PathORAM.access")),
        ],
    )
}

