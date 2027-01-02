use super::types::{BuiltinDispatch, VmVal};
use crate::eval::EvalSession;
use crate::stdlib;
use crate::value::Value;
use proofoven_syntax::{CallArg, Expr};

#[inline]
pub(super) fn extract_i64_imm(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(n) => i64::try_from(*n).ok(),
        _ => None,
    }
}

#[inline]
pub(super) fn is_zero_int_expr(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(0))
}

pub(super) fn extract_ident_field_path(expr: &Expr) -> Option<(&str, Vec<&str>)> {
    let mut fields = Vec::new();
    let mut cur = expr;
    while let Expr::Field { base, field } = cur {
        fields.push(field.as_str());
        cur = &base.node;
    }
    if let Expr::Ident(root) = cur {
        fields.reverse();
        Some((root.as_str(), fields))
    } else {
        None
    }
}

pub(super) fn lookup_stdlib_arg_order_path(
    full: &str,
) -> Option<&'static proofoven_ir::stdlib_api::StdlibArgOrderSpec> {
    if let Some(spec) = proofoven_ir::stdlib_api::lookup_arg_order(full) {
        return Some(spec);
    }
    if let Some((_, method)) = full.rsplit_once('.') {
        if let Some((owner, _)) = full.rsplit_once('.').and_then(|(prefix, _)| prefix.rsplit_once('.')) {
            let two = format!("{owner}.{method}");
            if let Some(spec) = proofoven_ir::stdlib_api::lookup_arg_order(&two) {
                return Some(spec);
            }
        }
        if let Some((owner, _)) = full.split_once('.') {
            let two = format!("{owner}.{method}");
            if let Some(spec) = proofoven_ir::stdlib_api::lookup_arg_order(&two) {
                return Some(spec);
            }
        }
    }
    None
}

/// Lower named arguments for a canonical stdlib API into positional canonical
/// order so bytecode compilation remains possible for Step 8b call sites.
pub(super) fn lower_named_stdlib_args(path: &str, args: &[CallArg]) -> Option<Vec<CallArg>> {
    use proofoven_ir::stdlib_api::canonical_named_param;
    let spec = lookup_stdlib_arg_order_path(path)?;
    let mut positional: Vec<&CallArg> = Vec::new();
    let mut named: Vec<(&'static str, &CallArg)> = Vec::new();
    for a in args {
        if let Some(name) = &a.name {
            let canonical = canonical_named_param(spec, name)?;
            if named.iter().any(|(k, _)| *k == canonical) {
                return None;
            }
            named.push((canonical, a));
        } else {
            positional.push(a);
        }
    }
    if positional.len() > spec.params.len() {
        return None;
    }
    let mut out = Vec::with_capacity(spec.params.len());
    for (idx, param) in spec.params.iter().enumerate() {
        let picked = named
            .iter()
            .find(|(k, _)| k == param)
            .map(|(_, a)| *a)
            .or_else(|| positional.get(idx).copied());
        if let Some(a) = picked {
            out.push(CallArg {
                name: None,
                value: a.value.clone(),
            });
        } else {
            return None;
        }
    }
    Some(out)
}

pub(super) fn resolve_stdlib_callable(root: &str, fields: &[&str]) -> Option<&'static str> {
    let mut cur: &'static Value = stdlib::lookup_stdlib(root)?;
    for &f in fields {
        match cur {
            Value::Map(m) => cur = m.get(f)?,
            _ => return None,
        }
    }
    match cur {
        Value::BuiltinFn(canonical) => {
            if canonical.contains(':') && !canonical.starts_with("self_hosted:") {
                return None;
            }
            Some(canonical.as_str())
        }
        Value::Map(m) => match m.get("__call") {
            Some(Value::Str(target)) => Some(target.as_str()),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn classify_builtin_dispatch(builtin: &'static str, argc: u16) -> BuiltinDispatch {
    if builtin.starts_with("self_hosted:") || stdlib::self_hosted::is_self_hosted_builtin(builtin) {
        return BuiltinDispatch::Generic;
    }
    if builtin == "Byte" && argc == 1 {
        return BuiltinDispatch::Byte1;
    }
    if builtin == "len" && argc == 1 {
        return BuiltinDispatch::Len1;
    }
    if builtin == "xor_bytes" && argc == 2 {
        return BuiltinDispatch::XorBytes2;
    }
    if (builtin == "push" || builtin == "append") && argc == 2 {
        return BuiltinDispatch::Push2;
    }
    if let Some((prefix, _)) = builtin.split_once('.') {
        return match prefix {
            "Lattice" => BuiltinDispatch::Lattice,
            "Alpha26" | "Hex" | "Utf8" | "io" => BuiltinDispatch::TextBytes,
            "AES128"
            | "AES_GCM"
            | "ChaCha20_Poly1305"
            | "AES_CMAC"
            | "AES_CFB"
            | "AES_OFB"
            | "AES_CTR"
            | "ChaCha20"
            | "MLKEM"
            | "P256"
            | "Ristretto255"
            | "BLS12_381"
            | "Shamir"
            | "ElGamal"
            | "Rabin"
            | "GoldwasserMicali"
            | "Paillier"
            | "ZKP"
            | "SigmaBullets"
            | "Poseidon2" => BuiltinDispatch::Crypto,
            "TraitorTracing"
            | "BroadcastEnc"
            | "IPFE"
            | "ABE"
            | "PuncturedPRF"
            | "iO"
            | "VDF"
            | "TLP"
            | "FROST"
            | "AdaptorSig"
            | "PathORAM" => BuiltinDispatch::Frontier,
            "RSA_OAEP" | "RSA_PSS" | "SPECK" | "Ascon" => BuiltinDispatch::PkSymExtra,
            "Caesar"
            | "Vigenere"
            | "Atbash"
            | "Affine"
            | "Playfair"
            | "Hill"
            | "Enigma"
            | "DES"
            | "TDES"
            | "TripleDES"
            | "RC4"
            | "MD5"
            | "SHA1"
            | "DSA"
            | "LFSR"
            | "RSA_textbook"
            | "AES_ECB"
            | "AES_CBC" => BuiltinDispatch::Legacy,
            _ => BuiltinDispatch::Generic,
        };
    }
    match builtin {
        "SHA256"
        | "SHA3_256"
        | "HMAC_SHA256"
        | "BLAKE3"
        | "Poseidon2"
        | "RandomOracle"
        | "goldreich_levin_bit"
        | "merkle_root"
        | "batch_ec_mul" => BuiltinDispatch::Crypto,
        "to_bytes_be"
        | "to_bytes_le"
        | "from_bytes_be"
        | "from_bytes_le"
        | "to_bits"
        | "from_bits"
        | "chunks"
        | "reshape"
        | "flatten"
        | "pad_pkcs7"
        | "unpad_pkcs7"
        | "pad_10star"
        | "transcript_encode"
        | "xor_bytes"
        | "__bit_slice" => BuiltinDispatch::TextBytes,
        "crt"
        | "egcd"
        | "mod_inv"
        | "mod_pow"
        | "is_prime"
        | "gcd"
        | "lcm"
        | "totient"
        | "is_primitive_root"
        | "find_generator"
        | "sum"
        | "prod"
        | "zip"
        | "len"
        | "map"
        | "map2d"
        | "map_deep"
        | "filter"
        | "fold"
        | "range"
        | "abs"
        | "min"
        | "max"
        | "GF"
        | "Z"
        | "Matrix"
        | "gf_mul"
        | "transpose"
        | "mat_mul"
        | "det"
        | "inv"
        | "rref"
        | "poly_eval"
        | "lagrange_interp"
        | "ntt"
        | "intt"
        | "push"
        | "append"
        | "reverse"
        | "reversed"
        | "sort"
        | "keys"
        | "values"
        | "str"
        | "int"
        | "float"
        | "bytes"
        | "bits"
        | "set"
        | "list"
        | "diff"
        | "set_diff"
        | "is_subset"
        | "is_superset"
        | "sym_diff"
        | "rotl"
        | "rotr" => BuiltinDispatch::Math,
        "uniform"
        | "bernoulli"
        | "cbd"
        | "discrete_gauss"
        | "laplace"
        | "choose"
        | "tvd"
        | "shannon_entropy"
        | "entropy"
        | "min_entropy"
        | "hist" => BuiltinDispatch::Dist,
        "SHA256_trace" | "AES128_trace" | "ChaCha20_trace" | "NTT_trace" => {
            BuiltinDispatch::TracePrimitives
        }
        "Lattice" => BuiltinDispatch::Lattice,
        _ => BuiltinDispatch::Generic,
    }
}

#[inline]
pub(super) fn dispatch_stdlib_builtin(
    dispatch: BuiltinDispatch,
    builtin: &str,
    args: &[Value],
    session: &mut EvalSession,
) -> Result<Value, String> {
    // Step 8b deprecation guards and argument-order normalization must match
    // the generic `call_builtin` path for AST/VM parity.
    if proofoven_ir::stdlib_api::lookup_arg_order(builtin).is_some()
        || proofoven_ir::stdlib_api::lookup_alias(builtin).is_some_and(|a| a.deprecated)
    {
        return stdlib::call_builtin_ordered(builtin, args, &[], session);
    }
    let opt = match dispatch {
        BuiltinDispatch::Crypto => stdlib::crypto::call(builtin, args, &[], session),
        BuiltinDispatch::Math | BuiltinDispatch::Len1 | BuiltinDispatch::Push2 => {
            stdlib::math::call(builtin, args, &[], session)
        }
        BuiltinDispatch::Lattice => stdlib::lattice::call(builtin, args, &[], session),
        BuiltinDispatch::TextBytes | BuiltinDispatch::XorBytes2 => {
            stdlib::text_bytes::call(builtin, args, &[], session)
        }
        BuiltinDispatch::Frontier => stdlib::frontier::call(builtin, args, &[], session),
        BuiltinDispatch::Dist => stdlib::dist::call(builtin, args, &[], session),
        BuiltinDispatch::PkSymExtra => stdlib::pk_sym_extra::call(builtin, args, &[], session),
        BuiltinDispatch::TracePrimitives => {
            stdlib::trace_primitives::call(builtin, args, &[], session)
        }
        BuiltinDispatch::Legacy => stdlib::legacy::call(builtin, args, &[], session),
        BuiltinDispatch::Byte1 | BuiltinDispatch::Generic => None,
    };
    match opt {
        Some(res) => res,
        None => stdlib::call_builtin_ordered(builtin, args, &[], session),
    }
}

#[inline(always)]
pub(super) fn with_value_ref<R>(v: &VmVal, f: impl FnOnce(&Value) -> R) -> R {
    match v {
        VmVal::Shared(arc) => f(arc.as_ref()),
        VmVal::Uninit | VmVal::Unit => f(&Value::Unit),
        VmVal::Bool(b) => f(&Value::Bool(*b)),
        VmVal::Byte(b) => f(&Value::Byte(*b)),
        VmVal::Int(n) => f(&Value::Int(*n as i128)),
        VmVal::BigInt128(n) => f(&Value::Int(**n)),
    }
}

#[inline]
pub(super) fn is_heavy_to_clone(v: &Value) -> bool {
    match v {
        Value::Map(_)
        | Value::Matrix { .. }
        | Value::Lattice(_)
        | Value::BigInt(_)
        | Value::ModInt { .. } => true,
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => !xs.is_empty(),
        Value::Bytes(bs) => bs.len() >= 32,
        Value::Str(s) => s.len() >= 32,
        _ => false,
    }
}
