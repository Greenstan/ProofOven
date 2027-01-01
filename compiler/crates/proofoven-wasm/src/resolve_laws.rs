use proofoven_eval::{EvalOptions, EvalSession, Value};
use proofoven_ir::{lookup_primitive, PrimitiveInfo, PrimitiveKind, RankedCandidate};
use proofoven_syntax::{parse, Param, Spanned, StubLaw, TopDecl, TypeExpr};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

// ===========================================================================
// Pillar 6.6 Property-Directed Primitive Resolver (byte-identical JSON parity
// with `oven resolve --json`)
// ===========================================================================

const LAW_CHECK_TRIALS: usize = 6;
const LAW_BASE_SEED: u64 = 0x5052_4F4F_4630_3031;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct LawRejection {
    pub(crate) candidate: String,
    pub(crate) law_name: String,
    pub(crate) trial: usize,
    pub(crate) inputs: BTreeMap<String, String>,
    pub(crate) reason: String,
}

fn stdlib_namespace_for_primitive(name: &str) -> &'static str {
    match name {
        "P256" | "P384" | "Ristretto255" | "BLS12_381" => "std.ec",
        "RSA_OAEP" | "RSA_PSS" => "std.pk",
        "SigmaBullets" => "std.zk",
        "TraitorTracing" | "BroadcastEnc" | "IPFE" | "ABE" | "PuncturedPRF" | "VDF" | "TLP"
        | "FROST" | "AdaptorSig" | "PathORAM" => "std.adv",
        "CBC_MAC" | "TripleDES" | "AES_CBC_NoMAC" | "MD5" | "SHA1" | "DES" | "DoubleDES"
        | "RC4" | "AES_ECB" | "TextbookRSA" | "CRC32" => "std.legacy",
        "Caesar" | "Vigenere" | "Affine" | "Substitution" | "Hill" | "RailFence" => {
            "std.classical"
        }
        _ => "std.crypto",
    }
}

fn runtime_eval_name(name: &str) -> &str {
    match name {
        "ChaCha20Poly1305" => "ChaCha20_Poly1305",
        other => other,
    }
}

pub(crate) fn collect_stub_laws(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, Vec<StubLaw>>) {
    for item in items {
        match &item.node {
            TopDecl::Stub {
                name, constraints, ..
            } => {
                if !constraints.laws.is_empty() {
                    out.insert(name.clone(), constraints.laws.clone());
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_stub_laws(body, out),
            _ => {}
        }
    }
}

#[derive(Clone, Copy)]
struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let w = self.next_u64().to_le_bytes();
            let take = (len - out.len()).min(8);
            out.extend_from_slice(&w[..take]);
        }
        out
    }
}

fn format_value_short(v: &Value) -> String {
    match v {
        Value::Bytes(bs) => {
            let mut hex = String::with_capacity(2 + bs.len() * 2);
            hex.push_str("0x");
            for b in bs {
                hex.push_str(&format!("{b:02x}"));
            }
            hex
        }
        other => other.to_display_string(),
    }
}

fn synth_param_value(
    param: &Param,
    info: Option<&PrimitiveInfo>,
    trial: usize,
    rng: &mut SplitMix64,
) -> Value {
    let lower = param.name.to_ascii_lowercase();
    let ty_is_int = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path
                .last()
                .is_some_and(|s| matches!(s.as_str(), "Int" | "Nat" | "i64" | "u64" | "BigInt"))
    );
    let ty_is_bool = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path.last().is_some_and(|s| matches!(s.as_str(), "Bool" | "bool"))
    );
    let ty_is_str = matches!(
        &param.ty,
        Some(TypeExpr::Named { path, .. })
            if path.last().is_some_and(|s| matches!(s.as_str(), "Str" | "String"))
    );

    if ty_is_bool {
        return Value::Bool((rng.next_u64() & 1) == 1);
    }
    if ty_is_int {
        return Value::Int(((rng.next_u64() % 1000) + 1) as i128);
    }
    if ty_is_str {
        let len = [4, 8, 12, 16, 20, 24][trial % 6];
        let s: String = rng
            .next_bytes(len)
            .into_iter()
            .map(|b| (b'a' + (b % 26)) as char)
            .collect();
        return Value::Str(s);
    }

    let key_bytes = info
        .map(|i| (i.signature.key_bits as usize) / 8)
        .filter(|&n| n > 0)
        .unwrap_or(32);
    let nonce_bytes = info
        .map(|i| (i.signature.nonce_bits as usize) / 8)
        .filter(|&n| n > 0)
        .unwrap_or(12);
    let kind = info.map(|i| i.kind);
    let prim_name = info.map(|i| i.name).unwrap_or("");

    if matches!(lower.as_str(), "k" | "key" | "sk" | "k1" | "k2")
        || lower.starts_with("key_")
    {
        return Value::Bytes(rng.next_bytes(key_bytes));
    }
    if matches!(lower.as_str(), "n" | "nonce" | "iv" | "n1" | "n2")
        || lower.starts_with("nonce_")
    {
        return Value::Bytes(rng.next_bytes(nonce_bytes));
    }
    if matches!(lower.as_str(), "ad" | "aad") {
        let len = if trial == 0 { 0 } else { (trial * 7) % 32 + 1 };
        return Value::Bytes(rng.next_bytes(len));
    }
    if prim_name == "Paillier"
        && (lower == "m" || lower == "m1" || lower == "m2" || lower == "x" || lower == "y")
    {
        return Value::Int(((rng.next_u64() % 50) + 1) as i128);
    }
    if matches!(kind, Some(PrimitiveKind::BlockCipher))
        && matches!(lower.as_str(), "m" | "pt" | "x" | "block")
    {
        let block_len = if prim_name == "DES" || prim_name == "TripleDES" || prim_name == "DoubleDES"
        {
            8
        } else {
            16
        };
        return Value::Bytes(rng.next_bytes(block_len));
    }

    let msg_len = [16, 0, 1, 32, 47, 64][trial % 6];
    Value::Bytes(rng.next_bytes(msg_len))
}

fn build_law_preamble(stub_name: &str, cand: &RankedCandidate, info: Option<&PrimitiveInfo>) -> String {
    let rt_name = runtime_eval_name(&cand.name);
    let mut src = String::new();
    let ns = stdlib_namespace_for_primitive(rt_name);
    src.push_str(&format!("import {ns}.{rt_name}\n"));
    if stub_name != rt_name {
        src.push_str(&format!("import {ns}.{rt_name} as {stub_name}\n"));
    }

    let key_bits = info.map(|i| i.signature.key_bits).unwrap_or(0);
    let nonce_bits = info.map(|i| i.signature.nonce_bits).unwrap_or(0);
    let out_bits = info.map(|i| i.signature.tag_or_out_bits).unwrap_or(0);
    src.push_str(&format!("key_len = {key_bits}\n"));
    src.push_str(&format!("nonce_len = {nonce_bits}\n"));
    src.push_str(&format!("tag_len = {out_bits}\n"));
    src.push_str(&format!("out_len = {out_bits}\n"));
    src.push_str(&format!("classical_bits = {}\n", cand.classical_bits));
    src.push_str(&format!("quantum_bits = {}\n", cand.quantum_bits));

    match cand.kind {
        PrimitiveKind::Aead => {
            src.push_str(&format!(
                "fn enc(k, n, m, ad):\n  return {rt_name}.encrypt(k, n, ad, m)\n\
                 fn dec(k, n, ct_tag, ad):\n  (ct, tag) = ct_tag\n  return {rt_name}.decrypt(k, n, ad, ct, tag)\n"
            ));
        }
        PrimitiveKind::Hash => {
            if rt_name == "Poseidon2" || rt_name == "Ascon" {
                src.push_str(&format!(
                    "fn hash(m):\n  return {rt_name}.hash(m)\nfn H(m):\n  return {rt_name}.hash(m)\n"
                ));
            } else {
                src.push_str(&format!(
                    "fn hash(m):\n  return {rt_name}(m)\nfn H(m):\n  return {rt_name}(m)\n"
                ));
            }
        }
        PrimitiveKind::Mac => {
            if rt_name == "HMAC_SHA256" {
                src.push_str(
                    "fn mac(k, m):\n  return HMAC_SHA256(k, m)\n\
                     fn verify(k, m, t):\n  return HMAC_SHA256(k, m) == t\n",
                );
            } else {
                src.push_str(&format!(
                    "fn mac(k, m):\n  return {rt_name}.mac(k, m)\n\
                     fn verify(k, m, t):\n  return {rt_name}.verify(k, m, t)\n"
                ));
            }
        }
        PrimitiveKind::BlockCipher => {
            src.push_str(&format!(
                "fn enc(k, m):\n  return {rt_name}.encrypt(k, m)\n\
                 fn dec(k, c):\n  return {rt_name}.decrypt(k, c)\n"
            ));
        }
        PrimitiveKind::StreamCipher | PrimitiveKind::SymEncMode => {
            src.push_str(&format!(
                "fn enc(k, n, m):\n  return {rt_name}.encrypt(k, n, m)\n\
                 fn dec(k, n, c):\n  return {rt_name}.decrypt(k, n, c)\n"
            ));
        }
        PrimitiveKind::Kem => {
            src.push_str(&format!(
                "fn keygen():\n  return {rt_name}.keygen()\n\
                 fn encaps(ek):\n  return {rt_name}.encaps(ek)\n\
                 fn decaps(dk, ct):\n  return {rt_name}.decaps(dk, ct)\n"
            ));
        }
        PrimitiveKind::Pke => {
            src.push_str(&format!(
                "fn keygen():\n  return {rt_name}.keygen()\n\
                 fn enc(pk, m):\n  return {rt_name}.encrypt(pk, m)\n\
                 fn dec(sk, c):\n  return {rt_name}.decrypt(sk, c)\n"
            ));
        }
        _ => {}
    }
    src
}

pub(crate) fn check_candidate_laws(
    stub_name: &str,
    cand: &RankedCandidate,
    laws: &[StubLaw],
) -> Result<(), LawRejection> {
    if laws.is_empty() {
        return Ok(());
    }
    if cand.is_combinator {
        return Err(LawRejection {
            candidate: cand.name.clone(),
            law_name: laws[0].name.clone(),
            trial: 0,
            inputs: BTreeMap::new(),
            reason: "combinator recipe is not directly executable for behavioral law verification"
                .to_string(),
        });
    }
    if !cand.runtime_backed {
        return Err(LawRejection {
            candidate: cand.name.clone(),
            law_name: laws[0].name.clone(),
            trial: 0,
            inputs: BTreeMap::new(),
            reason: "metadata-only primitive is not runtime-backed in proofoven-eval; cannot verify behavioral law"
                .to_string(),
        });
    }

    let info = lookup_primitive(&cand.name);
    let preamble_src = build_law_preamble(stub_name, cand, info);
    let preamble_ast = match parse(&preamble_src) {
        Ok(ast) => ast,
        Err(errs) => {
            return Err(LawRejection {
                candidate: cand.name.clone(),
                law_name: laws[0].name.clone(),
                trial: 0,
                inputs: BTreeMap::new(),
                reason: format!("internal law harness parse error: {errs:?}"),
            });
        }
    };

    for (law_idx, law) in laws.iter().enumerate() {
        let trials = if law.params.is_empty() {
            1
        } else {
            LAW_CHECK_TRIALS
        };
        let mut rng = SplitMix64(
            LAW_BASE_SEED
                ^ ((law_idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))
                ^ (cand.name.len() as u64),
        );

        for trial in 0..trials {
            let mut opts = EvalOptions::default();
            opts.allow_io = false;
            opts.max_steps = 500_000;
            opts.seed = LAW_BASE_SEED.wrapping_add((law_idx as u64) * 100 + trial as u64);

            let mut session = EvalSession::new(opts);
            if let Err(err) = session.load_file(&preamble_ast) {
                return Err(LawRejection {
                    candidate: cand.name.clone(),
                    law_name: law.name.clone(),
                    trial,
                    inputs: BTreeMap::new(),
                    reason: format!("law harness setup failed: {err}"),
                });
            }

            let mut bound_inputs = BTreeMap::new();
            for p in &law.params {
                let val = synth_param_value(p, info, trial, &mut rng);
                bound_inputs.insert(p.name.clone(), format_value_short(&val));
                session.define_local(p.name.clone(), val);
            }

            match session.eval_expr(&law.expr) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!("law `{}` evaluated to `false`", law.name),
                    });
                }
                Ok(other) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!(
                            "law `{}` returned non-boolean value `{}`",
                            law.name,
                            other.to_display_string()
                        ),
                    });
                }
                Err(err) => {
                    return Err(LawRejection {
                        candidate: cand.name.clone(),
                        law_name: law.name.clone(),
                        trial,
                        inputs: bound_inputs,
                        reason: format!("law `{}` raised runtime error: {err}", law.name),
                    });
                }
            }
        }
    }

    Ok(())
}
