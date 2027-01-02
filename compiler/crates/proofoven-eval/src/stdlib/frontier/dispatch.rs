use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_traits::ToPrimitive;

use super::abe::{abe_decrypt, abe_encrypt, abe_keygen, abe_setup};
use super::broadcast_enc::{bc_decrypt, bc_encrypt, bc_keygen, bc_setup};
use super::frost_adaptor::{
    adaptor_adapt, adaptor_extract, adaptor_keygen, adaptor_pre_sign, adaptor_pre_verify,
    adaptor_verify, frost_aggregate, frost_keygen, frost_nonce_commit, frost_sign_share,
    frost_verify,
};
use super::ipfe::{ipfe_decrypt, ipfe_encrypt, ipfe_keygen, ipfe_setup};
use super::path_oram::{oram_access, oram_init};
use super::pprf_io::{
    io_check_equiv, io_eval_any, io_obfuscate, io_sw_pke_decrypt, io_sw_pke_encrypt,
    io_sw_pke_keygen, pprf_eval, pprf_eval_punctured, pprf_keygen, pprf_puncture,
};
use super::traitor_tracing::{
    tt_decrypt_inner, tt_encrypt_index_inner, tt_keygen, tt_setup, tt_trace_keys,
};
use super::vdf_tlp::{
    tlp_lock, tlp_setup, tlp_trapdoor_unlock, tlp_unlock, vdf_challenge_prime, vdf_eval,
    vdf_verify,
};

// ===========================================================================
// Builtin Dispatch Entry Point
// ===========================================================================

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        // --- TraitorTracing ---
        "TraitorTracing.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("TraitorTracing.setup(n) expects 1 argument".to_string());
            }
            let n = usize::try_from(pos_args[0].as_i128()?)
                .map_err(|_| "TraitorTracing.setup(n) requires 1 <= n <= 64".to_string())?;
            if n == 0 || n > 64 {
                return Err("TraitorTracing.setup(n) requires 1 <= n <= 64".to_string());
            }
            tt_setup(n, &mut session.rng)
        })(),
        "TraitorTracing.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.keygen(msk, idx) expects 2 arguments".to_string());
            }
            let idx = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "TraitorTracing.keygen idx must be >= 1".to_string())?;
            if idx == 0 {
                return Err("TraitorTracing.keygen idx must be >= 1".to_string());
            }
            tt_keygen(&pos_args[0], idx)
        })(),
        "TraitorTracing.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.encrypt(pk, msg) expects 2 arguments".to_string());
            }
            tt_encrypt_index_inner(&pos_args[0], &pos_args[1], 1, &mut session.rng)
        })(),
        "TraitorTracing.encrypt_index" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "TraitorTracing.encrypt_index(pk, msg, cutoff_i) expects 3 arguments".to_string(),
                );
            }
            let cutoff = usize::try_from(pos_args[2].as_i128()?)
                .map_err(|_| "TraitorTracing.encrypt_index cutoff_i must be >= 1".to_string())?;
            if cutoff == 0 {
                return Err("TraitorTracing.encrypt_index cutoff_i must be >= 1".to_string());
            }
            tt_encrypt_index_inner(&pos_args[0], &pos_args[1], cutoff, &mut session.rng)
        })(),
        "TraitorTracing.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            tt_decrypt_inner(&pos_args[0], &pos_args[1])
        })(),
        "TraitorTracing.trace_keys" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "TraitorTracing.trace_keys(pk, msk, traitor_sks) expects 3 arguments".to_string(),
                );
            }
            tt_trace_keys(&pos_args[0], &pos_args[1], &pos_args[2], &mut session.rng)
        })(),

        // --- BroadcastEnc ---
        "BroadcastEnc.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("BroadcastEnc.setup(n) expects 1 argument".to_string());
            }
            let n = usize::try_from(pos_args[0].as_i128()?)
                .map_err(|_| "BroadcastEnc.setup(n) requires 1 <= n <= 256".to_string())?;
            if n == 0 || n > 256 {
                return Err("BroadcastEnc.setup(n) requires 1 <= n <= 256".to_string());
            }
            bc_setup(n, &mut session.rng)
        })(),
        "BroadcastEnc.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("BroadcastEnc.keygen(msk, user_id) expects 2 arguments".to_string());
            }
            let uid = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "BroadcastEnc.keygen user_id must be >= 1".to_string())?;
            if uid == 0 {
                return Err("BroadcastEnc.keygen user_id must be >= 1".to_string());
            }
            bc_keygen(&pos_args[0], uid)
        })(),
        "BroadcastEnc.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "BroadcastEnc.encrypt(pk, recipient_set, msg) expects 3 arguments".to_string(),
                );
            }
            bc_encrypt(&pos_args[0], &pos_args[1], &pos_args[2], &mut session.rng)
        })(),
        "BroadcastEnc.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "BroadcastEnc.decrypt(sk_i, recipient_set, ct) expects 3 arguments".to_string(),
                );
            }
            bc_decrypt(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),

        // --- IPFE ---
        "IPFE.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("IPFE.setup(dim) expects 1 argument".to_string());
            }
            let dim = pos_args[0].as_i128()?;
            if dim <= 0 {
                return Err("IPFE.setup(dim) requires dim >= 1".to_string());
            }
            ipfe_setup(dim as usize, &mut session.rng)
        })(),
        "IPFE.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.keygen(msk, y_vec) expects 2 arguments".to_string());
            }
            ipfe_keygen(&pos_args[0], &pos_args[1])
        })(),
        "IPFE.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.encrypt(pk, x_vec) expects 2 arguments".to_string());
            }
            ipfe_encrypt(&pos_args[0], &pos_args[1], &mut session.rng)
        })(),
        "IPFE.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.decrypt(sk_y, ct) expects 2 arguments".to_string());
            }
            ipfe_decrypt(&pos_args[0], &pos_args[1])
        })(),

        // --- ABE ---
        "ABE.setup" => (|| {
            if !pos_args.is_empty() {
                return Err("ABE.setup() expects 0 arguments".to_string());
            }
            abe_setup(&mut session.rng)
        })(),
        "ABE.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("ABE.keygen(msk, attrs) expects 2 arguments".to_string());
            }
            abe_keygen(&pos_args[0], &pos_args[1], &mut session.rng)
        })(),
        "ABE.encrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "ABE.encrypt(pk, required_attrs, threshold, msg) expects 4 arguments"
                        .to_string(),
                );
            }
            let thr = usize::try_from(pos_args[2].as_i128()?)
                .map_err(|_| "ABE.encrypt threshold out of range".to_string())?;
            if thr == 0 {
                return Err("ABE.encrypt threshold must be >= 1".to_string());
            }
            abe_encrypt(&pos_args[0], &pos_args[1], thr, &pos_args[3], &mut session.rng)
        })(),
        "ABE.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("ABE.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            abe_decrypt(&pos_args[0], &pos_args[1])
        })(),

        // --- PuncturedPRF ---
        "PuncturedPRF.keygen" => (|| {
            if !pos_args.is_empty() {
                return Err("PuncturedPRF.keygen() expects 0 arguments".to_string());
            }
            Ok(pprf_keygen(&mut session.rng))
        })(),
        "PuncturedPRF.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("PuncturedPRF.eval(k, x) expects 2 arguments".to_string());
            }
            pprf_eval(&pos_args[0], &pos_args[1])
        })(),
        "PuncturedPRF.puncture" => (|| {
            if pos_args.len() != 2 {
                return Err("PuncturedPRF.puncture(k, x_star) expects 2 arguments".to_string());
            }
            pprf_puncture(&pos_args[0], &pos_args[1])
        })(),
        "PuncturedPRF.eval_punctured" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "PuncturedPRF.eval_punctured(k_punct, x) expects 2 arguments".to_string(),
                );
            }
            pprf_eval_punctured(&pos_args[0], &pos_args[1])
        })(),

        // --- iO ---
        "iO.obfuscate" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.obfuscate(tag, table_or_spec) expects 2 arguments".to_string());
            }
            io_obfuscate(&pos_args[0], &pos_args[1], &mut session.rng)
        })(),
        "iO.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.eval(obf, x) expects 2 arguments".to_string());
            }
            io_eval_any(&pos_args[0], &pos_args[1])
        })(),
        "iO.check_equiv" => (|| {
            if pos_args.len() != 3 {
                return Err("iO.check_equiv(c0, c1, domain) expects 3 arguments".to_string());
            }
            io_check_equiv(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),
        "iO.sw_pke_keygen" => (|| {
            if !pos_args.is_empty() {
                return Err("iO.sw_pke_keygen() expects 0 arguments".to_string());
            }
            Ok(io_sw_pke_keygen(&mut session.rng))
        })(),
        "iO.sw_pke_encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.sw_pke_encrypt(pk, msg) expects 2 arguments".to_string());
            }
            io_sw_pke_encrypt(&pos_args[0], &pos_args[1], &mut session.rng)
        })(),
        "iO.sw_pke_decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.sw_pke_decrypt(sk, ct) expects 2 arguments".to_string());
            }
            io_sw_pke_decrypt(&pos_args[0], &pos_args[1])
        })(),

        // --- VDF ---
        "VDF.eval" => (|| {
            if pos_args.len() != 3 {
                return Err("VDF.eval(g, T, N) expects 3 arguments".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("VDF.eval T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[2])?;
            vdf_eval(&g, t, &n)
        })(),
        "VDF.verify" => (|| {
            if pos_args.len() != 5 {
                return Err("VDF.verify(g, y, pi, T, N) expects 5 arguments".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let y = value_to_bigint(&pos_args[1])?;
            let pi = value_to_bigint(&pos_args[2])?;
            let t = value_to_bigint(&pos_args[3])?
                .to_u64()
                .ok_or("VDF.verify T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[4])?;
            vdf_verify(&g, &y, &pi, t, &n)
        })(),
        "VDF.challenge_prime" => (|| {
            if pos_args.len() != 3 {
                return Err("VDF.challenge_prime(g, y, T) expects 3 arguments".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let y = value_to_bigint(&pos_args[1])?;
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("VDF.challenge_prime T must be a non-negative u64")?;
            Ok(bigint_to_value(vdf_challenge_prime(&g, &y, t)))
        })(),

        // --- TLP ---
        "TLP.setup" => (|| {
            if pos_args.len() != 2 {
                return Err("TLP.setup(p, q) expects 2 arguments".to_string());
            }
            let p = value_to_bigint(&pos_args[0])?;
            let q = value_to_bigint(&pos_args[1])?;
            tlp_setup(&p, &q)
        })(),
        "TLP.lock" => (|| {
            if pos_args.len() != 3 && pos_args.len() != 4 {
                return Err("TLP.lock(msg, T, N, phi_N?) expects 3 or 4 arguments".to_string());
            }
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("TLP.lock T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[2])?;
            let phi_opt = pos_args.get(3).map(value_to_bigint).transpose()?;
            tlp_lock(&pos_args[0], t, &n, phi_opt.as_ref(), &mut session.rng)
        })(),
        "TLP.unlock" => (|| {
            if pos_args.len() != 4 {
                return Err("TLP.unlock(a, c_enc, T, N) expects 4 arguments".to_string());
            }
            let a = value_to_bigint(&pos_args[0])?;
            let c_enc = pos_args[1].as_bytes()?;
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.unlock T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[3])?;
            tlp_unlock(&a, &c_enc, t, &n)
        })(),
        "TLP.trapdoor_unlock" => (|| {
            if pos_args.len() != 5 {
                return Err(
                    "TLP.trapdoor_unlock(a, c_enc, T, N, phi_N) expects 5 arguments".to_string(),
                );
            }
            let a = value_to_bigint(&pos_args[0])?;
            let c_enc = pos_args[1].as_bytes()?;
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.trapdoor_unlock T must be a non-negative u64")?;
            let n = value_to_bigint(&pos_args[3])?;
            let phi_n = value_to_bigint(&pos_args[4])?;
            tlp_trapdoor_unlock(&a, &c_enc, t, &n, &phi_n)
        })(),

        // --- FROST ---
        "FROST.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("FROST.keygen(t, n) expects 2 arguments".to_string());
            }
            let t = pos_args[0].as_i128()?;
            let n = pos_args[1].as_i128()?;
            if t <= 0 || n <= 0 {
                return Err("FROST.keygen requires positive t and n".to_string());
            }
            frost_keygen(t as usize, n as usize, &mut session.rng)
        })(),
        "FROST.nonce_commit" => (|| {
            if pos_args.len() != 1 {
                return Err("FROST.nonce_commit(share) expects 1 argument".to_string());
            }
            frost_nonce_commit(&pos_args[0], &mut session.rng)
        })(),
        "FROST.sign_share" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "FROST.sign_share(share, nonces, all_comms, msg) expects 4 arguments"
                        .to_string(),
                );
            }
            frost_sign_share(&pos_args[0], &pos_args[1], &pos_args[2], &pos_args[3])
        })(),
        "FROST.aggregate" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "FROST.aggregate(all_comms, shares_z, msg) expects 3 arguments".to_string(),
                );
            }
            frost_aggregate(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),
        "FROST.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("FROST.verify(group_pk, msg, sig) expects 3 arguments".to_string());
            }
            frost_verify(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),

        // --- AdaptorSig ---
        "AdaptorSig.keygen" | "AdaptorSig.gen_statement" => (|| {
            if !pos_args.is_empty() {
                return Err(format!("{name}() expects 0 arguments"));
            }
            adaptor_keygen(&mut session.rng)
        })(),
        "AdaptorSig.pre_sign" => (|| {
            if pos_args.len() != 3 {
                return Err("AdaptorSig.pre_sign(sk, stmt_T, msg) expects 3 arguments".to_string());
            }
            adaptor_pre_sign(&pos_args[0], &pos_args[1], &pos_args[2], &mut session.rng)
        })(),
        "AdaptorSig.pre_verify" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "AdaptorSig.pre_verify(pk, stmt_T, msg, pre_sig) expects 4 arguments"
                        .to_string(),
                );
            }
            adaptor_pre_verify(&pos_args[0], &pos_args[1], &pos_args[2], &pos_args[3])
        })(),
        "AdaptorSig.adapt" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.adapt(pre_sig, witness_t) expects 2 arguments".to_string());
            }
            adaptor_adapt(&pos_args[0], &pos_args[1])
        })(),
        "AdaptorSig.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("AdaptorSig.verify(pk, msg, sig) expects 3 arguments".to_string());
            }
            adaptor_verify(&pos_args[0], &pos_args[1], &pos_args[2])
        })(),
        "AdaptorSig.extract" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.extract(pre_sig, sig) expects 2 arguments".to_string());
            }
            adaptor_extract(&pos_args[0], &pos_args[1])
        })(),

        // --- PathORAM ---
        "PathORAM.init" => (|| {
            if pos_args.len() != 2 {
                return Err("PathORAM.init(num_blocks, bucket_size) expects 2 arguments".to_string());
            }
            let nb = pos_args[0].as_i128()?;
            let bz = pos_args[1].as_i128()?;
            if nb <= 0 || bz <= 0 {
                return Err("PathORAM.init requires positive num_blocks and bucket_size".to_string());
            }
            oram_init(nb as usize, bz as usize, &mut session.rng)
        })(),
        "PathORAM.access" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err(
                    "PathORAM.access(state, op, addr, data?) expects 3 or 4 arguments".to_string(),
                );
            }
            let addr = pos_args[2].as_i128()?;
            let data = pos_args.get(3).cloned().unwrap_or(Value::Unit);
            oram_access(&pos_args[0], &pos_args[1], addr, &data, &mut session.rng)
        })(),

        _ => return None,
    };
    Some(res)
}
