mod bls12_381;
mod ct_limbs;
mod curve_params;
mod dispatch_ec;
mod dispatch_pk;
mod dispatch_sym;
mod ec_ops;
mod ec_point;
mod ed25519;
mod fp25519;
mod hashes;
mod mlkem;
mod mlkem_ntt;
mod namespaces;
mod p256_curve;
mod p256_field;
mod p384;
mod poseidon2;
mod ristretto255;
mod sigma_ipa;
mod sigma_ristretto;
mod symmetric;
mod threshold_exp;
mod threshold_exp_ops;
mod zkp;
mod zkp_sim;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_curves;

pub use bls12_381::{
    bls_gt_generator, bls_hash_to_g1, bls_hash_to_g1_affine_with_dst, make_bls_g1_point,
    make_bls_g2_point, make_bls_gt_point, BLS_SIG_G1_RFC9380_DST,
};
pub(crate) use bls12_381::{
    serialize_bls_gt_bytes, value_to_bls_g1_affine, value_to_bls_g2_affine,
    value_to_bls_gt,
};
pub use curve_params::{bls_order, p256_order, p384_order, p384_prime, ristretto_order};
pub(crate) use dispatch_pk::sample_uniform_below;
pub use ec_ops::{
    curve_generator, curve_identity, ec_add, ec_curve_name, ec_is_identity, ec_is_on_curve, ec_neg,
    ec_order_for_curve, ec_point_to_bytes, ec_point_to_hex, ec_points_equal, ec_scalar_mul,
    is_curve_namespace,
};
pub use ristretto255::{ristretto_decode, ristretto_encode};
pub(crate) use ec_point::EdPoint;
pub use ec_point::{
    is_ec_point, make_p256_point, make_p384_point, make_ristretto_point, p384_from_bytes,
};
pub use hashes::{
    chacha20_xor, hmac_sha256_bytes, query_random_oracle, sha3_256_bytes, sha3_512_bytes,
    shake128_xof, shake256_xof,
};
pub use mlkem::{
    mlkem_decaps, mlkem_encaps, mlkem_encaps_deterministic, mlkem_keygen,
    mlkem_keygen_deterministic,
};
pub use mlkem_ntt::{mlkem_intt, mlkem_ntt, mlkem_ntt_mul};
pub use namespaces::{
    aes128_namespace, aes256_namespace, aes_cfb_namespace, aes_cmac_namespace, aes_ctr_namespace,
    aes_gcm_namespace, aes_ofb_namespace, bls12_381_namespace, chacha20_namespace,
    chacha20_poly1305_namespace, goldwasser_micali_namespace, mlkem_namespace, p256_namespace,
    p384_namespace, paillier_namespace, poseidon2_namespace, rabin_namespace,
    ristretto255_namespace, shamir_namespace, sigma_bullets_namespace, zkp_namespace,
};
pub use poseidon2::{poseidon2_permute, poseidon2_permute_inv};
pub use sigma_ipa::{sigma_prove_ipa, sigma_verify_ipa};
pub(crate) use sigma_ristretto::{
    ed_decode_subgroup_to_value, ed_encode_value_point, hash_to_ristretto_value,
};
pub use sigma_ristretto::sigma_pedersen_commit;
pub use zkp::{check_false_string_stmt, ristretto_point_to_zkp_bytes};
pub use zkp_sim::sim_prove_zkp_call;

use crate::eval::EvalSession;
use crate::stdlib::text_bytes::hex_encode;
use crate::value::Value;
use hashes::encode_hash_inputs;
use threshold_exp_ops::call_threshold_exp;

pub fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    // Handle dynamic RandomOracle callable names: `RO:<name>`
    if let Some(oracle_name) = name.strip_prefix("RO:") {
        return Some((|| {
            let data = encode_hash_inputs(pos_args)?;
            let mut out = query_random_oracle(oracle_name, &data, session);
            if let Some(&nbytes) = session.stub_output_bytes.get(oracle_name) {
                if nbytes < out.len() {
                    out.truncate(nbytes);
                }
            }
            if !session.suppress_logs {
                session.record_ro_query(oracle_name, &hex_encode(&data), &hex_encode(&out));
            }
            Ok(Value::Bytes(out))
        })());
    }

    if let Some(res) = dispatch_sym::call_sym(name, pos_args, session) {
        return Some(res);
    }
    if let Some(res) = dispatch_ec::call_ec(name, pos_args, session) {
        return Some(res);
    }
    if let Some(res) = dispatch_pk::call_pk(name, pos_args, session) {
        return Some(res);
    }
    if name.starts_with("ThresholdExp.") || name.starts_with("ThresholdExp::") {
        return Some(call_threshold_exp(name, pos_args, session));
    }
    None
}
