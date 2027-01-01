mod dispatch_linalg;
mod dispatch_math;
mod dispatch_seq;
mod dispatch_types;
mod gf;
mod linalg;
mod number_theory;
mod poly;
mod seq_ops;

use crate::eval::EvalSession;
use crate::value::Value;

pub use gf::{
    coerce_into_field_desc, coerce_to_gf, coerce_to_mod_int, extract_gf_desc,
    extract_mod_ring_desc, gf_inv_poly, gf_mask, gf_mul_poly, gf_mul_u8, gf_poly_is_irreducible,
    gf_pow_poly, gf_rotl, gf_rotr, make_gf_field, make_mod_ring,
};
pub use linalg::transpose_value;
pub use number_theory::{
    crt_big, egcd_big, factor_distinct_primes_big, find_generator_big, is_prime_big,
    is_primitive_root_big, mod_inv_big, mod_norm, mod_pow_big, totient_big,
};
pub use poly::{lagrange_interp_at, lagrange_interp_coeffs, poly_eval_mod};
pub use seq_ops::value_len;

pub fn call(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    if let Some(res) = dispatch_math::call(name, pos_args, named_args, session) {
        return Some(res);
    }
    if let Some(res) = dispatch_linalg::call(name, pos_args, named_args, session) {
        return Some(res);
    }
    if let Some(res) = dispatch_seq::call(name, pos_args, named_args, session) {
        return Some(res);
    }
    dispatch_types::call(name, pos_args, named_args, session)
}
