#![forbid(unsafe_code)]

mod babai;
mod gso;
mod gso_exact;
mod reduce;
mod scalar;

pub use babai::{babai_cvp, babai_nearest_plane, babai_rounding};
pub use reduce::{
    lll_reduce, lll_reduce_with_transform, lll_reduce_with_transform_budget,
    lll_reduce_with_transform_budget_deadline, verify_lovasz,
};
pub use scalar::vec_norm_sq;

pub(crate) use gso::ScaledGso;
pub(crate) use scalar::{
    dot_bigint_unit_vec, frexp_pos, log2_bigint, round_scaled_f64_to_bigint, scale_f64_pow2,
};
