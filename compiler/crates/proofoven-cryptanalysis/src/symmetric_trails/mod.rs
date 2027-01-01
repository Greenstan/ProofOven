//! Parallel S-box security property analysis (DDT, LAT, BCT, ANF algebraic degree),
//! Wide Trail Strategy active S-box lower-bound certification with MILP + LRAT UNSAT proofs,
//! reduced-round differential trail analysis for AES, SPECK-32/64, DES, ChaCha, and Ascon,
//! and terminal heatmap rendering.

mod aes_milp;
mod ascon;
mod boomerang;
mod chacha;
mod ciphers;
mod des;
mod division;
mod impossible_diff;
mod impossible_diff_cnf;
mod rotational_xor;
mod sbox;
mod speck;

pub use aes_milp::{
    AesMilpTrailCert, build_aes_column_milp, build_aes_word_milp,
    certify_aes_rounds_milp_and_lrat,
};
pub use ascon::{
    AsconTrailAnalysis, analyze_ascon_trails, ascon_linear_layer, ascon_permute_rounds,
    ascon_sbox_layer, build_ascon_active_sbox_milp,
};
pub use boomerang::{BoomerangBctReport, BoomerangCipher, analyze_boomerang_bct};
pub use chacha::{
    ChaChaDifferentialReport, chacha_quarter_round, chacha_rounds,
    detect_chacha_differential_bias,
};
pub use ciphers::{
    aes_encrypt_reduced_rounds, present64_encrypt_rounds, present_p_layer, speck32_64_decrypt,
    speck32_inv_round, validate_bijective_sbox,
};
pub use des::{
    DES_E, DES_P, DES_SBOXES, DesDifferentialTrail, compute_des_sbox_ddts, des_encrypt_rounds,
    des_expand, des_f, des_p, des_sbox_lookup, find_des_differential_trail,
};
pub use division::{
    DivisionCipher, DivisionPropertyReport, compute_sbox_division_trails,
    search_division_property,
};
pub use impossible_diff::find_impossible_differential;
pub use impossible_diff_cnf::{
    ImpossibleDiffCipher, ImpossibleDifferentialReport, TruncState,
};
pub use rotational_xor::{
    RotationalXorReport, RxArxCipher, da_rot_prob, rx_add_prob, search_rotational_xor_arx,
};
pub use sbox::{
    AES_SBOX, ASCON_SBOX, ActiveSBoxBoundCert, PRESENT_SBOX, SBoxReport, SKINNY_SBOX,
    analyze_sbox, certify_aes_4round_active_sboxes, compute_bct, compute_ddt, compute_lat,
    render_active_sbox_heatmap,
};
pub use speck::{
    SpeckDifferentialTrail, find_speck32_differential_trail, speck32_64_encrypt,
    speck32_64_expand_key, speck32_round, xdp_add_weight_u16,
};
