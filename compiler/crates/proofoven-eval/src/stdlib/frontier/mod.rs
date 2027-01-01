#![forbid(unsafe_code)]

//! Phase 5 Frontier Cryptographic Standard Library (`std.adv.*`).
//!
//! Concrete, pure-Rust, `wasm32`-compatible implementations of advanced / frontier
//! cryptographic primitives:
//! 1. `TraitorTracing` — PLBE / Boneh–Sahai–Waters index-hiding traitor tracing over Ristretto255.
//! 2. `BroadcastEnc` — Public-key Complete Subtree (NNL01 / BGW05-style) Subset-Cover broadcast encryption.
//! 3. `IPFE` — Abdalla–Bourse–De Caro–Pointcheval (ABDP15) DDH Inner-Product Functional Encryption with BSGS.
//! 4. `ABE` — Bethencourt–Sahai–Waters (BSW07) Threshold CP-ABE over BLS12-381 Type-3 pairings (collusion-resistant).
//! 5. `PuncturedPRF` & `iO` — Goldreich–Goldwasser–Micali (GGM) binary-tree punctured PRF + Sahai–Waters iO/PKE model.
//! 6. `VDF` & `TLP` — Wesolowski (2019) Verifiable Delay Function + Rivest–Shamir–Wagner (1996) Time-Lock Puzzle.
//! 7. `FROST` & `AdaptorSig` — 2-Round Commitment-Binding Threshold Schnorr + Schnorr Adaptor Signatures over Ristretto255.
//! 8. `PathORAM` — Stefanov et al. (2013) binary-tree Path ORAM with stash & bottom-up eviction.


mod abe;
mod broadcast_enc;
mod dispatch;
mod frost_adaptor;
mod ipfe;
mod namespaces;
mod path_oram;
mod pprf_io;
mod traitor_tracing;
mod utils;
mod vdf_tlp;

#[cfg(test)]
mod tests;

pub use dispatch::call;
pub(crate) use ipfe::ipfe_bsgs_solve;
pub use namespaces::{
    abe_namespace, adaptor_sig_namespace, broadcast_enc_namespace, frost_namespace, io_namespace,
    ipfe_namespace, path_oram_namespace, punctured_prf_namespace, tlp_namespace,
    traitor_tracing_namespace, vdf_namespace,
};
pub(crate) use pprf_io::{
    sw_pke_eval_obf_program, sw_pke_has_obf_program, sw_pke_register_obf_program,
};
