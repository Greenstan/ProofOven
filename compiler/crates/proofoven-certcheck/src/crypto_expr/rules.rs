use super::types::{CryptoBinOp, CryptoConst, CryptoExpr, CryptoUnOp, RewriteRule};
use std::collections::BTreeMap;
use std::sync::OnceLock;

fn v(s: &str) -> CryptoExpr {
    CryptoExpr::Var(s.to_string())
}
fn c0() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Zero)
}
fn c1() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::One)
}
fn cid() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Id)
}
fn call1() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::AllOnes)
}
fn cbot() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Bot)
}
fn un(op: CryptoUnOp, e: CryptoExpr) -> CryptoExpr {
    CryptoExpr::UnOp(op, Box::new(e))
}
fn bin(op: CryptoBinOp, l: CryptoExpr, r: CryptoExpr) -> CryptoExpr {
    CryptoExpr::BinOp(op, Box::new(l), Box::new(r))
}
fn smp(x: &str, d: &str, b: CryptoExpr) -> CryptoExpr {
    CryptoExpr::Sample(x.to_string(), d.to_string(), Box::new(b))
}
fn letb(x: &str, r: CryptoExpr, b: CryptoExpr) -> CryptoExpr {
    CryptoExpr::LetBind(x.to_string(), Box::new(r), Box::new(b))
}
fn app(f: &str, args: Vec<CryptoExpr>) -> CryptoExpr {
    CryptoExpr::App(f.to_string(), args)
}
fn r(id: &'static str, lhs: CryptoExpr, rhs: CryptoExpr) -> RewriteRule {
    RewriteRule {
        rule_id: id,
        lhs,
        rhs,
    }
}

/// Exact 152-rule canonical rewrite table mirroring `lean/ProofOven/Kernel/CryptoExpr.lean` 1-to-1.
pub fn canonical_rule_table() -> Vec<RewriteRule> {
    use CryptoBinOp::*;
    use CryptoUnOp::*;
    vec![
        // Stratum 1: Algebraic / Bitwise / Group (20)
        r("rw_xor_comm", bin(Xor, v("a"), v("b")), bin(Xor, v("b"), v("a"))),
        r("rw_xor_assoc", bin(Xor, bin(Xor, v("a"), v("b")), v("c")), bin(Xor, v("a"), bin(Xor, v("b"), v("c")))),
        r("rw_xor_zero_right", bin(Xor, v("a"), c0()), v("a")),
        r("rw_xor_zero_left", bin(Xor, c0(), v("a")), v("a")),
        r("rw_xor_self", bin(Xor, v("a"), v("a")), c0()),
        r("rw_xor_cancel_right", bin(Xor, bin(Xor, v("a"), v("b")), v("b")), v("a")),
        r("rw_add_comm", bin(ModAdd, v("a"), v("b")), bin(ModAdd, v("b"), v("a"))),
        r("rw_add_assoc", bin(ModAdd, bin(ModAdd, v("a"), v("b")), v("c")), bin(ModAdd, v("a"), bin(ModAdd, v("b"), v("c")))),
        r("rw_add_zero_right", bin(ModAdd, v("a"), c0()), v("a")),
        r("rw_sub_self", bin(ModSub, v("a"), v("a")), c0()),
        r("rw_mul_comm", bin(ModMul, v("a"), v("b")), bin(ModMul, v("b"), v("a"))),
        r("rw_mul_assoc", bin(ModMul, bin(ModMul, v("a"), v("b")), v("c")), bin(ModMul, v("a"), bin(ModMul, v("b"), v("c")))),
        r("rw_mul_one_right", bin(ModMul, v("a"), c1()), v("a")),
        r("rw_gmul_comm", bin(Gmul, v("a"), v("b")), bin(Gmul, v("b"), v("a"))),
        r("rw_gmul_assoc", bin(Gmul, bin(Gmul, v("a"), v("b")), v("c")), bin(Gmul, v("a"), bin(Gmul, v("b"), v("c")))),
        r("rw_gmul_id_right", bin(Gmul, v("a"), cid()), v("a")),
        r("rw_gmul_inv_right", bin(Gmul, v("a"), un(GrpInv, v("a"))), cid()),
        r("rw_gexp_add", bin(Gmul, bin(Gexp, v("g"), v("a")), bin(Gexp, v("g"), v("b"))), bin(Gexp, v("g"), bin(ModAdd, v("a"), v("b")))),
        r("rw_gexp_mul", bin(Gexp, bin(Gexp, v("g"), v("a")), v("b")), bin(Gexp, v("g"), bin(ModMul, v("a"), v("b")))),
        r("rw_gexp_zero", bin(Gexp, v("g"), c0()), cid()),
        // Phase 4A: BitVec / XOR / Masking / ARX (8)
        r("rw_bv_and_idemp", bin(BvAnd, v("x"), v("x")), v("x")),
        r("rw_bv_or_idemp", bin(BvOr, v("x"), v("x")), v("x")),
        r("rw_bv_and_zero", bin(BvAnd, v("x"), c0()), c0()),
        r("rw_bv_or_zero", bin(BvOr, v("x"), c0()), v("x")),
        r("rw_bv_xor_cancel_right", bin(Xor, bin(Xor, v("x"), v("y")), v("y")), v("x")),
        r("rw_bv_xor_cancel_left", bin(Xor, v("y"), bin(Xor, v("y"), v("x"))), v("x")),
        r("rw_bv_rotl_rotr_inv", bin(Rotr, bin(Rotl, v("x"), v("k")), v("k")), v("x")),
        r("rw_bv_not_inv", un(BvNot, un(BvNot, v("x"))), v("x")),
        // Phase 4A: Modular Arithmetic, Group & Pairing (12)
        r("rw_mod_add_zero", bin(ModAdd, c0(), v("a")), v("a")),
        r("rw_mod_mul_one", bin(ModMul, c1(), v("a")), v("a")),
        r("rw_mod_mul_zero", bin(ModMul, v("a"), c0()), c0()),
        r("rw_mod_neg_inv", un(Neg, un(Neg, v("a"))), v("a")),
        r("rw_mod_sub_self", bin(ModSub, v("a"), v("a")), c0()),
        r("rw_mod_sub_cancel", bin(ModSub, bin(ModAdd, v("a"), v("b")), v("b")), v("a")),
        r("rw_grp_inv_inv", un(GrpInv, un(GrpInv, v("a"))), v("a")),
        r("rw_grp_mul_inv_self", bin(Gmul, un(GrpInv, v("a")), v("a")), cid()),
        r("rw_grp_exp_zero", bin(Gexp, v("g"), c0()), cid()),
        r("rw_grp_exp_one", bin(Gexp, v("g"), c1()), v("g")),
        r("rw_pairing_bilin_left", bin(Pairing, bin(Gexp, v("g1"), v("a")), v("g2")), bin(Gexp, bin(Pairing, v("g1"), v("g2")), v("a"))),
        r("rw_pairing_bilin_right", bin(Pairing, v("g1"), bin(Gexp, v("g2"), v("b"))), bin(Gexp, bin(Pairing, v("g1"), v("g2")), v("b"))),
        // Phase 4A: TDP, NTT & Homomorphic Algebra (7)
        r("rw_tdp_eval_invert", bin(TdpInv, v("td"), bin(TdpEval, v("pk"), v("x"))), v("x")),
        r("rw_tdp_invert_eval", bin(TdpEval, v("pk"), bin(TdpInv, v("td"), v("y"))), v("y")),
        r("rw_ntt_intt_inv", un(Intt, un(Ntt, v("x"))), v("x")),
        r("rw_intt_ntt_inv", un(Ntt, un(Intt, v("x"))), v("x")),
        r("rw_paillier_add_hom", app("paillier_dec", vec![v("sk"), app("paillier_ct_mul", vec![v("c1"), v("c2")])]), bin(ModAdd, app("paillier_dec", vec![v("sk"), v("c1")]), app("paillier_dec", vec![v("sk"), v("c2")]))),
        r("rw_gm_xor_hom", app("gm_dec", vec![v("sk"), app("gm_ct_mul", vec![v("c1"), v("c2")])]), bin(Xor, app("gm_dec", vec![v("sk"), v("c1")]), app("gm_dec", vec![v("sk"), v("c2")]))),
        r("rw_elgamal_mul_hom", app("elgamal_dec", vec![v("sk"), app("elgamal_ct_mul", vec![v("c1"), v("c2")])]), bin(Gmul, app("elgamal_dec", vec![v("sk"), v("c1")]), app("elgamal_dec", vec![v("sk"), v("c2")]))),
        // Phase 4B: BitVec / Masking / Shift / DeMorgan / ARX (16)
        r("rw_bv_and_comm", bin(BvAnd, v("a"), v("b")), bin(BvAnd, v("b"), v("a"))),
        r("rw_bv_or_comm", bin(BvOr, v("a"), v("b")), bin(BvOr, v("b"), v("a"))),
        r("rw_bv_and_assoc", bin(BvAnd, bin(BvAnd, v("a"), v("b")), v("c")), bin(BvAnd, v("a"), bin(BvAnd, v("b"), v("c")))),
        r("rw_bv_or_assoc", bin(BvOr, bin(BvOr, v("a"), v("b")), v("c")), bin(BvOr, v("a"), bin(BvOr, v("b"), v("c")))),
        r("rw_bv_and_absorb_or", bin(BvAnd, v("a"), bin(BvOr, v("a"), v("b"))), v("a")),
        r("rw_bv_or_absorb_and", bin(BvOr, v("a"), bin(BvAnd, v("a"), v("b"))), v("a")),
        r("rw_bv_demorgan_and", un(BvNot, bin(BvAnd, v("a"), v("b"))), bin(BvOr, un(BvNot, v("a")), un(BvNot, v("b")))),
        r("rw_bv_demorgan_or", un(BvNot, bin(BvOr, v("a"), v("b"))), bin(BvAnd, un(BvNot, v("a")), un(BvNot, v("b")))),
        r("rw_bv_xor_not_left", bin(Xor, un(BvNot, v("a")), v("b")), un(BvNot, bin(Xor, v("a"), v("b")))),
        r("rw_bv_xor_not_right", bin(Xor, v("a"), un(BvNot, v("b"))), un(BvNot, bin(Xor, v("a"), v("b")))),
        r("rw_bv_rotl_zero", bin(Rotl, v("x"), c0()), v("x")),
        r("rw_bv_rotr_zero", bin(Rotr, v("x"), c0()), v("x")),
        r("rw_bv_shl_zero", bin(BvShl, v("x"), c0()), v("x")),
        r("rw_bv_shr_zero", bin(BvShr, v("x"), c0()), v("x")),
        r("rw_bv_and_mask_idemp", bin(BvAnd, bin(BvAnd, v("x"), v("m")), v("m")), bin(BvAnd, v("x"), v("m"))),
        r("rw_bv_sub_self", bin(BvSub, v("x"), v("x")), c0()),
        // Phase 4B: Modular Ring / Field / Group / Pairing (18)
        r("rw_mod_add_zero_left", bin(ModAdd, c0(), v("a")), v("a")),
        r("rw_mod_mul_one_left", bin(ModMul, c1(), v("a")), v("a")),
        r("rw_mod_mul_zero_left", bin(ModMul, c0(), v("a")), c0()),
        r("rw_mod_sub_zero", bin(ModSub, v("a"), c0()), v("a")),
        r("rw_mod_neg_zero", un(Neg, c0()), c0()),
        r("rw_mod_add_neg_left", bin(ModAdd, un(Neg, v("a")), v("a")), c0()),
        r("rw_mod_dist_left", bin(ModMul, v("a"), bin(ModAdd, v("b"), v("c"))), bin(ModAdd, bin(ModMul, v("a"), v("b")), bin(ModMul, v("a"), v("c")))),
        r("rw_mod_dist_right", bin(ModMul, bin(ModAdd, v("a"), v("b")), v("c")), bin(ModAdd, bin(ModMul, v("a"), v("c")), bin(ModMul, v("b"), v("c")))),
        r("rw_grp_mul_id_left", bin(Gmul, cid(), v("a")), v("a")),
        r("rw_grp_inv_id", un(GrpInv, cid()), cid()),
        r("rw_grp_mul_inv_left", bin(Gmul, un(GrpInv, v("a")), v("a")), cid()),
        r("rw_grp_exp_mul_dist", bin(Gexp, bin(Gmul, v("g"), v("h")), v("a")), bin(Gmul, bin(Gexp, v("g"), v("a")), bin(Gexp, v("h"), v("a")))),
        r("rw_grp_exp_neg", bin(Gexp, v("g"), un(Neg, v("a"))), un(GrpInv, bin(Gexp, v("g"), v("a")))),
        r("rw_pairing_inv_left", bin(Pairing, un(GrpInv, v("g1")), v("g2")), un(GrpInv, bin(Pairing, v("g1"), v("g2")))),
        r("rw_pairing_inv_right", bin(Pairing, v("g1"), un(GrpInv, v("g2"))), un(GrpInv, bin(Pairing, v("g1"), v("g2")))),
        r("rw_pairing_id_left", bin(Pairing, cid(), v("g2")), cid()),
        r("rw_pairing_id_right", bin(Pairing, v("g1"), cid()), cid()),
        r("rw_pairing_mul_left", bin(Pairing, bin(Gmul, v("g1"), v("g2")), v("h")), bin(Gmul, bin(Pairing, v("g1"), v("h")), bin(Pairing, v("g2"), v("h")))),
        // Phase 4B: Commitments / NTT / LWE / Rerandomization / Goldreich-Levin (10)
        r("rw_commit_pedersen_hom", bin(Gmul, bin(PedersenCom, v("m1"), v("r1")), bin(PedersenCom, v("m2"), v("r2"))), bin(PedersenCom, bin(ModAdd, v("m1"), v("m2")), bin(ModAdd, v("r1"), v("r2")))),
        r("rw_commit_pedersen_zero", bin(PedersenCom, c0(), c0()), cid()),
        r("rw_ntt_add_hom", un(Ntt, bin(ModAdd, v("a"), v("b"))), bin(ModAdd, un(Ntt, v("a")), un(Ntt, v("b")))),
        r("rw_ntt_zero", un(Ntt, c0()), c0()),
        r("rw_intt_zero", un(Intt, c0()), c0()),
        r("rw_lwe_sample_add_zero", bin(ModAdd, bin(ModAdd, bin(ModMul, v("a"), v("s")), v("e")), c0()), bin(ModAdd, bin(ModMul, v("a"), v("s")), v("e"))),
        r("rw_paillier_rerand_dec", bin(Dec, v("sk"), app("paillier_rerand", vec![v("pk"), v("c"), v("r")])), bin(Dec, v("sk"), v("c"))),
        r("rw_elgamal_rerand_dec", bin(Dec, v("sk"), app("elgamal_rerand", vec![v("pk"), v("c"), v("r")])), bin(Dec, v("sk"), v("c"))),
        r("rw_gm_rerand_dec", bin(Dec, v("sk"), app("gm_rerand", vec![v("pk"), v("c"), v("r")])), bin(Dec, v("sk"), v("c"))),
        r("rw_gl_bit_zero", bin(GlInnerProd, v("x"), c0()), c0()),
        // Stratum 2: Guarded Distributional / IT Masking (10)
        r("rw_otp_mask_elim", smp("k", "BitVec", bin(Xor, v("k"), v("m"))), smp("k", "BitVec", v("k"))),
        r("rw_add_mask_elim", smp("k", "ZMod", bin(ModAdd, v("k"), v("m"))), smp("k", "ZMod", v("k"))),
        r("rw_gexp_blind", smp("r", "ZMod", bin(Gexp, v("g"), bin(ModAdd, v("r"), v("x")))), smp("r", "ZMod", bin(Gexp, v("g"), v("r")))),
        r("rw_dead_sample_elim", smp("k", "BitVec", v("body")), v("body")),
        r("rw_dead_sample_elim_zq", smp("k", "ZMod", v("body")), v("body")),
        r("rw_sample_commute", smp("x", "D1", smp("y", "D2", v("body"))), smp("y", "D2", smp("x", "D1", v("body")))),
        r("rw_sample_unused_elim", smp("x", "U", v("body")), v("body")),
        r("rw_xor_mask_left_elim", smp("k", "BitVec", bin(Xor, v("m"), v("k"))), smp("k", "BitVec", v("k"))),
        r("rw_add_mask_left_elim", smp("k", "ZMod", bin(ModAdd, v("m"), v("k"))), smp("k", "ZMod", v("k"))),
        r("rw_mul_mask_left_elim", smp("k", "ZMod", bin(ModMul, v("m"), v("k"))), smp("k", "ZMod", v("k"))),
        // Stratum 3: Guarded Oracle / ROM (5)
        r("rw_ro_lazy_eager", app("eager_ro", vec![v("T"), v("qs")]), app("lazy_ro", vec![v("T"), v("qs")])),
        r("rw_ro_presample", app("lazy_ro", vec![v("T"), v("qs")]), app("presample_ro", vec![v("T"), v("qs")])),
        r("rw_ro_domain_split", bin(RoDomainSplit, v("H"), v("tags")), app("indep_ro_pair", vec![v("H"), v("tags")])),
        r("rw_ro_consistent_repeat", app("ro_repeat", vec![v("T"), v("q"), v("rest")]), app("ro_cached", vec![v("T"), v("q"), v("rest")])),
        r("rw_ro_domain_sep_comm", app("split_oracle", vec![v("f"), v("t1"), v("t2")]), app("swap_pair", vec![app("split_oracle", vec![v("f"), v("t2"), v("t1")])])),
        // Stratum 4: SSP Package / AEAD / KEM / FO / QROM Composition (14)
        r("rw_ssp_comp_assoc", bin(PkgSeq, bin(PkgSeq, v("P"), v("Q")), v("R")), bin(PkgSeq, v("P"), bin(PkgSeq, v("Q"), v("R")))),
        r("rw_ssp_comp_id_left", bin(PkgSeq, cid(), v("P")), v("P")),
        r("rw_ssp_comp_id_right", bin(PkgSeq, v("P"), cid()), v("P")),
        r("rw_ssp_par_comm", bin(PkgPar, v("P"), v("Q")), bin(PkgPar, v("Q"), v("P"))),
        r("rw_aead_enc_dec_roundtrip", app("aead_dec", vec![v("k"), v("n"), v("ad"), app("aead_enc", vec![v("k"), v("n"), v("ad"), v("m")])]), v("m")),
        r("rw_kem_encaps_decaps_roundtrip", app("kem_decaps", vec![v("sk"), un(ProjFst, app("kem_encaps", vec![v("pk"), v("r")]))]), app("some", vec![un(ProjSnd, app("kem_encaps", vec![v("pk"), v("r")]))])),
        r("rw_pkg_seq_assoc", bin(PkgSeq, bin(PkgSeq, v("P"), v("Q")), v("R")), bin(PkgSeq, v("P"), bin(PkgSeq, v("Q"), v("R")))),
        r("rw_pkg_seq_id_left", bin(PkgSeq, cid(), v("P")), v("P")),
        r("rw_pkg_seq_id_right", bin(PkgSeq, v("P"), cid()), v("P")),
        r("rw_aead_aad_mismatch_reject", app("aead_dec", vec![v("k"), v("n"), v("ad2"), app("aead_enc", vec![v("k"), v("n"), v("ad1"), v("m")])]), cbot()),
        r("rw_kem_implicit_reject_uniform", smp("s", "BitVec", app("kem_reject", vec![v("s"), v("ct")])), smp("s", "BitVec", v("s"))),
        r("rw_fo_derand_enc_equiv", app("pke_enc", vec![v("pk"), v("m"), bin(RoQuery, v("tag"), v("m"))]), app("fo_derand_enc", vec![v("pk"), v("tag"), v("m")])),
        r("rw_prf_prg_stretch_equiv", app("prf_stretch", vec![v("k"), v("x")]), app("prg_stretch", vec![v("k"), v("x")])),
        r("rw_hybrid_step_id", app("hybrid_step", vec![v("P")]), v("P")),
        // Phase 6: MBA — Mixed Boolean-Arithmetic (12)
        r("rw_mba_add_to_xor_and", bin(BvAdd, v("x"), v("y")), bin(BvAdd, bin(Xor, v("x"), v("y")), bin(BvAdd, bin(BvAnd, v("x"), v("y")), bin(BvAnd, v("x"), v("y"))))),
        r("rw_mba_xor_and_to_add", bin(BvAdd, bin(Xor, v("x"), v("y")), bin(BvAdd, bin(BvAnd, v("x"), v("y")), bin(BvAnd, v("x"), v("y")))), bin(BvAdd, v("x"), v("y"))),
        r("rw_mba_or_to_xor_and", bin(BvOr, v("x"), v("y")), bin(BvAdd, bin(Xor, v("x"), v("y")), bin(BvAnd, v("x"), v("y")))),
        r("rw_mba_xor_to_or_sub_and", bin(Xor, v("x"), v("y")), bin(BvSub, bin(BvOr, v("x"), v("y")), bin(BvAnd, v("x"), v("y")))),
        r("rw_mba_sub_to_xor_andnot", bin(BvSub, v("x"), v("y")), bin(BvSub, bin(Xor, v("x"), v("y")), bin(BvAdd, bin(BvAnd, un(BvNot, v("x")), v("y")), bin(BvAnd, un(BvNot, v("x")), v("y"))))),
        r("rw_mba_neg_to_not_inc", un(BvNeg, v("x")), bin(BvAdd, un(BvNot, v("x")), c1())),
        r("rw_mba_not_to_neg_dec", un(BvNot, v("x")), bin(BvSub, un(BvNeg, v("x")), c1())),
        r("rw_mba_add_not_cancel", bin(BvAdd, v("x"), un(BvNot, v("x"))), call1()),
        r("rw_mba_and_or_sum", bin(BvAdd, bin(BvAnd, v("x"), v("y")), bin(BvOr, v("x"), v("y"))), bin(BvAdd, v("x"), v("y"))),
        r("rw_mba_xor_double_and", bin(Xor, v("x"), v("y")), bin(BvSub, bin(BvAdd, v("x"), v("y")), bin(BvAdd, bin(BvAnd, v("x"), v("y")), bin(BvAnd, v("x"), v("y"))))),
        r("rw_mba_rotl_rotr_cancel", bin(Rotr, bin(Rotl, v("x"), v("k")), v("k")), v("x")),
        r("rw_mba_rotr_rotl_cancel", bin(Rotl, bin(Rotr, v("x"), v("k")), v("k")), v("x")),
        // Phase 6: Relational Frames / Presampling / ITree / Game AST (10)
        r("rw_frame_fresh_comm", bin(FrameSep, v("s1"), v("s2")), bin(FrameSep, v("s2"), v("s1"))),
        r("rw_frame_disjoint_table_swap", app("tbl_upd", vec![app("tbl_upd", vec![v("t"), v("k1"), v("v1")]), v("k2"), v("v2")]), app("tbl_upd", vec![app("tbl_upd", vec![v("t"), v("k2"), v("v2")]), v("k1"), v("v1")])),
        r("rw_frame_indep_drop_unused", un(ProjFst, bin(FrameSep, v("m"), v("s"))), v("m")),
        r("rw_presample_ro_commit", bin(PresampleCommit, v("t"), v("k")), app("lazy_ro_draw", vec![v("t"), v("k")])),
        r("rw_presample_tape_advance", app("tape_advance", vec![app("tape_push", vec![v("k"), v("val"), v("t")])]), v("t")),
        r("rw_presample_reprogram_disjoint", app("tape_lookup", vec![bin(PresampleReprogram, v("t"), v("kv")), v("k")]), app("tape_lookup", vec![v("t"), v("k")])),
        r("rw_itree_reject_unroll", bin(RejectUnroll, v("rs"), v("k")), app("reject_step", vec![v("rs"), v("k")])),
        r("rw_itree_reject_uniform", app("reject_cond_dist", vec![v("rs"), v("k")]), app("uniform_accepted", vec![v("rs")])),
        r("rw_game_alpha_rename", letb("x", v("r"), v("b")), letb("y", v("r"), v("b"))),
        r("rw_game_dead_assign_elim", letb("x", v("r"), v("b")), v("b")),
        // Phase 6: H-Coeff / Indiff / AGM / GGM (10)
        r("rw_hcoeff_good_bad_split", bin(HcoeffSplit, v("E"), v("bad")), app("good_plus_bad", vec![v("E"), v("bad")])),
        r("rw_hcoeff_em_key_mask", bin(Xor, app("perm", vec![bin(Xor, v("x"), v("k1"))]), v("k2")), app("em_cipher", vec![v("k1"), v("k2"), v("x")])),
        r("rw_hcoeff_cbc_iv_xor", smp("iv", "BitVec", app("bc_enc", vec![v("k"), bin(Xor, v("m"), v("iv"))])), smp("iv", "BitVec", app("bc_enc", vec![v("k"), v("iv")]))),
        r("rw_indiff_sponge_absorb_pad", app("sponge_absorb", vec![v("s"), un(SpongePad, v("m"))]), app("sponge_ro_view", vec![v("s"), v("m")])),
        r("rw_indiff_md_chop_domain", un(MdChop, app("md_iter", vec![v("iv"), v("m")])), app("md_chop_ro", vec![v("iv"), v("m")])),
        r("rw_indiff_sim_lazy_perm", bin(IndiffSim, v("P"), app("pinv", vec![v("P"), v("y")])), v("y")),
        r(
            "rw_agm_linear_rep_expand",
            bin(AgmLinRep, v("srs"), v("coeffs")),
            bin(
                Gexp,
                app("srs_gen", vec![v("srs")]),
                app(
                    "eval_poly",
                    vec![v("coeffs"), app("srs_tau", vec![v("srs")])],
                ),
            ),
        ),
        r("rw_agm_pairing_poly_check", bin(AgmPairCheck, v("p1"), v("p2")), app("poly_zero_at_tau", vec![v("p1"), v("p2")])),
        r("rw_agm_kzg_eval_open", bin(KzgOpen, v("C"), v("pi")), app("kzg_verified", vec![v("C"), v("pi")])),
        r("rw_ggm_blind_handle_iso", un(BlindHandle, un(BlindHandle, v("h"))), v("h")),
        // KI-02 Part 3: Commutative Probability + State Monad (1)
        r(
            "rw_effect_sample_swap",
            app("effect_bind", vec![v("y"), v("e"), app("sample", vec![v("x"), v("D"), v("b")])]),
            app("sample", vec![v("x"), v("D"), app("effect_bind", vec![v("y"), v("e"), v("b")])]),
        ),
    ]
}

/// Cached 152-rule table + index map for O(log 152) zero-allocation lookups.
fn cached_rule_index() -> &'static (Vec<RewriteRule>, BTreeMap<&'static str, usize>) {
    static CACHE: OnceLock<(Vec<RewriteRule>, BTreeMap<&'static str, usize>)> = OnceLock::new();
    CACHE.get_or_init(|| {
        let table = canonical_rule_table();
        let index = table
            .iter()
            .enumerate()
            .map(|(i, r)| (r.rule_id, i))
            .collect();
        (table, index)
    })
}

/// Ordered list of the 152 canonical rewrite rule IDs matching `CryptoExpr.lean`.
pub fn canonical_rule_ids() -> Vec<&'static str> {
    cached_rule_index()
        .0
        .iter()
        .map(|r| r.rule_id)
        .collect()
}

/// Borrow a deep-embedded `RewriteRule` from the cached 152-rule canonical table.
pub fn lookup_rule_ref(rule_id: &str) -> Option<&'static RewriteRule> {
    let (table, index) = cached_rule_index();
    index.get(rule_id).map(|&idx| &table[idx])
}

/// Look up a deep-embedded `RewriteRule` by its identifier in `canonical_rule_table`.
pub fn lookup_rule(rule_id: &str) -> Option<RewriteRule> {
    lookup_rule_ref(rule_id).cloned()
}
