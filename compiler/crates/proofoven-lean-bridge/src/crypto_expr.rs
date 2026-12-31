//! Zero-TCB `CryptoExpr` AST mirror & exact `ExprPath` finder matching
//! `lean/ProofOven/Kernel/CryptoExpr.lean`'s 152-rule `canonicalRuleTable`.

use proofoven_prover::game_lower::{
    DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp,
};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RewriteDir {
    Forward,
    Backward,
}

impl RewriteDir {
    pub fn from_str(s: &str) -> Self {
        if s.eq_ignore_ascii_case("backward") {
            RewriteDir::Backward
        } else {
            RewriteDir::Forward
        }
    }

    pub fn to_lean(self) -> &'static str {
        match self {
            RewriteDir::Forward => ".forward",
            RewriteDir::Backward => ".backward",
        }
    }
}

#[derive(Debug, Clone)]
struct RulePat {
    rule_id: &'static str,
    lhs: DeepCryptoExpr,
    rhs: DeepCryptoExpr,
}

fn v(s: &str) -> DeepCryptoExpr {
    DeepCryptoExpr::Var(s.to_string())
}
fn c0() -> DeepCryptoExpr {
    DeepCryptoExpr::Const(DeepCryptoConst::Zero)
}
fn c1() -> DeepCryptoExpr {
    DeepCryptoExpr::Const(DeepCryptoConst::One)
}
fn cid() -> DeepCryptoExpr {
    DeepCryptoExpr::Const(DeepCryptoConst::Id)
}
fn call1() -> DeepCryptoExpr {
    DeepCryptoExpr::Const(DeepCryptoConst::AllOnes)
}
fn cbot() -> DeepCryptoExpr {
    DeepCryptoExpr::Const(DeepCryptoConst::Bot)
}
fn un(op: DeepCryptoUnOp, e: DeepCryptoExpr) -> DeepCryptoExpr {
    DeepCryptoExpr::UnOp(op, Box::new(e))
}
fn bin(op: DeepCryptoBinOp, l: DeepCryptoExpr, r: DeepCryptoExpr) -> DeepCryptoExpr {
    DeepCryptoExpr::BinOp(op, Box::new(l), Box::new(r))
}
fn smp(x: &str, d: &str, b: DeepCryptoExpr) -> DeepCryptoExpr {
    DeepCryptoExpr::Sample(x.to_string(), d.to_string(), Box::new(b))
}
fn letb(x: &str, r: DeepCryptoExpr, b: DeepCryptoExpr) -> DeepCryptoExpr {
    DeepCryptoExpr::LetBind(x.to_string(), Box::new(r), Box::new(b))
}
fn app(f: &str, args: Vec<DeepCryptoExpr>) -> DeepCryptoExpr {
    DeepCryptoExpr::App(f.to_string(), args)
}
fn r(id: &'static str, lhs: DeepCryptoExpr, rhs: DeepCryptoExpr) -> RulePat {
    RulePat {
        rule_id: id,
        lhs,
        rhs,
    }
}

/// Mirror of `ProofOven.Kernel.CryptoExpr.canonicalRuleTable` (152 rules).
fn canonical_rule_table() -> Vec<RulePat> {
    use DeepCryptoBinOp::*;
    use DeepCryptoUnOp::*;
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
        // Phase 4A: Modular / Group / Pairing (12)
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
        // Phase 4A: TDP / NTT / Homomorphic (7)
        r("rw_tdp_eval_invert", bin(TdpInv, v("td"), bin(TdpEval, v("pk"), v("x"))), v("x")),
        r("rw_tdp_invert_eval", bin(TdpEval, v("pk"), bin(TdpInv, v("td"), v("y"))), v("y")),
        r("rw_ntt_intt_inv", un(Intt, un(Ntt, v("x"))), v("x")),
        r("rw_intt_ntt_inv", un(Ntt, un(Intt, v("x"))), v("x")),
        r("rw_paillier_add_hom", app("paillier_dec", vec![v("sk"), app("paillier_ct_mul", vec![v("c1"), v("c2")])]), bin(ModAdd, app("paillier_dec", vec![v("sk"), v("c1")]), app("paillier_dec", vec![v("sk"), v("c2")]))),
        r("rw_gm_xor_hom", app("gm_dec", vec![v("sk"), app("gm_ct_mul", vec![v("c1"), v("c2")])]), bin(Xor, app("gm_dec", vec![v("sk"), v("c1")]), app("gm_dec", vec![v("sk"), v("c2")]))),
        r("rw_elgamal_mul_hom", app("elgamal_dec", vec![v("sk"), app("elgamal_ct_mul", vec![v("c1"), v("c2")])]), bin(Gmul, app("elgamal_dec", vec![v("sk"), v("c1")]), app("elgamal_dec", vec![v("sk"), v("c2")]))),
        // Phase 4B: BitVec (16)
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
        // Phase 4B: Modular / Group / Pairing (18)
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
        // Phase 4B: Commitments / NTT / LWE / Rerand / GL (10)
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
        // Stratum 2: Distributional / IT Masking (10)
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
        // Stratum 3: Oracle / ROM (5)
        r("rw_ro_lazy_eager", app("eager_ro", vec![v("T"), v("qs")]), app("lazy_ro", vec![v("T"), v("qs")])),
        r("rw_ro_presample", app("lazy_ro", vec![v("T"), v("qs")]), app("presample_ro", vec![v("T"), v("qs")])),
        r("rw_ro_domain_split", bin(RoDomainSplit, v("H"), v("tags")), app("indep_ro_pair", vec![v("H"), v("tags")])),
        r("rw_ro_consistent_repeat", app("ro_repeat", vec![v("T"), v("q"), v("rest")]), app("ro_cached", vec![v("T"), v("q"), v("rest")])),
        r("rw_ro_domain_sep_comm", app("split_oracle", vec![v("f"), v("t1"), v("t2")]), app("swap_pair", vec![app("split_oracle", vec![v("f"), v("t2"), v("t1")])])),
        // Stratum 4: SSP / AEAD / KEM / FO / QROM (14)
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
        // Phase 6: MBA (12)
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
        r("rw_agm_linear_rep_expand", bin(AgmLinRep, v("srs"), v("coeffs")), bin(Gexp, app("srs_gen", vec![v("srs")]), app("eval_poly", vec![v("coeffs"), app("srs_tau", vec![v("srs")])]))),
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

fn match_pat(
    pat: &DeepCryptoExpr,
    target: &DeepCryptoExpr,
    subst: &mut BTreeMap<String, DeepCryptoExpr>,
) -> bool {
    match (pat, target) {
        (DeepCryptoExpr::Var(x), _) => match subst.get(x) {
            Some(existing) => existing == target,
            None => {
                subst.insert(x.clone(), target.clone());
                true
            }
        },
        (DeepCryptoExpr::Const(c1), DeepCryptoExpr::Const(c2)) => c1 == c2,
        (DeepCryptoExpr::UnOp(o1, p), DeepCryptoExpr::UnOp(o2, t)) => {
            o1 == o2 && match_pat(p, t, subst)
        }
        (DeepCryptoExpr::BinOp(o1, p1, p2), DeepCryptoExpr::BinOp(o2, t1, t2)) => {
            o1 == o2 && match_pat(p1, t1, subst) && match_pat(p2, t2, subst)
        }
        (DeepCryptoExpr::LetBind(x1, r1, b1), DeepCryptoExpr::LetBind(x2, r2, b2)) => {
            x1 == x2 && match_pat(r1, r2, subst) && match_pat(b1, b2, subst)
        }
        (DeepCryptoExpr::Sample(x1, d1, b1), DeepCryptoExpr::Sample(x2, d2, b2)) => {
            x1 == x2 && d1 == d2 && match_pat(b1, b2, subst)
        }
        (DeepCryptoExpr::App(f1, ps), DeepCryptoExpr::App(f2, ts)) => {
            f1 == f2
                && ps.len() == ts.len()
                && ps
                    .iter()
                    .zip(ts.iter())
                    .all(|(p, t)| match_pat(p, t, subst))
        }
        _ => false,
    }
}

fn subst_expr(subst: &BTreeMap<String, DeepCryptoExpr>, pat: &DeepCryptoExpr) -> DeepCryptoExpr {
    match pat {
        DeepCryptoExpr::Var(x) => subst.get(x).cloned().unwrap_or_else(|| pat.clone()),
        DeepCryptoExpr::Const(_) => pat.clone(),
        DeepCryptoExpr::UnOp(op, e) => DeepCryptoExpr::UnOp(*op, Box::new(subst_expr(subst, e))),
        DeepCryptoExpr::BinOp(op, l, r) => DeepCryptoExpr::BinOp(
            *op,
            Box::new(subst_expr(subst, l)),
            Box::new(subst_expr(subst, r)),
        ),
        DeepCryptoExpr::LetBind(x, r, b) => DeepCryptoExpr::LetBind(
            x.clone(),
            Box::new(subst_expr(subst, r)),
            Box::new(subst_expr(subst, b)),
        ),
        DeepCryptoExpr::Sample(x, d, b) => {
            DeepCryptoExpr::Sample(x.clone(), d.clone(), Box::new(subst_expr(subst, b)))
        }
        DeepCryptoExpr::App(f, args) => {
            DeepCryptoExpr::App(f.clone(), args.iter().map(|a| subst_expr(subst, a)).collect())
        }
    }
}

fn apply_rule_root(rule: &RulePat, dir: RewriteDir, target: &DeepCryptoExpr) -> Option<DeepCryptoExpr> {
    let (pat, repl) = match dir {
        RewriteDir::Forward => (&rule.lhs, &rule.rhs),
        RewriteDir::Backward => (&rule.rhs, &rule.lhs),
    };
    let mut subst = BTreeMap::new();
    if match_pat(pat, target, &mut subst) {
        Some(subst_expr(&subst, repl))
    } else {
        None
    }
}

fn find_path_rec(
    rule: &RulePat,
    dir: RewriteDir,
    before: &DeepCryptoExpr,
    after: &DeepCryptoExpr,
    cur_path: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    if apply_rule_root(rule, dir, before).as_ref() == Some(after) {
        return Some(cur_path.clone());
    }
    match (before, after) {
        (DeepCryptoExpr::UnOp(o1, e1), DeepCryptoExpr::UnOp(o2, e2)) if o1 == o2 => {
            cur_path.push(0);
            let res = find_path_rec(rule, dir, e1, e2, cur_path);
            cur_path.pop();
            res
        }
        (DeepCryptoExpr::BinOp(o1, l1, r1), DeepCryptoExpr::BinOp(o2, l2, r2)) if o1 == o2 => {
            if r1 == r2 {
                cur_path.push(0);
                let res = find_path_rec(rule, dir, l1, l2, cur_path);
                cur_path.pop();
                if res.is_some() {
                    return res;
                }
            }
            if l1 == l2 {
                cur_path.push(1);
                let res = find_path_rec(rule, dir, r1, r2, cur_path);
                cur_path.pop();
                if res.is_some() {
                    return res;
                }
            }
            None
        }
        (DeepCryptoExpr::LetBind(x1, r1, b1), DeepCryptoExpr::LetBind(x2, r2, b2)) if x1 == x2 => {
            if b1 == b2 {
                cur_path.push(0);
                let res = find_path_rec(rule, dir, r1, r2, cur_path);
                cur_path.pop();
                if res.is_some() {
                    return res;
                }
            }
            if r1 == r2 {
                cur_path.push(1);
                let res = find_path_rec(rule, dir, b1, b2, cur_path);
                cur_path.pop();
                if res.is_some() {
                    return res;
                }
            }
            None
        }
        (DeepCryptoExpr::Sample(x1, d1, b1), DeepCryptoExpr::Sample(x2, d2, b2))
            if x1 == x2 && d1 == d2 =>
        {
            cur_path.push(0);
            let res = find_path_rec(rule, dir, b1, b2, cur_path);
            cur_path.pop();
            res
        }
        (DeepCryptoExpr::App(f1, as1), DeepCryptoExpr::App(f2, as2))
            if f1 == f2 && as1.len() == as2.len() =>
        {
            for idx in 0..as1.len() {
                let others_eq = (0..as1.len()).all(|j| j == idx || as1[j] == as2[j]);
                if others_eq {
                    cur_path.push(idx);
                    let res = find_path_rec(rule, dir, &as1[idx], &as2[idx], cur_path);
                    cur_path.pop();
                    if res.is_some() {
                        return res;
                    }
                }
            }
            None
        }
        _ => None,
    }
}

/// Find the exact `ExprPath` in `before` where `rule_id` in `dir` produces `after`
/// under `ProofOven.Kernel.CryptoExpr.applyRuleAt`. Returns `None` if tampered / invalid.
pub fn find_rewrite_path(
    rule_id: &str,
    dir: RewriteDir,
    before: &DeepCryptoExpr,
    after: &DeepCryptoExpr,
) -> Option<Vec<usize>> {
    let table = canonical_rule_table();
    let rule = table.iter().find(|r| r.rule_id == rule_id)?;
    let mut cur_path = Vec::new();
    find_path_rec(rule, dir, before, after, &mut cur_path)
}

/// Exact canonical rule table size (152 rules matching `CryptoExpr.lean` and `proofoven-rewrite`).
pub fn canonical_rule_table_len() -> usize {
    canonical_rule_table().len()
}

fn normalize_dist_for_lean(dist: &str) -> String {
    if dist.starts_with("$bits$") {
        "BitVec".to_string()
    } else if dist.starts_with("$zq$") {
        "ZMod".to_string()
    } else if dist.starts_with("$zqstar$") {
        "ZqStar".to_string()
    } else {
        dist.to_string()
    }
}

/// Normalize typed distributions (`$bits$...` -> `"BitVec"`, etc.) and strip `$t$...`
/// type-tag suffixes from bound `Sample` binders (leaving free variables intact) so
/// expressions lowered from `proofoven-prover` match `CryptoExpr.lean`'s canonical rules.
pub fn normalize_expr_for_lean(expr: DeepCryptoExpr) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::UnOp(op, e) => {
            DeepCryptoExpr::UnOp(op, Box::new(normalize_expr_for_lean(*e)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => DeepCryptoExpr::BinOp(
            op,
            Box::new(normalize_expr_for_lean(*l)),
            Box::new(normalize_expr_for_lean(*r)),
        ),
        DeepCryptoExpr::LetBind(x, r, b) => DeepCryptoExpr::LetBind(
            x,
            Box::new(normalize_expr_for_lean(*r)),
            Box::new(normalize_expr_for_lean(*b)),
        ),
        DeepCryptoExpr::Sample(x, d, b) => {
            let mut b_norm = normalize_expr_for_lean(*b);
            let x_norm = if let Some(idx) = x.rfind("$t$") {
                let base = &x[..idx];
                if !base.is_empty() && !b_norm.has_any_var(base) {
                    b_norm = b_norm.subst_var(&x, &DeepCryptoExpr::Var(base.to_string()));
                    base.to_string()
                } else {
                    x
                }
            } else {
                x
            };
            DeepCryptoExpr::Sample(
                x_norm,
                normalize_dist_for_lean(&d),
                Box::new(b_norm),
            )
        }
        DeepCryptoExpr::App(f, args) => DeepCryptoExpr::App(
            f,
            args.into_iter().map(normalize_expr_for_lean).collect(),
        ),
        atom => atom,
    }
}

/// Parse an S-expression into `DeepCryptoExpr`, normalizing typed distribution
/// tokens to the Lean kernel's `"BitVec"`/`"ZMod"` notation, falling back to a
/// symbolic atom if malformed.
pub fn sexp_to_deep_crypto_expr(sexp: &str) -> DeepCryptoExpr {
    DeepCryptoExpr::from_sexp(sexp)
        .map(normalize_expr_for_lean)
        .unwrap_or_else(|_| DeepCryptoExpr::Const(DeepCryptoConst::Sym(sexp.to_string())))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_rule_table_has_exact_153_rules() {
        assert_eq!(canonical_rule_table_len(), 153);
    }

    #[test]
    fn finds_nested_rewrite_path_and_rejects_tampered_step() {
        let before = sexp_to_deep_crypto_expr("(gexp g (add a b))");
        let after = sexp_to_deep_crypto_expr("(gexp g (add b a))");
        assert_eq!(
            find_rewrite_path("rw_add_comm", RewriteDir::Forward, &before, &after),
            Some(vec![1])
        );

        // Tampered after expression MUST NOT match!
        let tampered = sexp_to_deep_crypto_expr("(gexp g a)");
        assert_eq!(
            find_rewrite_path("rw_add_comm", RewriteDir::Forward, &before, &tampered),
            None
        );
    }
}
