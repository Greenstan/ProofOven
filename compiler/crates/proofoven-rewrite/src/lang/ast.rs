use egg::{define_language, Id, Symbol};

define_language! {
    /// Binder-safe cryptographic e-graph language spanning all 4 rewrite strata.
    pub enum CryptoLang {
        // Stratum 1: Bitwise / MBA / Algebraic
        "xor"    = Xor([Id; 2]),
        "and"    = And([Id; 2]),
        "or"     = Or([Id; 2]),
        "bnot"   = BNot(Id),
        "rotl"   = RotL([Id; 2]),
        "rotr"   = RotR([Id; 2]),
        "shl"    = Shl([Id; 2]),
        "shr"    = Shr([Id; 2]),
        "badd"   = BAdd([Id; 2]),
        "bsub"   = BSub([Id; 2]),
        "bmul"   = BMul([Id; 2]),
        "bneg"   = BNeg(Id),
        "concat" = Concat([Id; 2]),
        "add"    = Add([Id; 2]),
        "sub"    = Sub([Id; 2]),
        "mul"    = Mul([Id; 2]),
        "pow"    = Pow([Id; 2]),
        "inv"    = Inv(Id),
        "neg"    = Neg(Id),
        "mod"    = Mod([Id; 2]),
        "0"      = Zero,
        "1"      = One,
        "$bvlit" = BvLit([Id; 2]),
        Const(i64),

        // Stratum 1: Group / Pairing / TDP / NTT / Homomorphic
        "g"           = Gen,
        "gexp"        = GExp([Id; 2]),
        "gmul"        = GMul([Id; 2]),
        "ginv"        = GInv(Id),
        "gid"         = GId,
        "pairing"     = Pairing([Id; 2]),
        "tdp_eval"    = TdpEval([Id; 2]),
        "tdp_inv"     = TdpInv([Id; 2]),
        "ntt"         = Ntt(Id),
        "intt"        = Intt(Id),
        "paillier_dec"    = PaillierDec([Id; 2]),
        "paillier_rerand" = PaillierRerand([Id; 3]),
        "gm_dec"          = GmDec([Id; 2]),
        "gm_rerand"       = GmRerand([Id; 3]),
        "elgamal_dec"     = ElGamalDec([Id; 2]),
        "elgamal_rerand"  = ElGamalRerand([Id; 3]),
        "pedersen_commit" = PedersenCommit([Id; 2]),
        "lwe_sample"      = LweSample([Id; 3]),
        "gl_bit"          = GlBit([Id; 2]),
        "pair"            = Pair([Id; 2]),

        // Stratum 2: Probabilistic / Binder-Safe Distributions
        "sample"      = Sample([Id; 3]), // (sample var dist body)
        "U"           = Uniform,
        "Zq"          = UniformZq,
        "ZqStar"      = UniformZqStar,
        "dead_sample" = DeadSample(Id),
        "seq"         = Seq([Id; 2]),

        // Stratum 3: Oracles / ROM
        "ro"         = RO([Id; 2]),        // (ro tag x)
        "lazy_ro"    = LazyRO([Id; 2]),    // (lazy_ro tag x)
        "eager_ro"   = EagerRO([Id; 2]),   // (eager_ro tag x)
        "presample"  = Presample([Id; 2]), // (presample tag x)
        "indep_ro"   = IndepRO([Id; 2]),   // (indep_ro t1 t2)
        "ro_repeat"  = RoRepeat([Id; 2]),  // (ro_repeat tag x)
        "ro_dom_sep" = RoDomSep([Id; 3]),  // (ro_dom_sep t1 t2 x)

        // Stratum 4: SSP Packages / AEAD / KEM / FO / PRF-PRG
        "comp"                = Comp([Id; 2]),
        "pkg_seq"             = PkgSeq([Id; 2]),
        "par"                 = Par([Id; 2]),
        "id_pkg"              = IdPkg,
        "hybrid"              = Hybrid([Id; 2]),
        "inline"              = Inline([Id; 2]),
        "aead_enc"            = AeadEnc([Id; 4]),
        "aead_dec"            = AeadDec([Id; 4]),
        "bot"                 = Bot,
        "kem_encaps"          = KemEncaps([Id; 2]),
        "kem_decaps"          = KemDecaps([Id; 2]),
        "kem_ss"              = KemSs([Id; 2]),
        "kem_implicit_reject" = KemImplicitReject([Id; 2]),
        "fo_enc"              = FoEnc([Id; 3]),
        "fo_derand_enc"       = FoDerandEnc([Id; 3]),
        "prf_stretch"         = PrfStretch([Id; 2]),
        "prg_stretch"         = PrgStretch([Id; 2]),

        // Phase 6.4a: Relational Frames / Presampling / ITree / Game AST
        "frame_bind"          = FrameBind([Id; 3]),
        "fresh_frame"         = FreshFrame(Id),
        "unused_frame"        = UnusedFrame(Id),
        "table_put"           = TablePut([Id; 4]),
        "ro_commit"           = RoCommit([Id; 3]),
        "presample_val"       = PresampleVal([Id; 3]),
        "tape_read"           = TapeRead([Id; 2]),
        "tape_next"           = TapeNext(Id),
        "tape_step"           = TapeStep([Id; 2]),
        "ro_reprogram"        = RoReprogram([Id; 4]),
        "ro_lookup"           = RoLookup([Id; 2]),
        "itree_reject"        = ItreeReject([Id; 2]),
        "itree_branch"        = ItreeBranch([Id; 3]),
        "uniform_filt"        = UniformFilt(Id),
        "game_let"            = GameLet([Id; 3]),
        "game_rename"         = GameRename([Id; 3]),
        "effect_bind"         = EffectBind([Id; 3]),

        // Phase 6.4a: H-Coeff / Indiff / AGM / GGM
        "hcoeff_adv"          = HcoeffAdv([Id; 3]),
        "pr_bad"              = PrBad([Id; 2]),
        "good_ratio"          = GoodRatio([Id; 3]),
        "em_enc"              = EmEnc([Id; 3]),
        "perm_eval"           = PermEval([Id; 2]),
        "cbc_block"           = CbcBlock([Id; 3]),
        "bc_eval"             = BcEval([Id; 2]),
        "sponge_absorb"       = SpongeAbsorb([Id; 4]),
        "chop_md"             = ChopMd([Id; 3]),
        "chop"                = Chop(Id),
        "md_comp"             = MdComp([Id; 3]),
        "sim_perm"            = SimPerm([Id; 2]),
        "lazy_perm"           = LazyPerm([Id; 2]),
        "agm_rep"             = AgmRep([Id; 4]),
        "agm_pair_check"      = AgmPairCheck([Id; 4]),
        "kzg_open"            = KzgOpen([Id; 4]),
        "kzg_pair"            = KzgPair([Id; 4]),
        "ggm_encode"          = GgmEncode([Id; 2]),
        "ggm_handle"          = GgmHandle([Id; 2]),

        // Opaque n-ary function calls (`(opaque head (opaque_args ...))`) so
        // arbitrary `.oven` calls lower to parseable CryptoLang terms.
        "opaque"              = OpaqueCall([Id; 2]),
        "opaque_args"         = OpaqueArgs([Id; 2]),
        "opaque_nil"          = OpaqueNil,

        // Variables & domain tags (kept last so keywords match first)
        Symbol(Symbol),
    }
}
