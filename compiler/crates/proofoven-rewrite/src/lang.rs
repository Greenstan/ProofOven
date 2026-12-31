use crate::relational::RelationalFactStore;
use egg::{define_language, Analysis, DidMerge, EGraph, Id, Language, RecExpr, Symbol};
use std::collections::{BTreeMap, BTreeSet};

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

/// Cryptographic sort lattice for e-class type soundness.
/// `Unknown` is bottom (⊥), `BitVec`/`ZMod`/`Group`/`Dist`/`Pkg` are incomparable known sorts,
/// and `Conflict` is top (⊤) indicating an ill-sorted / cross-sort collision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum Sort {
    #[default]
    Unknown,
    BitVec,
    ZMod,
    GroupId,
    Group,
    GroupGT,
    Dist,
    Pkg,
    Conflict,
}

impl Sort {
    /// Join-semilattice operation on sorts (commutative, associative, idempotent).
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Sort::Unknown, s) | (s, Sort::Unknown) => s,
            (Sort::GroupId, Sort::Group) | (Sort::Group, Sort::GroupId) => Sort::Group,
            (Sort::GroupId, Sort::GroupGT) | (Sort::GroupGT, Sort::GroupId) => Sort::GroupGT,
            (s1, s2) if s1 == s2 => s1,
            _ => Sort::Conflict,
        }
    }

    /// True iff `self` is compatible with `expected` (i.e. `Unknown` or equal to `expected`,
    /// plus `GroupId` compatible with `Group` and `GroupGT`).
    /// Always `false` for `Sort::Conflict` or any distinct known sort.
    pub fn is_compatible(self, expected: Sort) -> bool {
        self == Sort::Unknown
            || self == expected
            || (self == Sort::GroupId && matches!(expected, Sort::Group | Sort::GroupGT))
    }

    /// True iff `self` is a group sort (`GroupId`, `Group`, or `GroupGT`) or `Unknown`.
    pub fn is_any_group(self) -> bool {
        matches!(self, Sort::Unknown | Sort::GroupId | Sort::Group | Sort::GroupGT)
    }
}

/// Size or modulus of a cryptographic domain, distinguishing concrete positive integers
/// from symbolic parameter hashes by construction without bit-63 tagging collisions (`Kimi:RT-1-42`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DomainSize {
    Concrete(u64),
    Symbolic(u64),
}

impl DomainSize {
    /// True iff this domain size represents a symbolic parameter rather than a concrete integer.
    pub const fn is_symbolic(self) -> bool {
        matches!(self, DomainSize::Symbolic(_))
    }

    /// Extract the concrete integer size/modulus, or `None` if symbolic.
    pub const fn concrete(self) -> Option<u64> {
        match self {
            DomainSize::Concrete(v) => Some(v),
            DomainSize::Symbolic(_) => None,
        }
    }

    /// True iff this domain size is either symbolic or a strictly positive concrete integer.
    pub const fn is_positive_or_symbolic(self) -> bool {
        match self {
            DomainSize::Concrete(v) => v > 0,
            DomainSize::Symbolic(_) => true,
        }
    }
}

impl std::fmt::Display for DomainSize {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DomainSize::Concrete(v) => write!(f, "{v}"),
            DomainSize::Symbolic(h) => write!(f, "sym${h:016x}"),
        }
    }
}

/// Typed cryptographic domain carried by a distribution or typed term.
/// Width (`BitVec`) and modulus (`ZMod`) are preserved through lowering so rewrite
/// side-conditions can require equal/matching domains and fail closed when unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DomainType {
    BitVec(DomainSize),
    ZMod(DomainSize),
    ZqStar(DomainSize),
}

impl DomainType {
    pub fn is_bitvec(self) -> bool {
        matches!(self, DomainType::BitVec(_))
    }
    pub fn is_zmod(self) -> bool {
        matches!(self, DomainType::ZMod(_) | DomainType::ZqStar(_))
    }
    pub fn sort(self) -> Sort {
        match self {
            DomainType::BitVec(_) => Sort::BitVec,
            DomainType::ZMod(_) | DomainType::ZqStar(_) => Sort::ZMod,
        }
    }
}

fn parse_positive_decimal_u64(s: &str) -> Option<u64> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let v = s.parse::<u64>().ok()?;
    (v > 0).then_some(v)
}

fn parse_domain_size_tag(rest: &str) -> Option<DomainSize> {
    if let Some(hex) = rest.strip_prefix("sym$") {
        if hex.is_empty() || hex.len() > 16 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let h = u64::from_str_radix(hex, 16).ok()?;
        return Some(DomainSize::Symbolic(h));
    }
    parse_positive_decimal_u64(rest).map(DomainSize::Concrete)
}

/// Deterministic hash-tagged identifier for a symbolic domain size/modulus (`name` non-empty).
pub fn symbolic_domain_tag(sym_name: &str) -> DomainSize {
    let h = blake3::hash(sym_name.as_bytes());
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&h.as_bytes()[..8]);
    DomainSize::Symbolic(u64::from_le_bytes(bytes))
}

/// Parse a typed distribution atom emitted by lowering (`$bits$128`, `$zq$3329`, `$zqstar$17`).
pub fn parse_dist_token(sym: &str) -> Option<DomainType> {
    if let Some(rest) = sym.strip_prefix("$bits$") {
        if let Some(sym_name) = rest.strip_prefix("sym$") {
            if sym_name.is_empty() {
                return None;
            }
            return Some(DomainType::BitVec(symbolic_domain_tag(sym_name)));
        }
        parse_positive_decimal_u64(rest).map(|n| DomainType::BitVec(DomainSize::Concrete(n)))
    } else if let Some(rest) = sym.strip_prefix("$zq$") {
        if rest == "q" || rest == "sym" {
            return Some(DomainType::ZMod(symbolic_domain_tag("q")));
        }
        if let Some(sym_name) = rest.strip_prefix("sym$") {
            if sym_name.is_empty() {
                return None;
            }
            return Some(DomainType::ZMod(symbolic_domain_tag(sym_name)));
        }
        parse_positive_decimal_u64(rest).map(|q| DomainType::ZMod(DomainSize::Concrete(q)))
    } else if let Some(rest) = sym.strip_prefix("$zqstar$") {
        if rest == "q" || rest == "sym" {
            return Some(DomainType::ZqStar(symbolic_domain_tag("q")));
        }
        if let Some(sym_name) = rest.strip_prefix("sym$") {
            if sym_name.is_empty() {
                return None;
            }
            return Some(DomainType::ZqStar(symbolic_domain_tag(sym_name)));
        }
        parse_positive_decimal_u64(rest).map(|q| DomainType::ZqStar(DomainSize::Concrete(q)))
    } else {
        None
    }
}

/// Extract an explicit concrete group-order tag `$grp$<q>` attached to a group element symbol, if any.
pub fn parse_group_order_tag(sym: &str) -> Option<u64> {
    let idx = sym.rfind("$grp$")?;
    let rest = &sym[idx + 5..];
    parse_positive_decimal_u64(rest)
}

/// Return true if `sym` represents an explicit canonical constant literal tag (e.g., `$str$...`,
/// `$bvlit$...`, `$bytes$...`) rather than an unconstrained free variable.
pub fn is_const_tag_symbol(sym: &str) -> bool {
    sym.starts_with("$str$")
        || sym.starts_with("$bvlit$")
        || sym.starts_with("$bytes$")
        || sym.starts_with("lit_str_")
}

/// Parse `$bigint$0x...` or `$bigint$<dec>` literal into its exact minimum bit-width (`RT-W1-3`)
/// so a 256-bit constant cannot be treated as an untyped 128-bit symbol and masked by `Bits(128)`.
pub fn parse_bigint_literal(sym: &str) -> Option<DomainType> {
    let raw = sym.strip_prefix("$bigint$")?;
    let trimmed = raw.trim_start_matches('-');
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        let clean: String = hex.chars().filter(|c| *c != '_').collect();
        let nz = clean.trim_start_matches('0');
        if nz.is_empty() {
            return Some(DomainType::BitVec(DomainSize::Concrete(1)));
        }
        let first = nz.chars().next()?.to_digit(16)?;
        let top_bits = (4 - first.leading_zeros().saturating_sub(28)) as u64;
        let total_bits = ((nz.len() - 1) as u64) * 4 + top_bits.max(1);
        return Some(DomainType::BitVec(DomainSize::Concrete(total_bits.max(1))));
    }
    // Decimal `$bigint$<digits>`: compute exact bit-length via repeated halving (arbitrary precision).
    let clean: String = trimmed.chars().filter(|c| *c != '_').collect();
    if clean.is_empty() || !clean.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let mut digits: Vec<u8> = clean.bytes().map(|b| b - b'0').collect();
    let mut bits: u64 = 0;
    while let Some(pos) = digits.iter().position(|&d| d != 0) {
        let mut carry: u8 = 0;
        for d in &mut digits[pos..] {
            let cur = carry * 10 + *d;
            *d = cur / 2;
            carry = cur % 2;
        }
        bits = bits.saturating_add(1);
    }
    Some(DomainType::BitVec(DomainSize::Concrete(bits.max(1))))
}

/// Parse typed bitvector literal `$bvlit$<width>$<hex>` or `$bigint$...` (`RT-W1-3`).
pub fn parse_typed_literal(sym: &str) -> Option<DomainType> {
    if let Some(dom) = parse_bigint_literal(sym) {
        return Some(dom);
    }
    let rest = sym.strip_prefix("$bvlit$")?;
    let (w, _) = rest.split_once('$')?;
    parse_positive_decimal_u64(w).map(|n| DomainType::BitVec(DomainSize::Concrete(n)))
}

/// Parse the type tag suffix attached to a sampled variable:
/// concrete (`name$t$b$128`, `name$t$z$17`, `name$t$s$5`) or symbolic
/// (`name$t$b$sym$<hex>`, `name$t$z$sym$<hex>`, `name$t$s$sym$<hex>`).
pub fn parse_var_type_tag(sym: &str) -> Option<DomainType> {
    let idx = sym.rfind("$t$")?;
    let tag = &sym[idx + 3..];
    if let Some(rest) = tag.strip_prefix("b$") {
        parse_domain_size_tag(rest).map(DomainType::BitVec)
    } else if let Some(rest) = tag.strip_prefix("z$") {
        parse_domain_size_tag(rest).map(DomainType::ZMod)
    } else if let Some(rest) = tag.strip_prefix("s$") {
        parse_domain_size_tag(rest).map(DomainType::ZqStar)
    } else {
        None
    }
}

/// Default bit-width convention for untyped free game message inputs (ambient secparam).
pub const DEFAULT_GAME_MESSAGE_BITS: u64 = 128;

/// Is an inferred/declared key width at least `required` bits? Symbolic widths
/// (`Bits(lambda)`) are assumed to come from a valid security parameter and cover the
/// default message width; concrete widths are compared exactly.
pub fn bitvec_width_at_least(key: DomainSize, required: u64) -> bool {
    match key {
        DomainSize::Symbolic(_) => true,
        DomainSize::Concrete(k) => k >= required,
    }
}

/// True when `sym` is an untyped free game-input symbol (e.g. `m` in `c = m xor k`)
/// rather than a typed literal, bigint/str/dist token, or typed sampled variable (`RT-W1-3`).
pub fn is_untyped_free_symbol(sym: &str) -> bool {
    !sym.starts_with('$')
        && parse_var_type_tag(sym).is_none()
        && parse_typed_literal(sym).is_none()
        && parse_dist_token(sym).is_none()
}

/// Check whether a key bit-width is at least the message bit-width.
/// Symbolic widths only cover the exact same symbolic parameter; a symbolic width
/// cannot be compared to a concrete one.
pub fn bitvec_width_covers(key: DomainSize, msg: DomainSize) -> bool {
    match (key, msg) {
        (DomainSize::Symbolic(k), DomainSize::Symbolic(m)) => k == m,
        (DomainSize::Concrete(k), DomainSize::Concrete(m)) => k >= m,
        _ => false,
    }
}

/// Attach a type tag suffix to a sampled variable name.
/// Concrete sizes serialize as `$t${b|z|s}$<dec>`; symbolic sizes serialize as `$t${b|z|s}$sym$<hex>`.
pub fn tag_var_name(var: &str, domain: DomainType) -> String {
    match domain {
        DomainType::BitVec(n) => format!("{var}$t$b${n}"),
        DomainType::ZMod(q) => format!("{var}$t$z${q}"),
        DomainType::ZqStar(q) => format!("{var}$t$s${q}"),
    }
}

/// Semantic metadata carried by every e-class in `CryptoAnalysis`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CryptoData {
    /// Bare symbol name if this e-class represents a single syntactic symbol.
    pub symbol: Option<Symbol>,
    /// Minimal (intersection-sound) set of free variables across equivalent terms in this e-class.
    /// If `v` is NOT in `free_vars`, some equivalent term in this e-class has zero free uses of `v`.
    pub free_vars: BTreeSet<Symbol>,
    /// Lower bound on free syntactic multiplicity per variable across equivalent terms in this e-class.
    /// Missing key represents `0`.
    pub var_counts: BTreeMap<Symbol, usize>,
    /// Whether ANY term in this e-class contains an unguarded secret-like symbol escape (union-sound).
    pub has_secret_escape: bool,
    /// Whether ANY term in this e-class contains an effectful/impure operator or known impure symbol (union-sound).
    pub has_effect: bool,
    /// Domain tags observed inside oracle expressions in this e-class.
    pub domain_tags: BTreeSet<Symbol>,
    /// Constant integer value if uniquely known (flat lattice with `const_conflict` as top).
    pub constant: Option<i64>,
    /// True if two distinct constant values were merged into this e-class.
    pub const_conflict: bool,
    /// True if this e-class is a uniform distribution token (`U` or `Zq`).
    pub is_uniform: bool,
    /// Inferred cryptographic sort of this e-class.
    pub sort: Sort,
    /// Known typed domain (width/modulus) when all merged terms agree; `None` = unknown/conflicting.
    pub domain: Option<DomainType>,
}

/// E-class analysis tracking free variables, exact/minimal variable multiplicities,
/// domain tags, cryptographic sorts, secret-escape information, and the relational
/// stateful-frame Datalog fact store for guarded rewrites.
#[derive(Debug, Clone)]
pub struct CryptoAnalysis {
    /// Datalog-style relational fact store synchronized across saturation rounds.
    pub facts: RelationalFactStore,
    /// Hard ceiling on expanding MBA rule applications to prevent e-graph explosion.
    pub mba_expand_budget: usize,
    /// Number of expanding MBA rule applications executed so far in this e-graph.
    pub mba_expansions_used: usize,
    /// Tracks `(rule_symbol, canonical_eclass)` pairs already expanded by MBA rules.
    pub mba_expanded_classes: BTreeSet<(Symbol, Id)>,
    /// Tracks canonical e-classes already unrolled by `rw_itree_reject_unroll`.
    pub itree_unrolled_classes: BTreeSet<Id>,
    /// True when the e-graph contains explicit MBA arithmetic ops (`badd`/`bmul`/`bneg`).
    pub has_mba_arith: bool,
    /// True when the e-graph contains relational frame/table/game operators requiring Datalog sync.
    pub has_relational_ops: bool,
}

impl Default for CryptoAnalysis {
    fn default() -> Self {
        Self {
            facts: RelationalFactStore::new(),
            mba_expand_budget: 6,
            mba_expansions_used: 0,
            mba_expanded_classes: BTreeSet::new(),
            itree_unrolled_classes: BTreeSet::new(),
            has_mba_arith: false,
            has_relational_ops: false,
        }
    }
}

impl CryptoAnalysis {
    /// Create a `CryptoAnalysis` initialized with an explicit relational fact store.
    pub fn with_facts(facts: RelationalFactStore) -> Self {
        Self {
            facts,
            ..Self::default()
        }
    }
    fn add_counts(a: &BTreeMap<Symbol, usize>, b: &BTreeMap<Symbol, usize>) -> BTreeMap<Symbol, usize> {
        let mut out = a.clone();
        for (sym, count) in b {
            *out.entry(*sym).or_insert(0) += *count;
        }
        out
    }

    fn union_sets(a: &BTreeSet<Symbol>, b: &BTreeSet<Symbol>) -> BTreeSet<Symbol> {
        let mut out = a.clone();
        out.extend(b.iter().copied());
        out
    }

    fn intersect_sets(a: &BTreeSet<Symbol>, b: &BTreeSet<Symbol>) -> BTreeSet<Symbol> {
        a.intersection(b).copied().collect()
    }

    fn min_counts(a: &BTreeMap<Symbol, usize>, b: &BTreeMap<Symbol, usize>) -> BTreeMap<Symbol, usize> {
        let mut out = BTreeMap::new();
        for (sym, c1) in a {
            if let Some(c2) = b.get(sym) {
                let m = (*c1).min(*c2);
                if m > 0 {
                    out.insert(*sym, m);
                }
            }
        }
        out
    }

    /// Commutative, associative, idempotent join-semilattice merge of two `CryptoData` values.
    pub fn merge_data(a: &CryptoData, b: &CryptoData) -> CryptoData {
        let symbol = match (a.symbol, b.symbol) {
            (Some(x), Some(y)) => {
                if x.as_str() <= y.as_str() {
                    Some(x)
                } else {
                    Some(y)
                }
            }
            (Some(x), None) | (None, Some(x)) => Some(x),
            (None, None) => None,
        };
        let free_vars = Self::intersect_sets(&a.free_vars, &b.free_vars);
        let var_counts = Self::min_counts(&a.var_counts, &b.var_counts);
        // Secret escape and effectfulness MUST use union (`||`) so merging an escaping or
        // impure term with a pure term never erases either property!
        let has_secret_escape = a.has_secret_escape || b.has_secret_escape;
        let has_effect = a.has_effect || b.has_effect;
        let domain_tags = Self::union_sets(&a.domain_tags, &b.domain_tags);
        let (constant, const_conflict) = if a.const_conflict || b.const_conflict {
            (None, true)
        } else {
            match (a.constant, b.constant) {
                (None, c) | (c, None) => (c, false),
                (Some(x), Some(y)) if x == y => (Some(x), false),
                (Some(_), Some(_)) => (None, true),
            }
        };
        let is_uniform = a.is_uniform || b.is_uniform;
        let sort = a.sort.join(b.sort);
        let domain = match (a.domain, b.domain) {
            (Some(x), Some(y)) if x == y => Some(x),
            _ => None,
        };
        CryptoData {
            symbol,
            free_vars,
            var_counts,
            has_secret_escape,
            has_effect,
            domain_tags,
            constant,
            const_conflict,
            is_uniform,
            sort,
            domain,
        }
    }

    fn infer_node_sort(enode: &CryptoLang, child_sort: impl Fn(&Id) -> Sort) -> Sort {
        match enode {
            // BitVec / MBA operators
            CryptoLang::Xor([a, b])
            | CryptoLang::And([a, b])
            | CryptoLang::Or([a, b])
            | CryptoLang::BAdd([a, b])
            | CryptoLang::BSub([a, b])
            | CryptoLang::BMul([a, b])
            | CryptoLang::GlBit([a, b])
            | CryptoLang::Concat([a, b]) => Sort::BitVec.join(child_sort(a)).join(child_sort(b)),
            CryptoLang::BNot(a) | CryptoLang::BNeg(a) => Sort::BitVec.join(child_sort(a)),
            CryptoLang::GmDec([_, c]) => {
                if Sort::Group.join(child_sort(c)) == Sort::Group {
                    Sort::BitVec
                } else {
                    Sort::Conflict
                }
            }
            CryptoLang::RotL([v, shift])
            | CryptoLang::RotR([v, shift])
            | CryptoLang::Shl([v, shift])
            | CryptoLang::Shr([v, shift]) => {
                let s_val = Sort::BitVec.join(child_sort(v));
                let s_shift = child_sort(shift);
                let shift_ok = matches!(s_shift, Sort::Unknown | Sort::ZMod | Sort::BitVec);
                if s_val == Sort::BitVec && shift_ok {
                    Sort::BitVec
                } else {
                    Sort::Conflict
                }
            }

            // ZMod operators
            CryptoLang::Add([a, b])
            | CryptoLang::Sub([a, b])
            | CryptoLang::Mul([a, b])
            | CryptoLang::Pow([a, b])
            | CryptoLang::Mod([a, b]) => Sort::ZMod.join(child_sort(a)).join(child_sort(b)),
            CryptoLang::LweSample([a, s, e]) => {
                Sort::ZMod.join(child_sort(a)).join(child_sort(s)).join(child_sort(e))
            }
            CryptoLang::Neg(a)
            | CryptoLang::Inv(a)
            | CryptoLang::Ntt(a)
            | CryptoLang::Intt(a) => Sort::ZMod.join(child_sort(a)),
            CryptoLang::PaillierDec([_, c]) => {
                if Sort::Group.join(child_sort(c)) == Sort::Group {
                    Sort::ZMod
                } else {
                    Sort::Conflict
                }
            }

            // Group & Pairing operators
            CryptoLang::Gen => Sort::Group,
            CryptoLang::GId => Sort::GroupId,
            CryptoLang::GInv(a) => {
                let sa = child_sort(a);
                if sa == Sort::GroupGT {
                    Sort::GroupGT
                } else if sa == Sort::GroupId {
                    Sort::GroupId
                } else {
                    Sort::Group.join(sa)
                }
            }
            CryptoLang::GMul([a, b]) => {
                let sa = child_sort(a);
                let sb = child_sort(b);
                if sa == Sort::GroupId && sb == Sort::GroupId {
                    Sort::GroupId
                } else if sa == Sort::GroupGT || sb == Sort::GroupGT {
                    if sa.is_compatible(Sort::GroupGT) && sb.is_compatible(Sort::GroupGT) {
                        Sort::GroupGT
                    } else {
                        Sort::Conflict
                    }
                } else {
                    Sort::Group.join(sa).join(sb)
                }
            }
            CryptoLang::Pairing([a, b]) => {
                let sa = child_sort(a);
                let sb = child_sort(b);
                // Bilinear pairing e: G1 x G2 -> GT strictly rejects GT inputs (no multilinear nesting).
                if sa.is_compatible(Sort::Group) && sb.is_compatible(Sort::Group) {
                    Sort::GroupGT
                } else {
                    Sort::Conflict
                }
            }
            CryptoLang::ElGamalDec([_, c])
            | CryptoLang::PaillierRerand([_, c, _])
            | CryptoLang::ElGamalRerand([_, c, _])
            | CryptoLang::GmRerand([_, c, _]) => Sort::Group.join(child_sort(c)),
            CryptoLang::PedersenCommit([m, r]) => {
                let sm = Sort::ZMod.join(child_sort(m));
                let sr = Sort::ZMod.join(child_sort(r));
                if sm == Sort::ZMod && sr == Sort::ZMod {
                    Sort::Group
                } else {
                    Sort::Conflict
                }
            }
            CryptoLang::GExp([base, exp]) => {
                let bs = child_sort(base);
                let exp_s = Sort::ZMod.join(child_sort(exp));
                if exp_s != Sort::ZMod {
                    Sort::Conflict
                } else if bs == Sort::GroupGT {
                    Sort::GroupGT
                } else if bs.is_compatible(Sort::Group) {
                    Sort::Group
                } else {
                    Sort::Conflict
                }
            }
            CryptoLang::AgmRep([g1, a1, g2, a2]) => {
                let sg = Sort::Group.join(child_sort(g1)).join(child_sort(g2));
                let sa = Sort::ZMod.join(child_sort(a1)).join(child_sort(a2));
                if sg == Sort::Group && sa == Sort::ZMod {
                    Sort::Group
                } else {
                    Sort::Conflict
                }
            }
            CryptoLang::AgmPairCheck([g1, g2, p, q]) => {
                let sg = Sort::Group.join(child_sort(g1)).join(child_sort(g2));
                let sa = Sort::ZMod.join(child_sort(p)).join(child_sort(q));
                if sg == Sort::Group && sa == Sort::ZMod {
                    Sort::Group
                } else {
                    Sort::Conflict
                }
            }
            CryptoLang::HcoeffAdv(_) | CryptoLang::PrBad(_) | CryptoLang::GoodRatio(_) => Sort::ZMod,

            // Distribution operators
            CryptoLang::Sample(_)
            | CryptoLang::Uniform
            | CryptoLang::UniformZq
            | CryptoLang::UniformZqStar
            | CryptoLang::DeadSample(_)
            | CryptoLang::Seq(_) => Sort::Dist,

            // Package / Oracle operators
            CryptoLang::IdPkg
            | CryptoLang::RO(_)
            | CryptoLang::LazyRO(_)
            | CryptoLang::EagerRO(_)
            | CryptoLang::Presample(_)
            | CryptoLang::IndepRO(_)
            | CryptoLang::RoRepeat(_)
            | CryptoLang::RoDomSep(_) => Sort::Pkg,
            CryptoLang::Comp([a, b])
            | CryptoLang::PkgSeq([a, b])
            | CryptoLang::Par([a, b])
            | CryptoLang::Hybrid([a, b])
            | CryptoLang::Inline([a, b]) => Sort::Pkg.join(child_sort(a)).join(child_sort(b)),

            CryptoLang::BvLit(_) => Sort::BitVec,
            // Polymorphic literals, pairs, TDP, AEAD, KEM, FO, PRF/PRG, frames/games/oracles, and bare variables
            CryptoLang::Zero
            | CryptoLang::One
            | CryptoLang::Const(_)
            | CryptoLang::Pair(_)
            | CryptoLang::TdpEval(_)
            | CryptoLang::TdpInv(_)
            | CryptoLang::AeadEnc(_)
            | CryptoLang::AeadDec(_)
            | CryptoLang::Bot
            | CryptoLang::KemEncaps(_)
            | CryptoLang::KemDecaps(_)
            | CryptoLang::KemSs(_)
            | CryptoLang::KemImplicitReject(_)
            | CryptoLang::FoEnc(_)
            | CryptoLang::FoDerandEnc(_)
            | CryptoLang::PrfStretch(_)
            | CryptoLang::PrgStretch(_)
            | CryptoLang::FrameBind(_)
            | CryptoLang::FreshFrame(_)
            | CryptoLang::UnusedFrame(_)
            | CryptoLang::TablePut(_)
            | CryptoLang::RoCommit(_)
            | CryptoLang::PresampleVal(_)
            | CryptoLang::TapeRead(_)
            | CryptoLang::TapeNext(_)
            | CryptoLang::TapeStep(_)
            | CryptoLang::RoReprogram(_)
            | CryptoLang::RoLookup(_)
            | CryptoLang::ItreeReject(_)
            | CryptoLang::ItreeBranch(_)
            | CryptoLang::UniformFilt(_)
            | CryptoLang::GameLet(_)
            | CryptoLang::GameRename(_)
            | CryptoLang::EffectBind(_)
            | CryptoLang::EmEnc(_)
            | CryptoLang::PermEval(_)
            | CryptoLang::CbcBlock(_)
            | CryptoLang::BcEval(_)
            | CryptoLang::SpongeAbsorb(_)
            | CryptoLang::ChopMd(_)
            | CryptoLang::Chop(_)
            | CryptoLang::MdComp(_)
            | CryptoLang::SimPerm(_)
            | CryptoLang::LazyPerm(_)
            | CryptoLang::KzgOpen(_)
            | CryptoLang::KzgPair(_)
            | CryptoLang::GgmEncode(_)
            | CryptoLang::GgmHandle(_)
            | CryptoLang::OpaqueCall(_)
            | CryptoLang::OpaqueArgs(_)
            | CryptoLang::OpaqueNil => Sort::Unknown,
            CryptoLang::Symbol(sym) => {
                if parse_dist_token(sym.as_str()).is_some() {
                    Sort::Dist
                } else if let Some(d) = parse_var_type_tag(sym.as_str())
                    .or_else(|| parse_typed_literal(sym.as_str()))
                {
                    d.sort()
                } else {
                    Sort::Unknown
                }
            }
        }
    }
}

impl Analysis<CryptoLang> for CryptoAnalysis {
    type Data = CryptoData;

    fn make(egraph: &EGraph<CryptoLang, Self>, enode: &CryptoLang) -> Self::Data {
        let d = |id: &Id| &egraph[*id].data;
        let sort = Self::infer_node_sort(enode, |id| {
            let cd = d(id);
            // Polymorphic numeric literals (0, 1, Const) may legitimately inhabit both
            // BitVec and ZMod e-classes in a shared multi-stratum e-graph.
            if cd.constant.is_some() && !cd.const_conflict && cd.sort == Sort::Conflict {
                Sort::Unknown
            } else if matches!(
                enode,
                CryptoLang::Pairing(_)
                    | CryptoLang::GMul(_)
                    | CryptoLang::GInv(_)
                    | CryptoLang::GExp(_)
            ) && matches!(cd.sort, Sort::GroupGT | Sort::Conflict)
                && egraph[*id].nodes.iter().any(|n| matches!(n, CryptoLang::GId))
            {
                if matches!(enode, CryptoLang::Pairing(_)) {
                    Sort::GroupId
                } else if cd.sort == Sort::Conflict {
                    Sort::GroupId
                } else {
                    cd.sort
                }
            } else {
                cd.sort
            }
        });
        let equal_bitvec = |ids: &[Id]| -> Option<DomainType> {
            let mut out: Option<DomainType> = None;
            for id in ids {
                let dom = d(id).domain?;
                match (out, dom) {
                    (None, DomainType::BitVec(n)) => out = Some(DomainType::BitVec(n)),
                    (Some(DomainType::BitVec(n1)), DomainType::BitVec(n2)) if n1 == n2 => {}
                    _ => return None,
                }
            }
            out
        };
        let equal_zmod = |ids: &[Id]| -> Option<DomainType> {
            let mut out: Option<DomainType> = None;
            for id in ids {
                let dom = d(id).domain?;
                let q = match dom {
                    DomainType::ZMod(q) | DomainType::ZqStar(q) => q,
                    _ => return None,
                };
                match out {
                    None => out = Some(DomainType::ZMod(q)),
                    Some(DomainType::ZMod(q1)) if q1 == q => {}
                    _ => return None,
                }
            }
            out
        };
        let const_u64 = |id: &Id| -> Option<u64> {
            let data = d(id);
            data.constant.and_then(|c| u64::try_from(c).ok())
        };
        let inferred_domain = match enode {
            CryptoLang::Symbol(sym) => parse_var_type_tag(sym.as_str())
                .or_else(|| parse_typed_literal(sym.as_str())),
            CryptoLang::BvLit([w_id, _]) => const_u64(w_id)
                .filter(|w| *w > 0)
                .map(|w| DomainType::BitVec(DomainSize::Concrete(w))),
            CryptoLang::Xor([a, b])
            | CryptoLang::And([a, b])
            | CryptoLang::Or([a, b])
            | CryptoLang::BAdd([a, b])
            | CryptoLang::BSub([a, b])
            | CryptoLang::BMul([a, b])
            | CryptoLang::GlBit([a, b]) => equal_bitvec(&[*a, *b]),
            CryptoLang::BNot(a) | CryptoLang::BNeg(a) => equal_bitvec(&[*a]),
            CryptoLang::Add([a, b])
            | CryptoLang::Sub([a, b])
            | CryptoLang::Mul([a, b])
            | CryptoLang::Mod([a, b]) => equal_zmod(&[*a, *b]),
            CryptoLang::Neg(a) | CryptoLang::Inv(a) | CryptoLang::Ntt(a) | CryptoLang::Intt(a) => {
                equal_zmod(&[*a])
            }
            _ => None,
        };

        let has_effect = crate::relational::is_effectful_node(enode)
            || enode.children().iter().any(|c| d(c).has_effect)
            || matches!(
                enode,
                CryptoLang::Symbol(sym) if egraph.analysis.facts.impure_exprs.contains(sym.as_str())
            );

        match enode {
            CryptoLang::Zero => CryptoData {
                constant: Some(0),
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::One => CryptoData {
                constant: Some(1),
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::Const(c) => CryptoData {
                constant: Some(*c),
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::Gen | CryptoLang::GId | CryptoLang::IdPkg => CryptoData {
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::Uniform | CryptoLang::UniformZq | CryptoLang::UniformZqStar => CryptoData {
                is_uniform: true,
                has_effect,
                sort,
                ..CryptoData::default()
            },
            CryptoLang::Symbol(sym) => {
                let mut free_vars = BTreeSet::new();
                free_vars.insert(*sym);
                let mut var_counts = BTreeMap::new();
                var_counts.insert(*sym, 1);
                let has_secret_escape = sym.as_str().starts_with("secret_");
                CryptoData {
                    symbol: Some(*sym),
                    free_vars,
                    var_counts,
                    has_secret_escape,
                    has_effect,
                    domain_tags: BTreeSet::new(),
                    constant: None,
                    const_conflict: false,
                    is_uniform: parse_dist_token(sym.as_str()).is_some(),
                    sort,
                    domain: inferred_domain,
                }
            }
            CryptoLang::Sample([var, dist, body])
            | CryptoLang::FrameBind([var, dist, body])
            | CryptoLang::GameLet([var, dist, body])
            | CryptoLang::EffectBind([var, dist, body]) => {
                let dist_d = d(dist);
                let body_d = d(body);
                let mut free_vars = body_d.free_vars.clone();
                let mut var_counts = body_d.var_counts.clone();
                // Remove binder variable from body scope only (dist is evaluated in outer scope).
                if let Some(binder) = d(var).symbol {
                    free_vars.remove(&binder);
                    var_counts.remove(&binder);
                }
                free_vars = Self::union_sets(&free_vars, &dist_d.free_vars);
                var_counts = Self::add_counts(&var_counts, &dist_d.var_counts);
                let domain_tags = Self::union_sets(&dist_d.domain_tags, &body_d.domain_tags);
                let has_secret_escape = dist_d.has_secret_escape || body_d.has_secret_escape;
                CryptoData {
                    symbol: None,
                    free_vars,
                    var_counts,
                    has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
            CryptoLang::DeadSample(body) => {
                let mut out = d(body).clone();
                out.has_effect = has_effect;
                out.sort = sort;
                out
            }
            CryptoLang::RO([tag, x])
            | CryptoLang::LazyRO([tag, x])
            | CryptoLang::EagerRO([tag, x])
            | CryptoLang::Presample([tag, x])
            | CryptoLang::RoRepeat([tag, x]) => {
                let td = d(tag);
                let xd = d(x);
                let mut domain_tags = Self::union_sets(&td.domain_tags, &xd.domain_tags);
                if let Some(tsym) = td.symbol {
                    domain_tags.insert(tsym);
                }
                CryptoData {
                    symbol: None,
                    free_vars: Self::union_sets(&td.free_vars, &xd.free_vars),
                    var_counts: Self::add_counts(&td.var_counts, &xd.var_counts),
                    has_secret_escape: td.has_secret_escape || xd.has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
            CryptoLang::IndepRO([t1, t2]) => {
                let d1 = d(t1);
                let d2 = d(t2);
                let mut domain_tags = Self::union_sets(&d1.domain_tags, &d2.domain_tags);
                if let Some(s1) = d1.symbol {
                    domain_tags.insert(s1);
                }
                if let Some(s2) = d2.symbol {
                    domain_tags.insert(s2);
                }
                CryptoData {
                    symbol: None,
                    free_vars: Self::union_sets(&d1.free_vars, &d2.free_vars),
                    var_counts: Self::add_counts(&d1.var_counts, &d2.var_counts),
                    has_secret_escape: d1.has_secret_escape || d2.has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
            CryptoLang::GExp([base, exp]) => {
                let bd = d(base);
                let ed = d(exp);
                let domain_tags = Self::union_sets(&bd.domain_tags, &ed.domain_tags);
                // Exponentiating a secret hides it (only base exposure escapes).
                let has_secret_escape = bd.has_secret_escape;
                CryptoData {
                    symbol: None,
                    free_vars: Self::union_sets(&bd.free_vars, &ed.free_vars),
                    var_counts: Self::add_counts(&bd.var_counts, &ed.var_counts),
                    has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
            other => {
                let mut free_vars = BTreeSet::new();
                let mut var_counts = BTreeMap::new();
                let mut domain_tags = BTreeSet::new();
                let mut has_secret_escape = false;
                for child in other.children() {
                    let cd = d(child);
                    free_vars.extend(cd.free_vars.iter().copied());
                    for (sym, count) in &cd.var_counts {
                        *var_counts.entry(*sym).or_insert(0) += *count;
                    }
                    domain_tags.extend(cd.domain_tags.iter().copied());
                    has_secret_escape |= cd.has_secret_escape;
                }
                CryptoData {
                    symbol: None,
                    free_vars,
                    var_counts,
                    has_secret_escape,
                    has_effect,
                    domain_tags,
                    constant: None,
                    const_conflict: false,
                    is_uniform: false,
                    sort,
                    domain: inferred_domain,
                }
            }
        }
    }

    fn merge(&mut self, to: &mut Self::Data, from: Self::Data) -> DidMerge {
        let merged = Self::merge_data(to, &from);
        let did_to = merged != *to;
        let did_from = merged != from;
        *to = merged;
        DidMerge(did_to, did_from)
    }
}

/// Infer the cryptographic `Sort` of a concrete `RecExpr<CryptoLang>` subtree bottom-up.
pub fn infer_subtree_sort(expr: &RecExpr<CryptoLang>, id: Id) -> Sort {
    CryptoAnalysis::infer_node_sort(&expr[id], |cid| infer_subtree_sort(expr, *cid))
}

/// Infer a concrete typed domain (bit width / modulus) for a subtree; `None` when unknown.
pub fn infer_subtree_domain(expr: &RecExpr<CryptoLang>, id: Id) -> Option<DomainType> {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            parse_var_type_tag(sym.as_str()).or_else(|| parse_typed_literal(sym.as_str()))
        }
        CryptoLang::BvLit([w_id, _]) => match &expr[*w_id] {
            CryptoLang::Const(n) if *n > 0 => {
                Some(DomainType::BitVec(DomainSize::Concrete(*n as u64)))
            }
            CryptoLang::Zero => None,
            CryptoLang::One => Some(DomainType::BitVec(DomainSize::Concrete(1))),
            CryptoLang::Symbol(s) => {
                parse_positive_decimal_u64(s.as_str()).map(|n| DomainType::BitVec(DomainSize::Concrete(n)))
            }
            _ => None,
        },
        CryptoLang::Xor([a, b])
        | CryptoLang::And([a, b])
        | CryptoLang::Or([a, b])
        | CryptoLang::BAdd([a, b])
        | CryptoLang::BSub([a, b])
        | CryptoLang::BMul([a, b])
        | CryptoLang::GlBit([a, b]) => {
            let da = infer_subtree_domain(expr, *a)?;
            let db = infer_subtree_domain(expr, *b)?;
            (da == db && da.is_bitvec()).then_some(da)
        }
        CryptoLang::BNot(a) | CryptoLang::BNeg(a) => {
            let da = infer_subtree_domain(expr, *a)?;
            da.is_bitvec().then_some(da)
        }
        CryptoLang::Add([a, b])
        | CryptoLang::Sub([a, b])
        | CryptoLang::Mul([a, b])
        | CryptoLang::Mod([a, b]) => {
            let da = infer_subtree_domain(expr, *a)?;
            let db = infer_subtree_domain(expr, *b)?;
            (da == db && da.is_zmod()).then_some(da)
        }
        CryptoLang::Neg(a) | CryptoLang::Inv(a) | CryptoLang::Ntt(a) | CryptoLang::Intt(a) => {
            let da = infer_subtree_domain(expr, *a)?;
            da.is_zmod().then_some(da)
        }
        _ => None,
    }
}

/// Extract the typed uniform domain from a distribution expression node.
pub fn infer_dist_domain(expr: &RecExpr<CryptoLang>, id: Id) -> Option<DomainType> {
    match &expr[id] {
        CryptoLang::Symbol(sym) => parse_dist_token(sym.as_str()),
        CryptoLang::Uniform => None,
        CryptoLang::UniformZq => None,
        CryptoLang::UniformZqStar => None,
        _ => None,
    }
}

/// Parse an s-expression string into a `RecExpr<CryptoLang>`.
pub fn parse_expr(s: &str) -> Result<RecExpr<CryptoLang>, String> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Err("empty s-expression".to_string());
    }
    trimmed
        .parse::<RecExpr<CryptoLang>>()
        .map_err(|e| format!("failed to parse CryptoLang s-expression '{trimmed}': {e}"))
}

/// Extract the root node ID of a non-empty `RecExpr`.
pub fn root_id(expr: &RecExpr<CryptoLang>) -> Id {
    Id::from(expr.as_ref().len() - 1)
}

/// Compute exact free variables of a concrete `RecExpr<CryptoLang>`.
pub fn recexpr_free_vars(expr: &RecExpr<CryptoLang>) -> BTreeSet<Symbol> {
    let mut out = BTreeSet::new();
    let mut bound = BTreeMap::<Symbol, usize>::new();
    collect_free_vars(expr, root_id(expr), &mut bound, &mut out);
    out
}

fn collect_free_vars(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    bound: &mut BTreeMap<Symbol, usize>,
    out: &mut BTreeSet<Symbol>,
) {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            if bound.get(sym).copied().unwrap_or(0) == 0 {
                out.insert(*sym);
            }
        }
        CryptoLang::Sample([var, dist, body])
        | CryptoLang::FrameBind([var, dist, body])
        | CryptoLang::GameLet([var, dist, body])
        | CryptoLang::EffectBind([var, dist, body]) => {
            // `dist` is evaluated in the outer scope.
            collect_free_vars(expr, *dist, bound, out);
            if let CryptoLang::Symbol(binder) = expr[*var] {
                *bound.entry(binder).or_insert(0) += 1;
                collect_free_vars(expr, *body, bound, out);
                if let Some(c) = bound.get_mut(&binder) {
                    *c -= 1;
                    if *c == 0 {
                        bound.remove(&binder);
                    }
                }
            } else {
                collect_free_vars(expr, *var, bound, out);
                collect_free_vars(expr, *body, bound, out);
            }
        }
        other => {
            for child in other.children() {
                collect_free_vars(expr, *child, bound, out);
            }
        }
    }
}

/// Compute exact syntactic free-variable multiplicities of a concrete `RecExpr<CryptoLang>`.
pub fn recexpr_var_counts(expr: &RecExpr<CryptoLang>) -> BTreeMap<Symbol, usize> {
    let mut out = BTreeMap::new();
    let mut bound = BTreeMap::<Symbol, usize>::new();
    collect_var_counts(expr, root_id(expr), &mut bound, &mut out);
    out
}

fn collect_var_counts(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    bound: &mut BTreeMap<Symbol, usize>,
    out: &mut BTreeMap<Symbol, usize>,
) {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            if bound.get(sym).copied().unwrap_or(0) == 0 {
                *out.entry(*sym).or_insert(0) += 1;
            }
        }
        CryptoLang::Sample([var, dist, body])
        | CryptoLang::FrameBind([var, dist, body])
        | CryptoLang::GameLet([var, dist, body])
        | CryptoLang::EffectBind([var, dist, body]) => {
            collect_var_counts(expr, *dist, bound, out);
            if let CryptoLang::Symbol(binder) = expr[*var] {
                *bound.entry(binder).or_insert(0) += 1;
                collect_var_counts(expr, *body, bound, out);
                if let Some(c) = bound.get_mut(&binder) {
                    *c -= 1;
                    if *c == 0 {
                        bound.remove(&binder);
                    }
                }
            } else {
                collect_var_counts(expr, *var, bound, out);
                collect_var_counts(expr, *body, bound, out);
            }
        }
        other => {
            for child in other.children() {
                collect_var_counts(expr, *child, bound, out);
            }
        }
    }
}

/// Compute exact free-variable multiplicities in a subtree `id` of `expr`.
pub fn subtree_var_counts(expr: &RecExpr<CryptoLang>, id: Id) -> BTreeMap<Symbol, usize> {
    let mut out = BTreeMap::new();
    let mut bound = BTreeMap::new();
    collect_var_counts(expr, id, &mut bound, &mut out);
    out
}

/// Compute exact free variables in a subtree `id` of `expr`.
pub fn subtree_free_vars(expr: &RecExpr<CryptoLang>, id: Id) -> BTreeSet<Symbol> {
    let mut out = BTreeSet::new();
    let mut bound = BTreeMap::new();
    collect_free_vars(expr, id, &mut bound, &mut out);
    out
}

/// Pick a binder prefix that cannot collide with any free variable in `expr`.
fn choose_fresh_prefix(expr: &RecExpr<CryptoLang>) -> String {
    let fvs = recexpr_free_vars(expr);
    let mut prefix = "__b".to_string();
    while fvs.iter().any(|s| s.as_str().starts_with(&prefix)) {
        prefix.push('_');
    }
    prefix
}

/// De Bruijn alpha-normalization: canonically renames every bound variable in `(sample v dist body)`
/// to `__b0`, `__b1`, ... (choosing extra underscores if needed to avoid colliding with free vars).
/// Two expressions are alpha-equivalent iff their `alpha_normalize` outputs are structurally equal.
pub fn alpha_normalize(expr: &RecExpr<CryptoLang>) -> RecExpr<CryptoLang> {
    let prefix = choose_fresh_prefix(expr);
    let mut out = RecExpr::default();
    let mut env: Vec<(Symbol, Symbol)> = Vec::new();
    alpha_norm_rec(expr, root_id(expr), 0, &prefix, &mut env, &mut out);
    out
}

fn alpha_norm_rec(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    depth: usize,
    prefix: &str,
    env: &mut Vec<(Symbol, Symbol)>,
    out: &mut RecExpr<CryptoLang>,
) -> Id {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            let mapped = env
                .iter()
                .rev()
                .find(|(orig, _)| orig == sym)
                .map(|(_, canon)| *canon)
                .unwrap_or(*sym);
            out.add(CryptoLang::Symbol(mapped))
        }
        CryptoLang::Sample([var, dist, body])
        | CryptoLang::FrameBind([var, dist, body])
        | CryptoLang::GameLet([var, dist, body])
        | CryptoLang::EffectBind([var, dist, body]) => {
            let rebuild = |v_id: Id, d_id: Id, b_id: Id| match &expr[id] {
                CryptoLang::Sample(_) => CryptoLang::Sample([v_id, d_id, b_id]),
                CryptoLang::FrameBind(_) => CryptoLang::FrameBind([v_id, d_id, b_id]),
                CryptoLang::GameLet(_) => CryptoLang::GameLet([v_id, d_id, b_id]),
                CryptoLang::EffectBind(_) => CryptoLang::EffectBind([v_id, d_id, b_id]),
                _ => unreachable!(),
            };
            // Normalize `dist` under the outer environment (before binding `var`).
            let dist_id = alpha_norm_rec(expr, *dist, depth, prefix, env, out);
            if let CryptoLang::Symbol(orig_var) = expr[*var] {
                let suffix = orig_var
                    .as_str()
                    .rfind("$t$")
                    .map(|idx| &orig_var.as_str()[idx..])
                    .unwrap_or("");
                let canon_var = Symbol::from(format!("{prefix}{depth}{suffix}"));
                let var_id = out.add(CryptoLang::Symbol(canon_var));
                env.push((orig_var, canon_var));
                let body_id = alpha_norm_rec(expr, *body, depth + 1, prefix, env, out);
                env.pop();
                out.add(rebuild(var_id, dist_id, body_id))
            } else {
                let var_id = alpha_norm_rec(expr, *var, depth, prefix, env, out);
                let body_id = alpha_norm_rec(expr, *body, depth, prefix, env, out);
                out.add(rebuild(var_id, dist_id, body_id))
            }
        }
        node => {
            let cloned = node.clone().map_children(|c| alpha_norm_rec(expr, c, depth, prefix, env, out));
            out.add(cloned)
        }
    }
}

/// Check exact capture-avoiding alpha-equivalence between two `CryptoLang` expressions.
pub fn alpha_equiv(a: &RecExpr<CryptoLang>, b: &RecExpr<CryptoLang>) -> bool {
    let na = alpha_normalize(a);
    let nb = alpha_normalize(b);
    na.to_string() == nb.to_string()
}

/// Extract the subtree rooted at `id` into a standalone `RecExpr<CryptoLang>`.
pub fn extract_subtree(expr: &RecExpr<CryptoLang>, id: Id) -> RecExpr<CryptoLang> {
    let mut out = RecExpr::default();
    copy_subtree(expr, id, &mut out);
    out
}

fn copy_subtree(expr: &RecExpr<CryptoLang>, id: Id, out: &mut RecExpr<CryptoLang>) -> Id {
    let cloned = expr[id].clone().map_children(|c| copy_subtree(expr, c, out));
    out.add(cloned)
}

/// Collect distinct bound variable names in order of first appearance (for alpha-renaming checks).
pub fn bound_var_names(expr: &RecExpr<CryptoLang>) -> Vec<Symbol> {
    let mut out = Vec::new();
    collect_bound_names(expr, root_id(expr), &mut out);
    out
}

fn collect_bound_names(expr: &RecExpr<CryptoLang>, id: Id, out: &mut Vec<Symbol>) {
    match &expr[id] {
        CryptoLang::Sample([var, dist, body])
        | CryptoLang::FrameBind([var, dist, body])
        | CryptoLang::GameLet([var, dist, body])
        | CryptoLang::EffectBind([var, dist, body]) => {
            collect_bound_names(expr, *dist, out);
            if let CryptoLang::Symbol(sym) = expr[*var] {
                if !out.contains(&sym) {
                    out.push(sym);
                }
            }
            collect_bound_names(expr, *body, out);
        }
        other => {
            for child in other.children() {
                collect_bound_names(expr, *child, out);
            }
        }
    }
}

/// Rename bound variables of `expr` positionally according to `mapping` (preserving free vars).
pub fn rename_bound_vars(expr: &RecExpr<CryptoLang>, target_names: &[Symbol]) -> RecExpr<CryptoLang> {
    let mut out = RecExpr::default();
    let mut env: Vec<(Symbol, Symbol)> = Vec::new();
    let mut next_idx = 0usize;
    rename_bound_rec(expr, root_id(expr), target_names, &mut next_idx, &mut env, &mut out);
    out
}

fn rename_bound_rec(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    target_names: &[Symbol],
    next_idx: &mut usize,
    env: &mut Vec<(Symbol, Symbol)>,
    out: &mut RecExpr<CryptoLang>,
) -> Id {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            let mapped = env
                .iter()
                .rev()
                .find(|(orig, _)| orig == sym)
                .map(|(_, canon)| *canon)
                .unwrap_or(*sym);
            out.add(CryptoLang::Symbol(mapped))
        }
        CryptoLang::Sample([var, dist, body])
        | CryptoLang::FrameBind([var, dist, body])
        | CryptoLang::GameLet([var, dist, body])
        | CryptoLang::EffectBind([var, dist, body]) => {
            let rebuild = |v_id: Id, d_id: Id, b_id: Id| match &expr[id] {
                CryptoLang::Sample(_) => CryptoLang::Sample([v_id, d_id, b_id]),
                CryptoLang::FrameBind(_) => CryptoLang::FrameBind([v_id, d_id, b_id]),
                CryptoLang::GameLet(_) => CryptoLang::GameLet([v_id, d_id, b_id]),
                CryptoLang::EffectBind(_) => CryptoLang::EffectBind([v_id, d_id, b_id]),
                _ => unreachable!(),
            };
            let dist_id = rename_bound_rec(expr, *dist, target_names, next_idx, env, out);
            if let CryptoLang::Symbol(orig_var) = expr[*var] {
                let new_var = target_names.get(*next_idx).copied().unwrap_or(orig_var);
                *next_idx += 1;
                let var_id = out.add(CryptoLang::Symbol(new_var));
                env.push((orig_var, new_var));
                let body_id = rename_bound_rec(expr, *body, target_names, next_idx, env, out);
                env.pop();
                out.add(rebuild(var_id, dist_id, body_id))
            } else {
                let var_id = rename_bound_rec(expr, *var, target_names, next_idx, env, out);
                let body_id = rename_bound_rec(expr, *body, target_names, next_idx, env, out);
                out.add(rebuild(var_id, dist_id, body_id))
            }
        }
        node => {
            let cloned = node
                .clone()
                .map_children(|c| rename_bound_rec(expr, c, target_names, next_idx, env, out));
            out.add(cloned)
        }
    }
}
