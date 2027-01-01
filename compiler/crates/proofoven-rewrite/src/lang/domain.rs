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

pub(super) fn parse_positive_decimal_u64(s: &str) -> Option<u64> {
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
