use std::cmp::Ordering;
use std::collections::BTreeMap;

// ============================================================================
// Monomial with Graded Reverse Lexicographic (`grevlex`) Order
// ============================================================================

/// Sparse monomial mapping variable names to positive exponents.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Monomial(pub BTreeMap<String, u32>);

impl Monomial {
    pub fn one() -> Self {
        Self(BTreeMap::new())
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut m = BTreeMap::new();
        m.insert(name.into(), 1);
        Self(m)
    }

    pub fn var_pow(name: impl Into<String>, exp: u32) -> Self {
        let mut m = BTreeMap::new();
        if exp > 0 {
            m.insert(name.into(), exp);
        }
        Self(m)
    }

    pub fn from_map(map: BTreeMap<String, u32>) -> Self {
        Self(map.into_iter().filter(|(_, e)| *e > 0).collect())
    }

    pub fn is_one(&self) -> bool {
        self.0.is_empty()
    }

    pub fn total_degree(&self) -> u32 {
        self.0.values().copied().sum()
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut out = self.0.clone();
        for (v, &e) in &other.0 {
            *out.entry(v.clone()).or_insert(0) += e;
        }
        Self(out)
    }

    pub fn lcm(&self, other: &Self) -> Self {
        let mut out = self.0.clone();
        for (v, &e) in &other.0 {
            out.entry(v.clone())
                .and_modify(|cur| {
                    if e > *cur {
                        *cur = e;
                    }
                })
                .or_insert(e);
        }
        Self(out)
    }

    /// Returns `true` iff `self` divides `other`.
    pub fn divides(&self, other: &Self) -> bool {
        self.0
            .iter()
            .all(|(v, &e)| other.0.get(v).copied().unwrap_or(0) >= e)
    }

    /// Exact quotient `self / divisor`, or `None` if `divisor` does not divide `self`.
    pub fn div_exact(&self, divisor: &Self) -> Option<Self> {
        if !divisor.divides(self) {
            return None;
        }
        let mut out = self.0.clone();
        for (v, &e) in &divisor.0 {
            let cur = out.get_mut(v)?;
            *cur -= e;
            if *cur == 0 {
                out.remove(v);
            }
        }
        Some(Self(out))
    }

    /// Returns `true` iff `self` and `other` share no variables (`gcd == 1`).
    pub fn is_coprime(&self, other: &Self) -> bool {
        self.0.keys().all(|v| !other.0.contains_key(v))
    }
}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Graded reverse lexicographic (`grevlex`) monomial ordering:
/// 1. Higher total degree is greater.
/// 2. On ties, scan variables from lexicographically largest to smallest;
///    the first variable where exponents differ has the *smaller* exponent
///    win (be greater).
impl Ord for Monomial {
    fn cmp(&self, other: &Self) -> Ordering {
        let deg_cmp = self.total_degree().cmp(&other.total_degree());
        if deg_cmp != Ordering::Equal {
            return deg_cmp;
        }
        let mut it_a = self.0.iter().rev().peekable();
        let mut it_b = other.0.iter().rev().peekable();
        loop {
            match (it_a.peek(), it_b.peek()) {
                (None, None) => return Ordering::Equal,
                (Some(_), None) => {
                    // `self` has a positive exponent on a variable where `other` has 0.
                    // In grevlex, smaller exponent (0) is GREATER => self < other.
                    return Ordering::Less;
                }
                (None, Some(_)) => {
                    return Ordering::Greater;
                }
                (Some(&(va, &ea)), Some(&(vb, &eb))) => match va.cmp(vb) {
                    Ordering::Greater => {
                        // `va` is larger than any remaining var in `other`, so `other` has 0.
                        return Ordering::Less;
                    }
                    Ordering::Less => {
                        return Ordering::Greater;
                    }
                    Ordering::Equal => {
                        if ea != eb {
                            // Smaller exponent is greater in grevlex.
                            return eb.cmp(&ea);
                        }
                        it_a.next();
                        it_b.next();
                    }
                },
            }
        }
    }
}
