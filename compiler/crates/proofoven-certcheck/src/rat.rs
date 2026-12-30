//! Exact arbitrary-precision non-negative rational arithmetic (`NonNegRat`) and
//! linear symbolic advantage bounds (`RatBound`), mirroring `ProofOven.Kernel.HopProof`.

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
use serde::de::{self, MapAccess, Visitor};
use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;

/// Maximum raw decimal digit count accepted during JSON deserialization before
/// `CheckLimits::max_rat_bits` is applied (prevents OOM during JSON parsing itself).
const MAX_DESER_DECIMAL_DIGITS: usize = 20_000;

/// Error returned by exact rational operations or limit checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RatError {
    ZeroDenominator,
    BitWidthExceeded { actual_bits: u64, max_bits: u64 },
}

impl fmt::Display for RatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RatError::ZeroDenominator => write!(f, "rational denominator must be strictly positive"),
            RatError::BitWidthExceeded {
                actual_bits,
                max_bits,
            } => write!(
                f,
                "rational bit width {} exceeds limit {}",
                actual_bits, max_bits
            ),
        }
    }
}

impl std::error::Error for RatError {}

/// Exact arbitrary-precision non-negative rational `num / den`.
///
/// Invariants:
/// - `den > 0`
/// - `gcd(num, den) == 1`
/// - When `num == 0`, `den == 1`
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NonNegRat {
    num: BigUint,
    den: BigUint,
}

impl NonNegRat {
    /// Exact rational `0 / 1`.
    pub fn zero() -> Self {
        Self {
            num: BigUint::zero(),
            den: BigUint::one(),
        }
    }

    /// Exact rational `1 / 1`.
    pub fn one() -> Self {
        Self {
            num: BigUint::one(),
            den: BigUint::one(),
        }
    }

    /// Construct an integer rational `n / 1`.
    pub fn from_u64(n: u64) -> Self {
        Self {
            num: BigUint::from(n),
            den: BigUint::one(),
        }
    }

    /// Construct a reduced `NonNegRat` from `u64` numerator and denominator.
    pub fn from_u64_ratio(num: u64, den: u64) -> Result<Self, RatError> {
        Self::new(BigUint::from(num), BigUint::from(den))
    }

    /// Construct a canonically reduced `NonNegRat`, rejecting `den == 0`.
    pub fn new(num: BigUint, den: BigUint) -> Result<Self, RatError> {
        if den.is_zero() {
            return Err(RatError::ZeroDenominator);
        }
        if num.is_zero() {
            return Ok(Self::zero());
        }
        let g = num.gcd(&den);
        if g.is_one() {
            Ok(Self { num, den })
        } else {
            Ok(Self {
                num: num / &g,
                den: den / g,
            })
        }
    }

    /// Construct a canonically reduced `NonNegRat` while enforcing `max_bits`.
    pub fn new_bounded(num: BigUint, den: BigUint, max_bits: u64) -> Result<Self, RatError> {
        if den.is_zero() {
            return Err(RatError::ZeroDenominator);
        }
        let raw_bits = num.bits().max(den.bits());
        if raw_bits > max_bits {
            return Err(RatError::BitWidthExceeded {
                actual_bits: raw_bits,
                max_bits,
            });
        }
        let r = Self::new(num, den)?;
        r.check_bits(max_bits)?;
        Ok(r)
    }

    /// Numerator accessor.
    pub fn num(&self) -> &BigUint {
        &self.num
    }

    /// Denominator accessor (always `> 0`).
    pub fn den(&self) -> &BigUint {
        &self.den
    }

    /// Returns `true` iff `self == 0`.
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    /// Returns `true` iff `self > 0`.
    pub fn is_positive(&self) -> bool {
        !self.num.is_zero()
    }

    /// Maximum bit width across numerator and denominator.
    pub fn max_bits(&self) -> u64 {
        self.num.bits().max(self.den.bits())
    }

    /// Check that both numerator and denominator fit within `max_bits`.
    pub fn check_bits(&self, max_bits: u64) -> Result<(), RatError> {
        let actual_bits = self.max_bits();
        if actual_bits > max_bits {
            Err(RatError::BitWidthExceeded {
                actual_bits,
                max_bits,
            })
        } else {
            Ok(())
        }
    }

    /// Exact unbounded addition (canonically reduced).
    pub fn add_exact(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        if self.den == rhs.den {
            let num = &self.num + &rhs.num;
            let g = num.gcd(&self.den);
            return Self {
                num: num / &g,
                den: &self.den / g,
            };
        }
        let g = self.den.gcd(&rhs.den);
        let a_den_red = &self.den / &g;
        let b_den_red = &rhs.den / &g;
        let num = &self.num * &b_den_red + &rhs.num * &a_den_red;
        let g2 = num.gcd(&g);
        let den = a_den_red * &rhs.den;
        if g2.is_one() {
            Self { num, den }
        } else {
            Self {
                num: num / &g2,
                den: den / g2,
            }
        }
    }

    /// Exact unbounded multiplication (canonically reduced).
    pub fn mul_exact(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let g1 = self.num.gcd(&rhs.den);
        let g2 = rhs.num.gcd(&self.den);
        let num = (&self.num / &g1) * (&rhs.num / &g2);
        let den = (&self.den / g2) * (&rhs.den / g1);
        Self { num, den }
    }

    /// Checked exact addition enforcing `max_bits` on inputs and reduced output.
    pub fn checked_add(&self, rhs: &Self, max_bits: u64) -> Result<Self, RatError> {
        self.check_bits(max_bits)?;
        rhs.check_bits(max_bits)?;
        let res = self.add_exact(rhs);
        res.check_bits(max_bits)?;
        Ok(res)
    }

    /// Checked exact multiplication enforcing `max_bits` on inputs and reduced output.
    pub fn checked_mul(&self, rhs: &Self, max_bits: u64) -> Result<Self, RatError> {
        self.check_bits(max_bits)?;
        rhs.check_bits(max_bits)?;
        let res = self.mul_exact(rhs);
        res.check_bits(max_bits)?;
        Ok(res)
    }

    /// Exact order test `self <= other` (`self.num * other.den <= other.num * self.den`).
    pub fn le_rat(&self, other: &Self) -> bool {
        self <= other
    }
}

impl PartialOrd for NonNegRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for NonNegRat {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.den == other.den {
            self.num.cmp(&other.num)
        } else {
            (&self.num * &other.den).cmp(&(&other.num * &self.den))
        }
    }
}

impl fmt::Display for NonNegRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl Serialize for NonNegRat {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut st = serializer.serialize_struct("NonNegRat", 2)?;
        st.serialize_field("num", &self.num.to_str_radix(10))?;
        st.serialize_field("den", &self.den.to_str_radix(10))?;
        st.end()
    }
}

/// Helper accepting either an unsigned JSON integer or a non-negative base-10 digit string.
struct NonNegBigUint(BigUint);

impl<'de> Deserialize<'de> for NonNegBigUint {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct NonNegBigUintVisitor;

        impl<'de> Visitor<'de> for NonNegBigUintVisitor {
            type Value = NonNegBigUint;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a non-negative integer or base-10 unsigned digit string")
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E>
            where
                E: de::Error,
            {
                Ok(NonNegBigUint(BigUint::from(v)))
            }

            fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E>
            where
                E: de::Error,
            {
                if v < 0 {
                    Err(E::custom(format!("negative value {v} rejected for NonNegRat")))
                } else {
                    Ok(NonNegBigUint(BigUint::from(v as u64)))
                }
            }

            fn visit_str<E>(self, s: &str) -> Result<Self::Value, E>
            where
                E: de::Error,
            {
                if s.is_empty() {
                    return Err(E::custom("empty string rejected for NonNegRat"));
                }
                if s.len() > MAX_DESER_DECIMAL_DIGITS {
                    return Err(E::custom("digit string exceeds maximum deserialization size"));
                }
                if !s.bytes().all(|b| b.is_ascii_digit()) {
                    return Err(E::custom(format!(
                        "non-digit or negative string {s:?} rejected for NonNegRat"
                    )));
                }
                BigUint::parse_bytes(s.as_bytes(), 10)
                    .map(NonNegBigUint)
                    .ok_or_else(|| E::custom("failed to parse unsigned integer"))
            }
        }

        deserializer.deserialize_any(NonNegBigUintVisitor)
    }
}

impl<'de> Deserialize<'de> for NonNegRat {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        enum Field {
            Num,
            Den,
        }

        impl<'de> Deserialize<'de> for Field {
            fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
            where
                D: Deserializer<'de>,
            {
                struct FieldVisitor;
                impl<'de> Visitor<'de> for FieldVisitor {
                    type Value = Field;
                    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                        formatter.write_str("`num` or `den`")
                    }
                    fn visit_str<E>(self, value: &str) -> Result<Field, E>
                    where
                        E: de::Error,
                    {
                        match value {
                            "num" => Ok(Field::Num),
                            "den" => Ok(Field::Den),
                            other => Err(de::Error::unknown_field(other, &["num", "den"])),
                        }
                    }
                }
                deserializer.deserialize_identifier(FieldVisitor)
            }
        }

        struct NonNegRatVisitor;

        impl<'de> Visitor<'de> for NonNegRatVisitor {
            type Value = NonNegRat;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("struct NonNegRat with non-negative `num` and positive `den`")
            }

            fn visit_map<V>(self, mut map: V) -> Result<NonNegRat, V::Error>
            where
                V: MapAccess<'de>,
            {
                let mut num: Option<NonNegBigUint> = None;
                let mut den: Option<NonNegBigUint> = None;
                while let Some(key) = map.next_key()? {
                    match key {
                        Field::Num => {
                            if num.is_some() {
                                return Err(de::Error::duplicate_field("num"));
                            }
                            num = Some(map.next_value()?);
                        }
                        Field::Den => {
                            if den.is_some() {
                                return Err(de::Error::duplicate_field("den"));
                            }
                            den = Some(map.next_value()?);
                        }
                    }
                }
                let num = num.ok_or_else(|| de::Error::missing_field("num"))?.0;
                let den = den.ok_or_else(|| de::Error::missing_field("den"))?.0;
                NonNegRat::new(num, den).map_err(de::Error::custom)
            }
        }

        deserializer.deserialize_struct("NonNegRat", &["num", "den"], NonNegRatVisitor)
    }
}

/// Deserialize a `BTreeMap<String, V>` while rejecting any duplicate JSON object keys
/// (`R3-BRG-07`: prevents silent last-key-wins overwrite even if called directly via `serde_json::from_str`).
pub(crate) fn deserialize_no_dup_btreemap<'de, D, V>(
    deserializer: D,
) -> Result<BTreeMap<String, V>, D::Error>
where
    D: Deserializer<'de>,
    V: Deserialize<'de>,
{
    struct NoDupMapVisitor<V>(std::marker::PhantomData<V>);

    impl<'de, V: Deserialize<'de>> Visitor<'de> for NoDupMapVisitor<V> {
        type Value = BTreeMap<String, V>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            formatter.write_str("a JSON object with unique keys")
        }

        fn visit_map<M>(self, mut access: M) -> Result<Self::Value, M::Error>
        where
            M: MapAccess<'de>,
        {
            let mut map = BTreeMap::new();
            while let Some((key, value)) = access.next_entry::<String, V>()? {
                if map.insert(key.clone(), value).is_some() {
                    return Err(de::Error::custom(format!(
                        "duplicate JSON object key `{key}`"
                    )));
                }
            }
            Ok(map)
        }
    }

    deserializer.deserialize_map(NoDupMapVisitor(std::marker::PhantomData))
}

/// Exact non-negative rational + symbolic linear advantage bound:
/// `const_part + ∑_{k} terms[k] * k`, where every symbolic key denotes a non-negative
/// cryptographic advantage or probability term.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RatBound {
    pub const_part: NonNegRat,
    #[serde(default, deserialize_with = "deserialize_no_dup_btreemap")]
    pub terms: BTreeMap<String, NonNegRat>,
}

impl RatBound {
    /// Exact zero bound.
    pub fn zero() -> Self {
        Self {
            const_part: NonNegRat::zero(),
            terms: BTreeMap::new(),
        }
    }

    /// Pure constant rational bound.
    pub fn of_rat(r: NonNegRat) -> Self {
        Self {
            const_part: r,
            terms: BTreeMap::new(),
        }
    }

    /// Single symbolic term bound `coeff * key`.
    pub fn of_term(key: impl Into<String>, coeff: NonNegRat) -> Self {
        let mut terms = BTreeMap::new();
        if !coeff.is_zero() {
            terms.insert(key.into(), coeff);
        }
        Self {
            const_part: NonNegRat::zero(),
            terms,
        }
    }

    /// Exact coefficient of symbolic basis term `key` (returns `0` if absent).
    pub fn coeff_of(&self, key: &str) -> NonNegRat {
        self.terms
            .get(key)
            .cloned()
            .unwrap_or_else(NonNegRat::zero)
    }

    /// Returns `true` iff `const_part == 0` and all symbolic coefficients are `0`.
    pub fn is_zero(&self) -> bool {
        self.const_part.is_zero() && self.terms.values().all(NonNegRat::is_zero)
    }

    /// Remove explicit zero-coefficient symbolic entries for canonical representation.
    pub fn canonicalize(&mut self) {
        self.terms.retain(|_, v| !v.is_zero());
    }

    /// Verify all rational components fit within `max_bits`.
    pub fn check_bits(&self, max_bits: u64) -> Result<(), RatError> {
        self.const_part.check_bits(max_bits)?;
        for coeff in self.terms.values() {
            coeff.check_bits(max_bits)?;
        }
        Ok(())
    }

    /// Exact point-wise dominance: returns `true` iff `other <= self`, i.e.:
    /// - `other.const_part <= self.const_part`, AND
    /// - for every symbolic key `k`, `other.coeff_of(k) <= self.coeff_of(k)`.
    pub fn dominates(&self, other: &RatBound) -> bool {
        if other.const_part > self.const_part {
            return false;
        }
        for (k, other_coeff) in &other.terms {
            if other_coeff.is_zero() {
                continue;
            }
            match self.terms.get(k) {
                Some(self_coeff) if other_coeff <= self_coeff => {}
                _ => return false,
            }
        }
        true
    }

    /// Convenience alias for `other.dominates(self)` (`self <= other`), mirroring Lean's `RatBound.leBool`.
    pub fn le_bound(&self, other: &RatBound) -> bool {
        other.dominates(self)
    }

    /// Checked addition of two `RatBound`s enforcing `max_bits`.
    pub fn checked_add(&self, other: &RatBound, max_bits: u64) -> Result<Self, RatError> {
        let const_part = self.const_part.checked_add(&other.const_part, max_bits)?;
        let mut terms = BTreeMap::new();
        for (k, v) in &self.terms {
            v.check_bits(max_bits)?;
            if !v.is_zero() {
                terms.insert(k.clone(), v.clone());
            }
        }
        for (k, v) in &other.terms {
            v.check_bits(max_bits)?;
            if v.is_zero() {
                continue;
            }
            match terms.get(k).cloned() {
                Some(existing) => {
                    let sum = existing.checked_add(v, max_bits)?;
                    if !sum.is_zero() {
                        terms.insert(k.clone(), sum);
                    }
                }
                None => {
                    terms.insert(k.clone(), v.clone());
                }
            }
        }
        Ok(Self { const_part, terms })
    }

    /// Exact triangle-inequality sum over a sequence of `RatBound`s with `max_bits` guard.
    pub fn sum_bounds<'a>(
        bounds: impl IntoIterator<Item = &'a RatBound>,
        max_bits: u64,
    ) -> Result<Self, RatError> {
        let mut acc = Self::zero();
        for b in bounds {
            acc = acc.checked_add(b, max_bits)?;
        }
        Ok(acc)
    }
}
