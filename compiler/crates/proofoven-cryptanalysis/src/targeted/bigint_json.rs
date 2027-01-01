//! BigInt JSON helpers (strings only, supports decimal, 0b binary, and 0x hex).

use num_bigint::BigInt;
use serde::{Deserialize, Deserializer, Serializer};

pub fn parse_bigint(raw: &str) -> Result<BigInt, String> {
    let t = raw.trim().replace('_', "");
    if t.is_empty() {
        return Err("empty bigint".to_string());
    }
    let (radix, digits) = if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        (16, h)
    } else if let Some(b) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        (2, b)
    } else {
        (10, t.as_str())
    };
    BigInt::parse_bytes(digits.as_bytes(), radix)
        .ok_or_else(|| format!("invalid bigint `{raw}`"))
}

pub fn serialize<S>(v: &BigInt, s: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    s.serialize_str(&format!("0x{:x}", v))
}

pub fn deserialize<'de, D>(d: D) -> Result<BigInt, D::Error>
where
    D: Deserializer<'de>,
{
    let raw = String::deserialize(d)?;
    parse_bigint(&raw).map_err(serde::de::Error::custom)
}

pub mod bigint_opt {
    use super::parse_bigint;
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(v: &Option<BigInt>, s: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        match v {
            Some(x) => s.serialize_some(&format!("0x{:x}", x)),
            None => s.serialize_none(),
        }
    }

    pub fn deserialize<'de, D>(d: D) -> Result<Option<BigInt>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = Option::<String>::deserialize(d)?;
        match raw {
            Some(s) => parse_bigint(&s).map(Some).map_err(serde::de::Error::custom),
            None => Ok(None),
        }
    }
}

pub mod bigint_vec {
    use super::parse_bigint;
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(v: &[BigInt], s: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let out: Vec<String> = v.iter().map(|x| format!("0x{:x}", x)).collect();
        s.serialize_some(&out)
    }

    pub fn deserialize<'de, D>(d: D) -> Result<Vec<BigInt>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = Vec::<String>::deserialize(d)?;
        raw.iter()
            .map(|s| parse_bigint(s).map_err(serde::de::Error::custom))
            .collect()
    }
}

pub mod bigint_vec_vec {
    use super::parse_bigint;
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(v: &[Vec<BigInt>], s: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let out: Vec<Vec<String>> = v
            .iter()
            .map(|row| row.iter().map(|x| format!("0x{:x}", x)).collect())
            .collect();
        s.serialize_some(&out)
    }

    pub fn deserialize<'de, D>(d: D) -> Result<Vec<Vec<BigInt>>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = Vec::<Vec<String>>::deserialize(d)?;
        raw.iter()
            .map(|row| {
                row.iter()
                    .map(|s| parse_bigint(s).map_err(serde::de::Error::custom))
                    .collect()
            })
            .collect()
    }
}

