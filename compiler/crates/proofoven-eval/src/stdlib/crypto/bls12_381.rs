use ark_bls12_381::Bls12_381;
use ark_bls12_381::Fq12;
use ark_bls12_381::Fr as BlsFr;
use ark_bls12_381::G1Affine;
use ark_bls12_381::G1Projective;
use ark_bls12_381::G2Affine;
use ark_bls12_381::G2Projective;
use ark_ec::AffineRepr;
use ark_ec::CurveGroup;
use ark_ec::hashing::HashToCurve;
use ark_ec::hashing::curve_maps::wb::WBMap;
use ark_ec::hashing::map_to_curve_hasher::MapToCurveBasedHasher;
use ark_ec::pairing::Pairing;
use ark_ec::pairing::PairingOutput;
use ark_ff::Field as ArkField;
use ark_ff::PrimeField as ArkPrimeField;
use ark_ff::field_hashers::DefaultFieldHasher;
use ark_serialize::CanonicalDeserialize;
use ark_serialize::CanonicalSerialize;
use crate::stdlib::bigint_to_le_bytes_fixed;
use crate::stdlib::math::mod_norm;
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use num_bigint::Sign;
use sha2::Digest;
use sha2::Sha256;
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::collections::HashMap;
use std::collections::HashSet;
use std::sync::OnceLock;
use super::ct_limbs::value_bytes_cow;
use super::curve_params::bls_order;
use super::ed25519::EdExt;

// ---------------------------------------------------------------------------
// Concrete BLS12-381 Type-3 Pairing Helpers (`ark-bls12-381`, prime-order subgroups)
// ---------------------------------------------------------------------------

const BLS_POINT_CACHE_CAP: usize = 512;
const BLS_H2G1_CACHE_CAP: usize = 256;
pub(super) const ED_POINT_CACHE_CAP: usize = 1024;

pub(super) type BlsG1Prepared = <Bls12_381 as Pairing>::G1Prepared;
pub(super) type BlsG2Prepared = <Bls12_381 as Pairing>::G2Prepared;

thread_local! {
    static BLS_G1_CACHE: RefCell<HashMap<[u8; 48], G1Affine>> = RefCell::new(HashMap::with_capacity(64));
    static BLS_G2_CACHE: RefCell<HashMap<[u8; 96], G2Affine>> = RefCell::new(HashMap::with_capacity(64));
    static BLS_H2G1_CACHE: RefCell<HashMap<[u8; 32], G1Affine>> = RefCell::new(HashMap::with_capacity(32));
    pub(super) static ED_VALID_POINT_CACHE: RefCell<HashSet<([u64; 4], [u64; 4])>> = RefCell::new(HashSet::with_capacity(128));
    pub(super) static ED_DECODE_CACHE: RefCell<HashMap<[u8; 32], EdExt>> = RefCell::new(HashMap::with_capacity(64));
}

fn bls_g1_gen_bytes() -> &'static [u8; 48] {
    static BYTES: OnceLock<[u8; 48]> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut arr = [0u8; 48];
        G1Affine::generator()
            .serialize_compressed(&mut arr[..])
            .expect("G1 generator serialize");
        arr
    })
}

fn bls_g1_id_bytes() -> &'static [u8; 48] {
    static BYTES: OnceLock<[u8; 48]> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut arr = [0u8; 48];
        G1Affine::identity()
            .serialize_compressed(&mut arr[..])
            .expect("G1 identity serialize");
        arr
    })
}

fn bls_g2_gen_bytes() -> &'static [u8; 96] {
    static BYTES: OnceLock<[u8; 96]> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut arr = [0u8; 96];
        G2Affine::generator()
            .serialize_compressed(&mut arr[..])
            .expect("G2 generator serialize");
        arr
    })
}

fn bls_g2_id_bytes() -> &'static [u8; 96] {
    static BYTES: OnceLock<[u8; 96]> = OnceLock::new();
    BYTES.get_or_init(|| {
        let mut arr = [0u8; 96];
        G2Affine::identity()
            .serialize_compressed(&mut arr[..])
            .expect("G2 identity serialize");
        arr
    })
}

pub(super) fn bls_g2_gen_prepared() -> &'static BlsG2Prepared {
    static PREP: OnceLock<BlsG2Prepared> = OnceLock::new();
    PREP.get_or_init(|| BlsG2Prepared::from(G2Affine::generator()))
}

#[inline]
fn bls_cache_insert_g1(key: [u8; 48], pt: G1Affine) {
    BLS_G1_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= BLS_POINT_CACHE_CAP {
            map.clear();
        }
        map.insert(key, pt);
    });
}

#[inline]
fn bls_cache_insert_g2(key: [u8; 96], pt: G2Affine) {
    BLS_G2_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= BLS_POINT_CACHE_CAP {
            map.clear();
        }
        map.insert(key, pt);
    });
}

pub(super) fn bigint_to_bls_fr(s: &BigInt) -> BlsFr {
    if s.sign() != Sign::Minus {
        let mut iter = s.magnitude().iter_u64_digits();
        let d0 = iter.next().unwrap_or(0);
        let d1 = iter.next().unwrap_or(0);
        let d2 = iter.next().unwrap_or(0);
        let d3 = iter.next().unwrap_or(0);
        if iter.next().is_none() {
            if d1 == 0 && d2 == 0 && d3 == 0 {
                return BlsFr::from(d0);
            }
            let mut le = [0u8; 32];
            le[0..8].copy_from_slice(&d0.to_le_bytes());
            le[8..16].copy_from_slice(&d1.to_le_bytes());
            le[16..24].copy_from_slice(&d2.to_le_bytes());
            le[24..32].copy_from_slice(&d3.to_le_bytes());
            return BlsFr::from_le_bytes_mod_order(&le);
        }
    }
    let r = bls_order();
    let reduced = mod_norm(s, &r);
    let le = bigint_to_le_bytes_fixed(&reduced, 32);
    BlsFr::from_le_bytes_mod_order(&le)
}

#[inline]
pub(super) fn value_to_bls_fr(v: &Value) -> Result<BlsFr, String> {
    match v {
        Value::Int(n) if *n >= 0 => {
            if *n <= u64::MAX as i128 {
                Ok(BlsFr::from(*n as u64))
            } else {
                Ok(BlsFr::from_le_bytes_mod_order(&(*n as u128).to_le_bytes()))
            }
        }
        Value::BigInt(bi) => Ok(bigint_to_bls_fr(bi)),
        other => Ok(bigint_to_bls_fr(&value_to_bigint(other)?)),
    }
}

fn serialize_bls_gt(gt: PairingOutput<Bls12_381>) -> Vec<u8> {
    let mut out = Vec::with_capacity(576);
    gt.0.serialize_compressed(&mut out)
        .expect("Fq12 compressed serialization");
    out
}

pub(crate) fn serialize_bls_gt_bytes(v: &Value) -> Result<Vec<u8>, String> {
    Ok(serialize_bls_gt(value_to_bls_gt(v)?))
}

pub fn make_bls_g1_point(p: G1Projective) -> Value {
    let affine: G1Affine = p.into_affine();
    let is_inf = affine.is_zero();
    let mut arr = [0u8; 48];
    affine
        .serialize_compressed(&mut arr[..])
        .expect("G1Affine compressed serialization");
    bls_cache_insert_g1(arr, affine);
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("BLS12_381_G1".to_string()));
    m.insert("inf".to_string(), Value::Bool(is_inf));
    m.insert("bytes".to_string(), Value::Bytes(arr.to_vec()));
    Value::Map(m)
}

pub fn make_bls_g2_point(q: G2Projective) -> Value {
    let affine: G2Affine = q.into_affine();
    let is_inf = affine.is_zero();
    let mut arr = [0u8; 96];
    affine
        .serialize_compressed(&mut arr[..])
        .expect("G2Affine compressed serialization");
    bls_cache_insert_g2(arr, affine);
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("BLS12_381_G2".to_string()));
    m.insert("inf".to_string(), Value::Bool(is_inf));
    m.insert("bytes".to_string(), Value::Bytes(arr.to_vec()));
    Value::Map(m)
}

pub fn make_bls_gt_point(gt: PairingOutput<Bls12_381>) -> Value {
    let bytes = serialize_bls_gt(gt);
    let is_id = gt.0 == Fq12::ONE;
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    m.insert("curve".to_string(), Value::Str("BLS12_381_GT".to_string()));
    m.insert("inf".to_string(), Value::Bool(is_id));
    m.insert("bytes".to_string(), Value::Bytes(bytes));
    Value::Map(m)
}

pub(crate) fn value_to_bls_g1_affine(v: &Value) -> Result<G1Affine, String> {
    let bytes_cow: Cow<'_, [u8]> = match v {
        Value::Map(m) => {
            if !matches!(m.get("curve"), Some(Value::Str(c)) if c == "BLS12_381_G1") {
                return Err("expected BLS12_381_G1 point".to_string());
            }
            value_bytes_cow(m.get("bytes").ok_or("missing BLS12_381_G1 bytes")?)?
        }
        Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
        _ => return Err("expected BLS12_381_G1 point or compressed bytes".to_string()),
    };
    let slice = bytes_cow.as_ref();
    if slice.len() == 48 {
        let arr: [u8; 48] = slice.try_into().unwrap();
        if &arr == bls_g1_gen_bytes() {
            return Ok(G1Affine::generator());
        }
        if &arr == bls_g1_id_bytes() {
            return Ok(G1Affine::identity());
        }
        if let Some(hit) = BLS_G1_CACHE.with(|c| c.borrow().get(&arr).copied()) {
            return Ok(hit);
        }
        // `deserialize_compressed` enforces both on-curve AND prime-order subgroup checks.
        let affine = G1Affine::deserialize_compressed(&arr[..])
            .map_err(|e| format!("invalid BLS12_381 G1 point (curve/subgroup check failed): {e}"))?;
        bls_cache_insert_g1(arr, affine);
        return Ok(affine);
    }
    G1Affine::deserialize_compressed(slice)
        .map_err(|e| format!("invalid BLS12_381 G1 point (curve/subgroup check failed): {e}"))
}

pub(crate) fn value_to_bls_g2_affine(v: &Value) -> Result<G2Affine, String> {
    let bytes_cow: Cow<'_, [u8]> = match v {
        Value::Map(m) => {
            if !matches!(m.get("curve"), Some(Value::Str(c)) if c == "BLS12_381_G2") {
                return Err("expected BLS12_381_G2 point".to_string());
            }
            value_bytes_cow(m.get("bytes").ok_or("missing BLS12_381_G2 bytes")?)?
        }
        Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
        _ => return Err("expected BLS12_381_G2 point or compressed bytes".to_string()),
    };
    let slice = bytes_cow.as_ref();
    if slice.len() == 96 {
        let arr: [u8; 96] = slice.try_into().unwrap();
        if &arr == bls_g2_gen_bytes() {
            return Ok(G2Affine::generator());
        }
        if &arr == bls_g2_id_bytes() {
            return Ok(G2Affine::identity());
        }
        if let Some(hit) = BLS_G2_CACHE.with(|c| c.borrow().get(&arr).copied()) {
            return Ok(hit);
        }
        // `deserialize_compressed` enforces both on-curve AND prime-order subgroup checks.
        let affine = G2Affine::deserialize_compressed(&arr[..])
            .map_err(|e| format!("invalid BLS12_381 G2 point (curve/subgroup check failed): {e}"))?;
        bls_cache_insert_g2(arr, affine);
        return Ok(affine);
    }
    G2Affine::deserialize_compressed(slice)
        .map_err(|e| format!("invalid BLS12_381 G2 point (curve/subgroup check failed): {e}"))
}

pub(crate) fn value_to_bls_g2(v: &Value) -> Result<G2Projective, String> {
    Ok(value_to_bls_g2_affine(v)?.into_group())
}

pub(crate) fn value_to_bls_gt(v: &Value) -> Result<PairingOutput<Bls12_381>, String> {
    let bytes = match v {
        Value::Map(m) => {
            if !matches!(m.get("curve"), Some(Value::Str(c)) if c == "BLS12_381_GT") {
                return Err("expected BLS12_381_GT element".to_string());
            }
            value_bytes_cow(m.get("bytes").ok_or("missing BLS12_381_GT bytes")?)?
        }
        Value::Bytes(bs) => Cow::Borrowed(bs.as_slice()),
        _ => return Err("expected BLS12_381_GT element or compressed bytes".to_string()),
    };
    let fq12 = Fq12::deserialize_compressed(bytes.as_ref())
        .map_err(|e| format!("invalid BLS12_381 GT element: {e}"))?;
    // Verify prime-order-r subgroup membership in Fq12*.
    if fq12.pow(BlsFr::MODULUS) != Fq12::ONE {
        return Err("invalid BLS12_381 GT element (failed order-r subgroup check)".to_string());
    }
    Ok(PairingOutput(fq12))
}

/// Standard IETF RFC 9380 / BLS signature ciphersuite DST for BLS12-381 G1.
pub const BLS_SIG_G1_RFC9380_DST: &[u8] = b"BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_";

type BlsG1Rfc9380Hasher = MapToCurveBasedHasher<
    G1Projective,
    DefaultFieldHasher<Sha256, 128>,
    WBMap<ark_bls12_381::g1::Config>,
>;

fn default_bls_g1_hasher() -> &'static BlsG1Rfc9380Hasher {
    static HASHER: OnceLock<BlsG1Rfc9380Hasher> = OnceLock::new();
    HASHER.get_or_init(|| {
        BlsG1Rfc9380Hasher::new(BLS_SIG_G1_RFC9380_DST)
            .expect("RFC 9380 BLS12-381 G1 hasher initialization must succeed")
    })
}

/// RFC 9380 `BLS12381G1_XMD:SHA-256_SSWU_RO_` hash-to-curve with an explicit DST.
pub fn bls_hash_to_g1_affine_with_dst(msg: &[u8], dst: &[u8]) -> Result<G1Affine, String> {
    if dst == BLS_SIG_G1_RFC9380_DST {
        return Ok(bls_hash_to_g1_affine(msg));
    }
    let hasher = BlsG1Rfc9380Hasher::new(dst)
        .map_err(|e| format!("BLS12_381.hash_to_g1 RFC 9380 init failed: {e:?}"))?;
    hasher
        .hash(msg)
        .map_err(|e| format!("BLS12_381.hash_to_g1 RFC 9380 hash failed: {e:?}"))
}

pub(super) fn bls_hash_to_g1_affine(msg: &[u8]) -> G1Affine {
    let key: [u8; 32] = Sha256::digest(msg).into();
    if let Some(hit) = BLS_H2G1_CACHE.with(|c| c.borrow().get(&key).copied()) {
        return hit;
    }
    let pt = default_bls_g1_hasher()
        .hash(msg)
        .expect("RFC 9380 BLS12-381 G1 hash_to_curve is infallible for valid ciphersuite");
    BLS_H2G1_CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() >= BLS_H2G1_CACHE_CAP {
            map.clear();
        }
        map.insert(key, pt);
    });
    pt
}

/// Deterministic RFC 9380 (`BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_`) hash-to-G1
/// using `expand_message_xmd(SHA-256)` + Simplified SWU + 11-isogeny + cofactor clearing.
pub fn bls_hash_to_g1(msg: &[u8]) -> G1Projective {
    bls_hash_to_g1_affine(msg).into_group()
}

pub fn bls_gt_generator() -> PairingOutput<Bls12_381> {
    static GT_GEN: OnceLock<PairingOutput<Bls12_381>> = OnceLock::new();
    *GT_GEN.get_or_init(|| Bls12_381::pairing(G1Affine::generator(), G2Affine::generator()))
}

