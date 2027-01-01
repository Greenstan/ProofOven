use std::sync::OnceLock;
use super::ct_limbs::{ct_eq_u64, ct_select_u64, recode_signed_radix16};
use super::p256_field::Fp256;

// ---------------------------------------------------------------------------
// Constant-Time Complete P-256 Homogeneous Projective Arithmetic (a = -3)
// Renes–Costello–Batina 2015 (ePrint 2015/1060), Algorithm 7 + CT 16-entry scan
// ---------------------------------------------------------------------------

#[inline(always)]
fn ct_select_fp256(mask: u64, a: Fp256, b: Fp256) -> Fp256 {
    Fp256([
        ct_select_u64(mask, a.0[0], b.0[0]),
        ct_select_u64(mask, a.0[1], b.0[1]),
        ct_select_u64(mask, a.0[2], b.0[2]),
        ct_select_u64(mask, a.0[3], b.0[3]),
    ])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct P256Proj {
    pub(super) x: Fp256,
    pub(super) y: Fp256,
    pub(super) z: Fp256,
}

#[inline(always)]
fn ct_select_p256_proj(mask: u64, a: P256Proj, b: P256Proj) -> P256Proj {
    P256Proj {
        x: ct_select_fp256(mask, a.x, b.x),
        y: ct_select_fp256(mask, a.y, b.y),
        z: ct_select_fp256(mask, a.z, b.z),
    }
}

impl P256Proj {
    pub(super) const INF: Self = Self {
        x: Fp256::ZERO,
        y: Fp256::ONE,
        z: Fp256::ZERO,
    };

    #[inline]
    pub(super) fn from_affine(x: Fp256, y: Fp256) -> Self {
        Self {
            x,
            y,
            z: Fp256::ONE,
        }
    }

    pub(super) fn to_affine(self) -> Option<(Fp256, Fp256)> {
        if self.z.is_zero() {
            return None;
        }
        let zinv = self.z.inv();
        Some((self.x.mul(zinv), self.y.mul(zinv)))
    }

    /// Complete branchless projective point addition on P-256 (`a = -3`, `b = P256_B`).
    /// Implements Renes–Costello–Batina 2015, Algorithm 7 in homogeneous `(X, Y, Z)`:
    /// handles `P + Q`, `P + P`, `P + (-P) = O`, `O + P = P`, `P + O = P`, `O + O = O`
    /// identically with zero secret branches.
    #[inline]
    pub(super) fn add(self, rhs: Self) -> Self {
        let t0 = self.x.mul(rhs.x);
        let t1 = self.y.mul(rhs.y);
        let t2 = self.z.mul(rhs.z);
        let a = self.x.add(self.y).mul(rhs.x.add(rhs.y)).sub(t0.add(t1));
        let b = self.y.add(self.z).mul(rhs.y.add(rhs.z)).sub(t1.add(t2));
        let c = self.x.add(self.z).mul(rhs.x.add(rhs.z)).sub(t0.add(t2));

        let b3_t2 = Fp256::B3.mul(t2);
        let c3 = c.double().add(c);
        let d = b3_t2.sub(c3);
        let n = t1.add(d);
        let m = t1.sub(d);

        let u3 = t0.double().add(t0);
        let w3 = t2.double().add(t2);
        let l = u3.sub(w3);
        let w9 = w3.double().add(w3);
        let k = Fp256::B3.mul(c).sub(u3).sub(w9);

        let x3 = a.mul(m).sub(b.mul(k));
        let y3 = l.mul(k).add(n.mul(m));
        let z3 = b.mul(n).add(a.mul(l));
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    /// Complete branchless projective point doubling on P-256 (`a = -3`, `b = P256_B`).
    /// Exception-free for all points including the point at infinity `(0, Y, 0)`.
    #[inline]
    pub(super) fn double(self) -> Self {
        let t0 = self.x.sqr();
        let t1 = self.y.sqr();
        let t2 = self.z.sqr();
        let a = self.x.mul(self.y).double();
        let b = self.y.mul(self.z).double();
        let c = self.x.mul(self.z).double();

        let b3_t2 = Fp256::B3.mul(t2);
        let c3 = c.double().add(c);
        let d = b3_t2.sub(c3);
        let n = t1.add(d);
        let m = t1.sub(d);

        let u3 = t0.double().add(t0);
        let w3 = t2.double().add(t2);
        let l = u3.sub(w3);
        let w9 = w3.double().add(w3);
        let k = Fp256::B3.mul(c).sub(u3).sub(w9);

        let x3 = a.mul(m).sub(b.mul(k));
        let y3 = l.mul(k).add(n.mul(m));
        let z3 = b.mul(t1).double().double();
        Self {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    /// Constant-time signed 4-bit windowed scalar multiplication with 8-entry linear table scan.
    /// Zero secret branches and zero secret-dependent memory indexing.
    pub(super) fn mul_scalar(self, k: &[u64; 4]) -> Self {
        let mut table = [Self::INF; 8];
        table[0] = self;
        table[1] = self.double();
        table[2] = table[1].add(self);
        table[3] = table[1].double();
        table[4] = table[3].add(self);
        table[5] = table[2].double();
        table[6] = table[5].add(self);
        table[7] = table[3].double();

        let (digits, carry) = recode_signed_radix16(k);
        let mut acc = ct_select_p256_proj(ct_eq_u64(carry as u64, 1), self, Self::INF);
        for win in (0..64).rev() {
            acc = acc.double().double().double().double();
            let d = digits[win];
            let neg_mask = ((d >> 7) as i64) as u64;
            let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
            let mut selected = Self::INF;
            for (idx, &entry) in table.iter().enumerate() {
                let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
                selected = ct_select_p256_proj(mask, entry, selected);
            }
            let neg_y = selected.y.neg();
            selected.y = ct_select_fp256(neg_mask, neg_y, selected.y);
            acc = acc.add(selected);
        }
        acc
    }
}

struct P256BaseTable {
    rows: Vec<[P256Proj; 8]>,
    top: P256Proj,
}

/// Precomputed signed radix-16 fixed-base table for P-256 generator G:
/// `rows[i][j-1] = (j * 16^i) * G` (normalized with `Z = 1`) for `i in 0..64`, `j in 1..=8`,
/// plus `top = 16^64 * G`. Built once via Montgomery batch inversion (1 field inverse total).
fn p256_base_table() -> &'static P256BaseTable {
    static TABLE: OnceLock<P256BaseTable> = OnceLock::new();
    TABLE.get_or_init(|| {
        const TOTAL: usize = 64 * 8 + 1;
        let mut projs = Vec::with_capacity(TOTAL);
        let mut base = P256Proj::from_affine(Fp256::GX, Fp256::GY);
        for _ in 0..64 {
            let mut cur = base;
            projs.push(cur);
            for _ in 1..8 {
                cur = cur.add(base);
                projs.push(cur);
            }
            base = cur.double(); // 16 * base
        }
        projs.push(base); // 16^64 * G

        // Montgomery batch inversion of all 513 Z coordinates with a single inv().
        let mut prods = Vec::with_capacity(TOTAL);
        let mut acc = Fp256::ONE;
        for p in &projs {
            acc = acc.mul(p.z);
            prods.push(acc);
        }
        let mut inv = acc.inv();
        let mut rows = vec![[P256Proj::INF; 8]; 64];
        let mut top = P256Proj::INF;
        for idx in (0..TOTAL).rev() {
            let zinv = if idx == 0 {
                inv
            } else {
                let zi = inv.mul(prods[idx - 1]);
                inv = inv.mul(projs[idx].z);
                zi
            };
            let p = projs[idx];
            let norm = P256Proj::from_affine(p.x.mul(zinv), p.y.mul(zinv));
            if idx == TOTAL - 1 {
                top = norm;
            } else {
                rows[idx / 8][idx % 8] = norm;
            }
        }
        P256BaseTable { rows, top }
    })
}

/// Constant-time zero-doubling scalar multiplication `k * G` using 8-entry signed linear table scans.
pub(super) fn p256_mul_base(k: &[u64; 4]) -> P256Proj {
    let tbl = p256_base_table();
    let (digits, carry) = recode_signed_radix16(k);
    let mut acc = ct_select_p256_proj(ct_eq_u64(carry as u64, 1), tbl.top, P256Proj::INF);
    for (win, &d) in digits.iter().enumerate() {
        let neg_mask = ((d >> 7) as i64) as u64;
        let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
        let row = &tbl.rows[win];
        let mut selected = P256Proj::INF;
        for (idx, &entry) in row.iter().enumerate() {
            let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
            selected = ct_select_p256_proj(mask, entry, selected);
        }
        let neg_y = selected.y.neg();
        selected.y = ct_select_fp256(neg_mask, neg_y, selected.y);
        acc = acc.add(selected);
    }
    acc
}

