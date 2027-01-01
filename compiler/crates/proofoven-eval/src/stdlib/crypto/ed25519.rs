use std::sync::OnceLock;
use super::ct_limbs::{ct_eq_u64, ct_select_u64, recode_signed_radix16};
use super::fp25519::Fp25519;

// ---------------------------------------------------------------------------
// Stack-Allocated Ed25519 Extended Coordinates (a = -1, complete law)
// ---------------------------------------------------------------------------

#[inline(always)]
fn ct_select_fp25519(mask: u64, a: Fp25519, b: Fp25519) -> Fp25519 {
    Fp25519([
        ct_select_u64(mask, a.0[0], b.0[0]),
        ct_select_u64(mask, a.0[1], b.0[1]),
        ct_select_u64(mask, a.0[2], b.0[2]),
        ct_select_u64(mask, a.0[3], b.0[3]),
        ct_select_u64(mask, a.0[4], b.0[4]),
    ])
}

#[derive(Clone, Copy, Debug)]
pub(super) struct EdExt {
    pub(super) x: Fp25519,
    pub(super) y: Fp25519,
    pub(super) z: Fp25519,
    pub(super) t: Fp25519,
}

#[inline(always)]
fn ct_select_edext(mask: u64, a: EdExt, b: EdExt) -> EdExt {
    EdExt {
        x: ct_select_fp25519(mask, a.x, b.x),
        y: ct_select_fp25519(mask, a.y, b.y),
        z: ct_select_fp25519(mask, a.z, b.z),
        t: ct_select_fp25519(mask, a.t, b.t),
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct EdAffineCached {
    y_minus_x: Fp25519,
    y_plus_x: Fp25519,
    xy2d: Fp25519,
}

#[inline(always)]
fn ct_select_ed_affine_cached(
    mask: u64,
    a: EdAffineCached,
    b: EdAffineCached,
) -> EdAffineCached {
    EdAffineCached {
        y_minus_x: ct_select_fp25519(mask, a.y_minus_x, b.y_minus_x),
        y_plus_x: ct_select_fp25519(mask, a.y_plus_x, b.y_plus_x),
        xy2d: ct_select_fp25519(mask, a.xy2d, b.xy2d),
    }
}

impl EdAffineCached {
    const ID: Self = Self {
        y_minus_x: Fp25519::ONE,
        y_plus_x: Fp25519::ONE,
        xy2d: Fp25519::ZERO,
    };

    #[inline]
    fn from_affine(x: Fp25519, y: Fp25519) -> Self {
        Self {
            y_minus_x: y.sub(x),
            y_plus_x: y.add(x),
            xy2d: x.mul(y).mul(Fp25519::TWO_D),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct EdCached {
    y_minus_x: Fp25519,
    y_plus_x: Fp25519,
    z2: Fp25519,
    t2d: Fp25519,
}

#[inline(always)]
fn ct_select_ed_cached(mask: u64, a: EdCached, b: EdCached) -> EdCached {
    EdCached {
        y_minus_x: ct_select_fp25519(mask, a.y_minus_x, b.y_minus_x),
        y_plus_x: ct_select_fp25519(mask, a.y_plus_x, b.y_plus_x),
        z2: ct_select_fp25519(mask, a.z2, b.z2),
        t2d: ct_select_fp25519(mask, a.t2d, b.t2d),
    }
}

impl EdCached {
    #[inline]
    fn from_ext(p: EdExt) -> Self {
        Self {
            y_minus_x: p.y.sub(p.x),
            y_plus_x: p.y.add(p.x),
            z2: p.z.double(),
            t2d: p.t.mul(Fp25519::TWO_D),
        }
    }
}

impl EdExt {
    pub(super) const ID: Self = Self {
        x: Fp25519::ZERO,
        y: Fp25519::ONE,
        z: Fp25519::ONE,
        t: Fp25519::ZERO,
    };

    #[inline]
    pub(super) fn from_affine(x: Fp25519, y: Fp25519) -> Self {
        Self {
            x,
            y,
            z: Fp25519::ONE,
            t: x.mul(y),
        }
    }

    pub(super) fn to_affine(self) -> (Fp25519, Fp25519) {
        let zinv = self.z.inv();
        (self.x.mul(zinv), self.y.mul(zinv))
    }

    /// Dedicated twisted-Edwards (a = -1) doubling without computing T (4S + 3M).
    #[inline]
    pub(super) fn double_no_t(self) -> Self {
        let a = self.x.sqr();
        let b = self.y.sqr();
        let c = self.z.sqr().double_unreduced();
        let g = b.sub_2p(a);
        let f = c.sub_4p(g);
        let h = a.add_unreduced(b);
        let e = self.x.add_unreduced(self.y).sqr().sub_4p(h);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: Fp25519::ZERO,
        }
    }

    /// Dedicated twisted-Edwards (a = -1) doubling producing full extended coords (4S + 4M).
    #[inline]
    pub(super) fn double(self) -> Self {
        let a = self.x.sqr();
        let b = self.y.sqr();
        let c = self.z.sqr().double_unreduced();
        let g = b.sub_2p(a);
        let f = c.sub_4p(g);
        let h = a.add_unreduced(b);
        let e = self.x.add_unreduced(self.y).sqr().sub_4p(h);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    #[inline]
    pub(super) fn add_cached(self, rhs: EdCached) -> Self {
        let a = self.y.sub_2p(self.x).mul(rhs.y_minus_x);
        let b = self.y.add_unreduced(self.x).mul(rhs.y_plus_x);
        let c = self.t.mul(rhs.t2d);
        let d = self.z.mul(rhs.z2);
        let e = b.sub_2p(a);
        let f = d.sub_2p(c);
        let g = d.add_unreduced(c);
        let h = b.add_unreduced(a);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    /// Extended + Cached addition without computing T (7M, used when immediately followed by `double_no_t`).
    #[inline]
    pub(super) fn add_cached_no_t(self, rhs: EdCached) -> Self {
        let a = self.y.sub_2p(self.x).mul(rhs.y_minus_x);
        let b = self.y.add_unreduced(self.x).mul(rhs.y_plus_x);
        let c = self.t.mul(rhs.t2d);
        let d = self.z.mul(rhs.z2);
        let e = b.sub_2p(a);
        let f = d.sub_2p(c);
        let g = d.add_unreduced(c);
        let h = b.add_unreduced(a);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: Fp25519::ZERO,
        }
    }

    /// Mixed Extended + Affine cached addition (rhs has Z = 1): only 7M.
    #[inline]
    pub(super) fn add_affine_cached(self, rhs: EdAffineCached) -> Self {
        let a = self.y.sub_2p(self.x).mul(rhs.y_minus_x);
        let b = self.y.add_unreduced(self.x).mul(rhs.y_plus_x);
        let c = self.t.mul(rhs.xy2d);
        let d = self.z.double_unreduced();
        let e = b.sub_2p(a);
        let f = d.sub_2p(c);
        let g = d.add_unreduced(c);
        let h = b.add_unreduced(a);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    #[inline]
    pub(super) fn add(self, rhs: Self) -> Self {
        self.add_cached(EdCached::from_ext(rhs))
    }

    #[inline]
    pub(super) fn neg(self) -> Self {
        Self {
            x: self.x.neg(),
            y: self.y,
            z: self.z,
            t: self.t.neg(),
        }
    }

    /// Constant-time signed 4-bit windowed scalar multiplication with 8-entry linear table scan.
    /// Zero secret branches and zero secret-dependent memory indexing.
    pub(super) fn mul_scalar(self, k: &[u64; 4]) -> Self {
        let id_cached = EdCached::from_ext(Self::ID);
        let p1 = self;
        let p2 = p1.double();
        let p1_c = EdCached::from_ext(p1);
        let p3 = p2.add_cached(p1_c);
        let p4 = p2.double();
        let p5 = p4.add_cached(p1_c);
        let p6 = p3.double();
        let p7 = p6.add_cached(p1_c);
        let p8 = p4.double();
        let table = [
            p1_c,
            EdCached::from_ext(p2),
            EdCached::from_ext(p3),
            EdCached::from_ext(p4),
            EdCached::from_ext(p5),
            EdCached::from_ext(p6),
            EdCached::from_ext(p7),
            EdCached::from_ext(p8),
        ];

        let (digits, carry) = recode_signed_radix16(k);
        let mut acc = ct_select_edext(ct_eq_u64(carry as u64, 1), self, Self::ID);
        for win in (0..64).rev() {
            acc = acc.double_no_t().double_no_t().double_no_t().double();
            let d = digits[win];
            let neg_mask = ((d >> 7) as i64) as u64;
            let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
            let mut selected = id_cached;
            for (idx, &entry) in table.iter().enumerate() {
                let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
                selected = ct_select_ed_cached(mask, entry, selected);
            }
            let y_minus = ct_select_fp25519(neg_mask, selected.y_plus_x, selected.y_minus_x);
            let y_plus = ct_select_fp25519(neg_mask, selected.y_minus_x, selected.y_plus_x);
            let t2d = ct_select_fp25519(neg_mask, selected.t2d.neg(), selected.t2d);
            let signed_sel = EdCached {
                y_minus_x: y_minus,
                y_plus_x: y_plus,
                z2: selected.z2,
                t2d,
            };
            if win > 0 {
                acc = acc.add_cached_no_t(signed_sel);
            } else {
                acc = acc.add_cached(signed_sel);
            }
        }
        acc
    }
}

struct EdBaseTable {
    rows: Vec<[EdAffineCached; 8]>,
    top: EdAffineCached,
}

/// Precomputed signed radix-16 fixed-base table for Ed25519 basepoint B:
/// `rows[i][j-1] = (j * 16^i) * B` in affine cached form for `i in 0..64`, `j in 1..=8`,
/// plus `top = 16^64 * B`. Built once via Montgomery batch inversion (1 field inverse total).
fn ed_base_table() -> &'static EdBaseTable {
    static TABLE: OnceLock<EdBaseTable> = OnceLock::new();
    TABLE.get_or_init(|| {
        const TOTAL: usize = 64 * 8 + 1;
        let mut exts = Vec::with_capacity(TOTAL);
        let mut base = EdExt::from_affine(Fp25519::BX, Fp25519::BY);
        for _ in 0..64 {
            let base_c = EdCached::from_ext(base);
            let mut cur = base;
            exts.push(cur);
            for _ in 1..8 {
                cur = cur.add_cached(base_c);
                exts.push(cur);
            }
            base = cur.double(); // 16 * base
        }
        exts.push(base); // 16^64 * B

        let mut prods = Vec::with_capacity(TOTAL);
        let mut acc = Fp25519::ONE;
        for p in &exts {
            acc = acc.mul(p.z);
            prods.push(acc);
        }
        let mut inv = acc.inv();
        let mut rows = vec![[EdAffineCached::ID; 8]; 64];
        let mut top = EdAffineCached::ID;
        for idx in (0..TOTAL).rev() {
            let zinv = if idx == 0 {
                inv
            } else {
                let zi = inv.mul(prods[idx - 1]);
                inv = inv.mul(exts[idx].z);
                zi
            };
            let p = exts[idx];
            let norm = EdAffineCached::from_affine(p.x.mul(zinv), p.y.mul(zinv));
            if idx == TOTAL - 1 {
                top = norm;
            } else {
                rows[idx / 8][idx % 8] = norm;
            }
        }
        EdBaseTable { rows, top }
    })
}

/// Constant-time zero-doubling scalar multiplication `k * B` using 8-entry signed linear table scans.
pub(super) fn ed_mul_base(k: &[u64; 4]) -> EdExt {
    let tbl = ed_base_table();
    let (digits, carry) = recode_signed_radix16(k);
    let mut acc = EdExt::ID;
    for (win, &d) in digits.iter().enumerate() {
        let neg_mask = ((d >> 7) as i64) as u64;
        let abs_d = ((d as i64 ^ (neg_mask as i64)).wrapping_sub(neg_mask as i64)) as u64;
        let row = &tbl.rows[win];
        let mut selected = EdAffineCached::ID;
        for (idx, &entry) in row.iter().enumerate() {
            let mask = ct_eq_u64(abs_d, (idx + 1) as u64);
            selected = ct_select_ed_affine_cached(mask, entry, selected);
        }
        let signed_sel = EdAffineCached {
            y_minus_x: ct_select_fp25519(neg_mask, selected.y_plus_x, selected.y_minus_x),
            y_plus_x: ct_select_fp25519(neg_mask, selected.y_minus_x, selected.y_plus_x),
            xy2d: ct_select_fp25519(neg_mask, selected.xy2d.neg(), selected.xy2d),
        };
        acc = acc.add_affine_cached(signed_sel);
    }
    let top_sel = ct_select_ed_affine_cached(ct_eq_u64(carry as u64, 1), tbl.top, EdAffineCached::ID);
    acc.add_affine_cached(top_sel)
}

/// Batch-normalize a slice of `EdExt` points to affine `(Fp25519, Fp25519)` with a single
/// Montgomery batch inversion (`1` Fermat inverse total instead of `n`).
pub(super) fn ed_batch_to_affine(pts: &[EdExt]) -> Vec<(Fp25519, Fp25519)> {
    let n = pts.len();
    if n == 0 {
        return Vec::new();
    }
    let mut prods = Vec::with_capacity(n);
    let mut acc = Fp25519::ONE;
    for p in pts {
        acc = acc.mul(p.z);
        prods.push(acc);
    }
    let mut inv = acc.inv();
    let mut out = vec![(Fp25519::ZERO, Fp25519::ONE); n];
    for i in (0..n).rev() {
        let zinv = if i == 0 {
            inv
        } else {
            let zi = inv.mul(prods[i - 1]);
            inv = inv.mul(pts[i].z);
            zi
        };
        out[i] = (pts[i].x.mul(zinv), pts[i].y.mul(zinv));
    }
    out
}

#[inline]
pub(super) fn ed_affine_to_be_bytes(x: Fp25519, y: Fp25519) -> [u8; 32] {
    let y_limbs = y.to_canonical_u64x4();
    let x_limbs = x.to_canonical_u64x4();
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&y_limbs[3].to_be_bytes());
    out[8..16].copy_from_slice(&y_limbs[2].to_be_bytes());
    out[16..24].copy_from_slice(&y_limbs[1].to_be_bytes());
    out[24..32].copy_from_slice(&y_limbs[0].to_be_bytes());
    if (x_limbs[0] & 1) == 1 {
        out[0] |= 0x80;
    }
    out
}

