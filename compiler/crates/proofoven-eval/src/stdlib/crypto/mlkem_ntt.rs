// ---------------------------------------------------------------------------
// Genuine NIST FIPS 203 ML-KEM over Z_3329[X]/(X^256 + 1)
// Constant-Time Cooley-Tukey NTT, Gentleman-Sande INTT, BaseCaseMultiply,
// Barrett Reduction (zero `/` or `%` on secret coeffs), FIPS 202 G/H/J/PRF/XOF
// ---------------------------------------------------------------------------

pub(super) const MLKEM_Q: u32 = 3329;
pub(super) const MLKEM_N: usize = 256;

const fn mlkem_bitrev7(x: usize) -> u32 {
    let mut v = x as u32;
    let mut r = 0u32;
    let mut i = 0;
    while i < 7 {
        r = (r << 1) | (v & 1);
        v >>= 1;
        i += 1;
    }
    r
}

/// Compile-time modular exponentiation `base^exp mod 3329` for generating FIPS 203 zeta tables.
const fn mlkem_const_pow_q(mut base: u32, mut exp: u32) -> u16 {
    let mut acc = 1u32;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = (acc * base) % MLKEM_Q;
        }
        base = (base * base) % MLKEM_Q;
        exp >>= 1;
    }
    acc as u16
}

const fn build_mlkem_zetas() -> [u16; 128] {
    let mut t = [0u16; 128];
    let mut i = 0;
    while i < 128 {
        t[i] = mlkem_const_pow_q(17, mlkem_bitrev7(i));
        i += 1;
    }
    t
}

const fn build_mlkem_basecase_gammas() -> [u16; 128] {
    let mut t = [0u16; 128];
    let mut i = 0;
    while i < 128 {
        t[i] = mlkem_const_pow_q(17, 2 * mlkem_bitrev7(i) + 1);
        i += 1;
    }
    t
}

/// Exact NIST FIPS 203 `zetas[k] = 17^{BitRev_7(k)} mod 3329` for `k in 0..128`.
const MLKEM_ZETAS: [u16; 128] = build_mlkem_zetas();

/// Exact NIST FIPS 203 `BaseCaseMultiply` twiddles `17^{2 * BitRev_7(i) + 1} mod 3329`.
const MLKEM_BASECASE_GAMMAS: [u16; 128] = build_mlkem_basecase_gammas();

#[derive(Clone, Copy)]
pub(super) struct MlKemParams {
    pub(super) k: usize,
    pub(super) eta1: usize,
    pub(super) eta2: usize,
    pub(super) du: usize,
    pub(super) dv: usize,
}

impl MlKemParams {
    pub(super) fn from_level(level: i128) -> Result<Self, String> {
        match level {
            512 => Ok(Self { k: 2, eta1: 3, eta2: 2, du: 10, dv: 4 }),
            768 => Ok(Self { k: 3, eta1: 2, eta2: 2, du: 10, dv: 4 }),
            1024 => Ok(Self { k: 4, eta1: 2, eta2: 2, du: 11, dv: 5 }),
            other => Err(format!(
                "MLKEM.keygen expects security level 512, 768, or 1024, got {other}"
            )),
        }
    }

    pub(super) fn from_pk_len(len: usize) -> Result<Self, String> {
        match len {
            800 => Self::from_level(512),
            1184 => Self::from_level(768),
            1568 => Self::from_level(1024),
            other => Err(format!(
                "MLKEM invalid public key length {other} (expected 800, 1184, or 1568)"
            )),
        }
    }

    pub(super) fn from_sk_len(len: usize) -> Result<Self, String> {
        match len {
            1632 => Self::from_level(512),
            2400 => Self::from_level(768),
            3168 => Self::from_level(1024),
            other => Err(format!(
                "MLKEM invalid secret key length {other} (expected 1632, 2400, or 3168)"
            )),
        }
    }

    pub(super) fn pk_len(self) -> usize {
        384 * self.k + 32
    }

    pub(super) fn ct_len(self) -> usize {
        32 * (self.du * self.k + self.dv)
    }
}

pub(super) type MlKemPoly = [u16; MLKEM_N];

/// Branchless conditional subtraction of `MLKEM_Q` for `r < 2 * MLKEM_Q`.
#[inline(always)]
fn mlkem_cond_sub_q(r: u32) -> u16 {
    let d = r.wrapping_sub(MLKEM_Q);
    let mask = 0u32.wrapping_sub(d >> 31);
    ((r & mask) | (d & !mask)) as u16
}

/// Branchless constant-time Barrett reduction `a mod 3329` for any `a: u32`.
/// Uses zero hardware `/` or `%` instructions and zero secret branches.
#[inline(always)]
fn mlkem_barrett_reduce(a: u32) -> u16 {
    const BARRETT_M: u64 = 1_290_167; // floor(2^32 / 3329)
    let q_hat = (((a as u64) * BARRETT_M) >> 32) as u32;
    let r = a - q_hat * MLKEM_Q;
    mlkem_cond_sub_q(r)
}

#[inline(always)]
fn mlkem_add_q(a: u16, b: u16) -> u16 {
    mlkem_cond_sub_q((a as u32) + (b as u32))
}

#[inline(always)]
pub(super) fn mlkem_sub_q(a: u16, b: u16) -> u16 {
    mlkem_cond_sub_q((a as u32) + MLKEM_Q - (b as u32))
}

#[inline(always)]
fn mlkem_mul_q(a: u16, b: u16) -> u16 {
    mlkem_barrett_reduce((a as u32) * (b as u32))
}

pub(super) fn mlkem_poly_add(a: &MlKemPoly, b: &MlKemPoly) -> MlKemPoly {
    let mut out = [0u16; MLKEM_N];
    for i in 0..MLKEM_N {
        out[i] = mlkem_add_q(a[i], b[i]);
    }
    out
}

pub(super) fn mlkem_poly_sub(a: &MlKemPoly, b: &MlKemPoly) -> MlKemPoly {
    let mut out = [0u16; MLKEM_N];
    for i in 0..MLKEM_N {
        out[i] = mlkem_sub_q(a[i], b[i]);
    }
    out
}

/// Constant-time NIST FIPS 203 Algorithm 9: Cooley–Tukey forward NTT over Z_3329[X]/(X^256 + 1).
pub fn mlkem_ntt(f: &MlKemPoly) -> MlKemPoly {
    let mut a = *f;
    let mut i = 1usize;
    let mut len = 128usize;
    while len >= 2 {
        let mut start = 0usize;
        while start < MLKEM_N {
            let zeta = MLKEM_ZETAS[i];
            i += 1;
            for j in start..(start + len) {
                let t = mlkem_mul_q(zeta, a[j + len]);
                a[j + len] = mlkem_sub_q(a[j], t);
                a[j] = mlkem_add_q(a[j], t);
            }
            start += 2 * len;
        }
        len >>= 1;
    }
    a
}

/// Constant-time NIST FIPS 203 Algorithm 10: Gentleman–Sande inverse NTT over Z_3329[X]/(X^256 + 1).
pub fn mlkem_intt(f_hat: &MlKemPoly) -> MlKemPoly {
    let mut a = *f_hat;
    let mut i = 127usize;
    let mut len = 2usize;
    while len <= 128 {
        let mut start = 0usize;
        while start < MLKEM_N {
            let zeta = MLKEM_ZETAS[i];
            i = i.wrapping_sub(1);
            for j in start..(start + len) {
                let t = a[j];
                a[j] = mlkem_add_q(t, a[j + len]);
                a[j + len] = mlkem_mul_q(zeta, mlkem_sub_q(a[j + len], t));
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    const INV_128: u16 = 3303; // 128^{-1} mod 3329
    for c in a.iter_mut() {
        *c = mlkem_mul_q(*c, INV_128);
    }
    a
}

/// Constant-time NIST FIPS 203 Algorithm 12: BaseCaseMultiply in Z_3329[X]/(X^2 - gamma).
#[inline(always)]
fn mlkem_base_case_mul(a0: u16, a1: u16, b0: u16, b1: u16, gamma: u16) -> (u16, u16) {
    let c0 = mlkem_add_q(
        mlkem_mul_q(a0, b0),
        mlkem_mul_q(mlkem_mul_q(a1, b1), gamma),
    );
    let c1 = mlkem_add_q(mlkem_mul_q(a0, b1), mlkem_mul_q(a1, b0));
    (c0, c1)
}

/// Constant-time NIST FIPS 203 Algorithm 11: MultiplyNTTs.
pub fn mlkem_ntt_mul(f_hat: &MlKemPoly, g_hat: &MlKemPoly) -> MlKemPoly {
    let mut h_hat = [0u16; MLKEM_N];
    for i in 0..128 {
        let (c0, c1) = mlkem_base_case_mul(
            f_hat[2 * i],
            f_hat[2 * i + 1],
            g_hat[2 * i],
            g_hat[2 * i + 1],
            MLKEM_BASECASE_GAMMAS[i],
        );
        h_hat[2 * i] = c0;
        h_hat[2 * i + 1] = c1;
    }
    h_hat
}

/// Constant-time FIPS 203 `Compress_d(x) = round((2^d / 3329) * x) mod 2^d` for `d in 1..=11`.
/// Uses exact Barrett multiplication (`ceil(2^35 / 3329) = 10_321_340`) — zero hardware `/`.
#[inline(always)]
pub(super) fn mlkem_compress(x: u16, d: usize) -> u16 {
    const COMPRESS_M: u64 = 10_321_340; // ceil(2^35 / 3329), exact for all x < 3329, d <= 11
    let num = ((x as u64) << d) + 1664;
    let q = (num * COMPRESS_M) >> 35;
    let mask = (1u64 << d) - 1;
    (q & mask) as u16
}

#[inline(always)]
pub(super) fn mlkem_decompress(y: u16, d: usize) -> u16 {
    (((y as u32) * MLKEM_Q + (1u32 << (d - 1))) >> d) as u16
}

