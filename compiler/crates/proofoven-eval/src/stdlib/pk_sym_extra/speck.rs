// ===========================================================================
// 3. SPECK ARX Block Cipher (Beaulieu et al., NSA 2013, ePrint 2013/404)
// ===========================================================================
// Byte ordering follows the official NSA / Linux / ISO little-endian word convention:
// - Block bytes = y_le || x_le   (so paper's `(x, y)` has `y` in low bytes, `x` in high bytes)
// - Key bytes   = k0_le || l0_le || ... || l_{m-2}_le
//   (so paper's `(l_{m-2}, ..., l_0, k_0)` has `k_0` in low bytes).

#[inline]
fn speck16_round(x: u16, y: u16, k: u16) -> (u16, u16) {
    let x1 = x.rotate_right(7).wrapping_add(y) ^ k;
    let y1 = y.rotate_left(2) ^ x1;
    (x1, y1)
}

#[inline]
fn speck16_inv_round(x: u16, y: u16, k: u16) -> (u16, u16) {
    let y0 = (y ^ x).rotate_right(2);
    let x0 = (x ^ k).wrapping_sub(y0).rotate_left(7);
    (x0, y0)
}

fn speck_32_64_expand(key: &[u8; 8]) -> [u16; 22] {
    let mut k = u16::from_le_bytes([key[0], key[1]]);
    let mut l = [
        u16::from_le_bytes([key[2], key[3]]),
        u16::from_le_bytes([key[4], key[5]]),
        u16::from_le_bytes([key[6], key[7]]),
    ];
    let mut rk = [0u16; 22];
    rk[0] = k;
    for i in 0..21usize {
        let (l_next, k_next) = speck16_round(l[i % 3], k, i as u16);
        l[i % 3] = l_next;
        k = k_next;
        rk[i + 1] = k;
    }
    rk
}

pub fn speck_32_64_encrypt(key: &[u8; 8], pt: &[u8; 4]) -> [u8; 4] {
    let rk = speck_32_64_expand(key);
    let mut y = u16::from_le_bytes([pt[0], pt[1]]);
    let mut x = u16::from_le_bytes([pt[2], pt[3]]);
    for &k in &rk {
        let (nx, ny) = speck16_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 4];
    out[0..2].copy_from_slice(&y.to_le_bytes());
    out[2..4].copy_from_slice(&x.to_le_bytes());
    out
}

pub fn speck_32_64_decrypt(key: &[u8; 8], ct: &[u8; 4]) -> [u8; 4] {
    let rk = speck_32_64_expand(key);
    let mut y = u16::from_le_bytes([ct[0], ct[1]]);
    let mut x = u16::from_le_bytes([ct[2], ct[3]]);
    for &k in rk.iter().rev() {
        let (nx, ny) = speck16_inv_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 4];
    out[0..2].copy_from_slice(&y.to_le_bytes());
    out[2..4].copy_from_slice(&x.to_le_bytes());
    out
}

#[inline]
pub fn speck32_round(x: u32, y: u32, k: u32) -> (u32, u32) {
    let x1 = x.rotate_right(8).wrapping_add(y) ^ k;
    let y1 = y.rotate_left(3) ^ x1;
    (x1, y1)
}

#[inline]
fn speck32_inv_round(x: u32, y: u32, k: u32) -> (u32, u32) {
    let y0 = (y ^ x).rotate_right(3);
    let x0 = (x ^ k).wrapping_sub(y0).rotate_left(8);
    (x0, y0)
}

fn speck_64_128_expand(key: &[u8; 16]) -> [u32; 27] {
    let mut k = u32::from_le_bytes([key[0], key[1], key[2], key[3]]);
    let mut l = [
        u32::from_le_bytes([key[4], key[5], key[6], key[7]]),
        u32::from_le_bytes([key[8], key[9], key[10], key[11]]),
        u32::from_le_bytes([key[12], key[13], key[14], key[15]]),
    ];
    let mut rk = [0u32; 27];
    rk[0] = k;
    for i in 0..26usize {
        let (l_next, k_next) = speck32_round(l[i % 3], k, i as u32);
        l[i % 3] = l_next;
        k = k_next;
        rk[i + 1] = k;
    }
    rk
}

pub fn speck_64_128_encrypt(key: &[u8; 16], pt: &[u8; 8]) -> [u8; 8] {
    let rk = speck_64_128_expand(key);
    let mut y = u32::from_le_bytes([pt[0], pt[1], pt[2], pt[3]]);
    let mut x = u32::from_le_bytes([pt[4], pt[5], pt[6], pt[7]]);
    for &k in &rk {
        let (nx, ny) = speck32_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 8];
    out[0..4].copy_from_slice(&y.to_le_bytes());
    out[4..8].copy_from_slice(&x.to_le_bytes());
    out
}

pub fn speck_64_128_decrypt(key: &[u8; 16], ct: &[u8; 8]) -> [u8; 8] {
    let rk = speck_64_128_expand(key);
    let mut y = u32::from_le_bytes([ct[0], ct[1], ct[2], ct[3]]);
    let mut x = u32::from_le_bytes([ct[4], ct[5], ct[6], ct[7]]);
    for &k in rk.iter().rev() {
        let (nx, ny) = speck32_inv_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 8];
    out[0..4].copy_from_slice(&y.to_le_bytes());
    out[4..8].copy_from_slice(&x.to_le_bytes());
    out
}

#[inline]
fn speck64_round(x: u64, y: u64, k: u64) -> (u64, u64) {
    let x1 = x.rotate_right(8).wrapping_add(y) ^ k;
    let y1 = y.rotate_left(3) ^ x1;
    (x1, y1)
}

#[inline]
fn speck64_inv_round(x: u64, y: u64, k: u64) -> (u64, u64) {
    let y0 = (y ^ x).rotate_right(3);
    let x0 = (x ^ k).wrapping_sub(y0).rotate_left(8);
    (x0, y0)
}

fn speck_128_128_expand(key: &[u8; 16]) -> [u64; 32] {
    let mut k = u64::from_le_bytes([
        key[0], key[1], key[2], key[3], key[4], key[5], key[6], key[7],
    ]);
    let mut l = u64::from_le_bytes([
        key[8], key[9], key[10], key[11], key[12], key[13], key[14], key[15],
    ]);
    let mut rk = [0u64; 32];
    rk[0] = k;
    for i in 0..31usize {
        let (l_next, k_next) = speck64_round(l, k, i as u64);
        l = l_next;
        k = k_next;
        rk[i + 1] = k;
    }
    rk
}

pub fn speck_128_128_encrypt(key: &[u8; 16], pt: &[u8; 16]) -> [u8; 16] {
    let rk = speck_128_128_expand(key);
    let mut y = u64::from_le_bytes([
        pt[0], pt[1], pt[2], pt[3], pt[4], pt[5], pt[6], pt[7],
    ]);
    let mut x = u64::from_le_bytes([
        pt[8], pt[9], pt[10], pt[11], pt[12], pt[13], pt[14], pt[15],
    ]);
    for &k in &rk {
        let (nx, ny) = speck64_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 16];
    out[0..8].copy_from_slice(&y.to_le_bytes());
    out[8..16].copy_from_slice(&x.to_le_bytes());
    out
}

pub fn speck_128_128_decrypt(key: &[u8; 16], ct: &[u8; 16]) -> [u8; 16] {
    let rk = speck_128_128_expand(key);
    let mut y = u64::from_le_bytes([
        ct[0], ct[1], ct[2], ct[3], ct[4], ct[5], ct[6], ct[7],
    ]);
    let mut x = u64::from_le_bytes([
        ct[8], ct[9], ct[10], ct[11], ct[12], ct[13], ct[14], ct[15],
    ]);
    for &k in rk.iter().rev() {
        let (nx, ny) = speck64_inv_round(x, y, k);
        x = nx;
        y = ny;
    }
    let mut out = [0u8; 16];
    out[0..8].copy_from_slice(&y.to_le_bytes());
    out[8..16].copy_from_slice(&x.to_le_bytes());
    out
}
