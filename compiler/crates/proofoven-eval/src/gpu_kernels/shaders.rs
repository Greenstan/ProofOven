// ============================================================================
// WGSL Compute Shaders (Real Tier-A GPU Kernels)
// ============================================================================

/// WGSL compute shader for packed `u32` batch XOR (`@compute @workgroup_size(64)`).
pub const BATCH_XOR_WGSL: &str = r#"
@group(0) @binding(0) var<storage, read> lhs: array<u32>;
@group(0) @binding(1) var<storage, read> rhs: array<u32>;
@group(0) @binding(2) var<storage, read_write> out: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    if (idx < arrayLength(&out)) {
        out[idx] = lhs[idx] ^ rhs[idx];
    }
}
"#;

/// WGSL compute shader for branchless batch addition modulo q = 3329 (`@compute @workgroup_size(64)`).
pub const BATCH_ADD_MOD3329_WGSL: &str = r#"
const NTT_Q: u32 = 3329u;

@group(0) @binding(0) var<storage, read> lhs: array<u32>;
@group(0) @binding(1) var<storage, read> rhs: array<u32>;
@group(0) @binding(2) var<storage, read_write> out: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    if (idx < arrayLength(&out)) {
        let a = lhs[idx] % NTT_Q;
        let b = rhs[idx] % NTT_Q;
        let s = a + b;
        out[idx] = select(s, s - NTT_Q, s >= NTT_Q);
    }
}
"#;

/// WGSL compute shader for one iterative Cooley-Tukey DIT NTT butterfly stage modulo q = 3329.
pub const NTT_STAGE_MOD3329_WGSL: &str = r#"
const NTT_Q: u32 = 3329u;

struct NttStageParams {
    n: u32,
    len: u32,
    half_len: u32,
    _pad: u32,
}

@group(0) @binding(0) var<uniform> params: NttStageParams;
@group(0) @binding(1) var<storage, read> twiddles: array<u32>;
@group(0) @binding(2) var<storage, read_write> data: array<u32>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let butterfly_idx = gid.x;
    let total_butterflies = params.n / 2u;
    if (butterfly_idx >= total_butterflies) {
        return;
    }

    let block = butterfly_idx / params.half_len;
    let j = butterfly_idx % params.half_len;
    let base = block * params.len;
    let i0 = base + j;
    let i1 = i0 + params.half_len;

    let u = data[i0];
    let v = (data[i1] * twiddles[j]) % NTT_Q;

    let sum = u + v;
    data[i0] = select(sum, sum - NTT_Q, sum >= NTT_Q);

    let diff = u + NTT_Q - v;
    data[i1] = select(diff, diff - NTT_Q, diff >= NTT_Q);
}
"#;

/// Alias for `NTT_STAGE_MOD3329_WGSL` (radix-2 Cooley-Tukey NTT butterfly kernel mod 3329).
pub const NTT_BUTTERFLY_MOD3329_WGSL: &str = NTT_STAGE_MOD3329_WGSL;

/// WGSL compute shader for domain-separated BLAKE3 Merkle parent hashing over pairs of 32-byte hashes.
/// Matches CPU `merkle_root_blake3`: `blake3(0x01 || left || right)` (65-byte single-chunk message,
/// block 0 = 64 bytes with `FLAG_CHUNK_START`, block 1 = 1 byte with `FLAG_CHUNK_END | FLAG_ROOT`).
/// Note: currently unused by `wgpu_backend`, kept aligned with the CPU reference kernel.
pub const MERKLE_PAIR_HASH_WGSL: &str = r#"
const IV0: u32 = 0x6A09E667u;
const IV1: u32 = 0xBB67AE85u;
const IV2: u32 = 0x3C6EF372u;
const IV3: u32 = 0xA54FF53Au;
const IV4: u32 = 0x510E527Fu;
const IV5: u32 = 0x9B05688Cu;
const IV6: u32 = 0x1F83D9ABu;
const IV7: u32 = 0x5BE0CD19u;
const FLAG_CHUNK_START: u32 = 1u;
const FLAG_CHUNK_END: u32 = 2u;
const FLAG_ROOT: u32 = 8u;

@group(0) @binding(0) var<storage, read> child_pairs: array<u32>;
@group(0) @binding(1) var<storage, read_write> parents: array<u32>;

fn rotr32(x: u32, n: u32) -> u32 {
    return (x >> n) | (x << (32u - n));
}

fn blake3_g(
    s: ptr<function, array<u32, 16>>,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    mx: u32,
    my: u32,
) {
    (*s)[a] = (*s)[a] + (*s)[b] + mx;
    (*s)[d] = rotr32((*s)[d] ^ (*s)[a], 16u);
    (*s)[c] = (*s)[c] + (*s)[d];
    (*s)[b] = rotr32((*s)[b] ^ (*s)[c], 12u);
    (*s)[a] = (*s)[a] + (*s)[b] + my;
    (*s)[d] = rotr32((*s)[d] ^ (*s)[a], 8u);
    (*s)[c] = (*s)[c] + (*s)[d];
    (*s)[b] = rotr32((*s)[b] ^ (*s)[c], 7u);
}

fn blake3_round(s: ptr<function, array<u32, 16>>, m: array<u32, 16>) {
    blake3_g(s, 0u, 4u, 8u, 12u, m[0], m[1]);
    blake3_g(s, 1u, 5u, 9u, 13u, m[2], m[3]);
    blake3_g(s, 2u, 6u, 10u, 14u, m[4], m[5]);
    blake3_g(s, 3u, 7u, 11u, 15u, m[6], m[7]);
    blake3_g(s, 0u, 5u, 10u, 15u, m[8], m[9]);
    blake3_g(s, 1u, 6u, 11u, 12u, m[10], m[11]);
    blake3_g(s, 2u, 7u, 8u, 13u, m[12], m[13]);
    blake3_g(s, 3u, 4u, 9u, 14u, m[14], m[15]);
}

fn blake3_permute(m: array<u32, 16>) -> array<u32, 16> {
    var out: array<u32, 16>;
    out[0] = m[2];
    out[1] = m[6];
    out[2] = m[3];
    out[3] = m[10];
    out[4] = m[7];
    out[5] = m[0];
    out[6] = m[4];
    out[7] = m[13];
    out[8] = m[1];
    out[9] = m[11];
    out[10] = m[12];
    out[11] = m[5];
    out[12] = m[9];
    out[13] = m[14];
    out[14] = m[15];
    out[15] = m[8];
    return out;
}

fn blake3_compress(
    cv: array<u32, 8>,
    m_in: array<u32, 16>,
    block_len: u32,
    flags: u32,
) -> array<u32, 8> {
    var m = m_in;
    var s: array<u32, 16> = array<u32, 16>(
        cv[0], cv[1], cv[2], cv[3],
        cv[4], cv[5], cv[6], cv[7],
        IV0, IV1, IV2, IV3,
        0u, 0u, block_len, flags,
    );

    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);
    m = blake3_permute(m);
    blake3_round(&s, m);

    var out: array<u32, 8>;
    for (var i: u32 = 0u; i < 8u; i = i + 1u) {
        out[i] = s[i] ^ s[i + 8u];
    }
    return out;
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let pair_idx = gid.x;
    let num_pairs = arrayLength(&parents) / 8u;
    if (pair_idx >= num_pairs) {
        return;
    }

    let in_base = pair_idx * 16u;
    // Block 0: 0x01 || left[0..32] || right[0..31] (64 bytes, little-endian u32 packed).
    var m0: array<u32, 16>;
    m0[0] = 0x01u | (child_pairs[in_base + 0u] << 8u);
    for (var i: u32 = 1u; i < 16u; i = i + 1u) {
        m0[i] = (child_pairs[in_base + i - 1u] >> 24u) | (child_pairs[in_base + i] << 8u);
    }

    let iv = array<u32, 8>(IV0, IV1, IV2, IV3, IV4, IV5, IV6, IV7);
    let cv = blake3_compress(iv, m0, 64u, FLAG_CHUNK_START);

    // Block 1: right[31] zero-padded to 64 bytes.
    var m1: array<u32, 16>;
    m1[0] = child_pairs[in_base + 15u] >> 24u;
    for (var i: u32 = 1u; i < 16u; i = i + 1u) {
        m1[i] = 0u;
    }

    let root = blake3_compress(cv, m1, 1u, FLAG_CHUNK_END | FLAG_ROOT);
    let out_base = pair_idx * 8u;
    for (var i: u32 = 0u; i < 8u; i = i + 1u) {
        parents[out_base + i] = root[i];
    }
}
"#;

/// Tier-B WGSL compute shader for algebraic GF(2^8) NIST FIPS 197 AES S-box sweep
/// across packed 4-byte `u32` words (`@compute @workgroup_size(64)`).
pub const AES_SBOX_SWEEP_WGSL: &str = r#"
@group(0) @binding(0) var<storage, read> packed_in: array<u32>;
@group(0) @binding(1) var<storage, read_write> packed_out: array<u32>;

fn gf256_mul(a_in: u32, b_in: u32) -> u32 {
    var a: u32 = a_in & 0xFFu;
    var b: u32 = b_in & 0xFFu;
    var p: u32 = 0u;
    for (var i: u32 = 0u; i < 8u; i = i + 1u) {
        if ((b & 1u) != 0u) {
            p = p ^ a;
        }
        let hi = a & 0x80u;
        a = (a << 1u) & 0xFFu;
        if (hi != 0u) {
            a = a ^ 0x1Bu;
        }
        b = b >> 1u;
    }
    return p;
}

fn gf256_inv(x: u32) -> u32 {
    let x2 = gf256_mul(x, x);
    let x3 = gf256_mul(x2, x);
    let x6 = gf256_mul(x3, x3);
    let x12 = gf256_mul(x6, x6);
    let x15 = gf256_mul(x12, x3);
    let x30 = gf256_mul(x15, x15);
    let x60 = gf256_mul(x30, x30);
    let x120 = gf256_mul(x60, x60);
    let x126 = gf256_mul(x120, x6);
    let x127 = gf256_mul(x126, x);
    return gf256_mul(x127, x127);
}

fn rotl8(x: u32, n: u32) -> u32 {
    return ((x << n) | (x >> (8u - n))) & 0xFFu;
}

fn aes_sbox_byte(x: u32) -> u32 {
    let inv = gf256_inv(x);
    return (inv ^ rotl8(inv, 1u) ^ rotl8(inv, 2u) ^ rotl8(inv, 3u) ^ rotl8(inv, 4u) ^ 0x63u) & 0xFFu;
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    if (idx >= arrayLength(&packed_out)) {
        return;
    }
    let w = packed_in[idx];
    let b0 = aes_sbox_byte(w & 0xFFu);
    let b1 = aes_sbox_byte((w >> 8u) & 0xFFu);
    let b2 = aes_sbox_byte((w >> 16u) & 0xFFu);
    let b3 = aes_sbox_byte((w >> 24u) & 0xFFu);
    packed_out[idx] = b0 | (b1 << 8u) | (b2 << 16u) | (b3 << 24u);
}
"#;

/// Tier-B WGSL compute shader for parallel ChaCha20 ARX quarter-round sweep
/// across 4-word `[u32; 4]` states (`@compute @workgroup_size(64)`).
pub const ARX_CHACHA_QR_SWEEP_WGSL: &str = r#"
@group(0) @binding(0) var<storage, read> states_in: array<u32>;
@group(0) @binding(1) var<storage, read_write> states_out: array<u32>;

fn rotl32(x: u32, n: u32) -> u32 {
    return (x << n) | (x >> (32u - n));
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let idx = gid.x;
    let num_states = arrayLength(&states_out) / 4u;
    if (idx >= num_states) {
        return;
    }
    let base = idx * 4u;
    var a: u32 = states_in[base + 0u];
    var b: u32 = states_in[base + 1u];
    var c: u32 = states_in[base + 2u];
    var d: u32 = states_in[base + 3u];

    a = a + b;
    d = rotl32(d ^ a, 16u);
    c = c + d;
    b = rotl32(b ^ c, 12u);
    a = a + b;
    d = rotl32(d ^ a, 8u);
    c = c + d;
    b = rotl32(b ^ c, 7u);

    states_out[base + 0u] = a;
    states_out[base + 1u] = b;
    states_out[base + 2u] = c;
    states_out[base + 3u] = d;
}
"#;
