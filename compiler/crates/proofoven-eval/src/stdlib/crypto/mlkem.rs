use rand::RngCore;
use super::ct_limbs::{ct_eq_bytes, ct_select_u8};
use super::hashes::{Shake128Stream, sha3_256_bytes, sha3_512_bytes, shake256_xof};
use super::mlkem_ntt::{MLKEM_N, MLKEM_Q, MlKemParams, MlKemPoly, mlkem_compress, mlkem_decompress, mlkem_intt, mlkem_ntt, mlkem_ntt_mul, mlkem_poly_add, mlkem_poly_sub, mlkem_sub_q};

fn mlkem_byte_encode(poly: &MlKemPoly, d: usize) -> Vec<u8> {
    let mut out = vec![0u8; 32 * d];
    let mut bit_pos = 0usize;
    for &coeff in poly.iter() {
        let val = coeff as u32;
        for b in 0..d {
            out[bit_pos >> 3] |= (((val >> b) & 1) as u8) << (bit_pos & 7);
            bit_pos += 1;
        }
    }
    out
}

/// FIPS 203 `ByteDecode_d` for `d < 12` (output coefficients strictly `< 2^d < 3329`).
fn mlkem_byte_decode(bytes: &[u8], d: usize) -> MlKemPoly {
    let mut poly = [0u16; MLKEM_N];
    let mut bit_pos = 0usize;
    for coeff in poly.iter_mut() {
        let mut val = 0u32;
        for b in 0..d {
            let bit = (bytes[bit_pos >> 3] >> (bit_pos & 7)) & 1;
            val |= (bit as u32) << b;
            bit_pos += 1;
        }
        *coeff = val as u16;
    }
    poly
}

/// FIPS 203 `ByteDecode_12` with mandatory modulus validation (`0 <= coeff < 3329`).
/// Returns `Err` if any decoded 12-bit coefficient is `>= 3329` (FIPS 203 §7.2 encapsulation-key check).
fn mlkem_byte_decode_12_checked(bytes: &[u8]) -> Result<MlKemPoly, String> {
    if bytes.len() != 384 {
        return Err(format!(
            "MLKEM invalid 12-bit polynomial byte length {} (expected 384)",
            bytes.len()
        ));
    }
    let mut poly = [0u16; MLKEM_N];
    for i in 0..128 {
        let b0 = bytes[3 * i] as u16;
        let b1 = bytes[3 * i + 1] as u16;
        let b2 = bytes[3 * i + 2] as u16;
        let d0 = b0 | ((b1 & 0x0f) << 8);
        let d1 = (b1 >> 4) | (b2 << 4);
        if (d0 as u32) >= MLKEM_Q || (d1 as u32) >= MLKEM_Q {
            return Err(format!(
                "MLKEM malformed key: 12-bit coefficient >= {MLKEM_Q} (modulus validation failed)"
            ));
        }
        poly[2 * i] = d0;
        poly[2 * i + 1] = d1;
    }
    Ok(poly)
}

/// FIPS 203 Algorithm 8: `SamplePolyCBD_eta(PRF_eta(seed, nonce))` using SHAKE256.
fn mlkem_sample_cbd(seed: &[u8; 32], nonce: u8, eta: usize) -> MlKemPoly {
    let mut prf_in = [0u8; 33];
    prf_in[..32].copy_from_slice(seed);
    prf_in[32] = nonce;
    let buf = shake256_xof(&prf_in, 64 * eta);

    let mut poly = [0u16; MLKEM_N];
    for i in 0..MLKEM_N {
        let mut a = 0u16;
        let mut b = 0u16;
        for j in 0..eta {
            let bit_a = 2 * i * eta + j;
            let bit_b = 2 * i * eta + eta + j;
            a += ((buf[bit_a >> 3] >> (bit_a & 7)) & 1) as u16;
            b += ((buf[bit_b >> 3] >> (bit_b & 7)) & 1) as u16;
        }
        poly[i] = mlkem_sub_q(a, b);
    }
    poly
}

/// FIPS 203 Algorithm 7: `SampleNTT(XOF(rho, j, i))` using SHAKE128 rejection sampling (`d1, d2 < 3329`).
fn mlkem_sample_ntt(rho: &[u8; 32], i: u8, j: u8) -> MlKemPoly {
    let mut xof_in = [0u8; 34];
    xof_in[..32].copy_from_slice(rho);
    xof_in[32] = j;
    xof_in[33] = i;
    let mut stream = Shake128Stream::new(&xof_in);

    let mut poly = [0u16; MLKEM_N];
    let mut count = 0usize;
    while count < MLKEM_N {
        let b = stream.next_3_bytes();
        let d1 = (b[0] as u16) | (((b[1] as u16) & 0x0f) << 8);
        let d2 = ((b[1] as u16) >> 4) | ((b[2] as u16) << 4);
        if (d1 as u32) < MLKEM_Q {
            poly[count] = d1;
            count += 1;
        }
        if count < MLKEM_N && (d2 as u32) < MLKEM_Q {
            poly[count] = d2;
            count += 1;
        }
    }
    poly
}

/// FIPS 203 `G(c) = SHA3-512(c) -> (32 bytes, 32 bytes)`.
fn mlkem_g(input: &[u8]) -> ([u8; 32], [u8; 32]) {
    let digest = sha3_512_bytes(input);
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    a.copy_from_slice(&digest[..32]);
    b.copy_from_slice(&digest[32..]);
    (a, b)
}

/// FIPS 203 `J(z || c) = SHAKE256(z || c, 32)`.
fn mlkem_j(z: &[u8; 32], ct: &[u8]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(32 + ct.len());
    buf.extend_from_slice(z);
    buf.extend_from_slice(ct);
    let raw = shake256_xof(&buf, 32);
    let mut out = [0u8; 32];
    out.copy_from_slice(&raw);
    out
}

/// FIPS 203 Algorithm 14: `K-PKE.Encrypt(ek_PKE, m, r)` with mandatory `ek` modulus validation.
fn mlkem_pke_encrypt(
    params: MlKemParams,
    pk: &[u8],
    m: &[u8; 32],
    r: &[u8; 32],
) -> Result<Vec<u8>, String> {
    let k = params.k;
    let mut t_hat = Vec::with_capacity(k);
    for i in 0..k {
        t_hat.push(mlkem_byte_decode_12_checked(&pk[384 * i..384 * (i + 1)])?);
    }
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&pk[384 * k..384 * k + 32]);

    let mut n_ctr = 0u8;
    let mut y_hat = Vec::with_capacity(k);
    for _ in 0..k {
        let yi = mlkem_sample_cbd(r, n_ctr, params.eta1);
        y_hat.push(mlkem_ntt(&yi));
        n_ctr += 1;
    }
    let mut e1 = Vec::with_capacity(k);
    for _ in 0..k {
        e1.push(mlkem_sample_cbd(r, n_ctr, params.eta2));
        n_ctr += 1;
    }
    let e2 = mlkem_sample_cbd(r, n_ctr, params.eta2);

    // u = NTT^{-1}(A_hat^T o y_hat) + e1
    let mut u = vec![[0u16; MLKEM_N]; k];
    for i in 0..k {
        let mut acc_hat = [0u16; MLKEM_N];
        for j in 0..k {
            let a_ji = mlkem_sample_ntt(&rho, j as u8, i as u8);
            let prod = mlkem_ntt_mul(&a_ji, &y_hat[j]);
            acc_hat = mlkem_poly_add(&acc_hat, &prod);
        }
        let u_i = mlkem_intt(&acc_hat);
        u[i] = mlkem_poly_add(&u_i, &e1[i]);
    }

    // mu = Decompress_1(ByteDecode_1(m))
    let m_poly = mlkem_byte_decode(m, 1);
    let mut mu = [0u16; MLKEM_N];
    for idx in 0..MLKEM_N {
        mu[idx] = mlkem_decompress(m_poly[idx], 1);
    }

    // v = NTT^{-1}(t_hat^T o y_hat) + e2 + mu
    let mut ty_hat = [0u16; MLKEM_N];
    for i in 0..k {
        let prod = mlkem_ntt_mul(&t_hat[i], &y_hat[i]);
        ty_hat = mlkem_poly_add(&ty_hat, &prod);
    }
    let v = mlkem_poly_add(&mlkem_poly_add(&mlkem_intt(&ty_hat), &e2), &mu);

    let mut ct = Vec::with_capacity(params.ct_len());
    for i in 0..k {
        let mut u_comp = [0u16; MLKEM_N];
        for idx in 0..MLKEM_N {
            u_comp[idx] = mlkem_compress(u[i][idx], params.du);
        }
        ct.extend_from_slice(&mlkem_byte_encode(&u_comp, params.du));
    }
    let mut v_comp = [0u16; MLKEM_N];
    for idx in 0..MLKEM_N {
        v_comp[idx] = mlkem_compress(v[idx], params.dv);
    }
    ct.extend_from_slice(&mlkem_byte_encode(&v_comp, params.dv));
    Ok(ct)
}

/// Deterministic NIST FIPS 203 `ML-KEM.KeyGen_internal(d, z)`.
pub fn mlkem_keygen_deterministic(
    level: i128,
    d: &[u8; 32],
    z: &[u8; 32],
) -> Result<(Vec<u8>, Vec<u8>), String> {
    let params = MlKemParams::from_level(level)?;
    let k = params.k;

    let mut g_in = [0u8; 33];
    g_in[..32].copy_from_slice(d);
    g_in[32] = k as u8;
    let (rho, sigma) = mlkem_g(&g_in);

    let mut n_ctr = 0u8;
    let mut s_hat = Vec::with_capacity(k);
    for _ in 0..k {
        let si = mlkem_sample_cbd(&sigma, n_ctr, params.eta1);
        s_hat.push(mlkem_ntt(&si));
        n_ctr += 1;
    }
    let mut e_hat = Vec::with_capacity(k);
    for _ in 0..k {
        let ei = mlkem_sample_cbd(&sigma, n_ctr, params.eta1);
        e_hat.push(mlkem_ntt(&ei));
        n_ctr += 1;
    }

    // t_hat = A_hat o s_hat + e_hat
    let mut pk = Vec::with_capacity(params.pk_len());
    for i in 0..k {
        let mut acc = e_hat[i];
        for j in 0..k {
            let a_ij = mlkem_sample_ntt(&rho, i as u8, j as u8);
            let prod = mlkem_ntt_mul(&a_ij, &s_hat[j]);
            acc = mlkem_poly_add(&acc, &prod);
        }
        pk.extend_from_slice(&mlkem_byte_encode(&acc, 12));
    }
    pk.extend_from_slice(&rho);

    let h_pk = sha3_256_bytes(&pk);
    let mut sk = Vec::with_capacity(384 * k + pk.len() + 64);
    for i in 0..k {
        sk.extend_from_slice(&mlkem_byte_encode(&s_hat[i], 12));
    }
    sk.extend_from_slice(&pk);
    sk.extend_from_slice(&h_pk);
    sk.extend_from_slice(z);

    Ok((pk, sk))
}

pub fn mlkem_keygen(level: i128, rng: &mut impl RngCore) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut d = [0u8; 32];
    let mut z = [0u8; 32];
    rng.fill_bytes(&mut d);
    rng.fill_bytes(&mut z);
    mlkem_keygen_deterministic(level, &d, &z)
}

/// Deterministic NIST FIPS 203 `ML-KEM.Encaps_internal(ek, m)` with mandatory `ek` modulus check.
pub fn mlkem_encaps_deterministic(pk: &[u8], m: &[u8; 32]) -> Result<(Vec<u8>, Vec<u8>), String> {
    let params = MlKemParams::from_pk_len(pk.len())?;

    // Mandatory FIPS 203 §7.2 encapsulation-key modulus check before hashing/encrypting.
    for i in 0..params.k {
        let _ = mlkem_byte_decode_12_checked(&pk[384 * i..384 * (i + 1)])?;
    }

    let h_pk = sha3_256_bytes(pk);
    let mut g_in = [0u8; 64];
    g_in[..32].copy_from_slice(m);
    g_in[32..].copy_from_slice(&h_pk);
    let (k_shared, r) = mlkem_g(&g_in);

    let ct = mlkem_pke_encrypt(params, pk, m, &r)?;
    Ok((ct, k_shared.to_vec()))
}

pub fn mlkem_encaps(pk: &[u8], rng: &mut impl RngCore) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut m = [0u8; 32];
    rng.fill_bytes(&mut m);
    mlkem_encaps_deterministic(pk, &m)
}

pub fn mlkem_decaps(sk: &[u8], ct: &[u8]) -> Result<Vec<u8>, String> {
    let params = MlKemParams::from_sk_len(sk.len())?;
    if ct.len() != params.ct_len() {
        return Err(format!(
            "MLKEM invalid ciphertext length {} (expected {})",
            ct.len(),
            params.ct_len()
        ));
    }
    let k = params.k;
    let s_bytes_len = 384 * k;
    let pk_len = params.pk_len();

    let mut s_hat = Vec::with_capacity(k);
    for i in 0..k {
        s_hat.push(mlkem_byte_decode_12_checked(&sk[384 * i..384 * (i + 1)])?);
    }
    let pk = &sk[s_bytes_len..s_bytes_len + pk_len];
    let h_pk = &sk[s_bytes_len + pk_len..s_bytes_len + pk_len + 32];
    if ct_eq_bytes(&sha3_256_bytes(pk), h_pk) == 0 {
        return Err("MLKEM malformed decapsulation key: H(ek) mismatch".to_string());
    }
    let mut z = [0u8; 32];
    z.copy_from_slice(&sk[s_bytes_len + pk_len + 32..s_bytes_len + pk_len + 64]);

    // Decompress ciphertext (u', v')
    let u_chunk = 32 * params.du;
    let mut u_prime = Vec::with_capacity(k);
    for i in 0..k {
        let raw = mlkem_byte_decode(&ct[i * u_chunk..(i + 1) * u_chunk], params.du);
        let mut poly = [0u16; MLKEM_N];
        for idx in 0..MLKEM_N {
            poly[idx] = mlkem_decompress(raw[idx], params.du);
        }
        u_prime.push(poly);
    }
    let v_raw = mlkem_byte_decode(&ct[k * u_chunk..], params.dv);
    let mut v_prime = [0u16; MLKEM_N];
    for idx in 0..MLKEM_N {
        v_prime[idx] = mlkem_decompress(v_raw[idx], params.dv);
    }

    // w = v' - NTT^{-1}(s_hat^T o NTT(u'))
    let mut s_dot_u_hat = [0u16; MLKEM_N];
    for i in 0..k {
        let u_hat_i = mlkem_ntt(&u_prime[i]);
        let prod = mlkem_ntt_mul(&s_hat[i], &u_hat_i);
        s_dot_u_hat = mlkem_poly_add(&s_dot_u_hat, &prod);
    }
    let w = mlkem_poly_sub(&v_prime, &mlkem_intt(&s_dot_u_hat));
    let mut m_bits = [0u16; MLKEM_N];
    for idx in 0..MLKEM_N {
        m_bits[idx] = mlkem_compress(w[idx], 1);
    }
    let m_prime_vec = mlkem_byte_encode(&m_bits, 1);
    let mut m_prime = [0u8; 32];
    m_prime.copy_from_slice(&m_prime_vec);

    // FO transform: re-encrypt and constant-time implicit rejection (zero branch on c == c')
    let mut g_in = [0u8; 64];
    g_in[..32].copy_from_slice(&m_prime);
    g_in[32..].copy_from_slice(h_pk);
    let (k_prime, r_prime) = mlkem_g(&g_in);
    let ct_prime = mlkem_pke_encrypt(params, pk, &m_prime, &r_prime)?;
    let k_bar = mlkem_j(&z, ct);

    let eq_mask = ct_eq_bytes(ct, &ct_prime);
    let mut ss = vec![0u8; 32];
    for i in 0..32 {
        ss[i] = ct_select_u8(eq_mask, k_prime[i], k_bar[i]);
    }
    Ok(ss)
}

