#!/usr/bin/env python3
"""
Benchmark v2 B6: Pure Python 3 NIST FIPS 203 ML-KEM-768 Reference Implementation.
Implements full NTT/INTT (q=3329, n=256, k=3, eta1=2, eta2=2, du=10, dv=4),
SampleNTT (SHAKE-128), SamplePolyCBD (SHAKE-256), K-PKE, and FO ML-KEM-768.
"""
from __future__ import annotations

import hashlib
import os
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 5

Q = 3329
POLY_N = 256
K = 3
ETA1 = 2
ETA2 = 2
DU = 10
DV = 4


def _bit_rev7(x: int) -> int:
    r = 0
    for _ in range(7):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


ZETAS = [pow(17, _bit_rev7(i), Q) for i in range(128)]
ZETAS_BASEMUL = [pow(17, 2 * _bit_rev7(i) + 1, Q) for i in range(128)]
INV_128 = pow(128, Q - 2, Q)


def ntt(f: list[int]) -> list[int]:
    a = f[:]
    k = 1
    length = 128
    while length >= 2:
        for start in range(0, POLY_N, 2 * length):
            zeta = ZETAS[k]
            k += 1
            for j in range(start, start + length):
                t = (zeta * a[j + length]) % Q
                a[j + length] = (a[j] - t) % Q
                a[j] = (a[j] + t) % Q
        length >>= 1
    return a


def intt(f: list[int]) -> list[int]:
    a = f[:]
    k = 127
    length = 2
    while length <= 128:
        for start in range(0, POLY_N, 2 * length):
            zeta = ZETAS[k]
            k -= 1
            for j in range(start, start + length):
                t = a[j]
                a[j] = (t + a[j + length]) % Q
                a[j + length] = (zeta * (a[j + length] - t)) % Q
        length <<= 1
    return [(x * INV_128) % Q for x in a]


def ntt_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * POLY_N
    for i in range(128):
        g = ZETAS_BASEMUL[i]
        a0, a1 = a[2 * i], a[2 * i + 1]
        b0, b1 = b[2 * i], b[2 * i + 1]
        out[2 * i] = (a0 * b0 + a1 * b1 * g) % Q
        out[2 * i + 1] = (a0 * b1 + a1 * b0) % Q
    return out


def poly_add(a: list[int], b: list[int]) -> list[int]:
    return [(x + y) % Q for x, y in zip(a, b)]


def poly_sub(a: list[int], b: list[int]) -> list[int]:
    return [(x - y) % Q for x, y in zip(a, b)]


def sample_ntt(rho: bytes, j: int, i: int) -> list[int]:
    stream = hashlib.shake_128(rho + bytes([j, i])).digest(840)
    coeffs: list[int] = []
    pos = 0
    while len(coeffs) < POLY_N:
        b0, b1, b2 = stream[pos], stream[pos + 1], stream[pos + 2]
        pos += 3
        d1 = b0 + 256 * (b1 & 0x0F)
        d2 = (b1 >> 4) + 16 * b2
        if d1 < Q:
            coeffs.append(d1)
        if d2 < Q and len(coeffs) < POLY_N:
            coeffs.append(d2)
    return coeffs


def sample_cbd(eta: int, seed: bytes, nonce: int) -> list[int]:
    raw = hashlib.shake_256(seed + bytes([nonce])).digest(64 * eta)
    bits = int.from_bytes(raw, "little")
    mask = (1 << eta) - 1
    out = [0] * POLY_N
    for i in range(POLY_N):
        a = (bits & mask).bit_count()
        bits >>= eta
        b = (bits & mask).bit_count()
        bits >>= eta
        out[i] = (a - b) % Q
    return out


def compress(x: int, d: int) -> int:
    return (((x << d) + Q // 2) // Q) & ((1 << d) - 1)


def decompress(y: int, d: int) -> int:
    return ((y * Q) + (1 << (d - 1))) >> d


def byte_encode(poly: list[int], d: int) -> bytes:
    acc = 0
    shift = 0
    for c in poly:
        acc |= c << shift
        shift += d
    return acc.to_bytes(32 * d, "little")


def byte_decode(data: bytes, d: int) -> list[int]:
    val = int.from_bytes(data, "little")
    mask = (1 << d) - 1
    out = [0] * POLY_N
    for i in range(POLY_N):
        c = val & mask
        out[i] = c % Q if d == 12 else c
        val >>= d
    return out


def kpke_keygen(d_seed: bytes) -> tuple[bytes, bytes]:
    g_out = hashlib.sha3_512(d_seed + bytes([K])).digest()
    rho, sigma = g_out[:32], g_out[32:]
    a_hat = [[sample_ntt(rho, j, i) for j in range(K)] for i in range(K)]
    s = [sample_cbd(ETA1, sigma, i) for i in range(K)]
    e = [sample_cbd(ETA1, sigma, K + i) for i in range(K)]
    s_hat = [ntt(p) for p in s]
    e_hat = [ntt(p) for p in e]
    t_hat = []
    for i in range(K):
        acc = e_hat[i]
        for j in range(K):
            acc = poly_add(acc, ntt_mul(a_hat[i][j], s_hat[j]))
        t_hat.append(acc)
    ek_pke = b"".join(byte_encode(p, 12) for p in t_hat) + rho
    dk_pke = b"".join(byte_encode(p, 12) for p in s_hat)
    return ek_pke, dk_pke


def kpke_encrypt(ek_pke: bytes, m: bytes, r_seed: bytes) -> bytes:
    t_hat = [byte_decode(ek_pke[384 * i : 384 * (i + 1)], 12) for i in range(K)]
    rho = ek_pke[384 * K : 384 * K + 32]
    a_hat_t = [[sample_ntt(rho, i, j) for j in range(K)] for i in range(K)]
    r_vec = [ntt(sample_cbd(ETA1, r_seed, i)) for i in range(K)]
    e1 = [sample_cbd(ETA2, r_seed, K + i) for i in range(K)]
    e2 = sample_cbd(ETA2, r_seed, 2 * K)

    u = []
    for i in range(K):
        acc = [0] * POLY_N
        for j in range(K):
            acc = poly_add(acc, ntt_mul(a_hat_t[i][j], r_vec[j]))
        u.append(poly_add(intt(acc), e1[i]))

    v_ntt = [0] * POLY_N
    for i in range(K):
        v_ntt = poly_add(v_ntt, ntt_mul(t_hat[i], r_vec[i]))
    mu = [decompress(bit, 1) for bit in byte_decode(m, 1)]
    v = poly_add(poly_add(intt(v_ntt), e2), mu)

    c1 = b"".join(byte_encode([compress(x, DU) for x in poly], DU) for poly in u)
    c2 = byte_encode([compress(x, DV) for x in v], DV)
    return c1 + c2


def kpke_decrypt(dk_pke: bytes, ct: bytes) -> bytes:
    s_hat = [byte_decode(dk_pke[384 * i : 384 * (i + 1)], 12) for i in range(K)]
    c1_len = 32 * DU * K
    u = [
        ntt([decompress(x, DU) for x in byte_decode(ct[32 * DU * i : 32 * DU * (i + 1)], DU)])
        for i in range(K)
    ]
    v = [decompress(x, DV) for x in byte_decode(ct[c1_len:], DV)]
    su = [0] * POLY_N
    for i in range(K):
        su = poly_add(su, ntt_mul(s_hat[i], u[i]))
    w = poly_sub(v, intt(su))
    return byte_encode([compress(x, 1) for x in w], 1)


def mlkem768_keygen() -> tuple[bytes, bytes]:
    d_seed = os.urandom(32)
    z = os.urandom(32)
    ek, dk_pke = kpke_keygen(d_seed)
    h_ek = hashlib.sha3_256(ek).digest()
    dk = dk_pke + ek + h_ek + z
    return ek, dk


def mlkem768_encaps(ek: bytes) -> tuple[bytes, bytes]:
    m = os.urandom(32)
    h_ek = hashlib.sha3_256(ek).digest()
    g_out = hashlib.sha3_512(m + h_ek).digest()
    k_bar, r_seed = g_out[:32], g_out[32:]
    ct = kpke_encrypt(ek, m, r_seed)
    return ct, k_bar


def mlkem768_decaps(dk: bytes, ct: bytes) -> bytes:
    pke_sk_len = 384 * K
    ek_len = 384 * K + 32
    dk_pke = dk[:pke_sk_len]
    ek = dk[pke_sk_len : pke_sk_len + ek_len]
    h_ek = dk[pke_sk_len + ek_len : pke_sk_len + ek_len + 32]
    z = dk[pke_sk_len + ek_len + 32 : pke_sk_len + ek_len + 64]
    m_prime = kpke_decrypt(dk_pke, ct)
    g_out = hashlib.sha3_512(m_prime + h_ek).digest()
    k_prime, r_prime = g_out[:32], g_out[32:]
    k_reject = hashlib.shake_256(z + ct).digest(32)
    ct_prime = kpke_encrypt(ek, m_prime, r_prime)
    return k_prime if ct == ct_prime else k_reject


def main() -> None:
    for _ in range(N):
        ek, dk = mlkem768_keygen()
        ct, ss_enc = mlkem768_encaps(ek)
        ss_dec = mlkem768_decaps(dk, ct)
        assert ss_enc == ss_dec, "ML-KEM-768 shared secret mismatch"
        assert len(ss_enc) == 32


if __name__ == "__main__":
    main()
