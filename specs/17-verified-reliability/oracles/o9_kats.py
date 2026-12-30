#!/usr/bin/env python3
"""Spec 17 Oracle O9 — Independent Runtime Cryptographic KAT Suite.

Anti-circularity guarantee (§7.1–§7.4):
  - Every expected value is computed independently in Python 3 via `hashlib`,
    `hmac`, `cryptography`, pure-Python standard algorithms (NIST SP 800-232
    Ascon-AEAD128, NSA ePrint 2013/404 SPECK-128/128, FIPS 203 Alg. 9 NTT,
    GF(2^8) 0x11B linear algebra, exact D_{Z,sigma} probability sum), or
    exact published RFC/NIST/Wycheproof test vectors.
  - Expected values are NEVER derived from ProofOven.

Coverage:
  - Positive KATs (12): clean runtime primitives that MUST PASS on `oven`.
  - Negative / broken-primitive KATs (20): confirmed W7 stdlib/runtime defects
    that MUST FAIL on unfixed `oven 0.5.2` (failing-first baseline) and flip to
    PASS once Wave W7 remediates them.

Exit status:
  - 0 if and only if ALL KATs pass.
  - 1 if ANY KAT fails.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import math
import os
import re
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from typing import Callable, List, Optional, Tuple

from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305


# ---------------------------------------------------------------------------
# Independent Pure-Python Reference Implementations (Never from ProofOven)
# ---------------------------------------------------------------------------

MASK64 = (1 << 64) - 1


def _ror64(x: int, r: int) -> int:
    return ((x >> r) | ((x << (64 - r)) & MASK64)) & MASK64


def _rol64(x: int, r: int) -> int:
    return (((x << r) & MASK64) | (x >> (64 - r))) & MASK64


def ref_speck128_128_encrypt(key: bytes, pt: bytes) -> bytes:
    """Independent NSA ePrint 2013/404 SPECK-128/128 (little-endian 64-bit words)."""
    assert len(key) == 16 and len(pt) == 16
    b, a = struct.unpack("<QQ", key)
    y, x = struct.unpack("<QQ", pt)
    for i in range(32):
        x = (_ror64(x, 8) + y) & MASK64
        x ^= b
        y = _rol64(y, 3) ^ x
        a = (_ror64(a, 8) + b) & MASK64
        a ^= i
        b = _rol64(b, 3) ^ a
    return struct.pack("<QQ", y, x)


def _ascon_perm(state: List[int], rounds: int) -> None:
    for r in range(12 - rounds, 12):
        state[2] ^= ((0xF - r) << 4) | r
        state[0] ^= state[4]
        state[4] ^= state[3]
        state[2] ^= state[1]
        t = [(state[i] ^ MASK64) & state[(i + 1) % 5] for i in range(5)]
        for i in range(5):
            state[i] ^= t[(i + 1) % 5]
        state[1] ^= state[0]
        state[0] ^= state[4]
        state[3] ^= state[2]
        state[2] ^= MASK64
        state[0] ^= _ror64(state[0], 19) ^ _ror64(state[0], 28)
        state[1] ^= _ror64(state[1], 61) ^ _ror64(state[1], 39)
        state[2] ^= _ror64(state[2], 1) ^ _ror64(state[2], 6)
        state[3] ^= _ror64(state[3], 10) ^ _ror64(state[3], 17)
        state[4] ^= _ror64(state[4], 7) ^ _ror64(state[4], 41)


def ref_ascon_aead128_encrypt(
    key: bytes, nonce: bytes, aad: bytes, pt: bytes
) -> Tuple[bytes, bytes]:
    """Independent NIST SP 800-232 Ascon-AEAD128 encryption."""
    assert len(key) == 16 and len(nonce) == 16
    k0, k1 = struct.unpack("<QQ", key)
    n0, n1 = struct.unpack("<QQ", nonce)
    # NIST SP 800-232 IV for Ascon-AEAD128
    s = [0x00001000808C0001, k0, k1, n0, n1]
    _ascon_perm(s, 12)
    s[3] ^= k0
    s[4] ^= k1
    if aad:
        ad_pad = aad + b"\x01" + b"\x00" * (15 - (len(aad) % 16))
        for i in range(0, len(ad_pad), 16):
            a0, a1 = struct.unpack("<QQ", ad_pad[i : i + 16])
            s[0] ^= a0
            s[1] ^= a1
            _ascon_perm(s, 8)
    s[4] ^= 1 << 63
    ct = bytearray()
    full_blocks = (len(pt) // 16) * 16
    for i in range(0, full_blocks, 16):
        p0, p1 = struct.unpack("<QQ", pt[i : i + 16])
        s[0] ^= p0
        s[1] ^= p1
        ct += struct.pack("<QQ", s[0], s[1])
        _ascon_perm(s, 8)
    rem = pt[full_blocks:]
    rpad = rem + b"\x01" + b"\x00" * (15 - len(rem))
    r0, r1 = struct.unpack("<QQ", rpad)
    s[0] ^= r0
    s[1] ^= r1
    ct += struct.pack("<QQ", s[0], s[1])[: len(rem)]
    s[2] ^= k0
    s[3] ^= k1
    _ascon_perm(s, 12)
    t0 = s[3] ^ k0
    t1 = s[4] ^ k1
    return bytes(ct), struct.pack("<QQ", t0, t1)


def ref_fips203_ntt(f_in: List[int]) -> List[int]:
    """Independent FIPS 203 Algorithm 9 (ML-KEM negacyclic NTT mod 3329)."""
    q = 3329
    zeta = 17

    def bitrev7(x: int) -> int:
        r = 0
        for _ in range(7):
            r = (r << 1) | (x & 1)
            x >>= 1
        return r

    f = [c % q for c in f_in]
    assert len(f) == 256
    i = 1
    length = 128
    while length >= 2:
        for start in range(0, 256, 2 * length):
            z = pow(zeta, bitrev7(i), q)
            i += 1
            for j in range(start, start + length):
                t = (z * f[j + length]) % q
                f[j + length] = (f[j] - t) % q
                f[j] = (f[j] + t) % q
        length //= 2
    return f


def _gf256_mul(a: int, b: int) -> int:
    res = 0
    for _ in range(8):
        if b & 1:
            res ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return res


def _gf256_inv(a: int) -> int:
    assert a != 0
    # a^254 in GF(2^8)
    r = 1
    base = a
    e = 254
    while e:
        if e & 1:
            r = _gf256_mul(r, base)
        base = _gf256_mul(base, base)
        e >>= 1
    return r


def ref_gf256_mat_mul_2x2(m1: List[List[int]], m2: List[List[int]]) -> List[List[int]]:
    out = [[0, 0], [0, 0]]
    for i in range(2):
        for j in range(2):
            acc = 0
            for k in range(2):
                acc ^= _gf256_mul(m1[i][k], m2[k][j])
            out[i][j] = acc
    return out


def ref_gf256_mat_inv_2x2(m: List[List[int]]) -> List[List[int]]:
    det = _gf256_mul(m[0][0], m[1][1]) ^ _gf256_mul(m[0][1], m[1][0])
    inv_det = _gf256_inv(det)
    return [
        [_gf256_mul(m[1][1], inv_det), _gf256_mul(m[0][1], inv_det)],
        [_gf256_mul(m[1][0], inv_det), _gf256_mul(m[0][0], inv_det)],
    ]


def ref_discrete_gauss_p0(sigma: float) -> float:
    """Exact Pr[X = 0] for D_{Z, sigma}(k) proportional to exp(-k^2 / (2*sigma^2))."""
    z = sum(math.exp(-(k * k) / (2.0 * sigma * sigma)) for k in range(-30, 31))
    return 1.0 / z


# ---------------------------------------------------------------------------
# ProofOven Subprocess Helper
# ---------------------------------------------------------------------------


@dataclass
class KatResult:
    kat_id: str
    kind: str  # "POS" or "NEG"
    finding: str
    passed: bool
    detail: str


def run_oven_roast(
    oven_bin: str, code: str, tmpdir: str, name: str, seed: Optional[int] = 42
) -> Tuple[int, str, dict]:
    path = os.path.join(tmpdir, f"{name}.oven")
    with open(path, "w", encoding="utf-8") as f:
        f.write(code)
    cmd = [oven_bin, "--format", "plain"]
    if seed is not None:
        cmd += ["--seed", str(seed)]
    cmd += ["roast", path]
    proc = subprocess.run(
        cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30
    )
    out = proc.stdout.decode("utf-8", errors="replace")
    kv = {}
    for line in out.splitlines():
        m = re.match(r"^KAT:([A-Za-z0-9_]+)=(.*)$", line.strip())
        if m:
            kv[m.group(1)] = m.group(2).strip()
    return proc.returncode, out, kv


def norm_hex(s: str) -> str:
    s = s.strip().lower()
    if s.startswith("0x"):
        s = s[2:]
    return s


# ---------------------------------------------------------------------------
# Positive KATs (12) — Independent NIST / RFC / Python Cryptography Ground Truth
# ---------------------------------------------------------------------------


def kat_pos_aes128_ecb(oven: str, tmp: str) -> KatResult:
    # FIPS 197 Appendix C.1
    key = bytes.fromhex("000102030405060708090a0b0c0d0e0f")
    pt = bytes.fromhex("00112233445566778899aabbccddeeff")
    enc = Cipher(algorithms.AES(key), modes.ECB()).encryptor()
    exp_ct = enc.update(pt) + enc.finalize()
    assert exp_ct.hex() == "69c4e0d86a7b0430d8cdb78070b4c55a"
    code = f"""
let k = Hex("{key.hex()}")
let pt = Hex("{pt.hex()}")
let ct = AES128.encrypt(key = k, pt = pt)
let rt = AES128.decrypt(key = k, ct = ct)
print("KAT:ct=" || str(ct))
print("KAT:rt=" || str(rt))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_aes128")
    ok = rc == 0 and norm_hex(kv.get("ct", "")) == exp_ct.hex() and norm_hex(kv.get("rt", "")) == pt.hex()
    return KatResult("POS-AES128-ECB", "POS", "FIPS-197-C1", ok, f"ct={kv.get('ct')} exp=0x{exp_ct.hex()}")


def kat_pos_aes256_ecb(oven: str, tmp: str) -> KatResult:
    # FIPS 197 Appendix C.3
    key = bytes.fromhex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
    pt = bytes.fromhex("00112233445566778899aabbccddeeff")
    enc = Cipher(algorithms.AES(key), modes.ECB()).encryptor()
    exp_ct = enc.update(pt) + enc.finalize()
    assert exp_ct.hex() == "8ea2b7ca516745bfeafc49904b496089"
    code = f"""
let k = Hex("{key.hex()}")
let pt = Hex("{pt.hex()}")
let ct = AES256.encrypt(key = k, pt = pt)
let rt = AES256.decrypt(key = k, ct = ct)
print("KAT:ct=" || str(ct))
print("KAT:rt=" || str(rt))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_aes256")
    ok = rc == 0 and norm_hex(kv.get("ct", "")) == exp_ct.hex() and norm_hex(kv.get("rt", "")) == pt.hex()
    return KatResult("POS-AES256-ECB", "POS", "FIPS-197-C3", ok, f"ct={kv.get('ct')} exp=0x{exp_ct.hex()}")


def kat_pos_aes128_gcm(oven: str, tmp: str) -> KatResult:
    # NIST SP 800-38D Test Case 4 (non-empty AAD and PT)
    key = bytes.fromhex("feffe9928665731c6d6a8f9467308308")
    nonce = bytes.fromhex("cafebabefacedbaddecaf888")
    aad = bytes.fromhex("feedfacedeadbeeffeedfacedeadbeefabaddad2")
    pt = bytes.fromhex(
        "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72"
        "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"
    )
    ct_tag = AESGCM(key).encrypt(nonce, pt, aad)
    exp_ct, exp_tag = ct_tag[:-16], ct_tag[-16:]
    code = f"""
let k = Hex("{key.hex()}")
let n = Hex("{nonce.hex()}")
let aad = Hex("{aad.hex()}")
let pt = Hex("{pt.hex()}")
let (ct, tag) = AES_GCM.encrypt(key = k, nonce = n, aad = aad, pt = pt)
let rt = AES_GCM.decrypt(key = k, nonce = n, aad = aad, ct = ct, tag = tag)
print("KAT:ct=" || str(ct))
print("KAT:tag=" || str(tag))
print("KAT:rt=" || str(rt))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_aesgcm")
    ok = (
        rc == 0
        and norm_hex(kv.get("ct", "")) == exp_ct.hex()
        and norm_hex(kv.get("tag", "")) == exp_tag.hex()
        and norm_hex(kv.get("rt", "")) == pt.hex()
    )
    return KatResult("POS-AES128-GCM", "POS", "NIST-SP800-38D", ok, f"tag={kv.get('tag')} exp=0x{exp_tag.hex()}")


def kat_pos_chacha20_poly1305(oven: str, tmp: str) -> KatResult:
    # RFC 8439 Section 2.8.2
    key = bytes.fromhex("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")
    nonce = bytes.fromhex("070000004041424344454647")
    aad = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
    pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
    ct_tag = ChaCha20Poly1305(key).encrypt(nonce, pt, aad)
    exp_ct, exp_tag = ct_tag[:-16], ct_tag[-16:]
    code = f"""
let k = Hex("{key.hex()}")
let n = Hex("{nonce.hex()}")
let aad = Hex("{aad.hex()}")
let pt = Hex("{pt.hex()}")
let (ct, tag) = ChaCha20_Poly1305.encrypt(key = k, nonce = n, aad = aad, pt = pt)
let rt = ChaCha20_Poly1305.decrypt(key = k, nonce = n, aad = aad, ct = ct, tag = tag)
print("KAT:ct=" || str(ct))
print("KAT:tag=" || str(tag))
print("KAT:rt=" || str(rt))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_chacha")
    ok = (
        rc == 0
        and norm_hex(kv.get("ct", "")) == exp_ct.hex()
        and norm_hex(kv.get("tag", "")) == exp_tag.hex()
        and norm_hex(kv.get("rt", "")) == pt.hex()
    )
    return KatResult("POS-CHACHA20-POLY1305", "POS", "RFC-8439", ok, f"tag={kv.get('tag')} exp=0x{exp_tag.hex()}")


def kat_pos_sha256(oven: str, tmp: str) -> KatResult:
    exp_empty = hashlib.sha256(b"").hexdigest()
    exp_abc = hashlib.sha256(b"abc").hexdigest()
    code = """
print("KAT:empty=" || str(SHA256(Hex(""))))
print("KAT:abc=" || str(SHA256(Utf8("abc"))))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_sha256")
    ok = rc == 0 and norm_hex(kv.get("empty", "")) == exp_empty and norm_hex(kv.get("abc", "")) == exp_abc
    return KatResult("POS-SHA256", "POS", "FIPS-180-4", ok, f"abc={kv.get('abc')}")


def kat_pos_sha3_256(oven: str, tmp: str) -> KatResult:
    exp_empty = hashlib.sha3_256(b"").hexdigest()
    exp_abc = hashlib.sha3_256(b"abc").hexdigest()
    code = """
print("KAT:empty=" || str(SHA3_256(Hex(""))))
print("KAT:abc=" || str(SHA3_256(Utf8("abc"))))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_sha3")
    ok = rc == 0 and norm_hex(kv.get("empty", "")) == exp_empty and norm_hex(kv.get("abc", "")) == exp_abc
    return KatResult("POS-SHA3-256", "POS", "FIPS-202", ok, f"abc={kv.get('abc')}")


def kat_pos_blake3(oven: str, tmp: str) -> KatResult:
    # Official BLAKE3 test vectors (https://github.com/BLAKE3-team/BLAKE3/blob/master/test_vectors/test_vectors.json)
    exp_empty = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    exp_abc = "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    code = """
print("KAT:empty=" || str(BLAKE3(Hex(""))))
print("KAT:abc=" || str(BLAKE3(Utf8("abc"))))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_blake3")
    ok = rc == 0 and norm_hex(kv.get("empty", "")) == exp_empty and norm_hex(kv.get("abc", "")) == exp_abc
    return KatResult("POS-BLAKE3", "POS", "BLAKE3-SPEC", ok, f"abc={kv.get('abc')}")


def kat_pos_hmac_sha256(oven: str, tmp: str) -> KatResult:
    # RFC 4231 Test Cases 1 and 2
    k1 = bytes.fromhex("0b" * 20)
    m1 = b"Hi There"
    exp1 = hmac.new(k1, m1, hashlib.sha256).hexdigest()
    k2 = b"Jefe"
    m2 = b"what do ya want for nothing?"
    exp2 = hmac.new(k2, m2, hashlib.sha256).hexdigest()
    code = f"""
print("KAT:t1=" || str(HMAC_SHA256(Hex("{k1.hex()}"), Hex("{m1.hex()}"))))
print("KAT:t2=" || str(HMAC_SHA256(Hex("{k2.hex()}"), Hex("{m2.hex()}"))))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_hmac")
    ok = rc == 0 and norm_hex(kv.get("t1", "")) == exp1 and norm_hex(kv.get("t2", "")) == exp2
    return KatResult("POS-HMAC-SHA256", "POS", "RFC-4231", ok, f"t1={kv.get('t1')}")


def kat_pos_ascon_aead128(oven: str, tmp: str) -> KatResult:
    key = bytes.fromhex("000102030405060708090a0b0c0d0e0f")
    nonce = bytes.fromhex("101112131415161718191a1b1c1d1e1f")
    aad = b"ProofOven-AAD"
    pt = b"Ascon NIST SP 800-232 KAT payload!"
    exp_ct, exp_tag = ref_ascon_aead128_encrypt(key, nonce, aad, pt)
    code = f"""
let k = Hex("{key.hex()}")
let n = Hex("{nonce.hex()}")
let aad = Hex("{aad.hex()}")
let pt = Hex("{pt.hex()}")
let (ct, tag) = Ascon.encrypt(key = k, nonce = n, aad = aad, pt = pt)
let rt = Ascon.decrypt(key = k, nonce = n, aad = aad, ct = ct, tag = tag)
print("KAT:ct=" || str(ct))
print("KAT:tag=" || str(tag))
print("KAT:rt=" || str(rt))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_ascon")
    ok = (
        rc == 0
        and norm_hex(kv.get("ct", "")) == exp_ct.hex()
        and norm_hex(kv.get("tag", "")) == exp_tag.hex()
        and norm_hex(kv.get("rt", "")) == pt.hex()
    )
    return KatResult("POS-ASCON-AEAD128", "POS", "NIST-SP800-232", ok, f"tag={kv.get('tag')} exp=0x{exp_tag.hex()}")


def kat_pos_speck128_128(oven: str, tmp: str) -> KatResult:
    # NSA ePrint 2013/404 SPECK-128/128 vector in LE byte order
    key = bytes.fromhex("000102030405060708090a0b0c0d0e0f")
    pt = bytes.fromhex("206d616465206974206571756976616c")
    exp_ct = ref_speck128_128_encrypt(key, pt)
    assert exp_ct.hex() == "180d575cdffe60786532787951985da6"
    code = f"""
let k = Hex("{key.hex()}")
let pt = Hex("{pt.hex()}")
let ct = SPECK.encrypt(key = k, pt = pt)
let rt = SPECK.decrypt(key = k, ct = ct)
print("KAT:ct=" || str(ct))
print("KAT:rt=" || str(rt))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_speck")
    ok = rc == 0 and norm_hex(kv.get("ct", "")) == exp_ct.hex() and norm_hex(kv.get("rt", "")) == pt.hex()
    return KatResult("POS-SPECK-128-128", "POS", "ePrint-2013/404", ok, f"ct={kv.get('ct')} exp=0x{exp_ct.hex()}")


def kat_pos_p256_p384_sec1(oven: str, tmp: str) -> KatResult:
    # Independent SEC1 2*G check via Python cryptography
    p256_2g = ec.derive_private_key(2, ec.SECP256R1()).public_key().public_numbers()
    p384_2g = ec.derive_private_key(2, ec.SECP384R1()).public_key().public_numbers()
    code = """
let p2 = 2 * P256.generator()
let p3 = 2 * P384.generator()
print("KAT:p2x=" || str(p2.x))
print("KAT:p2y=" || str(p2.y))
print("KAT:p3x=" || str(p3.x))
print("KAT:p3y=" || str(p3.y))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_ec_nist")
    ok = (
        rc == 0
        and kv.get("p2x") == str(p256_2g.x)
        and kv.get("p2y") == str(p256_2g.y)
        and kv.get("p3x") == str(p384_2g.x)
        and kv.get("p3y") == str(p384_2g.y)
    )
    return KatResult("POS-P256-P384-2G", "POS", "FIPS-186-4", ok, f"p2x_ok={kv.get('p2x') == str(p256_2g.x)}")


def kat_pos_mlkem768(oven: str, tmp: str) -> KatResult:
    # FIPS 203 Table 2 parameter sizes for ML-KEM-768: ek=1184, dk=2400, ct=1088, ss=32
    code = """
let (ek, dk) = MLKEM.keygen(768)
let (ct, ss1) = MLKEM.encaps(ek)
let ss2 = MLKEM.decaps(dk, ct)
print("KAT:ek_len=" || str(len(ek)))
print("KAT:dk_len=" || str(len(dk)))
print("KAT:ct_len=" || str(len(ct)))
print("KAT:ss_len=" || str(len(ss1)))
print("KAT:eq=" || str(ss1 == ss2))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "pos_mlkem768")
    ok = (
        rc == 0
        and kv.get("ek_len") == "1184"
        and kv.get("dk_len") == "2400"
        and kv.get("ct_len") == "1088"
        and kv.get("ss_len") == "32"
        and kv.get("eq") == "true"
    )
    return KatResult("POS-MLKEM-768", "POS", "FIPS-203", ok, f"ek={kv.get('ek_len')} ct={kv.get('ct_len')} eq={kv.get('eq')}")


# ---------------------------------------------------------------------------
# Negative / Broken-Primitive KATs (20) — Must FAIL on unfixed oven 0.5.2
# ---------------------------------------------------------------------------


def kat_neg_zkp_fake_witness(oven: str, tmp: str) -> KatResult:
    code = """
let g = Ristretto255.generator()
let stmt = 7 * g
let pf = ZKP.prove(stmt, 999999)
print("KAT:ver=" || str(ZKP.verify(stmt, pf)))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_zkp")
    # Post-fix: either prove errors (rc != 0) or verify returns false.
    ok = (rc != 0) or (kv.get("ver") == "false")
    return KatResult("NEG-ZKP-FAKE-WITNESS", "NEG", "DEEP-EVAL-02", ok, f"rc={rc} ver={kv.get('ver')}")


def kat_neg_sigmabullets_false_stmt(oven: str, tmp: str) -> KatResult:
    code = """
let pf = SigmaBullets.prove("dlog", "0 == 1", "")
print("KAT:ver=" || str(SigmaBullets.verify("dlog", "0 == 1", pf)))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_sigma_false")
    ok = (rc != 0) or (kv.get("ver") == "false")
    return KatResult("NEG-SIGMABULLETS-FALSE-STMT", "NEG", "DEEP-EVAL-02", ok, f"rc={rc} ver={kv.get('ver')}")


def kat_neg_sigmabullets_forged_ipa(oven: str, tmp: str) -> KatResult:
    code = """
let ipa = SigmaBullets.prove_ipa([1, 2, 3, 4], [5, 6, 7, 8])
let tampered = {
  "__type": "IPAProof", "scheme": ipa["scheme"], "n": ipa["n"],
  "commitment": ipa["commitment"], "inner_product": 999999999,
  "L": ipa["L"], "R": ipa["R"], "a_final": ipa["a_final"], "b_final": ipa["b_final"]
}
print("KAT:ver=" || str(SigmaBullets.verify_ipa(tampered)))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_ipa")
    ok = rc == 0 and kv.get("ver") == "false"
    return KatResult("NEG-SIGMABULLETS-FORGED-IPA", "NEG", "R2-STD-05", ok, f"rc={rc} ver={kv.get('ver')}")


def kat_neg_vdf_zero_forgery(oven: str, tmp: str) -> KatResult:
    code = """
print("KAT:v10=" || str(std.adv.VDF.verify(3, 0, 0, 10, 77)))
print("KAT:v1e9=" || str(std.adv.VDF.verify(3, 0, 0, 1000000000, 77)))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_vdf")
    ok = rc == 0 and kv.get("v10") == "false" and kv.get("v1e9") == "false"
    return KatResult("NEG-VDF-ZERO-FORGERY", "NEG", "DEEP-EVAL-03", ok, f"v10={kv.get('v10')} v1e9={kv.get('v1e9')}")


def kat_neg_bls_trailing_bytes(oven: str, tmp: str) -> KatResult:
    code = """
let g2 = BLS12_381.g2()
let pk = BLS12_381.scalar_mul_g2(g2, 424242)
let sig = BLS12_381.sign(424242, Utf8("hello bls"))
print("KAT:ver=" || str(BLS12_381.verify(pk["bytes"] || Hex("deadbeef"), Utf8("hello bls"), sig["bytes"] || Hex("cafebabe"))))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_bls_trail")
    ok = (rc != 0) or (kv.get("ver") == "false")
    return KatResult("NEG-BLS12381-TRAILING-BYTES", "NEG", "R2-STD-04", ok, f"rc={rc} ver={kv.get('ver')}")


def kat_neg_bls_rfc9380_nul_dst(oven: str, tmp: str) -> KatResult:
    # IETF draft-irtf-cfrg-bls-signature Basic ciphersuite requires _NUL_ suffix
    code = """
let sig1 = BLS12_381.sign(1, Utf8("abc"))
let h_nul = BLS12_381.hash_to_g1(Utf8("abc"), "BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_")
print("KAT:eq_nul=" || str(sig1 == h_nul))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_bls_dst")
    ok = rc == 0 and kv.get("eq_nul") == "true"
    return KatResult("NEG-BLS12381-RFC9380-NUL-DST", "NEG", "AUD-STD-11", ok, f"eq_nul={kv.get('eq_nul')}")


def kat_neg_frost_id_and_mall(oven: str, tmp: str) -> KatResult:
    code = """
import std.adv.FROST
let O = Ristretto255.identity()
let id_ver = FROST.verify(O, Hex("68656c6c6f"), (O, 0))
let (gpk, shares) = FROST.keygen(2, 3)
let (n1, c1) = FROST.nonce_commit(shares[0])
let (n2, c2) = FROST.nonce_commit(shares[1])
let comms = [c1, c2]
let z1 = FROST.sign_share(shares[0], n1, comms, Utf8("frost"))
let z2 = FROST.sign_share(shares[1], n2, comms, Utf8("frost"))
let sig = FROST.aggregate(comms, [z1, z2], Utf8("frost"))
let mall_ver = FROST.verify(gpk, Utf8("frost"), (sig[0], sig[1] + Ristretto255.order()))
print("KAT:id_ver=" || str(id_ver))
print("KAT:mall_ver=" || str(mall_ver))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_frost")
    ok = rc == 0 and kv.get("id_ver") == "false" and kv.get("mall_ver") == "false"
    return KatResult("NEG-FROST-ID-AND-MALL", "NEG", "DEEP-EVAL-06,R2-STD-08", ok, f"id={kv.get('id_ver')} mall={kv.get('mall_ver')}")


def kat_neg_adaptorsig_id_and_mall(oven: str, tmp: str) -> KatResult:
    code = """
import std.adv.AdaptorSig
let O = Ristretto255.identity()
let id_ver = AdaptorSig.verify(O, Hex("68656c6c6f"), (O, 0))
let pre_id = AdaptorSig.pre_verify(O, O, Utf8("forged"), { "R": O, "T": O, "s_hat": 0 })
let (sk, pk) = AdaptorSig.keygen()
let (t_wit, T_stmt) = AdaptorSig.gen_statement()
let ps = AdaptorSig.pre_sign(sk, T_stmt, Utf8("swap"))
let asig = AdaptorSig.adapt(ps, t_wit)
let mall_ver = AdaptorSig.verify(pk, Utf8("swap"), (asig[0], asig[1] + Ristretto255.order()))
print("KAT:id_ver=" || str(id_ver))
print("KAT:pre_id=" || str(pre_id))
print("KAT:mall_ver=" || str(mall_ver))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_adaptor")
    ok = rc == 0 and kv.get("id_ver") == "false" and kv.get("pre_id") == "false" and kv.get("mall_ver") == "false"
    return KatResult("NEG-ADAPTORSIG-ID-AND-MALL", "NEG", "DEEP-EVAL-06,R2-STD-08", ok, f"id={kv.get('id_ver')} pre={kv.get('pre_id')} mall={kv.get('mall_ver')}")


def kat_neg_abe_identity_pk(oven: str, tmp: str) -> KatResult:
    code = """
import std.adv.ABE
let zero_pk = { "__type": "ABE_PK", "h2": BLS12_381.identity_g2(), "egg_alpha": BLS12_381.gt_identity() }
let ct = ABE.encrypt(zero_pk, ["A"], 1, "secret_abe")
let fake_sk = {
  "__type": "ABE_SK", "D": BLS12_381.identity_g1(), "attrs": ["A"],
  "attr_keys": { "A": { "d_a": BLS12_381.identity_g1(), "dp_a": BLS12_381.identity_g2() } }
}
print("KAT:dec=" || str(ABE.decrypt(fake_sk, ct)))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_abe")
    ok = (rc != 0) or (kv.get("dec") != "secret_abe")
    return KatResult("NEG-ABE-IDENTITY-PK", "NEG", "R2-STD-09", ok, f"rc={rc} dec={kv.get('dec')}")


def kat_neg_ipfe_identity_pk(oven: str, tmp: str) -> KatResult:
    code = """
import std.adv.IPFE
let id = Ristretto255.identity()
let ct = IPFE.encrypt({ "__type": "IPFE_PK", "dim": 2, "h": [id, id] }, [42, 7])
print("KAT:dec=" || str(IPFE.decrypt({ "__type": "IPFE_SK", "dim": 2, "y": [1, 0], "sk_y": 0 }, ct)))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_ipfe")
    ok = (rc != 0) or (kv.get("dec") != "42")
    return KatResult("NEG-IPFE-IDENTITY-PK", "NEG", "R2-STD-09", ok, f"rc={rc} dec={kv.get('dec')}")


def kat_neg_shamir_n_ge_p(oven: str, tmp: str) -> KatResult:
    code = """
let sh = Shamir.split(4, 3, 5, 5)
print("KAT:leak=" || str(sh[4][1]))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_shamir")
    # Post-fix: Shamir.split must reject n >= p (rc != 0)
    ok = rc != 0
    return KatResult("NEG-SHAMIR-N-GE-P", "NEG", "DEEP-EVAL-07", ok, f"rc={rc} share5={kv.get('leak')}")


def kat_neg_merkle_cve2012(oven: str, tmp: str) -> KatResult:
    code = """
print("KAT:collide=" || str(merkle_root(["a", "b", "c"]) == merkle_root(["a", "b", "c", "c"])))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_merkle")
    ok = rc == 0 and kv.get("collide") == "false"
    return KatResult("NEG-MERKLE-CVE-2012-2459", "NEG", "R2-STD-06", ok, f"collide={kv.get('collide')}")


def kat_neg_poseidon2_collisions(oven: str, tmp: str) -> KatResult:
    code = """
print("KAT:c1=" || str(Poseidon2.hash(Hex("00")) == Poseidon2.hash(Hex("0000"))))
print("KAT:c2=" || str(Poseidon2.hash(Hex("01")) == Poseidon2.hash(Hex("0001"))))
print("KAT:c3=" || str(Poseidon2.hash("abcdefg", "h") == Poseidon2.hash("abcdefgh")))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_poseidon2")
    ok = rc == 0 and kv.get("c1") == "false" and kv.get("c2") == "false" and kv.get("c3") == "false"
    return KatResult("NEG-POSEIDON2-COLLISIONS", "NEG", "R2-STD-07", ok, f"c1={kv.get('c1')} c2={kv.get('c2')} c3={kv.get('c3')}")


def kat_neg_hash_neg_int(oven: str, tmp: str) -> KatResult:
    code = """
print("KAT:sha_eq=" || str(SHA256(-1) == SHA256(1)))
print("KAT:b3_eq=" || str(BLAKE3(-5) == BLAKE3(5)))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_hash_sign")
    # Post-fix: either rejects signed int in hash (rc != 0) or produces distinct digests
    ok = (rc != 0) or (kv.get("sha_eq") == "false" and kv.get("b3_eq") == "false")
    return KatResult("NEG-HASH-NEG-INT-COLLISION", "NEG", "R3-VM-01", ok, f"rc={rc} sha_eq={kv.get('sha_eq')} b3_eq={kv.get('b3_eq')}")


def kat_neg_ristretto255_rfc9496(oven: str, tmp: str) -> KatResult:
    # RFC 9496 Appendix A.1 official test vectors for 0*B, 1*B, 2*B
    exp_b0 = "0000000000000000000000000000000000000000000000000000000000000000"
    exp_b1 = "e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76"
    exp_b2 = "6a493210f7499cd17fecb510ae0cea23a110e8d5b901f8acadd3095c73a3b919"
    code = """
print("KAT:b0=" || Ristretto255.identity().to_hex)
print("KAT:b1=" || Ristretto255.G.to_hex)
print("KAT:b2=" || (Ristretto255.G + Ristretto255.G).to_hex)
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_ristretto")
    ok = (
        rc == 0
        and norm_hex(kv.get("b0", "")) == exp_b0
        and norm_hex(kv.get("b1", "")) == exp_b1
        and norm_hex(kv.get("b2", "")) == exp_b2
    )
    return KatResult("NEG-RISTRETTO255-RFC9496", "NEG", "AUD-EC-01", ok, f"b1={kv.get('b1', '')[:16]}... exp={exp_b1[:16]}...")


def kat_neg_elgamal_identity_pk(oven: str, tmp: str) -> KatResult:
    code = """
let ct1 = ElGamal.encrypt(P256.identity(), 42)
let ct2 = ElGamal.encrypt(Ristretto255.identity(), 137)
print("KAT:d1=" || str(ElGamal.decrypt(0, ct1)))
print("KAT:d2=" || str(ElGamal.decrypt(0, ct2)))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_elgamal")
    ok = (rc != 0) or (kv.get("d1") != "42" and kv.get("d2") != "137")
    return KatResult("NEG-ELGAMAL-IDENTITY-PK", "NEG", "AUD-EVAL-06,DEEP-EVAL-21", ok, f"rc={rc} d1={kv.get('d1')} d2={kv.get('d2')}")


def kat_neg_ntt_fips203(oven: str, tmp: str) -> KatResult:
    poly = [0] * 256
    poly[1] = 1
    exp_first8 = ref_fips203_ntt(poly)[:8]
    assert exp_first8 == [0, 1, 0, 1, 0, 1, 0, 1]
    code = """
import std.poly.ntt
let v = [0 | _ in 0..256]
v[1] = 1
let x = ntt(v)
print("KAT:first8=" || str(x[0..8]))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_ntt")
    ok = rc == 0 and kv.get("first8") == str(exp_first8)
    return KatResult("NEG-NTT-FIPS203-NEGACYCLIC", "NEG", "AUD-STD-1", ok, f"got={kv.get('first8')} exp={exp_first8}")


def kat_neg_matrix_gf256(oven: str, tmp: str) -> KatResult:
    m = [[1, 2], [3, 4]]
    exp_sq = ref_gf256_mat_mul_2x2(m, m)
    exp_inv = ref_gf256_mat_inv_2x2(m)
    code = """
let F = GF(2^8, 0x11B)
let M = Matrix(F, [[1, 2], [3, 4]])
let sq = mat_mul(M, M)
let mi = inv(M)
print("KAT:sq00=" || str(sq[0][0]))
print("KAT:inv00=" || str(mi[0][0]))
print("KAT:inv10=" || str(mi[1][0]))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_mat_gf")
    exp_sq00 = f"GF(2^8)(0x{exp_sq[0][0]:02x})"
    exp_inv00 = f"GF(2^8)(0x{exp_inv[0][0]:02x})"
    exp_inv10 = f"GF(2^8)(0x{exp_inv[1][0]:02x})"
    ok = (
        rc == 0
        and kv.get("sq00") == exp_sq00
        and kv.get("inv00") == exp_inv00
        and kv.get("inv10") == exp_inv10
    )
    return KatResult("NEG-MATRIX-GF256-INV", "NEG", "AUD-MAT-01", ok, f"inv00={kv.get('inv00', '')[:20]} exp={exp_inv00}")


def kat_neg_discrete_gauss_tvd(oven: str, tmp: str) -> KatResult:
    sigma = 0.5
    exp_p0 = ref_discrete_gauss_p0(sigma)  # ~0.78657
    n_samples = 10000
    code = f"""
let zeros = 0
for _ in 0..{n_samples}:
  let x = discrete_gauss(0.5)
  if x == 0:
    zeros = zeros + 1
print("KAT:zeros=" || str(zeros))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_dgauss", seed=42)
    if rc == 0 and "zeros" in kv:
        p_hat = int(kv["zeros"]) / n_samples
        err = abs(p_hat - exp_p0)
        ok = err < 0.03
        detail = f"p_hat(0)={p_hat:.4f} exp={exp_p0:.4f} |err|={err:.4f}"
    else:
        ok = False
        detail = f"rc={rc} missing zeros"
    return KatResult("NEG-DISCRETE-GAUSS-TVD", "NEG", "DEEP-LAT-11", ok, detail)


def kat_neg_ec_cross_curve(oven: str, tmp: str) -> KatResult:
    code = """
let gp256 = P256.generator()
let gp384 = P384.generator()
let c1 = P256.is_on_curve(gp384)
let c2 = Ristretto255.is_on_curve(gp256)
let p256_p = 115792089210356248762697446949407573530086143415290314195533631308867097853951
let bad = { "__type": "ECPoint", "curve": "P256", "x": gp256.x + p256_p, "y": gp256.y, "inf": false }
let c3 = P256.is_on_curve(bad)
print("KAT:c1=" || str(c1))
print("KAT:c2=" || str(c2))
print("KAT:c3=" || str(c3))
"""
    rc, out, kv = run_oven_roast(oven, code, tmp, "neg_ec_cross")
    ok = rc == 0 and kv.get("c1") == "false" and kv.get("c2") == "false" and kv.get("c3") == "false"
    return KatResult("NEG-EC-CROSS-CURVE-NONCANON", "NEG", "DEEP-EVAL-05", ok, f"c1={kv.get('c1')} c2={kv.get('c2')} c3={kv.get('c3')}")


ALL_KATS: List[Callable[[str, str], KatResult]] = [
    # Positive KATs (12)
    kat_pos_aes128_ecb,
    kat_pos_aes256_ecb,
    kat_pos_aes128_gcm,
    kat_pos_chacha20_poly1305,
    kat_pos_sha256,
    kat_pos_sha3_256,
    kat_pos_blake3,
    kat_pos_hmac_sha256,
    kat_pos_ascon_aead128,
    kat_pos_speck128_128,
    kat_pos_p256_p384_sec1,
    kat_pos_mlkem768,
    # Negative / Broken-Primitive KATs (20)
    kat_neg_zkp_fake_witness,
    kat_neg_sigmabullets_false_stmt,
    kat_neg_sigmabullets_forged_ipa,
    kat_neg_vdf_zero_forgery,
    kat_neg_bls_trailing_bytes,
    kat_neg_bls_rfc9380_nul_dst,
    kat_neg_frost_id_and_mall,
    kat_neg_adaptorsig_id_and_mall,
    kat_neg_abe_identity_pk,
    kat_neg_ipfe_identity_pk,
    kat_neg_shamir_n_ge_p,
    kat_neg_merkle_cve2012,
    kat_neg_poseidon2_collisions,
    kat_neg_hash_neg_int,
    kat_neg_ristretto255_rfc9496,
    kat_neg_elgamal_identity_pk,
    kat_neg_ntt_fips203,
    kat_neg_matrix_gf256,
    kat_neg_discrete_gauss_tvd,
    kat_neg_ec_cross_curve,
]


def main() -> int:
    ap = argparse.ArgumentParser(description="Spec 17 Oracle O9 — Runtime Cryptographic KAT Suite")
    ap.add_argument(
        "--oven",
        default="compiler/target/release/oven",
        help="Path to oven release binary (default: compiler/target/release/oven)",
    )
    args = ap.parse_args()

    ver_proc = subprocess.run([args.oven, "--version"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    ver_str = ver_proc.stdout.decode("utf-8", errors="replace").strip()

    results: List[KatResult] = []
    with tempfile.TemporaryDirectory(prefix="po-o9-kats-") as tmpdir:
        for fn in ALL_KATS:
            results.append(fn(args.oven, tmpdir))

    print(f"=== Spec 17 Oracle O9 — Runtime Cryptographic KAT Suite ({ver_str}) ===")
    print(f"{'STATUS':<8} {'KIND':<4} {'KAT ID':<30} {'REF / FINDING':<22} DETAIL")
    print("-" * 100)
    for r in results:
        st = "PASS" if r.passed else "FAIL"
        print(f"{st:<8} {r.kind:<4} {r.kat_id:<30} {r.finding:<22} {r.detail}")
    print("-" * 100)

    pos_total = sum(1 for r in results if r.kind == "POS")
    pos_pass = sum(1 for r in results if r.kind == "POS" and r.passed)
    neg_total = sum(1 for r in results if r.kind == "NEG")
    neg_pass = sum(1 for r in results if r.kind == "NEG" and r.passed)
    total = len(results)
    passed = pos_pass + neg_pass
    failed = total - passed

    print(f"POSITIVE KATs : {pos_pass}/{pos_total} PASSED, {pos_total - pos_pass} FAILED")
    print(f"NEGATIVE KATs : {neg_pass}/{neg_total} PASSED, {neg_total - neg_pass} FAILED")
    print(f"SUMMARY       : PASSED={passed}  FAILED={failed}  TOTAL={total}")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
