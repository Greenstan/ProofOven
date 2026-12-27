#!/usr/bin/env python3
"""
Benchmark v2 B8: Pure Python 3 Reference for Frontier Research Primitives:
  1. PLBE Traitor Tracing (setup, keygen, encrypt, encrypt_index, decrypt, trace_keys)
  2. NNL01 Complete Subtree Broadcast Encryption (binary tree cover + AEAD)
  3. ABDP15 DDH Inner-Product Functional Encryption over prime-order subgroup (BSGS decrypt)
"""
from __future__ import annotations

import hashlib
import hmac
import math
import os
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 8

# 256-bit safe-prime Schnorr subgroup (p = 2*q + 1 or prime-order subgroup of secp256k1)
# Using RFC 3526 / safe prime group for fast modular exponentiation in pure Python:
# 256-bit prime q and 512-bit prime p = 2*k*q + 1, or secp256k1 curve group.
# Using a 256-bit safe prime P = 2*Q + 1 (exact DDH prime-order subgroup of order Q):
P_SAFE = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F  # field prime
# Generator g of prime-order subgroup of Z_{P_GRP}^* (512-bit safe prime):
# Verified safe prime: P_GRP = 2 * Q_GRP + 1 (256-bit Q_GRP):
# Actually let's use secp256k1 prime-order group (exact 256-bit prime order SECP_N) OR
# a 1024-bit MODP safe prime! Let's use RFC 5114 / RFC 3526 Group 14? Even better:
# RFC 2409 / Oakley 1024-bit safe prime (exact prime-order subgroup order q = (p-1)/2):
P_MODP = int(
    "FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD1"
    "29024E088A67CC74020BBEA63B139B22514A08798E3404DD"
    "EF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245"
    "E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED"
    "EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381"
    "FFFFFFFFFFFFFFFF",
    16,
)
Q_MODP = (P_MODP - 1) // 2
G_MODP = 4  # 2^2 mod P_MODP has exact prime order Q_MODP


def rand_scalar() -> int:
    return (int.from_bytes(os.urandom(32), "big") % (Q_MODP - 1)) + 1


def sym_enc(key: bytes, aad: bytes, pt: bytes) -> tuple[bytes, bytes]:
    ks = hashlib.shake_256(key + b"|enc|" + aad).digest(len(pt))
    ct = bytes(a ^ b for a, b in zip(pt, ks))
    tag = hmac.new(key, aad + ct, hashlib.sha256).digest()
    return ct, tag


def sym_dec(key: bytes, aad: bytes, ct: bytes, tag: bytes) -> bytes | None:
    expected = hmac.new(key, aad + ct, hashlib.sha256).digest()
    if not hmac.compare_digest(expected, tag):
        return None
    ks = hashlib.shake_256(key + b"|enc|" + aad).digest(len(ct))
    return bytes(a ^ b for a, b in zip(ct, ks))


# --- 1. PLBE Traitor Tracing ---
def tt_setup(n_users: int) -> tuple[list[int], list[int]]:
    msk = [rand_scalar() for _ in range(n_users)]
    pk = [pow(G_MODP, s, P_MODP) for s in msk]
    return pk, msk


def tt_keygen(msk: list[int], uid: int) -> tuple[int, int]:
    return (uid, msk[uid - 1])


def tt_encrypt_index(pk: list[int], msg: bytes, cutoff: int) -> dict:
    n = len(pk)
    dek = os.urandom(32)
    r = rand_scalar()
    c0 = pow(G_MODP, r, P_MODP)
    slots = []
    for idx in range(1, n + 1):
        if idx >= cutoff:
            shared = pow(pk[idx - 1], r, P_MODP)
            mask = hashlib.sha256(shared.to_bytes(128, "big") + idx.to_bytes(4, "big")).digest()
            slots.append(bytes(a ^ b for a, b in zip(dek, mask)))
        else:
            slots.append(os.urandom(32))
    ct, tag = sym_enc(dek, b"PLBE-TT", msg)
    return {"c0": c0, "slots": slots, "ct": ct, "tag": tag}


def tt_decrypt(sk: tuple[int, int], ct_obj: dict) -> bytes | None:
    uid, s_u = sk
    shared = pow(ct_obj["c0"], s_u, P_MODP)
    mask = hashlib.sha256(shared.to_bytes(128, "big") + uid.to_bytes(4, "big")).digest()
    dek = bytes(a ^ b for a, b in zip(ct_obj["slots"][uid - 1], mask))
    return sym_dec(dek, b"PLBE-TT", ct_obj["ct"], ct_obj["tag"])


def tt_trace_keys(pk: list[int], pirate_keys: list[tuple[int, int]]) -> int | None:
    if not pirate_keys:
        return None
    n = len(pk)
    probe = b"plbe-trace-probe"

    def pirate_decodes(cutoff: int) -> bool:
        ct = tt_encrypt_index(pk, probe, cutoff)
        return any(tt_decrypt(sk, ct) == probe for sk in pirate_keys)

    if not pirate_decodes(1):
        return None
    lo, hi = 1, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if pirate_decodes(mid):
            lo = mid
        else:
            hi = mid
    return lo


# --- 2. NNL01 Complete Subtree Broadcast Encryption ---
def bc_setup(n_users: int) -> tuple[dict, dict]:
    cap = 1 << (n_users - 1).bit_length()
    node_keys = {node: os.urandom(32) for node in range(1, 2 * cap)}
    return {"n": n_users, "cap": cap, "node_keys": node_keys}, {"n": n_users, "cap": cap, "node_keys": node_keys}


def bc_keygen(msk: dict, uid: int) -> dict:
    leaf = msk["cap"] + (uid - 1)
    path_keys = {}
    cur = leaf
    while cur >= 1:
        path_keys[cur] = msk["node_keys"][cur]
        cur //= 2
    return {"uid": uid, "path_keys": path_keys}


def _cs_cover(cap: int, authorized_set: set[int]) -> list[int]:
    cover: list[int] = []

    def dfs(node: int, lo: int, hi: int) -> None:
        all_in = all(u in authorized_set for u in range(lo, hi + 1))
        if all_in:
            cover.append(node)
            return
        if lo == hi:
            return
        mid = (lo + hi) // 2
        if any(u in authorized_set for u in range(lo, mid + 1)):
            dfs(node * 2, lo, mid)
        if any(u in authorized_set for u in range(mid + 1, hi + 1)):
            dfs(node * 2 + 1, mid + 1, hi)

    dfs(1, 1, cap)
    return cover


def bc_encrypt(pk: dict, authorized: list[int], msg: bytes) -> dict:
    auth_sorted = sorted(set(authorized))
    aad = b"NNL01:" + ",".join(str(u) for u in auth_sorted).encode()
    cover = _cs_cover(pk["cap"], set(auth_sorted))
    dek = os.urandom(32)
    wrapped = {}
    for node in cover:
        nk = pk["node_keys"][node]
        wrapped[node] = sym_enc(nk, aad + node.to_bytes(4, "big"), dek)
    ct, tag = sym_enc(dek, aad, msg)
    return {"cover": cover, "wrapped": wrapped, "ct": ct, "tag": tag}


def bc_decrypt(sk: dict, authorized: list[int], ct_obj: dict) -> bytes | None:
    auth_sorted = sorted(set(authorized))
    aad = b"NNL01:" + ",".join(str(u) for u in auth_sorted).encode()
    for node, nk in sk["path_keys"].items():
        if node in ct_obj["wrapped"]:
            w_ct, w_tag = ct_obj["wrapped"][node]
            dek = sym_dec(nk, aad + node.to_bytes(4, "big"), w_ct, w_tag)
            if dek is not None:
                return sym_dec(dek, aad, ct_obj["ct"], ct_obj["tag"])
    return None


# --- 3. ABDP15 DDH Inner-Product Functional Encryption ---
def ipfe_setup(dim: int) -> tuple[list[int], list[int]]:
    msk = [rand_scalar() for _ in range(dim)]
    pk = [pow(G_MODP, s, P_MODP) for s in msk]
    return pk, msk


def ipfe_keygen(msk: list[int], y_vec: list[int]) -> tuple[list[int], int]:
    sk_y = sum(s * y for s, y in zip(msk, y_vec)) % Q_MODP
    return y_vec, sk_y


def ipfe_encrypt(pk: list[int], x_vec: list[int]) -> tuple[int, list[int]]:
    r = rand_scalar()
    ct0 = pow(G_MODP, r, P_MODP)
    cts = [(pow(h, r, P_MODP) * pow(G_MODP, x % Q_MODP, P_MODP)) % P_MODP for h, x in zip(pk, x_vec)]
    return ct0, cts


def ipfe_decrypt(sk_pair: tuple[list[int], int], ct_pair: tuple[int, list[int]], bound: int = 10000) -> int:
    y_vec, sk_y = sk_pair
    ct0, cts = ct_pair
    prod = 1
    for c_i, y_i in zip(cts, y_vec):
        if y_i >= 0:
            prod = (prod * pow(c_i, y_i, P_MODP)) % P_MODP
        else:
            prod = (prod * pow(pow(c_i, P_MODP - 2, P_MODP), -y_i, P_MODP)) % P_MODP
    denom = pow(ct0, sk_y, P_MODP)
    target = (prod * pow(denom, P_MODP - 2, P_MODP)) % P_MODP

    # Baby-Step Giant-Step over [-bound, bound]
    m = math.isqrt(bound) + 1
    g_inv = pow(G_MODP, P_MODP - 2, P_MODP)
    table = {}
    cur = 1
    for j in range(m):
        table[cur] = j
        cur = (cur * G_MODP) % P_MODP
    # Positive search
    factor = pow(g_inv, m, P_MODP)
    gamma = target
    for i in range(m + 1):
        if gamma in table:
            return i * m + table[gamma]
        gamma = (gamma * factor) % P_MODP
    # Negative search
    factor_pos = pow(G_MODP, m, P_MODP)
    gamma = target
    for i in range(m + 1):
        inv_gamma = pow(gamma, P_MODP - 2, P_MODP)
        if inv_gamma in table:
            return -(i * m + table[inv_gamma])
        gamma = (gamma * factor_pos) % P_MODP
    raise ValueError("IPFE discrete log out of BSGS bound")


def main() -> None:
    # 1) PLBE Traitor Tracing
    pk_tt, msk_tt = tt_setup(N)
    tt_keys = [tt_keygen(msk_tt, u) for u in range(1, N + 1)]
    ct_all = tt_encrypt_index(pk_tt, b"b08:vip-broadcast-key", 1)
    assert tt_decrypt(tt_keys[0], ct_all) == b"b08:vip-broadcast-key"
    assert tt_decrypt(tt_keys[N - 1], ct_all) == b"b08:vip-broadcast-key"

    cutoff = (N // 2) + 1
    ct_cut = tt_encrypt_index(pk_tt, b"b08:trace-probe", cutoff)
    assert tt_decrypt(tt_keys[0], ct_cut) is None
    assert tt_decrypt(tt_keys[cutoff - 2], ct_cut) is None
    assert tt_decrypt(tt_keys[cutoff - 1], ct_cut) == b"b08:trace-probe"
    assert tt_decrypt(tt_keys[N - 1], ct_cut) == b"b08:trace-probe"

    pirate_a, pirate_b = 3, N - 1
    caught = tt_trace_keys(pk_tt, [tt_keys[pirate_a - 1], tt_keys[pirate_b - 1]])
    assert caught in (pirate_a, pirate_b)

    # 2) NNL01 Broadcast Encryption
    pk_bc, msk_bc = bc_setup(N)
    rev1, rev2 = 2, N - 1
    bc_keys = [bc_keygen(msk_bc, u) for u in range(1, N + 1)]
    authorized = [u for u in range(1, N + 1) if u not in (rev1, rev2)]
    ct_bc = bc_encrypt(pk_bc, authorized, b"b08:classified-stream")
    assert bc_decrypt(bc_keys[0], authorized, ct_bc) == b"b08:classified-stream"
    assert bc_decrypt(bc_keys[N - 1], authorized, ct_bc) == b"b08:classified-stream"
    assert bc_decrypt(bc_keys[rev1 - 1], authorized, ct_bc) is None
    assert bc_decrypt(bc_keys[rev2 - 1], authorized, ct_bc) is None

    # 3) ABDP15 IPFE
    pk_ip, msk_ip = ipfe_setup(N)
    vec_x = [(i % 5) + 1 for i in range(N)]
    vec_y = [(i % 3) - 1 for i in range(N)]
    expected_ip = sum(x * y for x, y in zip(vec_x, vec_y))
    ct_ip = ipfe_encrypt(pk_ip, vec_x)
    sk_y = ipfe_keygen(msk_ip, vec_y)
    assert ipfe_decrypt(sk_y, ct_ip) == expected_ip


if __name__ == "__main__":
    main()
