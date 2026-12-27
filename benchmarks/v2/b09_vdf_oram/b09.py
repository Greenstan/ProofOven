#!/usr/bin/env python3
"""
Benchmark v2 B9: Pure Python 3 Reference for Wesolowski VDF + RSW Time-Lock Puzzle +
Stefanov Path ORAM (64 accesses on 32-block binary tree, Z=4).
"""
from __future__ import annotations

import hashlib
import hmac
import os
import random
import sys

DELAY_T = int(sys.argv[1]) if len(sys.argv) > 1 else 64


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def vdf_challenge_prime(g: int, y: int, t: int) -> int:
    counter = 0
    while True:
        h = hashlib.sha256(f"VDF:prime:{g}:{y}:{t}:{counter}".encode()).digest()
        cand = (int.from_bytes(h[:16], "big") | (1 << 127) | 1)
        if is_prime(cand):
            return cand
        counter += 1


def vdf_eval(g: int, t: int, n_mod: int) -> tuple[int, int]:
    y = g % n_mod
    for _ in range(t):
        y = (y * y) % n_mod
    ell = vdf_challenge_prime(g, y, t)
    # Streaming long division of 2^t by ell: pi = g^(floor(2^t / ell)) mod n_mod
    pi = 1
    rem = 1
    for _ in range(t):
        rem <<= 1
        bit = 0
        if rem >= ell:
            rem -= ell
            bit = 1
        pi = (pi * pi) % n_mod
        if bit:
            pi = (pi * g) % n_mod
    return y, pi


def vdf_verify(g: int, y: int, pi: int, t: int, n_mod: int) -> bool:
    if pi < 0 or pi >= n_mod:
        return False
    ell = vdf_challenge_prime(g, y, t)
    r = pow(2, t, ell)
    lhs = (pow(pi, ell, n_mod) * pow(g, r, n_mod)) % n_mod
    return lhs == (y % n_mod)


def tlp_lock(payload: bytes, t: int, n_mod: int) -> tuple[int, tuple[bytes, bytes]]:
    a = (int.from_bytes(os.urandom(16), "big") % (n_mod - 3)) + 2
    s = a
    for _ in range(t):
        s = (s * s) % n_mod
    key = hashlib.sha256(s.to_bytes(16, "big")).digest()
    ks = hashlib.shake_256(key + b"|tlp").digest(len(payload))
    ct = bytes(x ^ y for x, y in zip(payload, ks))
    tag = hmac.new(key, ct, hashlib.sha256).digest()
    return a, (ct, tag)


def _tlp_open_with_secret(s: int, c_enc: tuple[bytes, bytes]) -> bytes | None:
    ct, tag = c_enc
    key = hashlib.sha256(s.to_bytes(16, "big")).digest()
    if not hmac.compare_digest(hmac.new(key, ct, hashlib.sha256).digest(), tag):
        return None
    ks = hashlib.shake_256(key + b"|tlp").digest(len(ct))
    return bytes(x ^ y for x, y in zip(ct, ks))


def tlp_unlock(a: int, c_enc: tuple[bytes, bytes], t: int, n_mod: int) -> bytes | None:
    s = a % n_mod
    for _ in range(t):
        s = (s * s) % n_mod
    return _tlp_open_with_secret(s, c_enc)


def tlp_trapdoor_unlock(a: int, c_enc: tuple[bytes, bytes], t: int, n_mod: int, phi_n: int) -> bytes | None:
    exp = pow(2, t, phi_n)
    s = pow(a % n_mod, exp, n_mod)
    return _tlp_open_with_secret(s, c_enc)


class PathORAM:
    def __init__(self, num_blocks: int = 32, bucket_z: int = 4) -> None:
        self.num_blocks = num_blocks
        self.bucket_z = bucket_z
        self.height = (num_blocks - 1).bit_length()
        self.num_leaves = 1 << self.height
        self.num_nodes = 2 * self.num_leaves - 1
        self.rng = random.Random(0x50415448)
        self.pos_map = [self.rng.randrange(self.num_leaves) for _ in range(num_blocks)]
        self.tree: list[list[tuple[int, int]]] = [[] for _ in range(self.num_nodes + 1)]
        self.stash: dict[int, int] = {}

    def _path_nodes(self, leaf: int) -> list[int]:
        node = self.num_leaves + leaf
        nodes = []
        while node >= 1:
            nodes.append(node)
            node //= 2
        nodes.reverse()
        return nodes

    def _node_at_level(self, leaf: int, level: int) -> int:
        return (self.num_leaves + leaf) >> (self.height - level)

    def access(self, op: str, addr: int, data: int = 0) -> tuple[int, list[int], int]:
        old_leaf = self.pos_map[addr]
        self.pos_map[addr] = self.rng.randrange(self.num_leaves)
        path = self._path_nodes(old_leaf)

        for node in path:
            for blk_id, val in self.tree[node]:
                self.stash[blk_id] = val
            self.tree[node] = []

        if op == "write":
            self.stash[addr] = data
            ret = data
        else:
            ret = self.stash.get(addr, 0)

        for level in range(self.height, -1, -1):
            node = path[level]
            placed = []
            for blk_id in list(self.stash.keys()):
                if len(placed) >= self.bucket_z:
                    break
                if self._node_at_level(self.pos_map[blk_id], level) == node:
                    placed.append((blk_id, self.stash.pop(blk_id)))
            self.tree[node] = placed

        return ret, path, len(self.stash)


def main() -> None:
    p = 10000000000000000051
    q = 10000000000000000099
    n_rsa = p * q
    phi_n = (p - 1) * (q - 1)
    g = 7

    # 1) Wesolowski VDF
    y, pi = vdf_eval(g, DELAY_T, n_rsa)
    assert vdf_verify(g, y, pi, DELAY_T, n_rsa)
    assert not vdf_verify(g, y, (pi + 1) % n_rsa, DELAY_T, n_rsa)

    # 2) RSW TLP
    payload = b"b09:sealed-auction-bid"
    a, c_enc = tlp_lock(payload, DELAY_T, n_rsa)
    assert tlp_unlock(a, c_enc, DELAY_T, n_rsa) == payload
    assert tlp_trapdoor_unlock(a, c_enc, DELAY_T, n_rsa, phi_n) == payload

    # 3) Stefanov Path ORAM (64 accesses on 32-block tree)
    oram = PathORAM(32, 4)
    for i in range(32):
        val, path, stash_sz = oram.access("write", i, i * 100 + 7)
        assert val == i * 100 + 7 and len(path) == 6 and stash_sz < 32
    for i in range(32):
        val, path, stash_sz = oram.access("read", i, 0)
        assert val == i * 100 + 7 and len(path) == 6 and stash_sz < 32


if __name__ == "__main__":
    main()
