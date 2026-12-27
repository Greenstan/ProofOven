# Python W5: PyCA cryptography AES-128 + hashlib SHA-256 + CRT (500x batch)
import hashlib
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

def egcd(a: int, b: int) -> tuple[int, int, int]:
    old_r, r, old_s, s = a, b, 1, 0
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
    return old_r, old_s, 0

def crt(pairs: list[tuple[int, int]]) -> int:
    M = 1
    for _, m in pairs:
        M *= m
    acc = 0
    for r, m in pairs:
        Mi = M // m
        _, inv, _ = egcd(Mi % m, m)
        acc = (acc + r * Mi * (inv % m)) % M
    return acc

pt = bytes.fromhex("00112233445566778899aabbccddeeff")
key = bytes.fromhex("000102030405060708090a0b0c0d0e0f")
expected = bytes.fromhex("69c4e0d86a7b0430d8cdb78070b4c55a")

for i in range(500):
    enc = Cipher(algorithms.AES(key), modes.ECB()).encryptor()
    ct = enc.update(pt) + enc.finalize()
    assert ct == expected
    h = hashlib.sha256(ct + i.to_bytes(8, "big")).digest()
    assert len(h) == 32
    assert crt([(2, 3), (3, 5), (2, 7)]) == 23
