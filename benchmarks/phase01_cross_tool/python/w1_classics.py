# Python W1: Caesar + Vigenere + 4-Round Feistel (from scratch)
import hashlib

def alpha26_enc(s: str) -> list[int]:
    return [ord(c) - 65 for c in s.upper() if "A" <= c <= "Z"]

def caesar_enc(pt: list[int], k: int) -> list[int]:
    return [(c + k) % 26 for c in pt]

def caesar_dec(ct: list[int], k: int) -> list[int]:
    return [(c + 26 - (k % 26)) % 26 for c in ct]

def vigenere_enc(pt: list[int], key: list[int]) -> list[int]:
    m = len(key)
    return [(pt[i] + key[i % m]) % 26 for i in range(len(pt))]

def vigenere_dec(ct: list[int], key: list[int]) -> list[int]:
    m = len(key)
    return [(ct[i] + 26 - (key[i % m] % 26)) % 26 for i in range(len(ct))]

def xor_bytes(a: bytes, b: bytes) -> bytes:
    return bytes(x ^ y for x, y in zip(a, b))

def f_round(x: bytes, k: bytes) -> bytes:
    return hashlib.sha256(x + k).digest()[:8]

def feistel_enc(l: bytes, r: bytes, keys: list[bytes], f) -> tuple[bytes, bytes]:
    for k in keys:
        l, r = r, xor_bytes(l, f(r, k))
    return l, r

def feistel_dec(l: bytes, r: bytes, keys: list[bytes], f) -> tuple[bytes, bytes]:
    for k in reversed(keys):
        l, r = xor_bytes(r, f(l, k)), l
    return l, r

pt = alpha26_enc("ATTACKATDAWNPROOFOVENBENCHMARK")
k_vig = alpha26_enc("LEMON")
ks = [
    bytes.fromhex("0102030405060708"),
    bytes.fromhex("1112131415161718"),
    bytes.fromhex("2122232425262728"),
    bytes.fromhex("3132333435363738"),
]
l0 = bytes.fromhex("0123456789abcdef")
r0 = bytes.fromhex("fedcba9876543210")

for _ in range(50):
    assert caesar_dec(caesar_enc(pt, 3), 3) == pt
    assert vigenere_dec(vigenere_enc(pt, k_vig), k_vig) == pt
    cl, cr = feistel_enc(l0, r0, ks, f_round)
    dl, dr = feistel_dec(cl, cr, ks, f_round)
    assert dl == l0 and dr == r0
