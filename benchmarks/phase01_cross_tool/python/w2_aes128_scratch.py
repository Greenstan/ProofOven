# Python W2: From-Scratch AES-128 (NIST FIPS 197 Appendix C.1)
RCON = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36]

def gf_mul(a: int, b: int) -> int:
    p = 0
    x, y = a & 0xFF, b & 0xFF
    for _ in range(8):
        if y & 1:
            p ^= x
        hi = x & 0x80
        x = (x << 1) & 0xFF
        if hi:
            x ^= 0x1B
        y >>= 1
    return p

def gf_inv(a: int) -> int:
    a &= 0xFF
    if a == 0:
        return 0
    res, base, exp = 1, a, 254
    while exp > 0:
        if exp & 1:
            res = gf_mul(res, base)
        base = gf_mul(base, base)
        exp >>= 1
    return res

def rotl8(x: int, n: int) -> int:
    return ((x << n) | (x >> (8 - n))) & 0xFF

def sbox(x: int) -> int:
    b = gf_inv(x)
    return (b ^ rotl8(b, 1) ^ rotl8(b, 2) ^ rotl8(b, 3) ^ rotl8(b, 4) ^ 0x63) & 0xFF

def shift_rows(s: list[list[int]]) -> list[list[int]]:
    return [[s[(c + r) % 4][r] for r in range(4)] for c in range(4)]

def mix_col(col: list[int]) -> list[int]:
    return [
        gf_mul(2, col[0]) ^ gf_mul(3, col[1]) ^ col[2] ^ col[3],
        col[0] ^ gf_mul(2, col[1]) ^ gf_mul(3, col[2]) ^ col[3],
        col[0] ^ col[1] ^ gf_mul(2, col[2]) ^ gf_mul(3, col[3]),
        gf_mul(3, col[0]) ^ col[1] ^ col[2] ^ gf_mul(2, col[3]),
    ]

def add_rk(s: list[list[int]], rk: list[list[int]]) -> list[list[int]]:
    return [[s[c][r] ^ rk[c][r] for r in range(4)] for c in range(4)]

def expand_key(key: bytes) -> list[list[list[int]]]:
    w = [[key[4 * c + r] for r in range(4)] for c in range(4)]
    for i in range(4, 44):
        t = w[i - 1]
        if i % 4 == 0:
            t = [sbox(t[1]) ^ RCON[(i // 4) - 1], sbox(t[2]), sbox(t[3]), sbox(t[0])]
        w.append([w[i - 4][r] ^ t[r] for r in range(4)])
    return [[w[4 * rnd + c] for c in range(4)] for rnd in range(11)]

def aes128_encrypt_scratch(pt: bytes, key: bytes) -> bytes:
    rks = expand_key(key)
    st = add_rk([[pt[4 * c + r] for r in range(4)] for c in range(4)], rks[0])
    for rnd in range(1, 10):
        st = [[sbox(st[c][r]) for r in range(4)] for c in range(4)]
        st = shift_rows(st)
        st = [mix_col(st[c]) for c in range(4)]
        st = add_rk(st, rks[rnd])
    st = [[sbox(st[c][r]) for r in range(4)] for c in range(4)]
    st = add_rk(shift_rows(st), rks[10])
    return bytes(st[i // 4][i % 4] for i in range(16))

pt = bytes.fromhex("00112233445566778899aabbccddeeff")
key = bytes.fromhex("000102030405060708090a0b0c0d0e0f")
expected = bytes.fromhex("69c4e0d86a7b0430d8cdb78070b4c55a")
for _ in range(5):
    assert aes128_encrypt_scratch(pt, key) == expected
