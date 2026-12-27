# Python B2: Full FIPS 197 AES-128 From Scratch (GF(2^8) inv + NIST Appendix C.1)
import sys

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


def shift_rows(s: list[int]) -> list[int]:
    return [
        s[0], s[5], s[10], s[15],
        s[4], s[9], s[14], s[3],
        s[8], s[13], s[2], s[7],
        s[12], s[1], s[6], s[11],
    ]


def mix_columns(s: list[int]) -> list[int]:
    out = [0] * 16
    for c in range(4):
        i = 4 * c
        a0, a1, a2, a3 = s[i], s[i + 1], s[i + 2], s[i + 3]
        out[i] = gf_mul(2, a0) ^ gf_mul(3, a1) ^ a2 ^ a3
        out[i + 1] = a0 ^ gf_mul(2, a1) ^ gf_mul(3, a2) ^ a3
        out[i + 2] = a0 ^ a1 ^ gf_mul(2, a2) ^ gf_mul(3, a3)
        out[i + 3] = gf_mul(3, a0) ^ a1 ^ a2 ^ gf_mul(2, a3)
    return out


def add_round_key(s: list[int], rks: list[int], rnd: int) -> list[int]:
    off = 16 * rnd
    return [s[i] ^ rks[off + i] for i in range(16)]


def expand_key(key: list[int]) -> list[int]:
    w = [0] * 176
    w[:16] = key
    for i in range(4, 44):
        off = 4 * i
        t0, t1, t2, t3 = w[off - 4], w[off - 3], w[off - 2], w[off - 1]
        if i % 4 == 0:
            t0, t1, t2, t3 = sbox(t1) ^ RCON[(i // 4) - 1], sbox(t2), sbox(t3), sbox(t0)
        w[off] = w[off - 16] ^ t0
        w[off + 1] = w[off - 15] ^ t1
        w[off + 2] = w[off - 14] ^ t2
        w[off + 3] = w[off - 13] ^ t3
    return w


def aes128_encrypt(pt: list[int], key: list[int]) -> list[int]:
    rks = expand_key(key)
    st = add_round_key(pt, rks, 0)
    for rnd in range(1, 10):
        st = [sbox(b) for b in st]
        st = shift_rows(st)
        st = mix_columns(st)
        st = add_round_key(st, rks, rnd)
    st = [sbox(b) for b in st]
    return add_round_key(shift_rows(st), rks, 10)


def main() -> None:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    pt = list(bytes.fromhex("00112233445566778899aabbccddeeff"))
    key = list(bytes.fromhex("000102030405060708090a0b0c0d0e0f"))
    expected = list(bytes.fromhex("69c4e0d86a7b0430d8cdb78070b4c55a"))

    state = pt
    for i in range(n):
        state = aes128_encrypt(state, key)
        if i == 0:
            assert state == expected
    assert len(state) == 16
    assert state != pt


if __name__ == "__main__":
    main()
