# Python B1: Classical Ciphers (Caesar + Vigenere + 4-Round Feistel from scratch)
import sys

PT = [0, 19, 19, 0, 2, 10, 0, 19, 3, 0, 22, 13, 15, 17, 14, 14, 5, 14, 21, 4, 13, 1, 4, 13, 2, 7, 12, 0, 17, 10]
K_VIG = [11, 4, 12, 14, 13]
KS = [0x01020304, 0x11121314, 0x21222324, 0x31323334]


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


def rotl32(x: int, n: int) -> int:
    return ((x << n) | (x >> (32 - n))) & 0xFFFFFFFF


def f_round(x: int, k: int) -> int:
    v = (x ^ k) & 0xFFFFFFFF
    v = ((v + rotl32(v, 7)) ^ rotl32(v, 13)) & 0xFFFFFFFF
    v = (v * 0x045D9F3B) & 0xFFFFFFFF
    return (v ^ (v >> 16)) & 0xFFFFFFFF


def feistel_enc(l: int, r: int, keys: list[int]) -> tuple[int, int]:
    for k in keys:
        l, r = r, (l ^ f_round(r, k)) & 0xFFFFFFFF
    return l, r


def feistel_dec(l: int, r: int, keys: list[int]) -> tuple[int, int]:
    for k in reversed(keys):
        l, r = (r ^ f_round(l, k)) & 0xFFFFFFFF, l
    return l, r


def main() -> None:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    l, r = 0x01234567, 0x89ABCDEF
    for i in range(n):
        k = (3 + i) % 26
        ct = caesar_enc(PT, k)
        assert caesar_dec(ct, k) == PT
        kv = [(K_VIG[0] + i) % 26, K_VIG[1], K_VIG[2], K_VIG[3], K_VIG[4]]
        vct = vigenere_enc(PT, kv)
        assert vigenere_dec(vct, kv) == PT
        cl, cr = feistel_enc(l, r, KS)
        dl, dr = feistel_dec(cl, cr, KS)
        assert dl == l and dr == r
        if i == 0:
            assert ct[0] == 3 and ct[1] == 22 and ct[29] == 13
            assert vct[0] == 11 and vct[1] == 23 and vct[2] == 5
            assert cl == 0xCE79DD78 and cr == 0x52F73CB3
        l = (cl ^ ct[i % 30] ^ vct[i % 30]) & 0xFFFFFFFF
        r = cr
    assert (l | r) != 0


if __name__ == "__main__":
    main()
