# Python B4: Math (CRT, egcd, mod_inv, is_prime) + P-256 ECC + Shamir (3,5) SS
import secrets
import sys

P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = P256_P - 3
P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
SHAMIR_P = (1 << 61) - 1


def egcd(a: int, b: int) -> tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def mod_inv(a: int, m: int) -> int:
    g, x, _ = egcd(a % m, m)
    assert g == 1
    return x % m


def crt(pairs: list[tuple[int, int]]) -> int:
    big_m = 1
    for _, m in pairs:
        big_m *= m
    total = 0
    for r, m in pairs:
        mi = big_m // m
        total = (total + r * mi * mod_inv(mi, m)) % big_m
    return total


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P256_P == 0:
        return None
    if p1 == p2:
        lam = ((3 * x1 * x1 + P256_A) * mod_inv(2 * y1, P256_P)) % P256_P
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, P256_P)) % P256_P
    x3 = (lam * lam - x1 - x2) % P256_P
    y3 = (lam * (x1 - x3) - y1) % P256_P
    return (x3, y3)


def ec_mul(k: int, pt):
    acc, base = None, pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, base)
        base = ec_add(base, base)
        k >>= 1
    return acc


def shamir_split(secret: int, t: int, n: int) -> list[tuple[int, int]]:
    coeffs = [secret % SHAMIR_P] + [secrets.randbelow(SHAMIR_P) for _ in range(t - 1)]
    out = []
    for x in range(1, n + 1):
        y = sum(c * pow(x, j, SHAMIR_P) for j, c in enumerate(coeffs)) % SHAMIR_P
        out.append((x, y))
    return out


def shamir_reconstruct(shares: list[tuple[int, int]]) -> int:
    acc = 0
    for i, (xi, yi) in enumerate(shares):
        num, den = 1, 1
        for j, (xj, _) in enumerate(shares):
            if i != j:
                num = (num * (-xj)) % SHAMIR_P
                den = (den * (xi - xj)) % SHAMIR_P
        acc = (acc + yi * num * mod_inv(den, SHAMIR_P)) % SHAMIR_P
    return acc


def main() -> None:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    g_pt = (P256_GX, P256_GY)
    for i in range(1, n + 1):
        x = crt([(2, 3), (3, 5), (2, 7), (i % 11, 11)])
        assert x % 3 == 2 and x % 5 == 3 and x % 7 == 2 and x % 11 == i % 11
        g, s, t = egcd(240 + i, 46)
        assert (240 + i) * s + 46 * t == g
        assert (17 * mod_inv(17, 3120)) % 3120 == 1
        assert is_prime(65537)
        a, b = 1000 + i, 2000 + i
        assert ec_add(ec_mul(a, g_pt), ec_mul(b, g_pt)) == ec_mul(a + b, g_pt)
        shares = shamir_split(424242 + i, 3, 5)
        assert shamir_reconstruct([shares[0], shares[2], shares[4]]) == 424242 + i


if __name__ == "__main__":
    main()
