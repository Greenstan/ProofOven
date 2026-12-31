#!/usr/bin/env python3
"""
Oracle O2 — Independent Exact Small-Instance Semantics (ProofOven Spec 17)

Pure-Python `fractions.Fraction` exact finite-distribution evaluator (`SubDist`,
exact total variation distance `tvd`, exact optimal distinguishing advantage)
for tiny cryptographic domains:
  - `Bits(w)` for w in 1..8
  - `Z(p)` modular arithmetic rings/fields
  - Small cyclic groups `(Z/pZ)*` with generator `g`
  - Stateful uniform PRF vs fresh random samples

Self-validation (`--self-test`) verifies analytical ground truth (including
exact non-zero TVDs for known Phase A / Gate G-A soundness counterexamples:
`DEEP-KRN-12`, `R3-PRV-01`, `AUD-PRV-21`, `AUD-PRV-22`, `DEEP-KRN-01`) AND runs
differential checks against `compiler/target/release/oven roast` on clean small
deterministic expressions.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Callable, Dict, Generic, Hashable, Iterable, List, Tuple, TypeVar

T = TypeVar("T", bound=Hashable)
U = TypeVar("U", bound=Hashable)

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_OVEN_BIN = Path("compiler/target/release/oven")


class SubDist(Generic[T]):
    """Exact finite sub-distribution over hashable values using `fractions.Fraction`."""

    def __init__(self, weights: Dict[T, Fraction] | None = None) -> None:
        self._w: Dict[T, Fraction] = {}
        if weights:
            for k, v in weights.items():
                frac = Fraction(v)
                if frac < 0:
                    raise ValueError(f"negative probability mass {frac} for {k!r}")
                if frac > 0:
                    self._w[k] = self._w.get(k, Fraction(0)) + frac

    @classmethod
    def point(cls, x: T) -> "SubDist[T]":
        return cls({x: Fraction(1)})

    @classmethod
    def uniform(cls, elems: Iterable[T]) -> "SubDist[T]":
        items = list(elems)
        if not items:
            raise ValueError("uniform distribution requires a non-empty domain")
        p = Fraction(1, len(items))
        acc: Dict[T, Fraction] = defaultdict(Fraction)
        for item in items:
            acc[item] += p
        return cls(dict(acc))

    @classmethod
    def bits(cls, width: int) -> "SubDist[int]":
        if not (1 <= width <= 8):
            raise ValueError(f"O2 Bits domain width must be in 1..8, got {width}")
        return cls.uniform(range(1 << width))

    @classmethod
    def zmod(cls, modulus: int) -> "SubDist[int]":
        if modulus < 1:
            raise ValueError(f"Z(p) modulus must be >= 1, got {modulus}")
        return cls.uniform(range(modulus))

    @classmethod
    def zmod_units(cls, modulus: int) -> "SubDist[int]":
        import math

        units = [a for a in range(1, modulus) if math.gcd(a, modulus) == 1]
        return cls.uniform(units)

    @classmethod
    def coin_bit(cls) -> "SubDist[int]":
        return cls({0: Fraction(1, 2), 1: Fraction(1, 2)})

    def mass(self) -> Fraction:
        return sum(self._w.values(), Fraction(0))

    def prob(self, x: T) -> Fraction:
        return self._w.get(x, Fraction(0))

    def support(self) -> List[T]:
        return list(self._w.keys())

    def items(self) -> Iterable[Tuple[T, Fraction]]:
        return self._w.items()

    def map(self, f: Callable[[T], U]) -> "SubDist[U]":
        acc: Dict[U, Fraction] = defaultdict(Fraction)
        for x, p in self._w.items():
            acc[f(x)] += p
        return SubDist(dict(acc))

    def bind(self, f: Callable[[T], "SubDist[U]"]) -> "SubDist[U]":
        acc: Dict[U, Fraction] = defaultdict(Fraction)
        for x, p in self._w.items():
            sub = f(x)
            for y, q in sub._w.items():
                acc[y] += p * q
        return SubDist(dict(acc))

    def product(self, other: "SubDist[U]") -> "SubDist[Tuple[T, U]]":
        acc: Dict[Tuple[T, U], Fraction] = defaultdict(Fraction)
        for x, p in self._w.items():
            for y, q in other._w.items():
                acc[(x, y)] += p * q
        return SubDist(dict(acc))

    def __repr__(self) -> str:
        return f"SubDist(support={len(self._w)}, mass={self.mass()})"


def tvd(d1: SubDist[T], d2: SubDist[T]) -> Fraction:
    """Exact total variation distance 1/2 * sum_x |P(x) - Q(x)| (for normalized dists)."""
    keys = set(d1.support()) | set(d2.support())
    total_abs = sum((abs(d1.prob(k) - d2.prob(k)) for k in keys), Fraction(0))
    return total_abs / 2


def optimal_advantage(d1: SubDist[T], d2: SubDist[T]) -> Tuple[Fraction, set]:
    """
    Exact optimal distinguishing advantage max_S |Pr_{d1}[S] - Pr_{d2}[S]|
    together with the optimal distinguishing event S = {x : d1(x) > d2(x)}.
    """
    keys = set(d1.support()) | set(d2.support())
    s_opt = {k for k in keys if d1.prob(k) > d2.prob(k)}
    p1 = sum((d1.prob(k) for k in s_opt), Fraction(0))
    p2 = sum((d2.prob(k) for k in s_opt), Fraction(0))
    return abs(p1 - p2), s_opt


def stateful_prf_two_queries(domain_bits: int, x1: int, x2: int) -> SubDist[Tuple[int, int]]:
    """
    Exact distribution of (f(x1), f(x2)) where f is a uniformly random function
    into Bits(domain_bits). When x1 == x2, f(x1) == f(x2) with probability 1;
    when x1 != x2, outputs are independent uniform draws.
    """
    u = SubDist.bits(domain_bits)
    if x1 == x2:
        return u.map(lambda y: (y, y))
    return u.product(u)


def run_analytical_self_tests() -> Tuple[int, int, List[str]]:
    """Run all exact analytical ground-truth checks."""
    passed = 0
    failed = 0
    lines: List[str] = []

    def check(name: str, observed: Fraction, expected: Fraction, note: str = "") -> None:
        nonlocal passed, failed
        ok = observed == expected
        status = "PASS" if ok else "FAIL"
        if ok:
            passed += 1
        else:
            failed += 1
        suffix = f" ({note})" if note else ""
        lines.append(f"  [{status}] {name}: observed={observed} expected={expected}{suffix}")

    # 1. OTP exact perfect secrecy: TVD = 0 for Bits(w), w=1..4
    for w in (1, 2, 3, 4):
        m = (1 << w) - 1
        d_otp = SubDist.bits(w).map(lambda k, msg=m: msg ^ k)
        d_unif = SubDist.bits(w)
        d_tvd = tvd(d_otp, d_unif)
        adv, _ = optimal_advantage(d_otp, d_unif)
        check(f"otp_bits{w}_tvd", d_tvd, Fraction(0), f"opt_adv={adv}")

    # 2. Two-time pad: (m1^k, m2^k) vs (u1, u2) for m1 != m2 => TVD = 1 - 2^-w
    for w in (1, 2, 3, 4):
        m1, m2 = 0, 1
        d_2tp = SubDist.bits(w).map(lambda k, a=m1, b=m2: (a ^ k, b ^ k))
        d_unif2 = SubDist.bits(w).product(SubDist.bits(w))
        expected = Fraction(1) - Fraction(1, 1 << w)
        check(f"two_time_pad_bits{w}_tvd", tvd(d_2tp, d_unif2), expected)

    # 3. Shamir 2-of-3 over Z(p): 1-corrupt TVD=0 vs 2-corrupt TVD=1 > 0 (DEEP-KRN-01)
    p = 7
    s0, s1 = 2, 5
    d_sh1_s0 = SubDist.zmod(p).map(lambda a: (s0 + a * 1) % p)
    d_sh1_s1 = SubDist.zmod(p).map(lambda a: (s1 + a * 1) % p)
    check("shamir_2of3_1corrupt_z7_tvd", tvd(d_sh1_s0, d_sh1_s1), Fraction(0))

    d_sh2_s0 = SubDist.zmod(p).map(lambda a: ((s0 + a * 1) % p, (s0 + a * 2) % p))
    d_sh2_s1 = SubDist.zmod(p).map(lambda a: ((s1 + a * 1) % p, (s1 + a * 2) % p))
    check(
        "shamir_2of3_2corrupt_z7_tvd",
        tvd(d_sh2_s0, d_sh2_s1),
        Fraction(1),
        "DEEP-KRN-01 ground truth: 2 shares reconstruct secret uniquely",
    )

    # 4. Z(17) affine cipher: E(a,b; m) = (a*m + b) mod 17, a <-$ Z(17)*, b <-$ Z(17)
    q_aff = 17
    key_aff = SubDist.zmod_units(q_aff).product(SubDist.zmod(q_aff))
    d_aff_1 = key_aff.map(lambda ab: (ab[0] * 5 + ab[1]) % q_aff)
    check("z17_affine_1msg_tvd", tvd(d_aff_1, SubDist.zmod(q_aff)), Fraction(0))
    d_aff_2 = key_aff.map(lambda ab: ((ab[0] * 3 + ab[1]) % q_aff, (ab[0] * 9 + ab[1]) % q_aff))
    d_unif_17_2 = SubDist.zmod(q_aff).product(SubDist.zmod(q_aff))
    # Distinct plaintexts never collide under a bijection: 17 diagonal pairs have prob 0
    check("z17_affine_2msg_tvd", tvd(d_aff_2, d_unif_17_2), Fraction(1, 17))

    # 5. AUD-PRV-21: coin_bit() - coin_bit() vs 0 => TVD = 1/2
    d_diff = SubDist.coin_bit().product(SubDist.coin_bit()).map(lambda xy: xy[0] - xy[1])
    check("aud_prv_21_coin_bit_diff_vs_0", tvd(d_diff, SubDist.point(0)), Fraction(1, 2))

    # 6. AUD-PRV-22: (Z(101)(7)^a)^b vs Z(101)(7)^(a*b) for a, b <-$ Z(101)
    # In Z(101)*, ord(7) = 100. LHS = pow(pow(7, a, 101), b, 101) = 7^(a*b mod 100) mod 101,
    # while RHS evaluates a*b in Z(101) first: 7^((a*b) mod 101) mod 101.
    # Exact TVD between the two output distributions over Z(101)*:
    p101 = 101
    lhs_acc: Dict[int, Fraction] = defaultdict(Fraction)
    rhs_acc: Dict[int, Fraction] = defaultdict(Fraction)
    unit_w = Fraction(1, p101 * p101)
    pow7 = [pow(7, e, p101) for e in range(p101)]
    for a in range(p101):
        base_a = pow7[a]
        for b in range(p101):
            lhs_val = pow(base_a, b, p101)
            rhs_val = pow7[(a * b) % p101]
            lhs_acc[lhs_val] += unit_w
            rhs_acc[rhs_val] += unit_w
    d_lhs = SubDist(dict(lhs_acc))
    d_rhs = SubDist(dict(rhs_acc))
    check(
        "aud_prv_22_z101_exp_assoc_tvd",
        tvd(d_lhs, d_rhs),
        Fraction(2960, 10201),
        "ord(7)=100 != 101 in Z(101)*",
    )

    # 7. DEEP-KRN-12 toy analog: Bits(2) key masking Bits(4) message vs uniform Bits(4) => TVD = 3/4
    m4 = 0b1010
    d_short_key = SubDist.bits(2).map(lambda k: m4 ^ k)
    check("deep_krn_12_bits2_vs_bits4_otp_tvd", tvd(d_short_key, SubDist.bits(4)), Fraction(3, 4))

    # 8. R3-PRV-01: Stateful PRF f(0), f(0) vs FreshSample u1, u2 on Bits(3) => TVD = 7/8
    d_prf_rep = stateful_prf_two_queries(3, 0, 0)
    d_fresh_2 = SubDist.bits(3).product(SubDist.bits(3))
    check("r3_prv_01_stateful_prf_repeat_bits3_tvd", tvd(d_prf_rep, d_fresh_2), Fraction(7, 8))
    d_prf_dist = stateful_prf_two_queries(3, 0, 1)
    check("r3_prv_01_stateful_prf_distinct_bits3_tvd", tvd(d_prf_dist, d_fresh_2), Fraction(0))

    # 9. 3-party additive secret sharing over Z(7): 2-corrupt TVD=0 vs 3-corrupt TVD=1
    d_add2_s0 = SubDist.zmod(p).product(SubDist.zmod(p))
    d_add2_s1 = SubDist.zmod(p).product(SubDist.zmod(p))
    check("additive_3party_2corrupt_z7_tvd", tvd(d_add2_s0, d_add2_s1), Fraction(0))
    d_add3_s0 = d_add2_s0.map(lambda r12, s=s0: (r12[0], r12[1], (s - r12[0] - r12[1]) % p))
    d_add3_s1 = d_add2_s1.map(lambda r12, s=s1: (r12[0], r12[1], (s - r12[0] - r12[1]) % p))
    check("additive_3party_3corrupt_z7_tvd", tvd(d_add3_s0, d_add3_s1), Fraction(1))

    # 10. Shamir 2-of-5 over Z(7): 1-corrupt TVD=0 vs 2-corrupt TVD=1 (RT-W14-16)
    d_sh25_1_s0 = SubDist.zmod(p).map(lambda a: (s0 + a * 3) % p)
    d_sh25_1_s1 = SubDist.zmod(p).map(lambda a: (s1 + a * 3) % p)
    check("shamir_2of5_1corrupt_z7_tvd", tvd(d_sh25_1_s0, d_sh25_1_s1), Fraction(0))
    d_sh25_2_s0 = SubDist.zmod(p).map(lambda a: ((s0 + a * 1) % p, (s0 + a * 2) % p))
    d_sh25_2_s1 = SubDist.zmod(p).map(lambda a: ((s1 + a * 1) % p, (s1 + a * 2) % p))
    check("shamir_2of5_2corrupt_z7_tvd", tvd(d_sh25_2_s0, d_sh25_2_s1), Fraction(1))

    # 11. CBC fixed-IV (IV=0) 2-block distinguisher on Bits(2) with random permutation pi in S_4
    import itertools

    perms4 = list(itertools.permutations(range(4)))
    d_perm4 = SubDist.uniform(perms4)
    # Fixed IV=0 encrypting prefix block m=1 twice produces identical first ciphertext block (pi(1), pi(1))
    d_cbc_fixed_same = d_perm4.map(lambda pi: (pi[1 ^ 0], pi[1 ^ 0]))
    d_bits2_pair = SubDist.bits(2).product(SubDist.bits(2))
    check(
        "cbc_fixed_iv_2blk_bits2_tvd",
        tvd(d_cbc_fixed_same, d_bits2_pair),
        Fraction(3, 4),
        "fixed IV forces c1 == c1' across repeated prefix blocks",
    )

    # 12. Encrypt-and-MAC with deterministic MAC on Bits(3): (t(m0), t(m0)) vs (t(m0), t(m1)) => TVD = 7/8
    d_eam_same = stateful_prf_two_queries(3, 2, 2)
    d_eam_diff = stateful_prf_two_queries(3, 2, 5)
    check(
        "eam_det_mac_eq_leak_bits3_tvd",
        tvd(d_eam_same, d_eam_diff),
        Fraction(7, 8),
        "deterministic MAC leaks plaintext equality m0 == m1",
    )

    # 13. Composite Z(15)* squaring vs prime Z(17)* generator modular exponentiation
    d_z15_sq = SubDist.zmod_units(15).map(lambda x: (x * x) % 15)
    check(
        "z15_composite_square_vs_units_tvd",
        tvd(d_z15_sq, SubDist.zmod_units(15)),
        Fraction(3, 4),
        "only {1,4} are quadratic residues out of 8 units in Z(15)*",
    )
    d_z17_gen = SubDist.zmod(16).map(lambda a: pow(3, a, 17))
    check(
        "z17_prime_gen3_vs_units_tvd",
        tvd(d_z17_gen, SubDist.zmod_units(17)),
        Fraction(0),
        "3 is a primitive root mod 17 (ord=16)",
    )

    # 14. 2-round Feistel CPA exact advantage on (Bits(1), Bits(1)) vs uniform random permutation on {0..3}
    # Standard 2-round Feistel: (L0, R0) -> (R0, L0^F1(R0)) -> (L0^F1(R0), R0^F2(L0^F1(R0)))
    # Querying (0, 0) and (1, 0) forces L1 ^ L2 == 0 ^ 1 == 1 for ALL 16 pairs (F1, F2).
    rf_bits1 = [(a, b) for a in (0, 1) for b in (0, 1)]
    f_pairs = [(f1, f2) for f1 in rf_bits1 for f2 in rf_bits1]

    def feistel2_l(l0: int, r0: int, f1: Tuple[int, int]) -> int:
        return l0 ^ f1[r0]

    d_f2_l1l2 = SubDist.uniform(f_pairs).map(
        lambda fs: (feistel2_l(0, 0, fs[0]), feistel2_l(1, 0, fs[0]))
    )
    # Random permutation pi on 4 elements {(0,0),(0,1),(1,0),(1,1)} mapped to (L1, L2) for inputs 0=(0,0) and 2=(1,0)
    d_rp_l1l2 = d_perm4.map(lambda pi: (pi[0] >> 1, pi[2] >> 1))
    check(
        "feistel_2r_cpa_bits1_vs_rp_tvd",
        tvd(d_f2_l1l2, d_rp_l1l2),
        Fraction(1, 3),
        "2-round Feistel forces L1^L2==1 with prob 1 vs 2/3 for random permutation on 4 elems",
    )
    check(
        "feistel_2r_cpa_bits1_vs_unif_tvd",
        tvd(d_f2_l1l2, SubDist.bits(1).product(SubDist.bits(1))),
        Fraction(1, 2),
        "exact optimal advantage against uniform pair on Bits(1)^2",
    )

    return passed, failed, lines


def run_oven_differential_tests(oven_bin: Path) -> Tuple[int, int, List[str]]:
    """
    Differential check against `oven roast` on clean small deterministic
    cryptographic expressions (verifying exact semantic agreement between O2
    and the ProofOven evaluator).
    """
    passed = 0
    failed = 0
    lines: List[str] = []

    if not oven_bin.exists():
        return 0, 1, [f"  [FAIL] oven binary not found at {oven_bin}"]

    # Deterministic small expressions with independent Python ground truth
    cases: List[Tuple[str, str, int]] = [
        ("xor_otp_roundtrip", "((11 xor 6) xor 6)", (11 ^ 6) ^ 6),
        ("z17_affine_enc", "((5 * 9 + 11) % 17)", (5 * 9 + 11) % 17),
        ("z17_affine_dec", "((7 * ((5 * 9 + 11) % 17 - 11 + 17)) % 17)", 9),
        ("z101_pow_lhs", "((7 ^ 13) % 101)", pow(7, 13, 101)),
        ("z101_nested_pow", "((((7 ^ 11) % 101) ^ 10) % 101)", pow(pow(7, 11, 101), 10, 101)),
        ("z101_mod_mul_pow", "(7 ^ ((11 * 10) % 101)) % 101", pow(7, (11 * 10) % 101, 101)),
        ("shamir_z7_share1", "((5 + 3 * 1) % 7)", (5 + 3 * 1) % 7),
        ("shamir_z7_share2", "((5 + 3 * 2) % 7)", (5 + 3 * 2) % 7),
        ("shamir_z7_lagrange", "((2 * ((5 + 3 * 1) % 7) - ((5 + 3 * 2) % 7) + 14) % 7)", 5),
        ("bits4_short_key_xor", "(10 xor 3)", 10 ^ 3),
        ("two_time_pad_diff", "((5 xor 9) xor (12 xor 9))", (5 ^ 9) ^ (12 ^ 9)),
        ("cyclic_group_z17_order", "((3 ^ 16) % 17)", pow(3, 16, 17)),
        ("additive_3party_sum_z7", "((4 + 5 + ((2 - 4 - 5 + 14) % 7)) % 7)", 2),
        ("shamir_2of5_z7_lagrange", "((2 * ((5 + 4 * 1) % 7) - ((5 + 4 * 2) % 7) + 14) % 7)", 5),
        ("cbc_fixed_iv_blk0_eq", "((1 xor 0) == (1 xor 0))", "true"),
        ("eam_det_mac_eq_xor", "((6 xor 3) xor (6 xor 3))", 0),
        ("z15_composite_qr_7sq", "((7 * 7) % 15)", (7 * 7) % 15),
        ("z15_composite_qr_8sq", "((8 * 8) % 15)", (8 * 8) % 15),
        ("feistel_2r_cpa_xor_cancel", "((0 xor 1) xor (1 xor 1))", (0 ^ 1) ^ (1 ^ 1)),
    ]

    oven_lines = ["level L0", "fn main():"]
    for name, expr, _ in cases:
        oven_lines.append(f'  print("{name}=" + str({expr}))')
    oven_lines.append("main()")
    src = "\n".join(oven_lines) + "\n"

    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o2-"))
    try:
        prog = tmpdir / "o2_diff.oven"
        prog.write_text(src, encoding="utf-8")
        proc = subprocess.run(
            [str(oven_bin), "--format", "plain", "--seed", "42", "roast", str(prog)],
            capture_output=True,
            text=True,
            timeout=30,
            cwd=str(REPO_ROOT),
        )
        if proc.returncode != 0:
            return 0, len(cases), [
                f"  [FAIL] oven roast exited {proc.returncode}: {(proc.stderr or proc.stdout).strip()[:200]}"
            ]

        observed_map: Dict[str, str] = {}
        for raw_line in proc.stdout.splitlines():
            s = raw_line.strip()
            if "=" in s:
                k, v = s.split("=", 1)
                observed_map[k.strip()] = v.strip()

        for name, _expr, expected in cases:
            obs_str = observed_map.get(name)
            ok = obs_str == str(expected)
            if ok:
                passed += 1
            else:
                failed += 1
            status = "PASS" if ok else "FAIL"
            lines.append(
                f"  [{status}] roast_diff/{name}: oven={obs_str!r} python_exact={expected}"
            )
    finally:
        for p in tmpdir.glob("*"):
            p.unlink(missing_ok=True)
        tmpdir.rmdir()

    return passed, failed, lines


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Oracle O2 — Exact Small-Instance Semantics")
    parser.add_argument("--self-test", action="store_true", help="Run analytical ground-truth self-tests")
    parser.add_argument("--diff-oven", action="store_true", help="Run differential checks against oven roast")
    parser.add_argument(
        "--oven",
        default=str(DEFAULT_OVEN_BIN),
        help="Path to oven binary (repo-relative or absolute)",
    )
    args = parser.parse_args(argv)

    run_self = args.self_test or not args.diff_oven
    run_diff = args.diff_oven or args.self_test or True

    oven_path = Path(args.oven)
    if not oven_path.is_absolute():
        oven_path = REPO_ROOT / oven_path

    total_pass = 0
    total_fail = 0

    print("=== O2: Exact Small-Instance Semantics (fractions.Fraction) ===")
    if run_self:
        print("-- Analytical Ground-Truth Self-Tests --")
        p, f, out = run_analytical_self_tests()
        total_pass += p
        total_fail += f
        print("\n".join(out))
        print(f"Analytical self-tests: {p} PASS, {f} FAIL")

    if run_diff:
        print("-- Differential Check vs `oven roast` --")
        p, f, out = run_oven_differential_tests(oven_path)
        total_pass += p
        total_fail += f
        print("\n".join(out))
        print(f"Differential roast checks: {p} PASS, {f} FAIL")

    print(f"O2 TOTAL: {total_pass} PASS, {total_fail} FAIL")
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
