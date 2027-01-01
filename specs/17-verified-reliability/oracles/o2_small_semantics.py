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
import math
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Callable, Dict, Generic, Hashable, Iterable, List, Optional, Tuple, TypeVar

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


RE_SCHEME_SEC = re.compile(
    r"Security\s+([0-9]+(?:\.[0-9]+)?|inf|∞)\s*b\s*classical\s*/\s*([0-9]+(?:\.[0-9]+)?|inf|∞)\s*b\s*quantum",
    re.IGNORECASE,
)
RE_PROVABLE = re.compile(
    r"Provable:\s*([0-9]+(?:\.[0-9]+)?|inf|∞)\s*b",
    re.IGNORECASE,
)
RE_ROW_PAIR = re.compile(
    r"([0-9]+(?:\.[0-9]+)?|inf|∞)\s*/\s*([0-9]+(?:\.[0-9]+)?|inf|∞)\s+(?:✓\s*OK|⚠\s*WEAK)"
)


def _parse_bound_bits(text: str) -> Tuple[Optional[float], Optional[float]]:
    """Extract (classical_bits, quantum_bits) from `oven --format plain estimate` output."""
    m = RE_SCHEME_SEC.search(text)
    if m:
        c = float("inf") if m.group(1).lower() in ("inf", "∞") else float(m.group(1))
        q = float("inf") if m.group(2).lower() in ("inf", "∞") else float(m.group(2))
        return c, q

    row_pairs = [
        (
            float("inf") if mr.group(1).lower() in ("inf", "∞") else float(mr.group(1)),
            float("inf") if mr.group(2).lower() in ("inf", "∞") else float(mr.group(2)),
        )
        for mr in RE_ROW_PAIR.finditer(text)
    ]
    if row_pairs:
        return min(c for c, _ in row_pairs), min(q for _, q in row_pairs)

    m_prov = RE_PROVABLE.search(text)
    if m_prov:
        val = float("inf") if m_prov.group(1).lower() in ("inf", "∞") else float(m_prov.group(1))
        return val, None

    return None, None


def _is_oven_panic(proc: subprocess.CompletedProcess[str]) -> bool:
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    return proc.returncode == 101 or "panicked at" in combined


def _brute_force_zk_witness_counts(
    p: int,
    pub_arity: int,
    priv_arity: int,
    predicate: Callable[[Tuple[int, ...], Tuple[int, ...]], bool],
) -> Tuple[int, int]:
    """
    Brute-force enumerate all (pub, priv) in F_p^pub_arity x F_p^priv_arity
    and return (min_witnesses, max_witnesses) across all public inputs.
    """
    import itertools

    counts: List[int] = []
    for pub in itertools.product(range(p), repeat=pub_arity):
        cnt = 0
        for priv in itertools.product(range(p), repeat=priv_arity):
            if predicate(pub, priv):
                cnt += 1
        counts.append(cnt)
    return min(counts), max(counts)


def run_oven_bound_soundness_tests(oven_bin: Path) -> Tuple[int, int, List[str]]:
    """
    Exact brute-force bound & ZK witness soundness checks against `oven`:
      1. Tiny-key entropy oracle (`Bits(2)`, `Bits(3)`, `Bits(4)`) vs `oven estimate --target-bits 128`
      2. Tiny-domain distinguishing advantage oracle (exact `Fraction` TVD over `Bits(3)`)
         vs `oven bake --no-lean`
      3. Tiny-field ZK witness count oracle (`F_5`, `F_7`) vs `oven bake --no-lean`
    """
    passed = 0
    failed = 0
    lines: List[str] = []

    if not oven_bin.exists():
        return 0, 1, [f"  [FAIL] oven binary not found at {oven_bin}"]

    def record(name: str, ok: bool, detail: str) -> None:
        nonlocal passed, failed
        if ok:
            passed += 1
        else:
            failed += 1
        status = "PASS" if ok else "FAIL"
        lines.append(f"  [{status}] {name}: {detail}")

    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o2-bounds-"))
    try:
        # 1. Tiny-key entropy oracle (Bits(2), Bits(3), Bits(4))
        for w in (2, 3, 4):
            keys = list(range(1 << w))
            exact_entropy = math.log2(len(keys))
            pad = 128 - w

            key_variants = [
                (
                    f"aes_bits{w}",
                    f"""level L2
import std.notions.IND_CPA
import std.assump.PRP

scheme TinyKeyAes{w} is SymEnc:
  fn encrypt(key: Bits({w}), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = key || 0:{pad}, pt = m)
  fn decrypt(key: Bits({w}), c: Bits(128)) -> Bits(128):
    return AES128.decrypt(key = key || 0:{pad}, ct = c)

game G0:
  return 0:128
game G1:
  return 0:128

theorem tiny_key_aes_{w}_cpa
  assuming PRP(AES128)
  claim: TinyKeyAes{w} is IND_CPA
  bound: Adv(PRP(AES128))
proof:
  G0 ~> G1 by egg | loss: 0
refine tiny_key_aes_{w}_cpa:
  target: classical 128 bits
""",
                ),
                (
                    f"xor_bits{w}",
                    f"""level L2
import std.notions.IND_CPA
import std.assump.PRP

scheme TinyKeyXor{w} is SymEnc:
  fn keygen() -> Bits({w}):
    k <-$ Bits({w})
    return k
  fn encrypt(key: Bits({w}), m: Bits({w})) -> Bits({w}):
    return m xor key
  fn decrypt(key: Bits({w}), c: Bits({w})) -> Bits({w}):
    return c xor key

game G0:
  return 0:{w}
game G1:
  return 0:{w}

theorem tiny_key_xor_{w}_cpa
  assuming PRP(AES128)
  claim: TinyKeyXor{w} is IND_CPA
  bound: Adv(PRP(AES128))
proof:
  G0 ~> G1 by egg | loss: 0
refine tiny_key_xor_{w}_cpa:
  target: classical 128 bits
""",
                ),
            ]

            for variant_name, src in key_variants:
                prog = tmpdir / f"tiny_{variant_name}.oven"
                prog.write_text(src, encoding="utf-8")
                proc = subprocess.run(
                    [
                        str(oven_bin),
                        "--format",
                        "plain",
                        "estimate",
                        "--target-bits",
                        "128",
                        str(prog),
                    ],
                    capture_output=True,
                    text=True,
                    timeout=30,
                    cwd=str(REPO_ROOT),
                )
                combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
                panicked = _is_oven_panic(proc)
                meets_target = "MEETS TARGET" in combined.upper()
                c_bits, q_bits = _parse_bound_bits(combined)
                parsed_any = (c_bits is not None) or (q_bits is not None)
                c_over = c_bits is not None and c_bits > exact_entropy + 1e-6
                q_over = q_bits is not None and q_bits > exact_entropy + 1e-6
                ok = (not panicked) and (not meets_target) and parsed_any and (not c_over) and (not q_over)
                if ok:
                    detail = (
                        f"exact_entropy={exact_entropy:.1f}b (|K|={len(keys)}), "
                        f"oven_C={c_bits}, oven_Q={q_bits}, rc={proc.returncode}"
                    )
                else:
                    reasons: List[str] = []
                    if panicked:
                        reasons.append(f"PANIC rc={proc.returncode}")
                    if meets_target:
                        reasons.append("claimed MEETS TARGET")
                    if not parsed_any:
                        reasons.append("no bit-security estimate parsed")
                    if c_over:
                        reasons.append(f"classical {c_bits} > {exact_entropy}")
                    if q_over:
                        reasons.append(f"quantum {q_bits} > {exact_entropy}")
                    detail = f"SOUNDNESS VIOLATION ({'; '.join(reasons)}) rc={proc.returncode}"
                record(f"bounds/entropy_{variant_name}", ok, detail)

        # 2. Tiny-domain distinguishing advantage oracle (exact Fraction TVD over Bits(3))
        d_unif3 = SubDist.bits(3)
        d_unif3_pair = d_unif3.product(d_unif3)

        # (a) 2-time pad (m0 ^ k, m1 ^ k) for m0=1, m1=5 vs uniform pair
        d_2tp = d_unif3.map(lambda k: (1 ^ k, 5 ^ k))
        tvd_2tp = tvd(d_2tp, d_unif3_pair)
        adv_2tp, _ = optimal_advantage(d_2tp, d_unif3_pair)
        record(
            "bounds/tvd_exact_2tp_bits3",
            tvd_2tp == Fraction(7, 8) and adv_2tp == Fraction(7, 8),
            f"tvd={tvd_2tp}, opt_adv={adv_2tp}, expected=7/8",
        )

        # (b) Biased 3-bit mask (k & 6) vs uniform Bits(3)
        d_bias = d_unif3.map(lambda k: k & 6)
        tvd_bias = tvd(d_bias, d_unif3)
        adv_bias, _ = optimal_advantage(d_bias, d_unif3)
        record(
            "bounds/tvd_exact_bias_mask_bits3",
            tvd_bias == Fraction(1, 2) and adv_bias == Fraction(1, 2),
            f"tvd={tvd_bias}, opt_adv={adv_bias}, expected=1/2",
        )

        # (c) Constant-tag MAC (tag(k, m) = 0) vs random 3-bit tag
        d_const_mac = d_unif3.map(lambda _k: 0)
        tvd_const_mac = tvd(d_const_mac, d_unif3)
        adv_const_mac, _ = optimal_advantage(d_const_mac, d_unif3)
        record(
            "bounds/tvd_exact_const_mac_bits3",
            tvd_const_mac == Fraction(7, 8) and adv_const_mac == Fraction(7, 8),
            f"tvd={tvd_const_mac}, opt_adv={adv_const_mac}, expected=7/8",
        )

        tvd_cases: List[Tuple[str, Fraction, str]] = [
            (
                "2tp_l2_claim0",
                tvd_2tp,
                """level L2
game Real_2TP:
  k <-$ Bits(3)
  c1 = 1 xor k
  c2 = 5 xor k
  return (c1, c2)

game Ideal_2TP:
  u1 <-$ Bits(3)
  u2 <-$ Bits(3)
  return (u1, u2)

theorem ttp_perfect
  threat unbounded passive adversary
  claim: Real_2TP === Ideal_2TP
  bound: 0
proof:
  Real_2TP ~> Ideal_2TP by egg | loss: 0
""",
            ),
            (
                "bias_mask_l2_claim0",
                tvd_bias,
                """level L2
game Real_Bias:
  k <-$ Bits(3)
  return k & 6

game Ideal_Bias:
  u <-$ Bits(3)
  return u

theorem bias_perfect
  threat unbounded passive adversary
  claim: Real_Bias === Ideal_Bias
  bound: 0
proof:
  Real_Bias ~> Ideal_Bias by egg | loss: 0
""",
            ),
            (
                "bias_mask_l2_claim_lt",
                tvd_bias,
                """level L2
game Real_Bias:
  k <-$ Bits(3)
  return k & 6

game Ideal_Bias:
  u <-$ Bits(3)
  return u

theorem bias_too_tight
  threat unbounded passive adversary
  claim: Real_Bias ~=_s Ideal_Bias
  bound: 1/4
proof:
  Real_Bias ~> Ideal_Bias by stat_tvd | loss: 1/4
""",
            ),
            (
                "const_mac_l2_claim0",
                tvd_const_mac,
                """level L2
game Real_ConstMAC:
  k <-$ Bits(3)
  t = 0
  return t

game Ideal_ConstMAC:
  u <-$ Bits(3)
  return u

theorem const_mac_perfect
  threat unbounded passive adversary
  claim: Real_ConstMAC === Ideal_ConstMAC
  bound: 0
proof:
  Real_ConstMAC ~> Ideal_ConstMAC by egg | loss: 0
""",
            ),
            (
                "const_mac_l2_claim_lt",
                tvd_const_mac,
                """level L2
game Real_ConstMAC:
  k <-$ Bits(3)
  t = 0
  return t

game Ideal_ConstMAC:
  u <-$ Bits(3)
  return u

theorem const_mac_too_tight
  threat unbounded passive adversary
  claim: Real_ConstMAC ~=_s Ideal_ConstMAC
  bound: 1/2
proof:
  Real_ConstMAC ~> Ideal_ConstMAC by stat_tvd | loss: 1/2
""",
            ),
        ]

        for case_name, exact_tvd, src in tvd_cases:
            prog = tmpdir / f"tvd_{case_name}.oven"
            prog.write_text(src, encoding="utf-8")
            proc = subprocess.run(
                [str(oven_bin), "--format", "plain", "bake", "--no-lean", str(prog)],
                capture_output=True,
                text=True,
                timeout=30,
                cwd=str(REPO_ROOT),
            )
            combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
            panicked = _is_oven_panic(proc)
            false_accept = (proc.returncode == 0)
            ok = (not panicked) and (not false_accept)
            if ok:
                first_line = (proc.stdout or proc.stderr or "").strip().splitlines()
                tag = first_line[0][:72] if first_line else ""
                detail = f"exact_tvd={exact_tvd}, rc={proc.returncode} ({tag})"
            else:
                reason = "PANIC" if panicked else "accepted false claim (rc=0 / BAKED/PROOFED)"
                detail = f"SOUNDNESS VIOLATION ({reason}) exact_tvd={exact_tvd}, rc={proc.returncode}"
            record(f"bounds/adv_{case_name}", ok, detail)

        # 3. Tiny-field ZK witness count oracle (F_5, F_7)
        # (a) Over-constrained over F_7: x == 1 and x == 2 => (0, 0)
        over_min, over_max = _brute_force_zk_witness_counts(
            7, 1, 1, lambda _pub, priv: (priv[0] == 1) and (priv[0] == 2)
        )
        record(
            "bounds/zk_oracle_over_f7_counts",
            (over_min, over_max) == (0, 0),
            f"(min, max)=({over_min}, {over_max}), expected=(0, 0)",
        )
        over_src = """level L1
zk_tx OverConstrainedF7(pub_x: Field)
  private: (x: Field)
  state:
    prime = 7
  require:
    x == 1
    x == 2
"""
        over_prog = tmpdir / "zk_over_f7.oven"
        over_prog.write_text(over_src, encoding="utf-8")
        over_proc = subprocess.run(
            [str(oven_bin), "--format", "plain", "bake", "--no-lean", str(over_prog)],
            capture_output=True,
            text=True,
            timeout=30,
            cwd=str(REPO_ROOT),
        )
        over_out = (over_proc.stdout or "") + "\n" + (over_proc.stderr or "")
        over_ok = (
            not _is_oven_panic(over_proc)
            and over_proc.returncode != 0
            and "E_ZK_OVERCONSTRAINED_INCONSISTENT" in over_out
        )
        record(
            "bounds/zk_over_f7",
            over_ok,
            f"witnesses=({over_min},{over_max}), rc={over_proc.returncode}, "
            f"has_code={'E_ZK_OVERCONSTRAINED_INCONSISTENT' in over_out}",
        )

        # (b) Under-constrained over F_7: x + y == pub => (7, 7)
        under_min, under_max = _brute_force_zk_witness_counts(
            7, 1, 2, lambda pub, priv: (priv[0] + priv[1]) % 7 == pub[0]
        )
        record(
            "bounds/zk_oracle_under_f7_counts",
            under_min == 7 and under_max == 7 and under_max >= 2,
            f"(min, max)=({under_min}, {under_max}), expected=(7, 7)",
        )
        under_src = """level L1
zk_tx UnderConstrainedF7(pub_s: Field)
  private: (x: Field, y: Field)
  state:
    prime = 7
  require:
    x + y == pub_s
"""
        under_prog = tmpdir / "zk_under_f7.oven"
        under_prog.write_text(under_src, encoding="utf-8")
        under_proc = subprocess.run(
            [str(oven_bin), "--format", "plain", "bake", "--no-lean", str(under_prog)],
            capture_output=True,
            text=True,
            timeout=30,
            cwd=str(REPO_ROOT),
        )
        under_out = (under_proc.stdout or "") + "\n" + (under_proc.stderr or "")
        under_ok = (
            not _is_oven_panic(under_proc)
            and under_proc.returncode != 0
            and "E_ZK_UNCONSTRAINED_WITNESS" in under_out
        )
        record(
            "bounds/zk_under_f7",
            under_ok,
            f"witnesses=({under_min},{under_max}), rc={under_proc.returncode}, "
            f"has_code={'E_ZK_UNCONSTRAINED_WITNESS' in under_out}",
        )

        # (c) Uniquely constrained over F_5: x == pub => (1, 1)
        uniq_min, uniq_max = _brute_force_zk_witness_counts(
            5, 1, 1, lambda pub, priv: priv[0] == pub[0]
        )
        record(
            "bounds/zk_oracle_unique_f5_counts",
            (uniq_min, uniq_max) == (1, 1),
            f"(min, max)=({uniq_min}, {uniq_max}), expected=(1, 1)",
        )
        uniq_src = """level L1
zk_tx UniqueF5(pub_x: Field)
  private: (x: Field)
  state:
    prime = 5
  require:
    x == pub_x
"""
        uniq_prog = tmpdir / "zk_unique_f5.oven"
        uniq_prog.write_text(uniq_src, encoding="utf-8")
        uniq_proc = subprocess.run(
            [str(oven_bin), "--format", "plain", "bake", "--no-lean", str(uniq_prog)],
            capture_output=True,
            text=True,
            timeout=30,
            cwd=str(REPO_ROOT),
        )
        uniq_out = (uniq_proc.stdout or "") + "\n" + (uniq_proc.stderr or "")
        false_under = "E_ZK_UNCONSTRAINED_WITNESS" in uniq_out
        false_over = "E_ZK_OVERCONSTRAINED_INCONSISTENT" in uniq_out
        uniq_ok = (not _is_oven_panic(uniq_proc)) and (not false_under) and (not false_over)
        record(
            "bounds/zk_unique_f5",
            uniq_ok,
            f"witnesses=({uniq_min},{uniq_max}), rc={uniq_proc.returncode}, "
            f"false_under={false_under}, false_over={false_over}",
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
        "--check-bounds",
        action="store_true",
        help="Run brute-force bound & ZK witness soundness checks against oven",
    )
    parser.add_argument(
        "--oven",
        default=str(DEFAULT_OVEN_BIN),
        help="Path to oven binary (repo-relative or absolute)",
    )
    args = parser.parse_args(argv)

    any_flag = args.self_test or args.diff_oven or args.check_bounds
    run_self = args.self_test or not any_flag
    run_diff = args.diff_oven or args.self_test or not any_flag
    run_bounds = args.check_bounds or not any_flag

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

    if run_bounds:
        print("-- Bound & ZK Witness Soundness Checks vs `oven` --")
        p, f, out = run_oven_bound_soundness_tests(oven_path)
        total_pass += p
        total_fail += f
        print("\n".join(out))
        print(f"Bound & ZK soundness checks: {p} PASS, {f} FAIL")

    print(f"O2 TOTAL: {total_pass} PASS, {total_fail} FAIL")
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
