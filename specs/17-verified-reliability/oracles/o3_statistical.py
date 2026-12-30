#!/usr/bin/env python3
"""
Oracle O3 — Statistical Advantage & Sampling Bias Verifier (ProofOven Spec 17)

Provides pure-Python exact Hoeffding and Clopper-Pearson confidence intervals
`(n, est, lo, hi, delta, sufficient)` with strict width sufficiency criteria
(no `confidence.max(0.5)` bug).

Modes:
  - `--self-test`: verifies empirical coverage >= 1 - delta on synthetic
    Bernoulli(p) streams across multiple (p, n) regimes and checks strict
    width sufficiency.
  - `--check-oven`: samples `discrete_gauss(0.5)` via `oven roast --seed 42`,
    compares against the exact discrete Gaussian D_{Z, 0.5}, and checks TVD
    and P(X = 0) against exact Clopper-Pearson bounds (catching `DEEP-LAT-11`
    ~10.4% TVD bias on unfixed `oven 0.5.2`).
"""

from __future__ import annotations

import argparse
import math
import random
import subprocess
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_OVEN_BIN = Path("compiler/target/release/oven")


@dataclass(frozen=True)
class ConfidenceInterval:
    n: int
    est: float
    lo: float
    hi: float
    delta: float
    sufficient: bool
    method: str

    def as_tuple(self) -> Tuple[int, float, float, float, float, bool]:
        return (self.n, self.est, self.lo, self.hi, self.delta, self.sufficient)


def _betacf(a: float, b: float, x: float) -> float:
    """Continued fraction evaluation for regularized incomplete beta I_x(a, b) (Lentz)."""
    max_iter = 200
    eps = 3.0e-14
    fpmin = 1.0e-300

    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, max_iter + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c

        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < eps:
            break
    return h


def regularized_incomplete_beta(a: float, b: float, x: float) -> float:
    """Regularized incomplete beta function I_x(a, b) for x in [0, 1]."""
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    ln_bt = (
        math.lgamma(a + b)
        - math.lgamma(a)
        - math.lgamma(b)
        + a * math.log(x)
        + b * math.log(1.0 - x)
    )
    bt = math.exp(ln_bt)
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def _inv_reg_beta(a: float, b: float, target: float) -> float:
    """Invert I_x(a, b) = target for x in [0, 1] by bisection to 1e-12."""
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if regularized_incomplete_beta(a, b, mid) < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def hoeffding_ci(
    successes: int, n: int, delta: float = 0.05, max_width: float = 0.05
) -> ConfidenceInterval:
    """Exact two-sided Hoeffding CI: P(|p_hat - p| >= eps) <= 2 exp(-2 n eps^2) = delta."""
    if n <= 0 or not (0 <= successes <= n):
        raise ValueError(f"invalid binomial counts: successes={successes}, n={n}")
    if not (0.0 < delta < 1.0):
        raise ValueError(f"delta must be in (0, 1), got {delta}")
    est = successes / n
    eps = math.sqrt(math.log(2.0 / delta) / (2.0 * n))
    lo = max(0.0, est - eps)
    hi = min(1.0, est + eps)
    sufficient = (hi - lo) <= max_width
    return ConfidenceInterval(n=n, est=est, lo=lo, hi=hi, delta=delta, sufficient=sufficient, method="hoeffding")


def clopper_pearson_ci(
    successes: int, n: int, delta: float = 0.05, max_width: float = 0.05
) -> ConfidenceInterval:
    """
    Exact two-sided Clopper-Pearson (1 - delta) CI for Binomial(n, p):
      lo = Beta^{-1}(delta/2; k, n - k + 1)   (0 if k == 0)
      hi = Beta^{-1}(1 - delta/2; k + 1, n - k) (1 if k == n)
    """
    if n <= 0 or not (0 <= successes <= n):
        raise ValueError(f"invalid binomial counts: successes={successes}, n={n}")
    if not (0.0 < delta < 1.0):
        raise ValueError(f"delta must be in (0, 1), got {delta}")
    est = successes / n
    half = delta / 2.0
    lo = 0.0 if successes == 0 else _inv_reg_beta(float(successes), float(n - successes + 1), half)
    hi = 1.0 if successes == n else _inv_reg_beta(float(successes + 1), float(n - successes), 1.0 - half)
    sufficient = (hi - lo) <= max_width
    return ConfidenceInterval(
        n=n, est=est, lo=lo, hi=hi, delta=delta, sufficient=sufficient, method="clopper_pearson"
    )


def exact_discrete_gaussian_pmf(sigma: float, support_radius: int = 12) -> Dict[int, float]:
    """Exact discrete Gaussian D_{Z, sigma} PMF truncated safely at +/- support_radius."""
    raw = {k: math.exp(-(k * k) / (2.0 * sigma * sigma)) for k in range(-support_radius, support_radius + 1)}
    z = sum(raw.values())
    return {k: v / z for k, v in raw.items()}


def empirical_tvd(counts: Counter[int], n: int, reference_pmf: Dict[int, float]) -> float:
    keys = set(counts.keys()) | set(reference_pmf.keys())
    return 0.5 * sum(abs(counts.get(k, 0) / n - reference_pmf.get(k, 0.0)) for k in keys)


def run_self_test() -> Tuple[int, int, List[str]]:
    passed = 0
    failed = 0
    lines: List[str] = []

    def record(name: str, ok: bool, detail: str) -> None:
        nonlocal passed, failed
        if ok:
            passed += 1
        else:
            failed += 1
        lines.append(f"  [{'PASS' if ok else 'FAIL'}] {name}: {detail}")

    # 1. Exact textbook Clopper-Pearson spot check: k=0, n=100, delta=0.05 => hi = 1 - 0.025^(1/100)
    cp0 = clopper_pearson_ci(0, 100, delta=0.05, max_width=0.10)
    exact_hi0 = 1.0 - (0.025 ** (1.0 / 100.0))
    record(
        "cp_k0_exact_formula",
        cp0.lo == 0.0 and abs(cp0.hi - exact_hi0) < 1e-10 and cp0.sufficient,
        f"lo={cp0.lo:.6f}, hi={cp0.hi:.6f}, exact_hi={exact_hi0:.6f}",
    )

    # 2. Strict sufficiency check: small n must mark sufficient=False (never inflate confidence)
    cp_small = clopper_pearson_ci(5, 10, delta=0.05, max_width=0.05)
    hf_small = hoeffding_ci(5, 10, delta=0.05, max_width=0.05)
    record(
        "strict_sufficiency_small_n",
        (not cp_small.sufficient) and (not hf_small.sufficient),
        f"cp_width={cp_small.hi - cp_small.lo:.4f}, hf_width={hf_small.hi - hf_small.lo:.4f}",
    )

    # 3. Hoeffding always conservatively contains Clopper-Pearson for interior p=0.5, n=500
    cp_mid = clopper_pearson_ci(250, 500, delta=0.05, max_width=0.10)
    hf_mid = hoeffding_ci(250, 500, delta=0.05, max_width=0.20)
    record(
        "hoeffding_contains_cp_interior",
        hf_mid.lo <= cp_mid.lo and hf_mid.hi >= cp_mid.hi,
        f"cp=[{cp_mid.lo:.4f},{cp_mid.hi:.4f}] subset hf=[{hf_mid.lo:.4f},{hf_mid.hi:.4f}]",
    )

    # 4. Synthetic Bernoulli empirical coverage >= 1 - delta across 1000 trials
    rng = random.Random(20261230)
    delta = 0.05
    trials = 1000
    for p_true, n in [(0.05, 100), (0.25, 80), (0.50, 100), (0.90, 100)]:
        cp_hits = 0
        hf_hits = 0
        for _ in range(trials):
            k = sum(1 for _ in range(n) if rng.random() < p_true)
            c_ci = clopper_pearson_ci(k, n, delta=delta, max_width=0.5)
            h_ci = hoeffding_ci(k, n, delta=delta, max_width=0.5)
            if c_ci.lo <= p_true <= c_ci.hi:
                cp_hits += 1
            if h_ci.lo <= p_true <= h_ci.hi:
                hf_hits += 1
        cp_cov = cp_hits / trials
        hf_cov = hf_hits / trials
        # Allow 2.5 SE sampling slack below 0.95 for finite 1000 trials: 0.95 - 0.02 = 0.93
        ok = cp_cov >= 0.935 and hf_cov >= 0.945
        record(
            f"bernoulli_coverage_p{p_true}_n{n}",
            ok,
            f"cp_cov={cp_cov:.3f}, hf_cov={hf_cov:.3f} (target >= {1 - delta:.2f})",
        )

    return passed, failed, lines


def run_check_oven(oven_bin: Path, sample_count: int = 8000) -> Tuple[int, int, List[str]]:
    """
    Sample `discrete_gauss(0.5)` from `oven roast` and verify exact sampling
    against D_{Z, 0.5} (catches `DEEP-LAT-11` Box-Muller rounding ~10.4% TVD bias).
    """
    passed = 0
    failed = 0
    lines: List[str] = []

    if not oven_bin.exists():
        return 0, 1, [f"  [FAIL] oven binary not found at {oven_bin}"]

    sigma = 0.5
    ref_pmf = exact_discrete_gaussian_pmf(sigma)

    # Batch-print histogram counts inside .oven so stdout stays tiny & fast
    oven_src = f"""level L0
fn sample_hist() -> Int:
  let mut c_neg2 = 0
  let mut c_neg1 = 0
  let mut c_0 = 0
  let mut c_pos1 = 0
  let mut c_pos2 = 0
  let mut c_other = 0
  for i in 0..{sample_count}:
    let x = discrete_gauss(0.5)
    if x == -2:
      c_neg2 = c_neg2 + 1
    else:
      if x == -1:
        c_neg1 = c_neg1 + 1
      else:
        if x == 0:
          c_0 = c_0 + 1
        else:
          if x == 1:
            c_pos1 = c_pos1 + 1
          else:
            if x == 2:
              c_pos2 = c_pos2 + 1
            else:
              c_other = c_other + 1
  print("HIST:" + str(c_neg2) + "," + str(c_neg1) + "," + str(c_0) + "," + str(c_pos1) + "," + str(c_pos2) + "," + str(c_other))
  return 0
sample_hist()
"""

    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o3-"))
    try:
        prog = tmpdir / "o3_dgauss.oven"
        prog.write_text(oven_src, encoding="utf-8")
        proc = subprocess.run(
            [str(oven_bin), "--format", "plain", "--seed", "42", "roast", str(prog)],
            capture_output=True,
            text=True,
            timeout=60,
            cwd=str(REPO_ROOT),
        )
        if proc.returncode != 0:
            return 0, 1, [
                f"  [FAIL] oven roast discrete_gauss exited {proc.returncode}: {(proc.stderr or proc.stdout).strip()[:200]}"
            ]

        hist_line = None
        for raw in proc.stdout.splitlines():
            if raw.strip().startswith("HIST:"):
                hist_line = raw.strip()[5:]
                break
        if hist_line is None:
            return 0, 1, [f"  [FAIL] missing HIST output from oven roast"]

        c_neg2, c_neg1, c_0, c_pos1, c_pos2, c_other = [int(x) for x in hist_line.split(",")]
        n = c_neg2 + c_neg1 + c_0 + c_pos1 + c_pos2 + c_other
        counts: Counter[int] = Counter(
            {-2: c_neg2, -1: c_neg1, 0: c_0, 1: c_pos1, 2: c_pos2, 99: c_other}
        )

        # Check 1: P(X = 0) exact Clopper-Pearson 99.9% CI must contain exact D_{Z,0.5}(0)
        p0_exact = ref_pmf[0]
        ci0 = clopper_pearson_ci(c_0, n, delta=0.001, max_width=0.04)
        ok_p0 = ci0.sufficient and (ci0.lo <= p0_exact <= ci0.hi)
        if ok_p0:
            passed += 1
        else:
            failed += 1
        lines.append(
            f"  [{'PASS' if ok_p0 else 'FAIL'}] discrete_gauss(0.5) P(X=0) [DEEP-LAT-11]: "
            f"n={ci0.n}, est={ci0.est:.5f}, 99.9% CI=[{ci0.lo:.5f}, {ci0.hi:.5f}], "
            f"exact={p0_exact:.5f}, sufficient={ci0.sufficient}"
        )

        # Check 2: Empirical TVD vs exact D_{Z, 0.5} must be <= 0.025 (Hoeffding/DKW margin)
        obs_tvd = empirical_tvd(counts, n, ref_pmf)
        ok_tvd = obs_tvd <= 0.025
        if ok_tvd:
            passed += 1
        else:
            failed += 1
        lines.append(
            f"  [{'PASS' if ok_tvd else 'FAIL'}] discrete_gauss(0.5) TVD [DEEP-LAT-11]: "
            f"observed_tvd={obs_tvd:.5f} (threshold <= 0.02500; counts={dict(counts)})"
        )
    finally:
        for p in tmpdir.glob("*"):
            p.unlink(missing_ok=True)
        tmpdir.rmdir()

    return passed, failed, lines


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Oracle O3 — Statistical Advantage & Bias Verifier")
    parser.add_argument("--self-test", action="store_true", help="Verify CI math & Bernoulli coverage")
    parser.add_argument("--check-oven", action="store_true", help="Check oven discrete_gauss(0.5) bias")
    parser.add_argument("--samples", type=int, default=8000, help="Sample count for --check-oven")
    parser.add_argument("--oven", default=str(DEFAULT_OVEN_BIN), help="Path to oven binary")
    args = parser.parse_args(argv)

    run_self = args.self_test or not args.check_oven
    run_oven = args.check_oven or not args.self_test

    oven_path = Path(args.oven)
    if not oven_path.is_absolute():
        oven_path = REPO_ROOT / oven_path

    total_pass = 0
    total_fail = 0

    print("=== O3: Statistical Advantage & Bias Verifier (Hoeffding + Clopper-Pearson) ===")
    if run_self:
        print("-- CI Self-Tests --")
        p, f, out = run_self_test()
        total_pass += p
        total_fail += f
        print("\n".join(out))
        print(f"O3 self-tests: {p} PASS, {f} FAIL")

    if run_oven:
        print("-- Live Oven Sampling Bias Check --")
        p, f, out = run_check_oven(oven_path, sample_count=args.samples)
        total_pass += p
        total_fail += f
        print("\n".join(out))
        print(f"O3 oven checks: {p} PASS, {f} FAIL")

    print(f"O3 TOTAL: {total_pass} PASS, {total_fail} FAIL")
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
