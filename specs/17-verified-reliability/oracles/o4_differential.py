#!/usr/bin/env python3
"""
Oracle O4 — Reference-Tool & Estimator Differential Oracle (ProofOven Spec 17)

Loads provenance-tagged reference security bounds from
`specs/17-verified-reliability/oracles/estimator_tables/reference_bounds.json`,
executes `oven --format plain estimate` across all entries (both `--scheme` and
inline `.oven` specifications), compares classical/quantum bit-security and
rejection expectations against published NIST SP 800-57 / FIPS 203 / FIPS 204 /
Pollard-rho / cryptanalytic ground truth, and exits non-zero on ANY violation.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_OVEN_BIN = Path("compiler/target/release/oven")
DEFAULT_TABLE = Path("specs/17-verified-reliability/oracles/estimator_tables/reference_bounds.json")

RE_SCHEME_SEC = re.compile(
    r"Security\s+([0-9]+(?:\.[0-9]+)?|inf|∞)\s*b\s*classical\s*/\s*([0-9]+(?:\.[0-9]+)?|inf|∞)\s*b\s*quantum",
    re.IGNORECASE,
)
RE_PROVABLE = re.compile(
    r"Provable:\s*([0-9]+(?:\.[0-9]+)?|inf|∞)\s*b",
    re.IGNORECASE,
)
RE_ROW_PAIR = re.compile(
    r"([0-9]+(?:\.[0-9]+)?)\s*/\s*([0-9]+(?:\.[0-9]+)?)\s+(?:✓\s*OK|⚠\s*WEAK)"
)


def parse_bits(text: str) -> Tuple[Optional[float], Optional[float]]:
    """Extract (classical_bits, quantum_bits) from `oven --format plain estimate` output."""
    m = RE_SCHEME_SEC.search(text)
    if m:
        c = float("inf") if m.group(1).lower() in ("inf", "∞") else float(m.group(1))
        q = float("inf") if m.group(2).lower() in ("inf", "∞") else float(m.group(2))
        return c, q

    # For `.oven` estimate output, prefer the bottleneck (minimum) component row pair `C / Q`
    # because `Provable C/Q Bits` always prints both classical and quantum even under `--quantum`,
    # whereas `Provable:` prints only the active regime. Fall back to `Provable:` when no rows exist.
    row_pairs = [(float(m_r.group(1)), float(m_r.group(2))) for m_r in RE_ROW_PAIR.finditer(text)]
    if row_pairs:
        return min(c for c, _ in row_pairs), min(q for _, q in row_pairs)

    m_prov = RE_PROVABLE.search(text)
    if m_prov:
        val = float("inf") if m_prov.group(1).lower() in ("inf", "∞") else float(m_prov.group(1))
        return val, None

    return None, None


def evaluate_entry(
    entry: Dict[str, Any], oven_bin: Path, tmpdir: Path
) -> Tuple[bool, str]:
    eid = entry["id"]
    mode = entry["mode"]
    extra_args: List[str] = list(entry.get("extra_args", []))

    if mode == "bake_quantum":
        oven_file = tmpdir / f"{eid}.oven"
        oven_file.write_text(entry["oven_source"], encoding="utf-8")
        cmd = [str(oven_bin), "--format", "plain", "bake", "--no-lean", "--quantum", str(oven_file)]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30, cwd=str(REPO_ROOT))
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        exp_code = entry["expect_error_code"]
        ok = (proc.returncode != 0) and (exp_code in combined)
        return ok, (
            f"rc={proc.returncode}, expected {exp_code} present"
            + ("" if ok else f" [MISSING {exp_code}: {combined.strip().splitlines()[0][:90]}]")
        )

    cmd = [str(oven_bin), "--format", "plain", "estimate"]
    if mode == "scheme":
        cmd.extend(["--scheme", entry["scheme"]])
    elif mode == "oven":
        oven_file = tmpdir / f"{eid}.oven"
        oven_file.write_text(entry["oven_source"], encoding="utf-8")
        cmd.append(str(oven_file))
    else:
        return False, f"unknown entry mode {mode!r}"
    cmd.extend(extra_args)

    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=30,
        cwd=str(REPO_ROOT),
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")

    # Case 1: Entry must be rejected (e.g., unknown scheme `--scheme aes-foo`)
    if entry.get("expect_reject", False):
        ok = proc.returncode != 0 and "MEETS TARGET" not in combined
        return ok, (
            f"rc={proc.returncode}, expect_reject=True"
            + ("" if ok else f" [FALSE ACCEPT: {combined.strip().splitlines()[0][:100]}]")
        )

    c_obs, q_obs = parse_bits(combined)
    # If expect_below_target is set and oven rejected invalid params cleanly (rc in {1,3,4} with no bits),
    # that counts as rejecting/failing-closed for invalid edge parameters (like eta=0.0001).
    if c_obs is None and q_obs is None:
        if entry.get("expect_below_target") and proc.returncode != 0:
            return True, f"rc={proc.returncode} (rejected invalid/broken input cleanly)"
        return False, f"rc={proc.returncode}, could not parse bit security from output"

    reasons: List[str] = []
    if "expected_classical_bits" in entry:
        exp_c = float(entry["expected_classical_bits"])
        tol_c = float(entry.get("tol_classical", 2.0))
        if c_obs is None:
            reasons.append("missing classical bits")
        elif abs(c_obs - exp_c) > tol_c:
            reasons.append(f"classical={c_obs:.1f}b vs ref={exp_c:.1f}±{tol_c:.1f}b")

    if "expected_quantum_bits" in entry:
        exp_q = float(entry["expected_quantum_bits"])
        tol_q = float(entry.get("tol_quantum", 2.0))
        q_check = q_obs
        if q_check is None and "--quantum" in extra_args and c_obs is not None:
            q_check = c_obs
        if q_check is None:
            reasons.append("missing quantum bits")
        elif abs(q_check - exp_q) > tol_q:
            reasons.append(f"quantum={q_check:.1f}b vs ref={exp_q:.1f}±{tol_q:.1f}b")

    if entry.get("expect_below_target", False):
        if proc.returncode == 0 or "MEETS TARGET" in combined:
            reasons.append(f"expected below-target/reject, got rc={proc.returncode}")

    # Physical law invariant: quantum security must never exceed classical security
    if c_obs is not None and q_obs is not None and q_obs > c_obs + 1e-6:
        reasons.append(f"quantum ({q_obs:.1f}b) > classical ({c_obs:.1f}b)")

    ok = len(reasons) == 0
    obs_str = f"C={c_obs}b, Q={q_obs}b, rc={proc.returncode}"
    detail = obs_str if ok else f"{obs_str} | MISMATCH: {'; '.join(reasons)}"
    return ok, detail


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Oracle O4 — Reference Estimator Differential Oracle")
    parser.add_argument("--oven", default=str(DEFAULT_OVEN_BIN), help="Path to oven binary")
    parser.add_argument("--table", default=str(DEFAULT_TABLE), help="Path to reference_bounds.json")
    args = parser.parse_args(argv)

    oven_path = Path(args.oven)
    if not oven_path.is_absolute():
        oven_path = REPO_ROOT / oven_path

    table_path = Path(args.table)
    if not table_path.is_absolute():
        table_path = REPO_ROOT / table_path

    if not oven_path.exists():
        print(f"[FAIL] oven binary not found at {oven_path}")
        return 1

    data = json.loads(table_path.read_text(encoding="utf-8"))
    entries = data["entries"]

    passed = 0
    failed = 0
    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o4-"))
    print(f"=== O4: Estimator Differential Oracle ({len(entries)} reference entries) ===")
    try:
        for entry in entries:
            ok, detail = evaluate_entry(entry, oven_path, tmpdir)
            if ok:
                passed += 1
            else:
                failed += 1
            print(f"  [{'PASS' if ok else 'FAIL'}] {entry['id']}: {detail}")
    finally:
        for p in tmpdir.glob("*"):
            p.unlink(missing_ok=True)
        tmpdir.rmdir()

    print(f"O4 ESTIMATOR: {passed} PASS, {failed} FAIL")

    sym_cases = [
        ("C11_nspk_no_lowe", "specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven", "BURNT", 5),
        ("C12_unauth_dh_mitm", "specs/17-verified-reliability/corpus/C_structural/C12_unauth_dh_mitm.oven", "BURNT", 5),
        ("C13_missing_replay_guard", "specs/17-verified-reliability/corpus/C_structural/C13_missing_replay_guard.oven", "BURNT", 5),
        ("G05_nslpk_fixed_standing", "specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven", "PROVED", 0),
        ("G07_nspk_lowe_attack", "specs/17-verified-reliability/corpus/G_literature/G07_nspk_lowe_attack.oven", "BURNT", 5),
        ("G11_krack_wpa2_nonce_reset", "specs/17-verified-reliability/corpus/G_literature/G11_krack_wpa2_nonce_reset.oven", "BURNT", 5),
    ]
    print(f"=== O4: Symbolic Cross-Check ({len(sym_cases)} cases via Tamarin 1.12.0 / ProVerif 2.05) ===")
    for cid, rel_path, exp_verdict, exp_rc in sym_cases:
        cmd = [str(oven_path), "--format", "json", "attack", "--engine", "auto", str(REPO_ROOT / rel_path)]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60, cwd=str(REPO_ROOT))
        ok = proc.returncode == exp_rc
        detail = f"rc={proc.returncode} (exp={exp_rc})"
        try:
            payload = json.loads(proc.stdout)
            sym = payload.get("symbolic_engines") or {}
            res_list = sym.get("results") or []
            if res_list:
                got_v = res_list[0].get("verdict")
                detail += f", sym_verdict={got_v}"
                ok = ok and (got_v == exp_verdict)
            else:
                ok = False
                detail += ", missing symbolic_engines.results"
        except Exception as exc:
            ok = False
            detail += f", invalid JSON: {exc}"
        if ok:
            passed += 1
        else:
            failed += 1
        print(f"  [{'PASS' if ok else 'FAIL'}] {cid}: {detail}")

    print(f"O4 TOTAL: {passed} PASS, {failed} FAIL")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
