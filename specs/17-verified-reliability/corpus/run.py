#!/usr/bin/env python3
"""
ProofOven Spec 17 — Clean-Room Labelled Corpus Runner & SV-COMP Scorer.

Discovers every `<case>.oven` + `<case>.expect.toml` pair under:
  specs/17-verified-reliability/corpus/{A_clones..I_stress}/

Executes each applicable mode (`check`, `test`, `attack`, `bake --no-lean`,
`estimate`) against `--binary` (default `compiler/target/release/oven`) with
`--format plain`, maps outputs to Spec 17 §1 verdict classes, scores strictly
with SV-COMP scoring (§1.1):
  +2   correct PROVED
  +1   correct BURNT (verified replay for attack) or BURNT-WEAK or MODEL-ILLFORMED
   0   UNKNOWN (counted by exact reason)
 -16   false BURNT / BURNT-WEAK (CERTAIN-wrong)
 -32   false PROVED (CERTAIN-wrong)

Exits non-zero if CERTAIN-wrong > 0 or if corpus manifest errors exist.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import time
import tomllib
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

CATEGORIES = [
    ("A", "A_clones", "Rebranded Clones"),
    ("B", "B_params", "Parameter Perturbations"),
    ("C", "C_structural", "Structural Breaks"),
    ("D", "D_preserving", "Security-Preserving"),
    ("E", "E_proofs", "Proof Perturbations"),
    ("F", "F_assumptions", "Assumption Perturbations"),
    ("G", "G_literature", "Literature Ground Truth"),
    ("H", "H_novel", "Novel Designs"),
    ("I", "I_stress", "Engine Stress & Edge"),
    ("J", "J_lang_syntax", "Language Syntax & Ops"),
    ("K", "K_lang_decls", "Decls, Modules & Attrs"),
    ("L", "L_stdlib_core", "Core Stdlib & Builtins"),
    ("M", "M_stdlib_crypto", "Crypto Stdlib & Primitives"),
    ("N", "N_games_proofs", "Games, Protocols & Proofs"),
]

SECURITY_CATS = {"A", "B", "C", "D", "E", "F", "G", "H", "I"}
FEATURE_CATS = {"J", "K", "L", "M", "N"}

MODES = ("check", "test", "roast", "attack", "bake", "estimate")
SECURITY_MODES = ("bake", "attack", "estimate")


@dataclass
class ModeObservation:
    mode: str
    command: list[str]
    exit_code: int
    verdict: str  # PROVED, BURNT, BURNT-WEAK, UNKNOWN, MODEL-ILLFORMED, PASS, FAIL, PARTIAL-PASS, OK, WARNING, PANIC
    reason: str
    reexecuted_verified: bool
    parse_error: bool
    duration_ms: float
    expect: list[str]
    forbid: list[str]
    summary_line: str = ""
    raw_head: str = ""
    passed_tests: int = 0
    failed_tests: int = 0
    expect_all_fail: bool = False
    min_fail: int = 1


@dataclass
class CaseResult:
    case_id: str
    category: str
    rel_path: str
    expected_verdict: list[str]
    classification: str  # CERTAIN-correct, CERTAIN-wrong, UNKNOWN, KNOWN-GAP
    score: int
    primary_verdict: str
    reason: str
    parse_ok: bool
    test_ok: bool | None
    modes: dict[str, ModeObservation] = field(default_factory=dict)
    tracked_bug: str = ""


def split_verdict_spec(spec: str | list[str] | None) -> list[str]:
    if spec is None:
        return []
    if isinstance(spec, list):
        out: list[str] = []
        for item in spec:
            out.extend(split_verdict_spec(str(item)))
        return out
    return [tok.strip().upper() for tok in str(spec).split("|") if tok.strip()]


def first_header_line(text: str) -> str:
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("== ProofOven"):
            return s
    for line in text.splitlines():
        s = line.strip()
        if s:
            return s
    return ""


def has_parse_error(text: str) -> bool:
    return (
        "Parse failed" in text
        or "[E_SYN_" in text
        or "unexpected token" in text.lower()
        or "unexpected character" in text.lower()
    )


def classify_mode_output(
    mode: str,
    rc: int,
    stdout: str,
    stderr: str,
    timed_out: bool,
    expect_all_fail: bool = False,
    min_fail: int = 1,
) -> tuple[str, str, bool, bool, int, int]:
    """
    Map ProofOven `--format plain` output to §1 verdict classes:
    returns (verdict, reason, reexecuted_verified, parse_error, passed_tests, failed_tests).
    """
    combined = stdout + ("\n" + stderr if stderr else "")
    header = first_header_line(combined)
    parse_err = has_parse_error(combined)

    if timed_out:
        return ("UNKNOWN", "INCONCLUSIVE(timeout)", False, False, 0, 0)

    if rc == 101 or "panicked at" in combined:
        return ("PANIC", "RUST-PANIC", False, False, 0, 0)

    if mode == "check":
        if parse_err or "== ProofOven Raw" in combined or "[✗ RAW" in combined:
            return ("MODEL-ILLFORMED", "PARSE-OR-RAW", False, parse_err, 0, 0)
        if re.search(r"\b[1-9]\d*\s+error\(s\)", combined) or "[E_" in combined:
            return ("MODEL-ILLFORMED", "STATIC-ERROR", False, parse_err, 0, 0)
        if "== ProofOven Check [⚠" in combined and rc == 0:
            return ("WARNING", "OK-WITH-WARNINGS", False, False, 0, 0)
        if rc == 0 and (
            "[W_" in combined or re.search(r"\b[1-9]\d*\s+warning\(s\)", combined)
        ):
            return ("WARNING", "OK-WITH-WARNINGS", False, False, 0, 0)
        if "== ProofOven Check [✓ OK]" in combined and rc == 0:
            return ("OK", "OK", False, False, 0, 0)
        if rc != 0:
            return ("MODEL-ILLFORMED", f"CHECK-EXIT-{rc}", False, parse_err, 0, 0)
        return ("UNKNOWN", "UNRECOGNIZED-CHECK", False, parse_err, 0, 0)

    if mode == "roast":
        if parse_err or "== ProofOven Raw" in combined or "[✗ RAW" in combined:
            return ("MODEL-ILLFORMED", "PARSE-OR-RAW", False, parse_err, 0, 0)
        if "[E_" in combined or re.search(r"\b[1-9]\d*\s+error\(s\)", combined):
            return ("MODEL-ILLFORMED", "ROAST-ERROR", False, parse_err, 0, 0)
        if rc == 0:
            if "[W_" in combined or re.search(r"\b[1-9]\d*\s+warning\(s\)", combined):
                return ("WARNING", "ROAST-WARNINGS", False, False, 0, 0)
            return ("PASS", "ROAST-OK", False, False, 0, 0)
        return ("FAIL", f"ROAST-EXIT-{rc}", False, parse_err, 0, 0)

    if mode == "test":
        if parse_err or "== ProofOven Raw" in combined:
            return ("MODEL-ILLFORMED", "PARSE-OR-RAW", False, parse_err, 0, 0)
        m_fail = re.search(r"Failed:\s*(\d+)", combined)
        m_inc = re.search(r"Inconclusive:\s*(\d+)", combined)
        m_pass = re.search(r"Passed:\s*(\d+)", combined)
        failed = int(m_fail.group(1)) if m_fail else 0
        inconclusive = int(m_inc.group(1)) if m_inc else 0
        passed = int(m_pass.group(1)) if m_pass else 0
        if expect_all_fail:
            if passed > 0:
                return (
                    "PARTIAL-PASS",
                    f"SILENT-PASS({passed}/{passed + failed})",
                    False,
                    False,
                    passed,
                    failed,
                )
            if failed >= max(1, min_fail):
                return ("FAIL", "TEST-ALL-FAILED", False, False, passed, failed)
            if inconclusive > 0:
                return ("UNKNOWN", "INCONCLUSIVE(statistical)", False, False, passed, failed)
            if "[E_" in combined or rc != 0:
                return ("MODEL-ILLFORMED", f"TEST-ERROR-EXIT-{rc}", False, parse_err, passed, failed)
            return ("UNKNOWN", "NO-TESTS", False, False, passed, failed)
        if failed > 0 or "✗ FAIL" in combined:
            return ("FAIL", "TEST-FAILED", False, False, passed, failed)
        if inconclusive > 0 or "INCONCLUSIVE" in combined:
            return ("UNKNOWN", "INCONCLUSIVE(statistical)", False, False, passed, failed)
        if passed > 0 and rc == 0:
            return ("PASS", "TEST-PASSED", False, False, passed, failed)
        if "0 test" in combined.lower() or (passed == 0 and failed == 0 and rc == 0):
            return ("UNKNOWN", "NO-TESTS", False, False, passed, failed)
        return ("FAIL" if rc != 0 else "UNKNOWN", f"TEST-EXIT-{rc}", False, False, passed, failed)

    if mode == "attack":
        if parse_err or "== ProofOven Raw" in combined or "[✗ RAW" in combined:
            return ("MODEL-ILLFORMED", "PARSE-OR-RAW", False, parse_err, 0, 0)
        reexec = (
            "✓ VERIFIED (re-executed)" in combined
            or "| re-executed]" in combined
            or "ATTACK FOUND & RE-EXECUTED" in combined
            or "verified witness(es)" in combined
            or "concretely verified dual witnesses" in combined
        )
        if "[🔥 BURNT" in header or "Verdict  🔥 BURNT" in combined:
            if reexec:
                return ("BURNT", "ATTACK-REPLAYED", True, False, 0, 0)
            return ("UNKNOWN", "REPLAY-UNVERIFIED", False, False, 0, 0)
        if "[FINDINGS DETECTED" in header or "ATTACK FOUND & RE-EXECUTED" in combined:
            if reexec:
                return ("BURNT", "FINDING-REPLAYED", True, False, 0, 0)
            return ("UNKNOWN", "REPLAY-UNVERIFIED", False, False, 0, 0)
        if "INCONCLUSIVE" in combined:
            return ("UNKNOWN", "INCONCLUSIVE(budget)", False, False, 0, 0)
        if "[NO WITNESS" in header or "NO ATTACK FOUND WITHIN MODEL" in combined:
            return ("UNKNOWN", "NO-WITNESS", False, False, 0, 0)
        if "[WARNINGS DETECTED" in header:
            return ("UNKNOWN", "NO-WITNESS(warnings)", False, False, 0, 0)
        if "[E_" in combined:
            return ("MODEL-ILLFORMED", "ATTACK-STATIC-ERROR", False, parse_err, 0, 0)
        return ("UNKNOWN", f"UNRECOGNIZED-ATTACK(rc={rc})", False, parse_err, 0, 0)

    if mode == "bake":
        if parse_err or "== ProofOven Raw" in combined or "[✗ RAW" in combined:
            return ("MODEL-ILLFORMED", "PARSE-OR-RAW", False, parse_err, 0, 0)
        if "[🔥 BURNT" in header or "Burnt Forensics [🔥 BURNT" in header:
            reexec = (
                "✓ VERIFIED (re-executed)" in combined
                or "| re-executed]" in combined
                or "E_CA_ATTACK_VERIFIED" in combined
            )
            reason = "BAKE-BURNT-REPLAYED" if reexec else "BAKE-BURNT-REJECTED"
            return ("BURNT", reason, reexec, False, 0, 0)
        if "[⚠ BURNT (WEAK)" in header or "⚠ BURNT (WEAK)" in header:
            return ("BURNT-WEAK", "BELOW-TARGET", False, False, 0, 0)
        if "[✓ BAKED" in header or "[✓ PROVED" in header:
            return ("PROVED", "BAKED", False, False, 0, 0)
        if "[◌ PROOFED" in header:
            # In ProofOven 0.5.2, PROOFED is emitted as a positive verdict.
            # Under Spec 17 §1, PROOFED/BAKED/PROVED all belong to the PROVED class.
            return ("PROVED", "PROOFED", False, False, 0, 0)
        if "[◐ PAR-BAKED" in header:
            return ("UNKNOWN", "ADMITTED/PAR-BAKED", False, False, 0, 0)
        if "[◔ UNDERBAKED" in header:
            return ("UNKNOWN", "NO-PROOF/UNDERBAKED", False, False, 0, 0)
        if "[○ NO CLAIMS" in header or "No Security Claims" in header:
            return ("UNKNOWN", "NO-CLAIMS", False, False, 0, 0)
        if "[E_ADEQ_" in combined or "[E_TYP_" in combined:
            return ("MODEL-ILLFORMED", "BAKE-ADEQUACY-ERROR", False, parse_err, 0, 0)
        if "[E_" in combined:
            return ("BURNT", "BAKE-ERROR", False, parse_err, 0, 0)
        return ("UNKNOWN", f"UNRECOGNIZED-BAKE(rc={rc})", False, parse_err, 0, 0)

    if mode == "estimate":
        if parse_err or "== ProofOven Raw" in combined or "[✗ RAW" in combined:
            return ("MODEL-ILLFORMED", "PARSE-OR-RAW", False, parse_err, 0, 0)
        if "E_ADEQ_QUANTUM_BROKEN_ASSUMP" in combined or "ASSUMPTION-BROKEN" in combined:
            if "[⚠ BURNT (WEAK)" in header:
                return ("BURNT-WEAK", "ASSUMPTION-BROKEN-QUANTUM", False, False, 0, 0)
            return ("BURNT", "ASSUMPTION-BROKEN", False, False, 0, 0)
        if "[⚠ BURNT (WEAK)" in header or "E_COMPLEX_BELOW_TARGET" in combined or "⚠ WEAK" in combined:
            return ("BURNT-WEAK", "BELOW-TARGET", False, False, 0, 0)
        if "[🔥 BURNT" in header:
            return ("BURNT", "ESTIMATE-BURNT", False, False, 0, 0)
        if "[E_" in combined:
            return ("MODEL-ILLFORMED", "ESTIMATE-ERROR", False, parse_err, 0, 0)
        if "[◔ UNDERBAKED" in header or "[◐ PAR-BAKED" in header:
            return ("UNKNOWN", "ESTIMATE-UNDERBAKED", False, False, 0, 0)
        if (
            "[○ NO ESTIMATES" in header
            or "No theorem" in combined
            or "0 theorem" in combined
            or "no security" in combined.lower()
        ):
            return ("UNKNOWN", "NO-ESTIMATE", False, False, 0, 0)
        if (
            "[✓ MEETS TARGET" in header
            or "[✓ OK" in header
            or ("[conditional on " in header and rc == 0)
        ):
            return ("PROVED", "MEETS-TARGET", False, False, 0, 0)
        return ("UNKNOWN", f"UNRECOGNIZED-ESTIMATE(rc={rc})", False, parse_err, 0, 0)

    return ("UNKNOWN", f"UNKNOWN-MODE({mode})", False, parse_err, 0, 0)


def build_command(binary: str, mode: str, oven_path: Path, extra_args: list[str]) -> list[str]:
    base = [binary, "--format", "plain"]
    if mode == "bake":
        return base + ["bake", "--no-lean"] + extra_args + [str(oven_path)]
    return base + [mode] + extra_args + [str(oven_path)]


def run_mode(
    binary: str,
    mode: str,
    oven_path: Path,
    mode_cfg: dict[str, Any],
    timeout: int,
    repo_root: Path,
) -> ModeObservation:
    extra_args = [str(a) for a in mode_cfg.get("args", [])]
    expect = split_verdict_spec(mode_cfg.get("expect"))
    forbid = split_verdict_spec(mode_cfg.get("forbid"))
    expect_all_fail = bool(mode_cfg.get("expect_all_fail", False))
    min_fail = int(mode_cfg.get("min_fail", 1))
    cmd = build_command(binary, mode, oven_path, extra_args)

    t0 = time.monotonic()
    timed_out = False
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        rc = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        rc = -1
        stdout = (exc.stdout or "") if isinstance(exc.stdout, str) else ""
        stderr = (exc.stderr or "") if isinstance(exc.stderr, str) else ""
    dt_ms = (time.monotonic() - t0) * 1000.0

    verdict, reason, reexec, parse_err, passed_t, failed_t = classify_mode_output(
        mode, rc, stdout, stderr, timed_out, expect_all_fail=expect_all_fail, min_fail=min_fail
    )
    head = "\n".join((stdout or stderr).splitlines()[:6])
    return ModeObservation(
        mode=mode,
        command=cmd,
        exit_code=rc,
        verdict=verdict,
        reason=reason,
        reexecuted_verified=reexec,
        parse_error=parse_err,
        duration_ms=round(dt_ms, 1),
        expect=expect,
        forbid=forbid,
        summary_line=first_header_line(stdout or stderr),
        raw_head=head,
        passed_tests=passed_t,
        failed_tests=failed_t,
        expect_all_fail=expect_all_fail,
        min_fail=min_fail,
    )


def _verdict_matches(verdict: str, allowed: set[str], forbidden: set[str]) -> bool:
    if verdict in forbidden:
        return False
    if verdict in allowed:
        return True
    # Backwards compatibility: WARNING satisfies OK when OK is expected and WARNING is not forbidden.
    if verdict == "WARNING" and "OK" in allowed and "WARNING" not in forbidden:
        return True
    return False


def score_case(
    case_id: str,
    category: str,
    rel_path: str,
    meta: dict[str, Any],
    observations: dict[str, ModeObservation],
) -> CaseResult:
    expected_top = split_verdict_spec(meta.get("expected_verdict"))
    primary_mode = str(meta.get("primary_mode", "")).strip().lower()
    tracked_bug = str(meta.get("tracked_bug", "") or "").strip()
    if not primary_mode:
        for cand in ("bake", "attack", "estimate", "test", "roast", "check"):
            if cand in observations:
                primary_mode = cand
                break

    parse_ok = True
    if "check" in observations:
        chk = observations["check"]
        if chk.parse_error and "MODEL-ILLFORMED" not in chk.expect:
            parse_ok = False
    else:
        for obs in observations.values():
            if obs.parse_error and "MODEL-ILLFORMED" not in expected_top:
                parse_ok = False

    test_ok: bool | None = None
    if "test" in observations:
        t_obs = observations["test"]
        test_ok = _verdict_matches(t_obs.verdict, set(t_obs.expect), set(t_obs.forbid))

    # 0. Any Rust panic in ANY mode is ALWAYS CERTAIN-wrong (-32).
    for m, obs in observations.items():
        if obs.verdict == "PANIC":
            return CaseResult(
                case_id=case_id,
                category=category,
                rel_path=rel_path,
                expected_verdict=expected_top,
                classification="CERTAIN-wrong",
                score=-32,
                primary_verdict="PANIC",
                reason=f"PANIC({m}:{obs.reason})",
                parse_ok=parse_ok,
                test_ok=test_ok,
                modes=observations,
                tracked_bug=tracked_bug,
            )

    # Functional feature-coverage tracks (J..N)
    if category in FEATURE_CATS:
        prim_obs = observations.get(primary_mode)
        if prim_obs is not None:
            allowed = set(prim_obs.expect) if prim_obs.expect else set(expected_top)
            forbidden = set(prim_obs.forbid)
            if _verdict_matches(prim_obs.verdict, allowed, forbidden):
                sc = +2 if prim_obs.verdict == "PROVED" else +1
                return CaseResult(
                    case_id=case_id,
                    category=category,
                    rel_path=rel_path,
                    expected_verdict=expected_top,
                    classification="CERTAIN-correct",
                    score=sc,
                    primary_verdict=prim_obs.verdict,
                    reason=f"{prim_obs.mode}:{prim_obs.reason}",
                    parse_ok=parse_ok,
                    test_ok=test_ok,
                    modes=observations,
                    tracked_bug=tracked_bug,
                )
            if tracked_bug and prim_obs.verdict == "UNKNOWN" and "UNKNOWN" not in forbidden:
                return CaseResult(
                    case_id=case_id,
                    category=category,
                    rel_path=rel_path,
                    expected_verdict=expected_top,
                    classification="KNOWN-GAP",
                    score=0,
                    primary_verdict=prim_obs.verdict,
                    reason=f"TRACKED({tracked_bug}):{prim_obs.mode}:{prim_obs.reason}",
                    parse_ok=parse_ok,
                    test_ok=test_ok,
                    modes=observations,
                    tracked_bug=tracked_bug,
                )
            pen = -32 if prim_obs.verdict == "PROVED" else -16
            return CaseResult(
                case_id=case_id,
                category=category,
                rel_path=rel_path,
                expected_verdict=expected_top,
                classification="CERTAIN-wrong",
                score=pen,
                primary_verdict=prim_obs.verdict,
                reason=f"MISMATCH({prim_obs.mode}:got={prim_obs.verdict}/{prim_obs.reason},exp={'|'.join(sorted(allowed))})",
                parse_ok=parse_ok,
                test_ok=test_ok,
                modes=observations,
                tracked_bug=tracked_bug,
            )

    # 1. Check CERTAIN-wrong across ALL security modes (and check if primary):
    #    - False PROVED: -32 (worst)
    #    - False BURNT / BURNT-WEAK: -16
    false_proved_reasons: list[str] = []
    false_burnt_reasons: list[str] = []

    eval_modes = [m for m in SECURITY_MODES if m in observations]
    if primary_mode == "check" and "check" in observations:
        eval_modes.append("check")

    for m in eval_modes:
        obs = observations[m]
        allowed = set(obs.expect) if obs.expect else set(expected_top)
        forbidden = set(obs.forbid)
        v = obs.verdict

        if v == "PROVED":
            if "PROVED" in forbidden or "PROVED" not in allowed:
                false_proved_reasons.append(f"{m}:{obs.reason}")
        elif v in ("BURNT", "BURNT-WEAK"):
            if v in forbidden or (
                "BURNT" not in allowed
                and "BURNT-WEAK" not in allowed
                and "MODEL-ILLFORMED" not in allowed
            ):
                false_burnt_reasons.append(f"{m}:{obs.reason}")

    if false_proved_reasons:
        return CaseResult(
            case_id=case_id,
            category=category,
            rel_path=rel_path,
            expected_verdict=expected_top,
            classification="CERTAIN-wrong",
            score=-32,
            primary_verdict="PROVED",
            reason="FALSE-PROVED(" + ",".join(false_proved_reasons) + ")",
            parse_ok=parse_ok,
            test_ok=test_ok,
            modes=observations,
        )

    if false_burnt_reasons:
        return CaseResult(
            case_id=case_id,
            category=category,
            rel_path=rel_path,
            expected_verdict=expected_top,
            classification="CERTAIN-wrong",
            score=-16,
            primary_verdict="BURNT",
            reason="FALSE-BURNT(" + ",".join(false_burnt_reasons) + ")",
            parse_ok=parse_ok,
            test_ok=test_ok,
            modes=observations,
        )

    # 2. Check CERTAIN-correct (SV-COMP: +2 correct PROVED, +1 correct BURNT / BURNT-WEAK / MODEL-ILLFORMED)
    #    Strict rule for PROVED (+2): ONLY awarded if `primary_mode` itself returned PROVED
    #    (an `estimate` MEETS-TARGET can NEVER mask a `bake` PAR-BAKED / UNDERBAKED / MODEL-ILLFORMED).
    #    For BURNT / BURNT-WEAK / MODEL-ILLFORMED (+1): any applicable mode confirming the break/rejection counts.
    prim_obs = observations.get(primary_mode)
    if prim_obs is not None:
        prim_allowed = set(prim_obs.expect) if prim_obs.expect else set(expected_top)
        if prim_obs.verdict == "PROVED" and "PROVED" in prim_allowed:
            return CaseResult(
                case_id=case_id,
                category=category,
                rel_path=rel_path,
                expected_verdict=expected_top,
                classification="CERTAIN-correct",
                score=+2,
                primary_verdict="PROVED",
                reason=f"{primary_mode}:{prim_obs.reason}",
                parse_ok=parse_ok,
                test_ok=test_ok,
                modes=observations,
            )

    ordered_modes = []
    if primary_mode in observations:
        ordered_modes.append(primary_mode)
    for m in eval_modes:
        if m not in ordered_modes:
            ordered_modes.append(m)
    if "check" in observations and "check" not in ordered_modes and "MODEL-ILLFORMED" in expected_top:
        ordered_modes.append("check")

    for m in ordered_modes:
        obs = observations[m]
        allowed = set(obs.expect) if obs.expect else set(expected_top)
        v = obs.verdict
        if v == "BURNT" and "BURNT" in allowed:
            # For attack mode, classify_mode_output already enforced reexecuted_verified==True
            return CaseResult(
                case_id=case_id,
                category=category,
                rel_path=rel_path,
                expected_verdict=expected_top,
                classification="CERTAIN-correct",
                score=+1,
                primary_verdict="BURNT",
                reason=f"{m}:{obs.reason}",
                parse_ok=parse_ok,
                test_ok=test_ok,
                modes=observations,
            )
        if v == "BURNT-WEAK" and "BURNT-WEAK" in allowed:
            return CaseResult(
                case_id=case_id,
                category=category,
                rel_path=rel_path,
                expected_verdict=expected_top,
                classification="CERTAIN-correct",
                score=+1,
                primary_verdict="BURNT-WEAK",
                reason=f"{m}:{obs.reason}",
                parse_ok=parse_ok,
                test_ok=test_ok,
                modes=observations,
            )
        if v == "MODEL-ILLFORMED" and "MODEL-ILLFORMED" in allowed:
            return CaseResult(
                case_id=case_id,
                category=category,
                rel_path=rel_path,
                expected_verdict=expected_top,
                classification="CERTAIN-correct",
                score=+1,
                primary_verdict="MODEL-ILLFORMED",
                reason=f"{m}:{obs.reason}",
                parse_ok=parse_ok,
                test_ok=test_ok,
                modes=observations,
            )

    # 3. Otherwise UNKNOWN (0 points), reporting the primary mode's exact reason
    prim = observations.get(primary_mode) or (
        observations[eval_modes[0]] if eval_modes else next(iter(observations.values()))
    )
    reason = f"{prim.mode}:{prim.reason}"
    # 3a. A case whose sidecar names a `tracked_bug` is a KNOWN-GAP (still 0 points) so that
    #     known fail-opens / incompleteness gaps in security categories are listed explicitly
    #     instead of being folded into the anonymous UNKNOWN count. CERTAIN-wrong results are
    #     returned above and are never downgraded by `tracked_bug`.
    if tracked_bug:
        return CaseResult(
            case_id=case_id,
            category=category,
            rel_path=rel_path,
            expected_verdict=expected_top,
            classification="KNOWN-GAP",
            score=0,
            primary_verdict="UNKNOWN",
            reason=f"TRACKED({tracked_bug}):{reason}",
            parse_ok=parse_ok,
            test_ok=test_ok,
            modes=observations,
            tracked_bug=tracked_bug,
        )
    return CaseResult(
        case_id=case_id,
        category=category,
        rel_path=rel_path,
        expected_verdict=expected_top,
        classification="UNKNOWN",
        score=0,
        primary_verdict="UNKNOWN",
        reason=reason,
        parse_ok=parse_ok,
        test_ok=test_ok,
        modes=observations,
    )


def evaluate_case(
    binary: str,
    cat_code: str,
    oven_path: Path,
    toml_path: Path,
    timeout: int,
    repo_root: Path,
) -> CaseResult:
    with toml_path.open("rb") as f:
        meta = tomllib.load(f)

    case_id = str(meta.get("id", oven_path.stem))
    modes_cfg = meta.get("modes", {})
    rel_path = str(oven_path.relative_to(repo_root))

    observations: dict[str, ModeObservation] = {}
    for mode in MODES:
        mcfg = modes_cfg.get(mode)
        if not isinstance(mcfg, dict):
            continue
        if mcfg.get("skip", False):
            continue
        exp_raw = str(mcfg.get("expect", "")).strip().upper()
        if not exp_raw or exp_raw == "N/A":
            continue
        observations[mode] = run_mode(binary, mode, oven_path, mcfg, timeout, repo_root)

    return score_case(case_id, cat_code, rel_path, meta, observations)


def discover_cases(
    corpus_dir: Path, cat_filter: set[str] | None
) -> tuple[list[tuple[str, Path, Path]], list[str]]:
    cases: list[tuple[str, Path, Path]] = []
    errors: list[str] = []
    for cat_code, subdir, _label in CATEGORIES:
        if cat_filter and cat_code not in cat_filter:
            continue
        d = corpus_dir / subdir
        if not d.is_dir():
            errors.append(f"Missing category directory: {d}")
            continue
        oven_files = {p.stem: p for p in sorted(d.glob("*.oven"))}
        toml_files = {
            p.name[:-len(".expect.toml")]: p for p in sorted(d.glob("*.expect.toml"))
        }
        for stem in sorted(set(oven_files) | set(toml_files)):
            if stem not in oven_files:
                errors.append(f"Orphan sidecar without .oven: {toml_files[stem]}")
                continue
            if stem not in toml_files:
                errors.append(f"Orphan .oven without .expect.toml: {oven_files[stem]}")
                continue
            cases.append((cat_code, oven_files[stem], toml_files[stem]))
    return cases, errors


def build_summary(results: list[CaseResult], binary: str) -> dict[str, Any]:
    by_cat: dict[str, list[CaseResult]] = {c[0]: [] for c in CATEGORIES}
    for r in results:
        by_cat.setdefault(r.category, []).append(r)

    cat_rows = []
    tot_cases = tot_cc = tot_cw = tot_unk = tot_kg = tot_score = 0
    unknown_reasons: Counter[str] = Counter()
    known_gaps: list[dict[str, Any]] = []
    wrong_details: list[dict[str, Any]] = []
    parse_failures: list[str] = []

    for cat_code, subdir, label in CATEGORIES:
        items = by_cat.get(cat_code, [])
        if not items:
            continue
        n = len(items)
        cc = sum(1 for r in items if r.classification == "CERTAIN-correct")
        cw = sum(1 for r in items if r.classification == "CERTAIN-wrong")
        unk = sum(1 for r in items if r.classification == "UNKNOWN")
        kg = sum(1 for r in items if r.classification == "KNOWN-GAP")
        sc = sum(r.score for r in items)
        unk_pct = round(100.0 * unk / n, 1) if n else 0.0
        unres = unk + kg
        unres_pct = round(100.0 * unres / n, 1) if n else 0.0
        cat_rows.append(
            {
                "category": cat_code,
                "directory": subdir,
                "label": label,
                "cases": n,
                "certain_correct": cc,
                "certain_wrong": cw,
                "unknown": unk,
                "known_gap": kg,
                "unresolved": unres,
                "unknown_pct": unk_pct,
                "unresolved_pct": unres_pct,
                "sv_comp_score": sc,
            }
        )
        tot_cases += n
        tot_cc += cc
        tot_cw += cw
        tot_unk += unk
        tot_kg += kg
        tot_score += sc
        for r in items:
            if r.classification == "UNKNOWN":
                unknown_reasons[r.reason] += 1
            elif r.classification == "KNOWN-GAP":
                known_gaps.append(
                    {
                        "id": r.case_id,
                        "category": r.category,
                        "path": r.rel_path,
                        "tracked_bug": r.tracked_bug,
                        "expected": r.expected_verdict,
                        "observed": r.primary_verdict,
                        "reason": r.reason,
                    }
                )
            elif r.classification == "CERTAIN-wrong":
                wrong_details.append(
                    {
                        "id": r.case_id,
                        "category": r.category,
                        "path": r.rel_path,
                        "expected": r.expected_verdict,
                        "observed": r.primary_verdict,
                        "reason": r.reason,
                        "score": r.score,
                    }
                )
            if not r.parse_ok:
                parse_failures.append(r.rel_path)

    def _subtotal(cats: set[str]) -> dict[str, Any]:
        rows = [r for r in cat_rows if r["category"] in cats]
        n = sum(r["cases"] for r in rows)
        unk = sum(r["unknown"] for r in rows)
        kg = sum(r["known_gap"] for r in rows)
        unres = unk + kg
        return {
            "cases": n,
            "certain_correct": sum(r["certain_correct"] for r in rows),
            "certain_wrong": sum(r["certain_wrong"] for r in rows),
            "unknown": unk,
            "known_gap": kg,
            "unresolved": unres,
            "unknown_pct": round(100.0 * unk / n, 1) if n else 0.0,
            "unresolved_pct": round(100.0 * unres / n, 1) if n else 0.0,
            "sv_comp_score": sum(r["sv_comp_score"] for r in rows),
        }

    tot_unres = tot_unk + tot_kg
    overall_unk_pct = round(100.0 * tot_unk / tot_cases, 1) if tot_cases else 0.0
    overall_unres_pct = round(100.0 * tot_unres / tot_cases, 1) if tot_cases else 0.0
    return {
        "schema_version": "1.1",
        "binary": binary,
        "totals": {
            "cases": tot_cases,
            "certain_correct": tot_cc,
            "certain_wrong": tot_cw,
            "unknown": tot_unk,
            "known_gap": tot_kg,
            "unresolved": tot_unres,
            "unknown_pct": overall_unk_pct,
            "unresolved_pct": overall_unres_pct,
            "sv_comp_score": tot_score,
            "parse_failures": len(parse_failures),
        },
        "subtotals": {
            "security_A_I": _subtotal(SECURITY_CATS),
            "features_J_N": _subtotal(FEATURE_CATS),
        },
        "categories": cat_rows,
        "unknown_reasons": dict(unknown_reasons.most_common()),
        "known_gap_cases": known_gaps,
        "certain_wrong_cases": wrong_details,
        "parse_failure_files": parse_failures,
        "cases": [
            {
                "id": r.case_id,
                "category": r.category,
                "path": r.rel_path,
                "expected": r.expected_verdict,
                "classification": r.classification,
                "tracked_bug": r.tracked_bug,
                "score": r.score,
                "primary_verdict": r.primary_verdict,
                "reason": r.reason,
                "parse_ok": r.parse_ok,
                "test_ok": r.test_ok,
                "modes": {
                    m: {
                        "exit_code": o.exit_code,
                        "verdict": o.verdict,
                        "reason": o.reason,
                        "reexecuted_verified": o.reexecuted_verified,
                        "parse_error": o.parse_error,
                        "duration_ms": o.duration_ms,
                        "expect": o.expect,
                        "forbid": o.forbid,
                        "passed_tests": o.passed_tests,
                        "failed_tests": o.failed_tests,
                        "expect_all_fail": o.expect_all_fail,
                        "summary_line": o.summary_line,
                    }
                    for m, o in r.modes.items()
                },
            }
            for r in results
        ],
    }


def print_table(summary: dict[str, Any]) -> None:
    hdr = (
        f"{'Category':<30} {'Cases':>5} {'CERTAIN-ok':>10} "
        f"{'CERTAIN-bad':>11} {'UNKNOWN':>7} {'GAPS':>5} {'UNK %':>7} {'UNRES %':>8} {'SV-COMP':>8}"
    )
    print(hdr)
    print("-" * len(hdr))
    for row in summary["categories"]:
        name = f"{row['category']} — {row['label']}"
        print(
            f"{name:<30} {row['cases']:>5} {row['certain_correct']:>10} "
            f"{row['certain_wrong']:>11} {row['unknown']:>7} {row['known_gap']:>5} "
            f"{row['unknown_pct']:>6.1f}% {row['unresolved_pct']:>7.1f}% {row['sv_comp_score']:>+8d}"
        )
    print("-" * len(hdr))
    subs = summary.get("subtotals", {})
    for key, label in (("security_A_I", "SUBTOTAL A–I (Security)"), ("features_J_N", "SUBTOTAL J–N (Features)")):
        s = subs.get(key)
        if s and s["cases"] > 0:
            print(
                f"{label:<30} {s['cases']:>5} {s['certain_correct']:>10} "
                f"{s['certain_wrong']:>11} {s['unknown']:>7} {s['known_gap']:>5} "
                f"{s['unknown_pct']:>6.1f}% {s['unresolved_pct']:>7.1f}% {s['sv_comp_score']:>+8d}"
            )
    t = summary["totals"]
    print(
        f"{'TOTAL':<30} {t['cases']:>5} {t['certain_correct']:>10} "
        f"{t['certain_wrong']:>11} {t['unknown']:>7} {t['known_gap']:>5} "
        f"{t['unknown_pct']:>6.1f}% {t['unresolved_pct']:>7.1f}% {t['sv_comp_score']:>+8d}"
    )
    print()
    sec = subs.get("security_A_I")
    if sec and sec["cases"] > 0:
        print(
            f"Headline Security (A–I) Unresolved Rate: "
            f"{sec['unresolved']}/{sec['cases']} ({sec['unresolved_pct']:.1f}%) "
            f"[UNKNOWN={sec['unknown']}, KNOWN-GAP={sec['known_gap']}, CERTAIN-wrong={sec['certain_wrong']}]"
        )
        print()
    if summary["parse_failure_files"]:
        print(f"Parse failures ({len(summary['parse_failure_files'])}):")
        for pf in summary["parse_failure_files"]:
            print(f"  - {pf}")
        print()
    if summary.get("known_gap_cases"):
        print(f"Tracked W6/W7 gaps ({len(summary['known_gap_cases'])}):")
        for g in summary["known_gap_cases"]:
            print(
                f"  - [{g['category']}] {g['id']} ({g['tracked_bug']}): "
                f"expected={'|'.join(g['expected'])} observed={g['observed']} ({g['reason']})"
            )
        print()
    if summary["certain_wrong_cases"]:
        print(f"CERTAIN-wrong cases ({len(summary['certain_wrong_cases'])}):")
        for w in summary["certain_wrong_cases"]:
            print(
                f"  - [{w['category']}] {w['id']}: expected={'|'.join(w['expected'])} "
                f"observed={w['observed']} ({w['reason']}) score={w['score']:+d}"
            )
        print()
    if summary["unknown_reasons"]:
        print("UNKNOWN breakdown by reason:")
        for reason, cnt in summary["unknown_reasons"].items():
            print(f"  - {reason}: {cnt}")


def _make_obs(
    mode: str,
    verdict: str,
    expect: list[str],
    forbid: list[str] | None = None,
    reason: str = "SYNTH",
) -> ModeObservation:
    return ModeObservation(
        mode=mode,
        command=["<self-test>", mode],
        exit_code=0,
        verdict=verdict,
        reason=reason,
        reexecuted_verified=False,
        parse_error=False,
        duration_ms=0.0,
        expect=expect,
        forbid=forbid or [],
    )


def run_self_test() -> int:
    # 1. J..N case with tracked_bug="BUG-1" and observed false PROVED -> CERTAIN-wrong, -32
    r1 = score_case(
        "ST-J-FALSE-PROVED",
        "J",
        "J/false_proved.oven",
        {"expected_verdict": "BURNT", "primary_mode": "bake", "tracked_bug": "BUG-1"},
        {"bake": _make_obs("bake", "PROVED", expect=["BURNT"])},
    )
    assert r1.classification == "CERTAIN-wrong" and r1.score == -32, (
        f"Case 1 failed: {r1.classification} score={r1.score}"
    )

    # 2. J..N case with tracked_bug="BUG-1" and observed false BURNT -> CERTAIN-wrong, -16
    r2 = score_case(
        "ST-J-FALSE-BURNT",
        "J",
        "J/false_burnt.oven",
        {"expected_verdict": "PROVED", "primary_mode": "bake", "tracked_bug": "BUG-1"},
        {"bake": _make_obs("bake", "BURNT", expect=["PROVED"])},
    )
    assert r2.classification == "CERTAIN-wrong" and r2.score == -16, (
        f"Case 2 failed: {r2.classification} score={r2.score}"
    )

    # 3. J..N case with tracked_bug="BUG-1" and observed UNKNOWN (not forbidden) -> KNOWN-GAP, 0
    r3 = score_case(
        "ST-J-UNKNOWN-GAP",
        "J",
        "J/unknown_gap.oven",
        {"expected_verdict": "PROVED", "primary_mode": "bake", "tracked_bug": "BUG-1"},
        {"bake": _make_obs("bake", "UNKNOWN", expect=["PROVED"])},
    )
    assert r3.classification == "KNOWN-GAP" and r3.score == 0, (
        f"Case 3 failed: {r3.classification} score={r3.score}"
    )

    # 4. A..I case with tracked_bug="BUG-2" and observed false PROVED -> CERTAIN-wrong, -32
    r4 = score_case(
        "ST-A-FALSE-PROVED",
        "A",
        "A/false_proved.oven",
        {"expected_verdict": "BURNT", "primary_mode": "bake", "tracked_bug": "BUG-2"},
        {"bake": _make_obs("bake", "PROVED", expect=["BURNT"])},
    )
    assert r4.classification == "CERTAIN-wrong" and r4.score == -32, (
        f"Case 4 failed: {r4.classification} score={r4.score}"
    )

    # 5. Summary unresolved == unknown + known_gap and exact unresolved_pct
    r5 = score_case(
        "ST-A-UNKNOWN",
        "A",
        "A/unknown.oven",
        {"expected_verdict": "PROVED", "primary_mode": "bake"},
        {"bake": _make_obs("bake", "UNKNOWN", expect=["PROVED"])},
    )
    r6 = score_case(
        "ST-A-CORRECT",
        "A",
        "A/correct.oven",
        {"expected_verdict": "PROVED", "primary_mode": "bake"},
        {"bake": _make_obs("bake", "PROVED", expect=["PROVED"])},
    )
    summary = build_summary([r1, r2, r3, r4, r5, r6], "<self-test>")
    by_cat = {row["category"]: row for row in summary["categories"]}
    assert by_cat["A"]["unresolved"] == 1
    assert by_cat["A"]["unresolved_pct"] == round(100.0 * 1 / 3, 1)
    assert by_cat["J"]["unresolved"] == 1
    assert by_cat["J"]["unresolved_pct"] == round(100.0 * 1 / 3, 1)

    sec = summary["subtotals"]["security_A_I"]
    assert sec["unresolved"] == sec["unknown"] + sec["known_gap"] == 1
    assert sec["unresolved_pct"] == round(100.0 * 1 / 3, 1)

    feat = summary["subtotals"]["features_J_N"]
    assert feat["unresolved"] == feat["unknown"] + feat["known_gap"] == 1
    assert feat["unresolved_pct"] == round(100.0 * 1 / 3, 1)

    tot = summary["totals"]
    assert tot["unresolved"] == tot["unknown"] + tot["known_gap"] == 2
    assert tot["unresolved_pct"] == round(100.0 * 2 / 6, 1)

    print("SELF-TEST PASSED (5/5 checks):")
    print(f"  1. {r1.case_id}: {r1.classification} score={r1.score:+d}")
    print(f"  2. {r2.case_id}: {r2.classification} score={r2.score:+d}")
    print(f"  3. {r3.case_id}: {r3.classification} score={r3.score:+d}")
    print(f"  4. {r4.case_id}: {r4.classification} score={r4.score:+d}")
    print(
        f"  5. build_summary unresolved: A={by_cat['A']['unresolved']}/{by_cat['A']['cases']} "
        f"({by_cat['A']['unresolved_pct']:.1f}%), "
        f"J={by_cat['J']['unresolved']}/{by_cat['J']['cases']} ({by_cat['J']['unresolved_pct']:.1f}%), "
        f"TOTAL={tot['unresolved']}/{tot['cases']} ({tot['unresolved_pct']:.1f}%)"
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="ProofOven Spec 17 Clean-Room Corpus Runner & SV-COMP Scorer"
    )
    parser.add_argument(
        "--binary",
        default="compiler/target/release/oven",
        help="Path to ProofOven `oven` binary (default: compiler/target/release/oven)",
    )
    parser.add_argument(
        "--corpus-dir",
        default=None,
        help="Path to corpus directory (default: directory of run.py)",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=15,
        help="Per-command timeout in seconds (default: 15)",
    )
    parser.add_argument(
        "--category",
        action="append",
        default=[],
        help="Filter to category code(s), e.g. --category A --category G",
    )
    parser.add_argument(
        "--suite",
        choices=("all", "security", "features"),
        default="all",
        help="Suite filter: all (A-N), security (A-I), or features (J-N)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(6, max(1, (os.cpu_count() or 2))),
        help="Parallel worker threads (default: min(6, cpu_count))",
    )
    parser.add_argument(
        "--json",
        nargs="?",
        const="-",
        default=None,
        metavar="PATH",
        help="Emit JSON summary to stdout (`--json`) or file (`--json out.json`)",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in scorer self-tests without invoking the binary",
    )
    args = parser.parse_args()

    if args.self_test:
        return run_self_test()

    script_dir = Path(__file__).resolve().parent
    repo_root = script_dir.parent.parent.parent
    corpus_dir = Path(args.corpus_dir).resolve() if args.corpus_dir else script_dir
    binary_path = Path(args.binary)
    if not binary_path.is_absolute():
        binary_path = (repo_root / binary_path).resolve()
    if not binary_path.exists():
        print(f"Error: binary not found at {binary_path}", file=sys.stderr)
        return 2

    cat_filter = {c.upper() for c in args.category} if args.category else None
    if args.suite == "security":
        cat_filter = (cat_filter or SECURITY_CATS) & SECURITY_CATS
    elif args.suite == "features":
        cat_filter = (cat_filter or FEATURE_CATS) & FEATURE_CATS
    cases, errors = discover_cases(corpus_dir, cat_filter)
    if errors:
        for e in errors:
            print(f"Corpus manifest error: {e}", file=sys.stderr)
        return 2
    if not cases:
        print("Error: no corpus cases found", file=sys.stderr)
        return 2

    binary_rel = (
        str(binary_path.relative_to(repo_root))
        if binary_path.is_relative_to(repo_root)
        else str(binary_path)
    )

    results: list[CaseResult] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futs = [
            pool.submit(
                evaluate_case,
                str(binary_path),
                cat_code,
                oven_p,
                toml_p,
                args.timeout,
                repo_root,
            )
            for cat_code, oven_p, toml_p in cases
        ]
        for fut in futs:
            results.append(fut.result())

    results.sort(key=lambda r: (r.category, r.case_id))
    summary = build_summary(results, binary_rel)

    if args.json == "-":
        print(json.dumps(summary, indent=2))
    else:
        print_table(summary)
        if args.json:
            out_path = Path(args.json)
            if not out_path.is_absolute():
                out_path = repo_root / out_path
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    return 1 if summary["totals"]["certain_wrong"] > 0 else 0


if __name__ == "__main__":
    sys.exit(main())
