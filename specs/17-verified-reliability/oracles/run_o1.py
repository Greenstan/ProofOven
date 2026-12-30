#!/usr/bin/env python3
"""Spec 17 Oracle O1 — Regression Fixture Harness.

Loads `o1_w1_w4.tsv` and (if present) `o1_w5_w8.tsv` (or explicit `--manifest`
paths), runs each fixture against the ProofOven CLI binary, and evaluates
post-fix expectations.

TSV schema (9 tab-separated columns):
    id  wave  finding_ids  fixture  oven_args  pattern  mode  expect_rc  notes

Semantics:
- `mode`:
    * `present` — `pattern` (Python regex) MUST match combined stdout+stderr AFTER fix.
    * `absent`  — `pattern` MUST NOT match combined stdout+stderr AFTER fix.
- `expect_rc`:
    * `*`       — any non-crash exit code (>= 0 and != 101).
    * `!=0`     — any non-zero, non-crash exit code (rc > 0 and rc != 101).
    * `!=N`     — rc != N (and >= 0).
    * `N` or `N1,N2,...` — rc must equal one of the listed integer exit codes.
- Row status:
    * `OK`  — post-fix expectation is satisfied (both `mode` and `expect_rc`).
    * `BUG` — post-fix expectation is violated (bug currently reproduces).
    * `ERR` — manifest/regex/missing-fixture/timeout/harness error.

Exit code:
- Default mode: exits `0` iff `0` BUGs and `0` ERRs (post-fix CI guard).
- `--expect-baseline-bugs`: exits `0` iff `0` ERRs and 100% of rows reproduce as `BUG`
  (Phase C §7.4 failing-first validation).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time
from typing import List, Optional, Sequence, Tuple


EXPECTED_COLUMNS = 9
HEADER_FIRST_COL = "id"


@dataclass
class ManifestRow:
    row_id: str
    wave: str
    finding_ids: str
    fixture: str
    oven_args: str
    pattern: str
    mode: str
    expect_rc: str
    notes: str
    manifest_rel: str
    line_no: int


@dataclass
class RowResult:
    id: str
    wave: str
    finding_ids: str
    fixture: str
    status: str  # "OK" | "BUG" | "ERR"
    rc: Optional[int]
    expect_rc: str
    mode: str
    pattern_matched: Optional[bool]
    pattern_ok: Optional[bool]
    rc_ok: Optional[bool]
    elapsed_ms: int
    detail: str
    notes: str


def repo_root_from_script() -> Path:
    # specs/17-verified-reliability/oracles/run_o1.py -> repo root is 3 parents up
    return Path(__file__).resolve().parents[3]


def oracles_dir_from_script() -> Path:
    return Path(__file__).resolve().parent


def make_repo_rel(path: Path, repo: Path) -> str:
    try:
        return path.resolve().relative_to(repo.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def validate_expect_rc_spec(spec: str) -> Optional[str]:
    s = spec.strip()
    if not s:
        return "empty expect_rc"
    if s == "*":
        return None
    if s.startswith("!="):
        try:
            int(s[2:].strip())
            return None
        except ValueError:
            return f"invalid expect_rc negation: {spec!r}"
    if s.startswith("!"):
        try:
            int(s[1:].strip())
            return None
        except ValueError:
            return f"invalid expect_rc negation: {spec!r}"
    parts = [p.strip() for p in s.split(",") if p.strip()]
    if not parts:
        return f"empty expect_rc list: {spec!r}"
    for p in parts:
        try:
            int(p)
        except ValueError:
            return f"invalid expect_rc integer {p!r} in {spec!r}"
    return None


def check_expect_rc(rc: int, spec: str) -> bool:
    s = spec.strip()
    if s == "*":
        return rc >= 0 and rc != 101
    if s.startswith("!=") or s.startswith("!"):
        val = int((s[2:] if s.startswith("!=") else s[1:]).strip())
        if val == 0:
            return rc > 0 and rc != 101
        return rc >= 0 and rc != val
    allowed = {int(p.strip()) for p in s.split(",") if p.strip()}
    return rc in allowed


def resolve_fixture_path(fixture_field: str, oracles_dir: Path, repo: Path) -> Optional[Path]:
    raw = fixture_field.strip()
    if not raw or raw == "-":
        return None
    candidates = [
        oracles_dir / raw,
        oracles_dir / "fixtures" / raw,
        repo / raw,
    ]
    for cand in candidates:
        if cand.exists():
            return cand
    return None


def parse_manifest(path: Path, repo: Path) -> Tuple[List[ManifestRow], List[str]]:
    rows: List[ManifestRow] = []
    errors: List[str] = []
    rel = make_repo_rel(path, repo)
    if not path.is_file():
        return rows, [f"manifest not found: {rel}"]

    for idx, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            continue
        parts = raw.split("\t")
        if len(parts) != EXPECTED_COLUMNS:
            errors.append(
                f"{rel}:{idx}: expected {EXPECTED_COLUMNS} tab-separated columns, got {len(parts)}"
            )
            continue
        row_id, wave, finding_ids, fixture, oven_args, pattern, mode, expect_rc, notes = [
            p.strip() for p in parts
        ]
        if row_id == HEADER_FIRST_COL and wave == "wave":
            continue
        if not row_id:
            errors.append(f"{rel}:{idx}: empty id")
            continue
        if mode not in ("present", "absent"):
            errors.append(f"{rel}:{idx} ({row_id}): invalid mode {mode!r} (expected 'present' or 'absent')")
            continue
        rc_err = validate_expect_rc_spec(expect_rc)
        if rc_err is not None:
            errors.append(f"{rel}:{idx} ({row_id}): {rc_err}")
            continue
        try:
            re.compile(pattern)
        except re.error as exc:
            errors.append(f"{rel}:{idx} ({row_id}): invalid regex {pattern!r}: {exc}")
            continue
        rows.append(
            ManifestRow(
                row_id=row_id,
                wave=wave.upper(),
                finding_ids=finding_ids,
                fixture=fixture,
                oven_args=oven_args,
                pattern=pattern,
                mode=mode,
                expect_rc=expect_rc,
                notes=notes,
                manifest_rel=rel,
                line_no=idx,
            )
        )
    return rows, errors


def build_subprocess_env() -> dict[str, str]:
    env = os.environ.copy()
    home = env.get("HOME", "")
    extra_bins = []
    if home:
        extra_bins.extend([os.path.join(home, ".cargo", "bin"), os.path.join(home, ".elan", "bin")])
    cur_path = env.get("PATH", "")
    prefix = ":".join(p for p in extra_bins if p and p not in cur_path.split(":"))
    if prefix:
        env["PATH"] = f"{prefix}:{cur_path}" if cur_path else prefix
    return env


def run_single_row(
    row: ManifestRow,
    binary: Path,
    oracles_dir: Path,
    repo: Path,
    timeout_secs: float,
    env: dict[str, str],
) -> RowResult:
    t0 = time.monotonic()

    fixture_rel = row.fixture
    if row.fixture != "-":
        resolved = resolve_fixture_path(row.fixture, oracles_dir, repo)
        if resolved is None:
            return RowResult(
                id=row.row_id,
                wave=row.wave,
                finding_ids=row.finding_ids,
                fixture=row.fixture,
                status="ERR",
                rc=None,
                expect_rc=row.expect_rc,
                mode=row.mode,
                pattern_matched=None,
                pattern_ok=None,
                rc_ok=None,
                elapsed_ms=0,
                detail=f"missing fixture file: {row.fixture}",
                notes=row.notes,
            )
        fixture_rel = make_repo_rel(resolved, repo)

    fixtures_dir_rel = make_repo_rel(oracles_dir / "fixtures", repo)
    try:
        raw_tokens = shlex.split(row.oven_args)
    except ValueError as exc:
        return RowResult(
            id=row.row_id,
            wave=row.wave,
            finding_ids=row.finding_ids,
            fixture=fixture_rel,
            status="ERR",
            rc=None,
            expect_rc=row.expect_rc,
            mode=row.mode,
            pattern_matched=None,
            pattern_ok=None,
            rc_ok=None,
            elapsed_ms=0,
            detail=f"bad oven_args quoting: {exc}",
            notes=row.notes,
        )

    args = [
        tok.replace("{fixture}", fixture_rel).replace("{fixtures_dir}", fixtures_dir_rel)
        for tok in raw_tokens
    ]
    stdin_bytes: Optional[bytes] = None
    if "<" in args:
        redir_idx = args.index("<")
        if redir_idx + 1 < len(args):
            stdin_path = repo / args[redir_idx + 1]
            if not stdin_path.is_file():
                stdin_path = Path(args[redir_idx + 1])
            stdin_bytes = stdin_path.read_bytes()
            args = args[:redir_idx] + args[redir_idx + 2 :]

    has_format = any(tok == "--format" or tok.startswith("--format=") for tok in args)
    argv = [str(binary)]
    if not has_format:
        argv.extend(["--format", "plain"])
    argv.extend(args)

    try:
        proc = subprocess.run(
            argv,
            cwd=str(repo),
            env=env,
            input=stdin_bytes,
            capture_output=True,
            timeout=timeout_secs,
        )
        stdout_txt = (proc.stdout or b"").decode("utf-8", errors="replace")
        stderr_txt = (proc.stderr or b"").decode("utf-8", errors="replace")
    except subprocess.TimeoutExpired:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        return RowResult(
            id=row.row_id,
            wave=row.wave,
            finding_ids=row.finding_ids,
            fixture=fixture_rel,
            status="ERR",
            rc=None,
            expect_rc=row.expect_rc,
            mode=row.mode,
            pattern_matched=None,
            pattern_ok=None,
            rc_ok=None,
            elapsed_ms=elapsed_ms,
            detail=f"timeout after {timeout_secs}s",
            notes=row.notes,
        )
    except OSError as exc:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        return RowResult(
            id=row.row_id,
            wave=row.wave,
            finding_ids=row.finding_ids,
            fixture=fixture_rel,
            status="ERR",
            rc=None,
            expect_rc=row.expect_rc,
            mode=row.mode,
            pattern_matched=None,
            pattern_ok=None,
            rc_ok=None,
            elapsed_ms=elapsed_ms,
            detail=f"exec error: {exc}",
            notes=row.notes,
        )

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    combined = stdout_txt + stderr_txt
    matched = re.search(row.pattern, combined, re.MULTILINE) is not None
    pattern_ok = matched if row.mode == "present" else (not matched)
    rc_ok = check_expect_rc(proc.returncode, row.expect_rc)

    if pattern_ok and rc_ok:
        status = "OK"
        detail = f"rc={proc.returncode} (expect {row.expect_rc}), pattern({row.mode}) satisfied"
    else:
        status = "BUG"
        reasons = []
        if not pattern_ok:
            expect_desc = "expected match" if row.mode == "present" else "expected absent"
            reasons.append(f"pattern {expect_desc} (matched={matched})")
        if not rc_ok:
            reasons.append(f"rc={proc.returncode} violates expect_rc={row.expect_rc}")
        detail = "; ".join(reasons)

    return RowResult(
        id=row.row_id,
        wave=row.wave,
        finding_ids=row.finding_ids,
        fixture=fixture_rel,
        status=status,
        rc=proc.returncode,
        expect_rc=row.expect_rc,
        mode=row.mode,
        pattern_matched=matched,
        pattern_ok=pattern_ok,
        rc_ok=rc_ok,
        elapsed_ms=elapsed_ms,
        detail=detail,
        notes=row.notes,
    )


def get_oven_version(binary: Path, repo: Path, env: dict[str, str]) -> str:
    try:
        proc = subprocess.run(
            [str(binary), "--version"],
            cwd=str(repo),
            env=env,
            capture_output=True,
            text=True,
            timeout=10,
        )
        out = (proc.stdout or proc.stderr or "").strip()
        return out.splitlines()[0] if out else "unknown"
    except Exception:
        return "unknown"


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Spec 17 Oracle O1 Regression Fixture Harness"
    )
    parser.add_argument(
        "--binary",
        default="compiler/target/release/oven",
        help="Path to oven binary (default: compiler/target/release/oven)",
    )
    parser.add_argument(
        "--manifest",
        action="append",
        default=None,
        help="Manifest TSV path (repeatable). Defaults to o1_w1_w4.tsv (+ o1_w5_w8.tsv if present).",
    )
    parser.add_argument(
        "--wave",
        default=None,
        help="Filter to wave(s), e.g. W1 or W1,W2",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=30.0,
        help="Per-fixture timeout in seconds (default: 30)",
    )
    parser.add_argument(
        "--jobs",
        "-j",
        type=int,
        default=1,
        help="Parallel worker threads (default: 1)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output",
    )
    parser.add_argument(
        "--expect-baseline-bugs",
        action="store_true",
        help="Baseline failing-first mode: report bug reproduction count and exit 0 iff 100%% of rows are BUG with 0 ERR.",
    )
    args = parser.parse_args(argv)

    repo = repo_root_from_script()
    oracles_dir = oracles_dir_from_script()

    binary_path = Path(args.binary)
    if not binary_path.is_absolute():
        binary_path = repo / binary_path
    if not binary_path.is_file():
        msg = f"oven binary not found: {make_repo_rel(binary_path, repo)}"
        if args.json:
            print(json.dumps({"ok": False, "error": msg}, indent=2))
        else:
            print(f"ERROR: {msg}", file=sys.stderr)
        return 2

    manifest_paths: List[Path] = []
    if args.manifest:
        for m in args.manifest:
            mp = Path(m)
            if not mp.is_absolute():
                mp = repo / mp
            manifest_paths.append(mp)
    else:
        default_w1_w4 = oracles_dir / "o1_w1_w4.tsv"
        default_w5_w8 = oracles_dir / "o1_w5_w8.tsv"
        manifest_paths.append(default_w1_w4)
        if default_w5_w8.is_file():
            manifest_paths.append(default_w5_w8)

    all_rows: List[ManifestRow] = []
    parse_errors: List[str] = []
    seen_ids: set[str] = set()
    for mp in manifest_paths:
        rows, errs = parse_manifest(mp, repo)
        parse_errors.extend(errs)
        for r in rows:
            if r.row_id in seen_ids:
                parse_errors.append(
                    f"{r.manifest_rel}:{r.line_no}: duplicate row id {r.row_id!r}"
                )
            seen_ids.add(r.row_id)
            all_rows.append(r)

    if args.wave:
        wanted_waves = {w.strip().upper() for w in args.wave.split(",") if w.strip()}
        all_rows = [r for r in all_rows if r.wave in wanted_waves]

    env = build_subprocess_env()
    oven_version = get_oven_version(binary_path, repo, env)

    if args.jobs > 1 and len(all_rows) > 1:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(
                pool.map(
                    lambda r: run_single_row(
                        r, binary_path, oracles_dir, repo, args.timeout, env
                    ),
                    all_rows,
                )
            )
    else:
        results = [
            run_single_row(r, binary_path, oracles_dir, repo, args.timeout, env)
            for r in all_rows
        ]

    ok_count = sum(1 for r in results if r.status == "OK")
    bug_count = sum(1 for r in results if r.status == "BUG")
    err_count = sum(1 for r in results if r.status == "ERR") + len(parse_errors)
    total = len(results)

    by_wave: dict[str, dict[str, int]] = {}
    for r in results:
        slot = by_wave.setdefault(r.wave, {"total": 0, "ok": 0, "bug": 0, "err": 0})
        slot["total"] += 1
        slot[r.status.lower()] += 1

    if args.expect_baseline_bugs:
        passed = err_count == 0 and total > 0 and bug_count == total
    else:
        passed = err_count == 0 and bug_count == 0

    if args.json:
        payload = {
            "binary": make_repo_rel(binary_path, repo),
            "oven_version": oven_version,
            "manifests": [make_repo_rel(mp, repo) for mp in manifest_paths],
            "mode": "expect_baseline_bugs" if args.expect_baseline_bugs else "post_fix_guard",
            "ok": passed,
            "summary": {
                "total": total,
                "ok": ok_count,
                "bug": bug_count,
                "err": err_count,
                "by_wave": by_wave,
            },
            "parse_errors": parse_errors,
            "results": [asdict(r) for r in results],
        }
        print(json.dumps(payload, indent=2))
    else:
        print(
            f"O1 Regression Harness | binary={make_repo_rel(binary_path, repo)} ({oven_version}) "
            f"| manifests={', '.join(make_repo_rel(mp, repo) for mp in manifest_paths)}"
        )
        for pe in parse_errors:
            print(f"ERR   [manifest] {pe}")
        for r in results:
            print(
                f"{r.status:<4} {r.wave:<3} {r.id:<34} [{r.finding_ids:<22}] "
                f"rc={str(r.rc) if r.rc is not None else '-':<4} ({r.elapsed_ms:>5}ms)  {r.detail}"
            )
        print("")
        wave_summary = "  ".join(
            f"{w}: {d['bug']}/{d['total']} BUG ({d['ok']} OK, {d['err']} ERR)"
            for w, d in sorted(by_wave.items())
        )
        print(f"Per-wave: {wave_summary}")
        if args.expect_baseline_bugs:
            print(
                f"Baseline §7.4 check: {bug_count}/{total} rows reproduce BUG, "
                f"{ok_count} OK, {err_count} ERR -> {'PASS (100% failing-first)' if passed else 'FAIL'}"
            )
        else:
            print(
                f"Total: {ok_count}/{total} OK, {bug_count} BUG, {err_count} ERR -> "
                f"{'PASS' if passed else 'FAIL'}"
            )

    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
