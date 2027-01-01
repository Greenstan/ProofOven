#!/usr/bin/env python3
"""Automated LOC ceiling tracker and Wave C4 ratchet (Spec 17 §16).

Scans `compiler/crates/*/src/**/*.rs` (strictly skipping `target/`), grades
every file against the LOC ceiling:
  - Great:        < 500 LOC
  - Acceptable:   500..=1000 LOC
  - Over Ceiling: > 1000 LOC

Categorizes `> 1000` LOC files into Wave C4 decomposition tiers:
  - Tier 1 (Trust Base & Cert/Lean): proofoven-certcheck, proofoven-lean-bridge, proofoven-rewrite
  - Tier 2 (Core Frontend & Prover): proofoven-syntax, proofoven-ir, proofoven-prover
  - Tier 3 (Cryptanalysis & Eval):   proofoven-cryptanalysis, proofoven-eval
  - Tier 4 (CLI, Engines, Solvers, Lattice, Estimators, Latex, WASM): all other crates
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

CEILING_GREAT = 500
CEILING_MAX = 1000

TIER_NAMES: dict[int, str] = {
    1: "Trust Base & Cert/Lean",
    2: "Core Frontend & Prover",
    3: "Cryptanalysis & Eval",
    4: "CLI, Engines, Solvers, Lattice, Estimators, Latex, WASM",
}

CRATE_TIERS: dict[str, int] = {
    "proofoven-certcheck": 1,
    "proofoven-lean-bridge": 1,
    "proofoven-rewrite": 1,
    "proofoven-syntax": 2,
    "proofoven-ir": 2,
    "proofoven-prover": 2,
    "proofoven-cryptanalysis": 3,
    "proofoven-eval": 3,
}


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def tier_for_crate(crate_name: str) -> int:
    return CRATE_TIERS.get(crate_name, 4)


def grade_for_loc(loc: int) -> str:
    if loc < CEILING_GREAT:
        return "Great"
    if loc <= CEILING_MAX:
        return "Acceptable"
    return "Over Ceiling"


def scan_rust_sources(root: Path) -> list[tuple[str, str, int, int]]:
    """Return sorted list of `(rel_posix_path, crate_name, tier, loc)`."""
    crates_dir = root / "compiler" / "crates"
    if not crates_dir.is_dir():
        raise FileNotFoundError(f"Crates directory not found: {crates_dir}")

    entries: list[tuple[str, str, int, int]] = []
    for path in sorted(crates_dir.glob("*/src/**/*.rs")):
        if not path.is_file():
            continue
        rel = path.relative_to(root)
        if "target" in rel.parts:
            continue
        crate_name = rel.parts[2]
        loc = len(path.read_text(encoding="utf-8", errors="replace").splitlines())
        entries.append((rel.as_posix(), crate_name, tier_for_crate(crate_name), loc))
    return entries


def print_report(entries: list[tuple[str, str, int, int]]) -> None:
    total_files = len(entries)
    total_loc = sum(loc for _, _, _, loc in entries)
    great = sum(1 for _, _, _, loc in entries if loc < CEILING_GREAT)
    acceptable = sum(1 for _, _, _, loc in entries if CEILING_GREAT <= loc <= CEILING_MAX)
    over = [e for e in entries if e[3] > CEILING_MAX]
    great_pct = (100.0 * great / total_files) if total_files else 0.0
    acceptable_pct = (100.0 * acceptable / total_files) if total_files else 0.0
    over_pct = (100.0 * len(over) / total_files) if total_files else 0.0

    print("ProofOven Rust Source LOC Ceiling Report")
    print("=" * 40)
    print(f"Total files:             {total_files}")
    print(f"Total LOC:               {total_loc}")
    print(f"Great (< {CEILING_GREAT} LOC):       {great} ({great_pct:.1f}%)")
    print(f"Acceptable (500..=1000): {acceptable} ({acceptable_pct:.1f}%)")
    print(f"Over Ceiling (> {CEILING_MAX}):   {len(over)} ({over_pct:.1f}%)")
    print()

    tier_counts: Counter[int] = Counter(tier for _, _, tier, _ in over)
    tier_locs: Counter[int] = Counter()
    for _, _, tier, loc in over:
        tier_locs[tier] += loc

    print("Over-Ceiling Files by Wave C4 Tier (> 1000 LOC):")
    for tier in (1, 2, 3, 4):
        print(
            f"  Tier {tier} ({TIER_NAMES[tier]}): "
            f"{tier_counts.get(tier, 0)} files, {tier_locs.get(tier, 0)} LOC"
        )
    print()

    over_sorted = sorted(over, key=lambda item: (-item[3], item[0]))
    print(f"All > {CEILING_MAX} LOC Files ({len(over_sorted)}):")
    for rel_path, _crate, tier, loc in over_sorted:
        print(f"  [Tier {tier}] {loc:6d}  {rel_path}")


def write_baseline(entries: list[tuple[str, str, int, int]], out_path: Path) -> None:
    baseline = {
        rel_path: loc
        for rel_path, _crate, _tier, loc in sorted(entries, key=lambda item: item[0])
        if loc > CEILING_MAX
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(baseline, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote baseline with {len(baseline)} > {CEILING_MAX} LOC files to {out_path}")


def check_baseline(entries: list[tuple[str, str, int, int]], baseline_path: Path) -> int:
    try:
        raw = json.loads(baseline_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"ERROR: failed to read baseline {baseline_path}: {exc}", file=sys.stderr)
        return 1

    if not isinstance(raw, dict) or not all(
        isinstance(k, str) and isinstance(v, int) and not isinstance(v, bool)
        for k, v in raw.items()
    ):
        print(f"ERROR: baseline {baseline_path} must be a JSON object mapping path -> int LOC", file=sys.stderr)
        return 1

    baseline: dict[str, int] = raw
    new_over: list[tuple[str, int]] = []
    grew: list[tuple[str, int, int]] = []
    shrank = 0
    resolved = 0

    seen: set[str] = set()
    for rel_path, _crate, _tier, loc in entries:
        seen.add(rel_path)
        if rel_path in baseline:
            prev = baseline[rel_path]
            if loc > prev:
                grew.append((rel_path, prev, loc))
            elif loc < prev:
                shrank += 1
                if loc <= CEILING_MAX:
                    resolved += 1
        elif loc > CEILING_MAX:
            new_over.append((rel_path, loc))

    removed = sum(1 for k in baseline if k not in seen)
    if new_over or grew:
        print(f"FAIL: LOC ceiling ratchet violated against {baseline_path}", file=sys.stderr)
        for rel_path, loc in sorted(new_over, key=lambda item: (-item[1], item[0])):
            print(f"  NEW > {CEILING_MAX} LOC: {loc:6d}  {rel_path}", file=sys.stderr)
        for rel_path, prev, loc in sorted(grew, key=lambda item: (-(item[2] - item[1]), item[0])):
            print(f"  GREW (+{loc - prev}): {prev:6d} -> {loc:6d}  {rel_path}", file=sys.stderr)
        return 1

    print(
        f"PASS: LOC ceiling ratchet clean against {baseline_path} "
        f"(baselined={len(baseline)}, shrank={shrank}, resolved_under_{CEILING_MAX}={resolved}, removed={removed})"
    )
    return 0


def check_max(entries: list[tuple[str, str, int, int]], max_loc: int) -> int:
    if max_loc < 0:
        print(f"ERROR: --check-max requires a non-negative integer, got {max_loc}", file=sys.stderr)
        return 1
    offenders = sorted(
        [(rel_path, tier, loc) for rel_path, _crate, tier, loc in entries if loc > max_loc],
        key=lambda item: (-item[2], item[0]),
    )
    if offenders:
        print(f"FAIL: {len(offenders)} file(s) exceed --check-max {max_loc}:", file=sys.stderr)
        for rel_path, tier, loc in offenders:
            print(f"  [Tier {tier}] {loc:6d}  {rel_path}", file=sys.stderr)
        return 1
    print(f"PASS: all {len(entries)} files are <= {max_loc} LOC")
    return 0


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Track Rust source LOC ceilings and enforce Spec 17 Wave C4 ratchets."
    )
    parser.add_argument(
        "--report",
        action="store_true",
        help="Print summary counts, Great %, per-tier counts, and sorted >1000 LOC files.",
    )
    parser.add_argument(
        "--write-baseline",
        type=Path,
        metavar="PATH",
        help="Write JSON baseline { rel_path: loc } for all files > 1000 LOC.",
    )
    parser.add_argument(
        "--baseline",
        type=Path,
        metavar="PATH",
        help="Ratchet mode: exit 1 if any new file > 1000 LOC or any baselined file grew.",
    )
    parser.add_argument(
        "--check-max",
        type=int,
        metavar="N",
        help="Exit 1 if any scanned file exceeds N lines.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    entries = scan_rust_sources(repo_root())

    did_action = False
    exit_code = 0

    if args.report:
        print_report(entries)
        did_action = True

    if args.write_baseline is not None:
        write_baseline(entries, args.write_baseline)
        did_action = True

    if args.baseline is not None:
        rc = check_baseline(entries, args.baseline)
        exit_code = max(exit_code, rc)
        did_action = True

    if args.check_max is not None:
        rc = check_max(entries, args.check_max)
        exit_code = max(exit_code, rc)
        did_action = True

    if not did_action:
        print_report(entries)

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
