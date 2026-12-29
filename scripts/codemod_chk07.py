#!/usr/bin/env python3
"""Spec 14 CHK-07 codemod: Bits(n) vs Int migration.

Rules:
  bits-literal-assign  Rewrite `name: Bits(<width>) = <integer literal>` into
                       `name: Bits(<width>) = bits(<literal>, <width>)` when the literal
                       is intended as a bitvector value. Literals that overflow a statically
                       known width are left untouched (they remain compile-time errors).

The script scans `.oven`, `.oven.md`, Markdown, website TS/TSX snippets, examples/ and Rust
files, skips protected Spec 16 / Spec 18 fixture trees, is idempotent, and supports `--check`.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys


BITS_ASSIGN_RE = re.compile(
    r"(?P<prefix>(?<![A-Za-z0-9_])(?:const\s+)?[A-Za-z_][A-Za-z0-9_]*\s*:\s*Bits\((?P<width>[^)\n]*)\)\s*=\s*)"
    r"(?P<lit>-?(?:0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|\d[\d_]*))"
    r"(?![:\w])"
)
IGNORE_MARKER = "@allow-chk07"
SKIP_PARTS = {".git", "target", "node_modules", "lean", ".lake", "dist", "build"}
SKIP_PREFIXES = (
    "specs/16-soundness-remediation/",
    "specs/18-key-freshness/",
)


def parse_int_literal(raw: str) -> int | None:
    s = raw.replace("_", "")
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    try:
        if s.lower().startswith("0x"):
            v = int(s, 16)
        elif s.lower().startswith("0b"):
            v = int(s, 2)
        elif s.lower().startswith("0o"):
            v = int(s, 8)
        else:
            v = int(s, 10)
    except ValueError:
        return None
    return -v if neg else v


def rewrite_text(text: str) -> tuple[str, int]:
    count = 0

    def repl(match: re.Match[str]) -> str:
        nonlocal count
        width_raw = match.group("width").strip()
        lit_raw = match.group("lit")
        value = parse_int_literal(lit_raw)
        if width_raw.isdigit() and value is not None:
            width = int(width_raw)
            if value < 0 or value >= (1 << width):
                # Deliberately invalid literal: keep it so the compiler still reports overflow.
                return match.group(0)
        count += 1
        return f"{match.group('prefix')}bits({lit_raw}, {width_raw})"

    new_text = BITS_ASSIGN_RE.sub(repl, text)
    return new_text, count


def discover_files(root: Path) -> list[Path]:
    files: set[Path] = set()
    for base in [
        root / "tests",
        root / "benchmarks",
        root / "examples",
        root / "compiler" / "crates",
        root / "docs",
        root / "specs",
        root / "website" / "src",
        root / "editors",
    ]:
        if not base.exists():
            continue
        for p in sorted(base.rglob("*")):
            if not p.is_file():
                continue
            if any(part in SKIP_PARTS for part in p.parts):
                continue
            rel = p.relative_to(root).as_posix()
            if any(rel.startswith(pref) for pref in SKIP_PREFIXES):
                continue
            if p.suffix in {".oven", ".rs", ".md", ".ts", ".tsx"} or p.name.endswith(".oven.md"):
                files.add(p)
    readme = root / "README.md"
    if readme.is_file():
        files.add(readme)
    return sorted(files)


def corpus_for(path: Path, root: Path) -> str:
    rel = path.relative_to(root).as_posix()
    if rel.startswith("examples/"):
        return "examples"
    if rel.startswith("tests/"):
        return "tests"
    if rel.startswith("benchmarks/"):
        return "benchmarks"
    if rel.startswith("docs/"):
        return "docs"
    if rel.startswith("website/src/"):
        return "website"
    if rel.startswith("compiler/"):
        return "compiler"
    if rel.startswith("specs/"):
        return "specs"
    return "other"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="report remaining sites without writing")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument(
        "--rule",
        choices=["all", "bits-literal-assign"],
        default="all",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()
    files = discover_files(root)
    changed_files: list[str] = []
    totals: dict[str, int] = {}
    for path in files:
        try:
            text = path.read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        if IGNORE_MARKER in text:
            continue
        new_text, count = rewrite_text(text)
        if count == 0:
            continue
        rel = path.relative_to(root).as_posix()
        changed_files.append(rel)
        totals[corpus_for(path, root)] = totals.get(corpus_for(path, root), 0) + count
        if not args.check:
            path.write_text(new_text, encoding="utf-8")
    if args.check:
        if changed_files:
            print(f"codemod_chk07 --check: {len(changed_files)} file(s) need migration")
            for rel in changed_files:
                print(f"  {rel}: contains Int literal assigned to Bits(n)")
            return 1
        print("codemod_chk07 --check: OK (no implicit Int->Bits assignment literals remain)")
        return 0
    print("codemod_chk07 summary:")
    for corpus in sorted(totals):
        print(f"  {corpus:<12} sites={totals[corpus]}")
    print(f"  TOTAL        files={len(changed_files)} sites={sum(totals.values())}")
    for rel in changed_files:
        print(f"  changed: {rel}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
