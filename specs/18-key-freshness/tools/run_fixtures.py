#!/usr/bin/env python3
"""Run the Spec 18 key-freshness regression manifest.

Usage: python3 specs/16-soundness-remediation/tools/run_fixtures.py [path-to-oven]

Every row in manifest.tsv is a reproduced soundness bug. The runner prints BUG
when that bug is still observable and ok when it is gone. It exits 1 while any
BUG remains, so CI fails until the spec is implemented; afterwards it guards
against regressions the other way round.
"""
import re
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent.parent
repo = here.parents[1]
oven = sys.argv[1] if len(sys.argv) > 1 else str(repo / "compiler" / "target" / "release" / "oven")
manifest = here / "manifest.tsv"

rows = []
for raw in manifest.read_text().splitlines():
    if not raw.strip() or raw.lstrip().startswith("#"):
        continue
    parts = raw.split("\t")
    if len(parts) != 5:
        sys.exit(f"bad manifest line: {raw!r}")
    rows.append(parts)

bugs = 0
for fid, fixture, args, pattern, state in rows:
    path = here / "fixtures" / fixture
    argv = [oven, "--format", "plain"] + [
        a.replace("{fixture}", str(path)) for a in args.split()
    ]
    try:
        out = subprocess.run(argv, cwd=repo, capture_output=True, text=True, timeout=120)
        text = out.stdout + out.stderr
    except subprocess.TimeoutExpired:
        text = "<timeout>"
    found = re.search(pattern, text) is not None
    bug = found if state == "present" else not found
    bugs += bug
    label = "BUG" if bug else "ok "
    print(f"{label}  {fid:<6} {fixture:<48} {'still reproduces' if bug else 'no longer reproduces'}")

print(f"\n{bugs} of {len(rows)} fixtures still reproduce a soundness bug.")
sys.exit(1 if bugs else 0)
