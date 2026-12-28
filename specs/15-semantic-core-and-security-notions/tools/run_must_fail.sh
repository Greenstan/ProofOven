#!/usr/bin/env bash
# Bake every fixtures/must_fail program. Exit 1 if any of them is ✓ BAKED.
# Usage: tools/run_must_fail.sh [path-to-oven]   (default: compiler/target/release/oven)
set -u
here="$(cd "$(dirname "$0")/.." && pwd)"
repo="$(cd "$here/../.." && pwd)"
oven="${1:-$repo/compiler/target/release/oven}"
scratch="$(mktemp -d)"
bad=0
for f in "$here"/fixtures/must_fail/*.oven; do
  out="$(cd "$scratch" && "$oven" bake "$f" --strict 2>&1)"
  verdicts="$(grep -oE '\[(✓ BAKED|◔ UNDERBAKED|🔥 BURNT|◌ PROOFED|◐ PAR-BAKED)\]' <<<"$out" | sort | uniq -c | tr -s ' \n' ' ')"
  if grep -q '✓ BAKED' <<<"$out"; then status=WRONG; bad=1; else status=ok; fi
  printf '%-36s %-5s %s\n' "$(basename "$f")" "$status" "$verdicts"
done
rm -rf "$scratch"
exit $bad
