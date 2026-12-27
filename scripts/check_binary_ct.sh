#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.cargo/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
COMPILER_DIR="$REPO_ROOT/compiler"

echo "==> [1/4] Building proofoven-eval release library..."
cargo build --manifest-path "$COMPILER_DIR/Cargo.toml" -p proofoven-eval --lib --release

RLIB="$COMPILER_DIR/target/release/libproofoven_eval.rlib"
if [[ ! -f "$RLIB" ]]; then
  echo "ERROR: release library not found at $RLIB" >&2
  exit 1
fi

if ! command -v objdump >/dev/null 2>&1; then
  echo "ERROR: objdump is required for binary constant-time disassembly audit" >&2
  exit 1
fi

echo "==> [2/4] Inspecting release disassembly of constant-time EC/ML-KEM symbols..."
TMP_DISASM="$(mktemp)"
trap 'rm -f "$TMP_DISASM"' EXIT

objdump -d --demangle "$RLIB" > "$TMP_DISASM"

# Audit constant-time symbols: ct_select*, u64x4_lt_ct, mlkem_ntt*, mlkem_barrett_reduce
AUDIT_RESULT="$(
  awk '
    BEGIN {
      in_fn = 0;
      fn_name = "";
      matched_syms = 0;
      violations = 0;
    }
    /^[0-9a-fA-F]+ <.*>:/ {
      in_fn = 0;
      line = $0;
      if (line ~ /(ct_select|u64x4_lt_ct|mlkem_ntt|mlkem_barrett_reduce)/) {
        in_fn = 1;
        fn_name = line;
        matched_syms++;
        seen[fn_name] = 1;
      }
      next;
    }
    in_fn == 1 {
      # x86_64/arm64 disassembly lines look like:
      #   "  123: 48 89 e5   mov %rsp,%rbp"
      # Extract mnemonic after the second tab (or after hex bytes)
      if ($0 ~ /^[[:space:]]*[0-9a-fA-F]+:/) {
        n = split($0, parts, "\t");
        if (n >= 3) {
          insn = parts[3];
          sub(/^[[:space:]]+/, "", insn);
          split(insn, tok, /[[:space:]]+/);
          mnem = tok[1];
          if (mnem ~ /^(i?div[lqwb]?|udiv|sdiv)$/) {
            printf("VIOLATION: hardware division instruction `%s` in %s\n", mnem, fn_name);
            violations++;
          }
        }
      }
    }
    END {
      printf("SUMMARY matched=%d violations=%d\n", matched_syms, violations);
      if (matched_syms == 0 || violations > 0) {
        exit 1;
      }
    }
  ' "$TMP_DISASM"
)"

echo "$AUDIT_RESULT"

echo "==> [3/4] Running fast empirical constant-time & ML-KEM NTT unit checks..."
cargo test --manifest-path "$COMPILER_DIR/Cargo.toml" -p proofoven-eval --release \
  --test stage_a_safety_tests test_constant_time -- --nocapture
cargo test --manifest-path "$COMPILER_DIR/Cargo.toml" -p proofoven-eval --release \
  --test phase3a_stdlib_and_rng_tests test_mlkem_ntt -- --nocapture

echo "==> [4/4] Running dudect Welch's t-test statistical constant-time suite..."
cargo test --manifest-path "$COMPILER_DIR/Cargo.toml" -p proofoven-eval --release \
  --test dudect_ct_tests -- --nocapture

echo "✓ PASS: Binary constant-time disassembly audit, unit checks, and dudect Welch's t-tests succeeded (0 hardware div/idiv violations)."
