#!/usr/bin/env bash
# ProofOven Phase 10 (Gate 6): Reproducible Charon + Aeneas TCB Verification Harness
# Audits `compiler/crates/proofoven-certcheck` for zero-unsafe, zero-panic, zero-internal-dep,
# wasm32 portability, Lean 4 AeneasCertCheck/AxiomAudit refinement readiness, and drives
# Charon LLBC extraction + Aeneas Lean 4 translation when installed.

set -euo pipefail

export PATH="$HOME/.proofoven/pantry/verify-rust/bin:$HOME/.bun/bin:$HOME/.elan/bin:$HOME/.local/bin:$HOME/.cargo/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
COMPILER_DIR="$REPO_ROOT/compiler"
CERTCHECK_DIR="$COMPILER_DIR/crates/proofoven-certcheck"
LEAN_DIR="$REPO_ROOT/lean"
AENEAS_OUT_DIR="$REPO_ROOT/target/aeneas"

MODE="check-readiness"

usage() {
  cat <<'EOF'
Usage: scripts/verify_certcheck_aeneas.sh [OPTIONS]

Audits `compiler/crates/proofoven-certcheck` TCB invariants and runs Charon + Aeneas
Lean 4 extraction when installed.

Options:
  --check-readiness   Run all TCB/WASM32/Lean 4 audits; if charon/aeneas are absent,
                      print install instructions and exit 0 (default).
  --require-aeneas    Require charon and aeneas to be installed and execute full
                      LLBC extraction + Lean 4 translation; exit 2 if absent.
  -h, --help          Show this help message.
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --check-readiness)
      MODE="check-readiness"
      shift
      ;;
    --require-aeneas)
      MODE="require-aeneas"
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: unknown option '$1'" >&2
      usage >&2
      exit 1
      ;;
  esac
done

echo "========================================================================="
echo " ProofOven Gate 6: proofoven-certcheck TCB & Charon + Aeneas Harness"
echo " Mode: $MODE"
echo "========================================================================="

# ---------------------------------------------------------------------------
# [1/6] Audit #![forbid(unsafe_code)] in src/lib.rs
# ---------------------------------------------------------------------------
echo "==> [1/6] Checking #![forbid(unsafe_code)] in proofoven-certcheck/src/lib.rs..."
LIB_RS="$CERTCHECK_DIR/src/lib.rs"
if [[ ! -f "$LIB_RS" ]]; then
  echo "FAIL: missing $LIB_RS" >&2
  exit 1
fi
if ! grep -Eq '^[[:space:]]*#!\[forbid\(unsafe_code\)\]' "$LIB_RS"; then
  echo "FAIL: #![forbid(unsafe_code)] not found in $LIB_RS" >&2
  exit 1
fi
echo "    OK: #![forbid(unsafe_code)] enforced in $LIB_RS"

# ---------------------------------------------------------------------------
# [2/6] Audit zero internal proofoven-* dependencies in Cargo.toml
# ---------------------------------------------------------------------------
echo "==> [2/6] Checking zero internal proofoven-* dependencies in Cargo.toml..."
CARGO_TOML="$CERTCHECK_DIR/Cargo.toml"
if [[ ! -f "$CARGO_TOML" ]]; then
  echo "FAIL: missing $CARGO_TOML" >&2
  exit 1
fi
INTERNAL_DEPS="$(
  awk '
    /^\[.*dependencies.*\]/ { in_deps = 1; next }
    /^\[/ { in_deps = 0; next }
    in_deps && /^[[:space:]]*proofoven-/ { print NR ":" $0 }
  ' "$CARGO_TOML"
)"
if [[ -n "$INTERNAL_DEPS" ]]; then
  echo "FAIL: internal proofoven-* dependency found in $CARGO_TOML:" >&2
  echo "$INTERNAL_DEPS" >&2
  exit 1
fi
echo "    OK: zero internal proofoven-* dependencies in $CARGO_TOML"

# ---------------------------------------------------------------------------
# [3/6] Audit zero unwrap()/expect()/panic!()/todo!()/unimplemented!() in src/
# ---------------------------------------------------------------------------
echo "==> [3/6] Checking zero panic/unwrap/expect/todo/unimplemented calls in src/..."
PANIC_HITS="$(
  grep -rnE '\.(unwrap|expect)\(|(^|[^[:alnum:]_])(panic|todo|unimplemented)!\(' "$CERTCHECK_DIR/src" \
    | grep -vE ':[0-9]+:[[:space:]]*//' \
    || true
)"
if [[ -n "$PANIC_HITS" ]]; then
  echo "FAIL: forbidden panic/unwrap/expect/todo/unimplemented call(s) found in $CERTCHECK_DIR/src:" >&2
  echo "$PANIC_HITS" >&2
  exit 1
fi
echo "    OK: zero unwrap()/expect()/panic!()/todo!()/unimplemented!() calls in $CERTCHECK_DIR/src"

# ---------------------------------------------------------------------------
# [4/6] Check wasm32-unknown-unknown portability
# ---------------------------------------------------------------------------
echo "==> [4/6] Checking proofoven-certcheck compiles cleanly for wasm32-unknown-unknown..."
cargo check \
  --manifest-path "$COMPILER_DIR/Cargo.toml" \
  -p proofoven-certcheck \
  --target wasm32-unknown-unknown
echo "    OK: proofoven-certcheck wasm32-unknown-unknown check passed"

# ---------------------------------------------------------------------------
# [5/6] Build Lean 4 AeneasCertCheck contract & AxiomAudit
# ---------------------------------------------------------------------------
echo "==> [5/6] Building Lean 4 ProofOven.Interop.AeneasCertCheck & ProofOven.Metatheory.AxiomAudit..."
(
  cd "$LEAN_DIR"
  lake build ProofOven.Interop.AeneasCertCheck ProofOven.Metatheory.AxiomAudit
)
echo "    OK: Lean 4 AeneasCertCheck refinement contract and AxiomAudit verified"

# ---------------------------------------------------------------------------
# [6/6] Charon + Aeneas extraction & Lean 4 translation (when installed)
# ---------------------------------------------------------------------------
echo "==> [6/6] Checking Charon + Aeneas toolchain availability..."
CHARON_BIN="$(command -v charon 2>/dev/null || true)"
AENEAS_BIN="$(command -v aeneas 2>/dev/null || true)"

if [[ -n "$CHARON_BIN" && -n "$AENEAS_BIN" ]]; then
  echo "    Found charon: $CHARON_BIN"
  echo "    Found aeneas: $AENEAS_BIN"
  mkdir -p "$AENEAS_OUT_DIR/lean"
  LLBC_OUT="$AENEAS_OUT_DIR/proofoven_certcheck.llbc"

  echo "    Extracting LLBC via charon -> $LLBC_OUT..."
  (
    cd "$REPO_ROOT"
    "$CHARON_BIN" cargo \
      --preset=aeneas \
      --dest-file "$LLBC_OUT" \
      -- \
      --manifest-path "$CERTCHECK_DIR/Cargo.toml" \
      --lib
  )

  if [[ ! -f "$LLBC_OUT" ]]; then
    echo "FAIL: expected LLBC output not found at $LLBC_OUT" >&2
    exit 1
  fi

  echo "    Translating LLBC to Lean 4 via aeneas -> $AENEAS_OUT_DIR/lean..."
  "$AENEAS_BIN" -backend lean -dest "$AENEAS_OUT_DIR/lean" "$LLBC_OUT"

  echo "========================================================================="
  echo " PASS: proofoven-certcheck TCB audit + Charon LLBC + Aeneas Lean 4 OK!"
  echo "   LLBC:      $LLBC_OUT"
  echo "   Lean out:  $AENEAS_OUT_DIR/lean"
  echo "========================================================================="
  exit 0
else
  echo "    Charon/Aeneas not installed in PATH or \$HOME/.proofoven/pantry/verify-rust/bin."
  [[ -z "$CHARON_BIN" ]] && echo "      - missing: charon"
  [[ -z "$AENEAS_BIN" ]] && echo "      - missing: aeneas"
  echo ""
  echo "    To install Charon + Aeneas for full Rust->Lean 4 extraction, run:"
  echo "      oven pantry install @pack/verify-rust"
  echo "    Or install upstream Charon & Aeneas:"
  echo "      https://github.com/AeneasVerif/charon"
  echo "      https://github.com/AeneasVerif/aeneas"
  echo ""
  if [[ "$MODE" == "require-aeneas" ]]; then
    echo "FAIL (--require-aeneas): charon and aeneas are required but not installed." >&2
    exit 2
  fi
  echo "========================================================================="
  echo " READY (--check-readiness): All 5 TCB/WASM32/Lean 4 audits PASSED."
  echo "   Install @pack/verify-rust and re-run with --require-aeneas for full"
  echo "   Charon LLBC extraction and Aeneas Lean 4 translation."
  echo "========================================================================="
  exit 0
fi
