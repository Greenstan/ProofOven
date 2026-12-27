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

echo "==> [2/4] Inspecting release disassembly of ct_audit_* & core CT field/cipher symbols..."
TMP_DISASM="$(mktemp)"
trap 'rm -f "$TMP_DISASM"' EXIT

objdump -d --demangle "$RLIB" > "$TMP_DISASM"

# Phase 2a: Full hardware variable-time division audit across all 9 ct_audit_* entrypoints
# and all core constant-time EC / ML-KEM / symmetric / AEAD symbols.
DIV_AUDIT_RESULT="$(
  awk '
    BEGIN {
      in_fn = 0;
      fn_name = "";
      matched_syms = 0;
      total_insns = 0;
      div_violations = 0;

      req_list = "ct_audit_p256_scalar_mul ct_audit_ristretto255_scalar_mul ct_audit_mlkem768_decaps ct_audit_aes128_encrypt ct_audit_aes_gcm_encrypt ct_audit_chacha20_poly1305_encrypt ct_audit_speck128_encrypt ct_audit_ascon_aead_encrypt ct_audit_rsa_oaep_unpad";
      n_req = split(req_list, req_syms, " ");
      for (i = 1; i <= n_req; i++) {
        found_req[req_syms[i]] = 0;
      }
    }
    /^[0-9a-fA-F]+ <.*>:/ {
      in_fn = 0;
      line = $0;
      # Skip compiler glue, iterators, closures, and namespace builders
      if (line ~ /(drop_glue|RawVec|closure|SpecFromIter|SpecExtend|IntoIter|LocalKey|_namespace|with_audit_session)/) {
        next;
      }
      if (line ~ /(ct_audit_[a-z0-9_]+>|ct_select|u64x4_lt_ct|Fp256>::(add|sub|mul|sqr|inv|mont_reduce)>|p256_fe_|P256Proj>::(add|double|mul_scalar)>|p256_mul_base>|Fp25519>::(mul|sqr|inv|to_canonical_u64x4)>|ed_fe_|EdExt>::(add_affine_cached|add_cached|double|double_no_t|mul_scalar)>|ed_mul_base>|ristretto255_scalar_mul|recode_signed_radix16>|mlkem_ntt>|mlkem_intt>|mlkem_ntt_mul>|mlkem_barrett_reduce|mlkem_decaps>|speck_(128_128|64_128|32_64)_(encrypt|decrypt|expand)>|ascon_(aead128_encrypt|aead128_decrypt|aead128_init|hash256)>|chacha20_(block|xor|poly1305_tag)>|Poly1305State>::|aes128_gcm_decrypt>|gcm_compute_tag>)/) {
        in_fn = 1;
        fn_name = line;
        matched_syms++;
        for (i = 1; i <= n_req; i++) {
          if (index(line, req_syms[i] ">") > 0) {
            found_req[req_syms[i]] = 1;
          }
        }
      }
      next;
    }
    in_fn == 1 {
      if ($0 ~ /^[[:space:]]*[0-9a-fA-F]+:/) {
        n = split($0, parts, "\t");
        if (n >= 3) {
          insn = parts[3];
          sub(/^[[:space:]]+/, "", insn);
          split(insn, tok, /[[:space:]]+/);
          mnem = tok[1];
          total_insns++;
          if (mnem ~ /^(i?div[lqwb]?|udiv|sdiv)$/) {
            printf("VIOLATION [DIV]: variable-time hardware division `%s` in %s\n", mnem, fn_name);
            div_violations++;
          }
        }
      }
    }
    END {
      missing_req = 0;
      for (i = 1; i <= n_req; i++) {
        if (found_req[req_syms[i]] == 0) {
          printf("VIOLATION [MISSING_SYMBOL]: required audit entrypoint `%s` not found in release rlib\n", req_syms[i]);
          missing_req++;
        }
      }
      printf("DIV_AUDIT matched_symbols=%d required_ct_audit=%d/%d total_insns=%d div_violations=%d\n",
             matched_syms, n_req - missing_req, n_req, total_insns, div_violations);
      if (matched_syms == 0 || missing_req > 0 || div_violations > 0) {
        exit 1;
      }
    }
  ' "$TMP_DISASM"
)"
echo "$DIV_AUDIT_RESULT"

# Phase 2b: Branch & Secret-Table Load Audit on Field & Cipher Hot Loops.
# - Tier 1 (Pure branchless field/group/MAC arithmetic):
#     MUST have 0 conditional branches (jcc) AND 0 SIB-indexed memory loads.
# - Tier 2 (Fixed-round-count hot loops):
#     MUST have 0 forward secret-dependent data branches (only allow-listed backward
#     fixed-count loop counter back-edges `target < pc` with jne/jnz/jb/jae/jl/jle),
#     and 0 RIP-relative secret-indexed LUT memory loads.
HOT_LOOP_AUDIT_RESULT="$(
  awk '
    function hex2dec(h,    i, c, v, n) {
      v = 0;
      n = length(h);
      for (i = 1; i <= n; i++) {
        c = substr(h, i, 1);
        v = v * 16 + index("0123456789abcdef", tolower(c)) - 1;
      }
      return v;
    }
    BEGIN {
      tier = 0;
      fn_name = "";
      t1_syms = 0;
      t2_syms = 0;
      t1_branch_viol = 0;
      t1_table_viol = 0;
      t2_fwd_branch_viol = 0;
      t2_lut_viol = 0;
      t2_allow_loop_jcc = 0;
      total_cmov = 0;
    }
    /^[0-9a-fA-F]+ <.*>:/ {
      tier = 0;
      line = $0;
      if (line ~ /(drop_glue|RawVec|closure|SpecFromIter|SpecExtend|IntoIter)/) {
        next;
      }
      # Tier 1: pure branchless field, group, and Poly1305 hot routines
      if (line ~ /(<proofoven_eval::stdlib::crypto::Fp256>::(add|sub|mul|sqr|mont_reduce)>|<proofoven_eval::stdlib::crypto::Fp25519>::(mul|sqr|to_canonical_u64x4)>|<proofoven_eval::stdlib::crypto::P256Proj>::(add|double)>|<proofoven_eval::stdlib::crypto::EdExt>::(add_affine_cached|add_cached|double|double_no_t)>|proofoven_eval::stdlib::crypto::chacha20_poly1305_tag>)/) {
        tier = 1;
        fn_name = line;
        t1_syms++;
      } else if (line ~ /(<proofoven_eval::stdlib::crypto::Fp256>::inv>|<proofoven_eval::stdlib::crypto::P256Proj>::mul_scalar>|proofoven_eval::stdlib::crypto::chacha20_block>|proofoven_eval::stdlib::crypto::recode_signed_radix16>|proofoven_eval::stdlib::crypto::mlkem_ntt_mul>|proofoven_eval::stdlib::pk_sym_extra::speck_(128_128|64_128|32_64)_(encrypt|decrypt|expand)>)/) {
        tier = 2;
        fn_name = line;
        t2_syms++;
      }
      next;
    }
    tier > 0 && /^[[:space:]]*[0-9a-fA-F]+:/ {
      addr_str = $1;
      sub(/:$/, "", addr_str);
      pc = hex2dec(addr_str);

      n = split($0, parts, "\t");
      if (n < 3) next;
      insn = parts[3];
      sub(/^[[:space:]]+/, "", insn);
      split(insn, tok, /[[:space:]]+/);
      mnem = tok[1];
      operands = (length(insn) > length(mnem)) ? substr(insn, length(mnem) + 1) : "";

      if (mnem ~ /^cmov/) {
        total_cmov++;
      }

      is_jcc = (mnem ~ /^j(e|ne|z|nz|g|ge|l|le|a|ae|b|be|s|ns|o|no|p|np|cxz|ecxz|rcxz)$/);
      # ARM64 conditional branch support
      if (mnem ~ /^(cbz|cbnz|tbz|tbnz|b\.(eq|ne|cs|hs|cc|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le))$/) {
        is_jcc = 1;
      }

      # Detect SIB-indexed memory loads (excluding `lea` arithmetic and `nop` padding)
      is_sib_mem = (operands ~ /\([^)]*,[^)]*,[1248]\)/) && (mnem !~ /^(lea|nop|data16|cs)/);
      is_rip_lut = (operands ~ /%rip/) && is_sib_mem;

      if (tier == 1) {
        if (is_jcc) {
          printf("VIOLATION [TIER1_BRANCH]: unexpected conditional branch `%s` in branchless %s\n", insn, fn_name);
          t1_branch_viol++;
        }
        if (is_sib_mem) {
          printf("VIOLATION [TIER1_TABLE_LOAD]: unexpected indexed memory operand `%s` in branchless %s\n", insn, fn_name);
          t1_table_viol++;
        }
      } else if (tier == 2) {
        if (is_jcc) {
          # Parse branch target hex address (first token of operands)
          tgt_str = tok[2];
          if (tgt_str ~ /^[0-9a-fA-F]+$/) {
            tgt = hex2dec(tgt_str);
            # Allow-list: backward loop back-edge on fixed round counter only
            if (tgt < pc && mnem ~ /^(jne|jnz|jb|jae|jl|jle)$/) {
              t2_allow_loop_jcc++;
            } else {
              printf("VIOLATION [TIER2_DATA_BRANCH]: non-loop conditional branch `%s` (pc=0x%x -> tgt=0x%x) in %s\n",
                     insn, pc, tgt, fn_name);
              t2_fwd_branch_viol++;
            }
          } else {
            printf("VIOLATION [TIER2_UNPARSED_BRANCH]: conditional branch `%s` in %s\n", insn, fn_name);
            t2_fwd_branch_viol++;
          }
        }
        if (is_rip_lut) {
          printf("VIOLATION [TIER2_LUT_LOAD]: unexpected RIP-relative table lookup `%s` in %s\n", insn, fn_name);
          t2_lut_viol++;
        }
      }
    }
    END {
      total_viol = t1_branch_viol + t1_table_viol + t2_fwd_branch_viol + t2_lut_viol;
      printf("HOT_LOOP_AUDIT tier1_branchless=%d tier2_fixed_loops=%d allowlisted_loop_jcc=%d branchless_cmov=%d violations=%d (t1_branch=%d t1_table=%d t2_data_branch=%d t2_lut=%d)\n",
             t1_syms, t2_syms, t2_allow_loop_jcc, total_cmov, total_viol,
             t1_branch_viol, t1_table_viol, t2_fwd_branch_viol, t2_lut_viol);
      if (t1_syms == 0 || t2_syms == 0 || total_viol > 0) {
        exit 1;
      }
    }
  ' "$TMP_DISASM"
)"
echo "$HOT_LOOP_AUDIT_RESULT"

echo "==> [3/4] Running fast empirical constant-time & ML-KEM NTT unit checks..."
cargo test --manifest-path "$COMPILER_DIR/Cargo.toml" -p proofoven-eval --release \
  --test stage_a_safety_tests test_constant_time -- --nocapture
cargo test --manifest-path "$COMPILER_DIR/Cargo.toml" -p proofoven-eval --release \
  --test phase3a_stdlib_and_rng_tests test_mlkem_ntt -- --nocapture

echo "==> [4/4] Running dudect Welch's t-test statistical constant-time suite..."
cargo test --manifest-path "$COMPILER_DIR/Cargo.toml" -p proofoven-eval --release \
  --test dudect_ct_tests -- --nocapture

echo "✓ PASS: Binary constant-time disassembly audit, hot-loop branch/table audit, unit checks, and dudect Welch's t-tests succeeded (0 hardware div/idiv or secret-branch/LUT violations)."
