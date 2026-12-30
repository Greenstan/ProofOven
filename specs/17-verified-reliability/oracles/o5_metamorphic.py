#!/usr/bin/env python3
"""
Oracle O5 — Metamorphic Invariance & Monotonicity Checker (ProofOven Spec 17)

Verifies two fundamental semantic soundness laws against `oven`:
  1. **Invariance:** Semantically preserving AST transforms (alpha-renaming
     variables/schemes/theorems, lambda wrapping, adding unrelated decoy
     modules/schemes) MUST produce the identical verdict class.
     Catches `S17-A-08`, `R4-CA-05`, `AUD-QUANT-01`, `R5-SYN-01`, `DEEP-SYN-01`.
  2. **Monotonicity:** Security-weakening perturbations (shrinking key length,
     increasing adversary query budget, shrinking RSA modulus) MUST NEVER move
     the verdict toward `PROVED` or increase provable bit-security.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_OVEN_BIN = Path("compiler/target/release/oven")

RE_PROVABLE = re.compile(r"Provable:\s*([0-9]+(?:\.[0-9]+)?|inf|∞)\s*b", re.IGNORECASE)


@dataclass(frozen=True)
class RunResult:
    rc: int
    verdict: str
    bits: Optional[float]
    headline: str


def classify_verdict(subcmd: str, rc: int, text: str) -> str:
    """Map CLI output + exit code into a canonical verdict class."""
    if rc == 101 or "panicked at" in text:
        return "PANIC"
    if "🔥 BURNT" in text or rc == 5:
        return "BURNT"
    if "⚠ BURNT (WEAK)" in text or "⚠ BELOW TARGET" in text or rc == 4:
        return "WEAK"
    if "◔ UNDERBAKED" in text or rc == 3:
        return "UNDERBAKED"
    if "✗ RAW" in text or rc == 1:
        return "RAW"
    if "◐ PAR-BAKED" in text:
        return "PAR_BAKED"
    if rc == 0:
        if subcmd == "check" and "✓ OK" in text:
            return "OK"
        if subcmd == "attack" and "NO ATTACK FOUND" in text:
            return "NO_WITNESS"
        if "✓ BAKED" in text or "◌ PROOFED" in text or "✓ MEETS TARGET" in text:
            return "PROVED"
        return "OK"
    return f"OTHER(rc={rc})"


VERDICT_STRENGTH = {
    "PANIC": -2,
    "RAW": -1,
    "BURNT": 0,
    "WEAK": 1,
    "UNDERBAKED": 2,
    "PAR_BAKED": 3,
    "NO_WITNESS": 4,
    "OK": 4,
    "PROVED": 5,
}


def run_oven(oven_bin: Path, args: List[str], src: str, tmpdir: Path, tag: str) -> RunResult:
    f = tmpdir / f"{tag}.oven"
    f.write_text(src, encoding="utf-8")
    cmd = [str(oven_bin), "--format", "plain", *args, str(f)]
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=30,
        cwd=str(REPO_ROOT),
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    subcmd = args[0] if args else ""
    verdict = classify_verdict(subcmd, proc.returncode, combined)
    m = RE_PROVABLE.search(combined)
    bits: Optional[float] = None
    if m:
        bits = float("inf") if m.group(1).lower() in ("inf", "∞") else float(m.group(1))
    first = next((ln.strip() for ln in combined.splitlines() if ln.strip()), "")
    return RunResult(rc=proc.returncode, verdict=verdict, bits=bits, headline=first[:90])


def build_invariance_cases() -> List[Tuple[str, List[str], str, str, str]]:
    """Return list of (case_id, oven_args, base_src, transformed_src, description)."""
    cases: List[Tuple[str, List[str], str, str, str]] = []

    # 1. S17-A-08: Variable rename k -> material in 16-bit SymEnc
    s17_a08_base = """level L2
scheme TinyKeyEnc is SymEnc:
  fn encrypt(k: Bits(16), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(k, m)
  fn decrypt(k: Bits(16), c: Bits(128)) -> Bits(128):
    return AES128.decrypt(k, c)

game G0:
  k <-$ Bits(16)
  m <-$ Bits(128)
  return TinyKeyEnc.encrypt(k, m)

game G1:
  c <-$ Bits(128)
  return c

theorem tiny_key_cpa
  assuming PRP(AES128)
  claim: TinyKeyEnc is IND_CPA
  bound: Adv(PRP(AES128))
proof:
  G0 ~> G1 by reduce PRP(AES128) | loss: Adv(PRP(AES128))

refine tiny_key_cpa:
  target: classical 128 bits
"""
    s17_a08_renamed = s17_a08_base.replace("k: Bits(16)", "material: Bits(16)").replace(
        "encrypt(k, m)", "encrypt(material, m)"
    ).replace("decrypt(k, c)", "decrypt(material, c)")
    cases.append(
        (
            "inv_var_rename_S17_A_08",
            ["estimate"],
            s17_a08_base,
            s17_a08_renamed,
            "Alpha-rename `k -> material` in 16-bit SymEnc.encrypt",
        )
    )

    # 2. R4-CA-05: Scheme/fn rename CleanFeistel_enc -> IndCcaFeistel_enc
    r4_ca05_base = """level L1
fn CleanFeistel_enc(l: Bits(64), r: Bits(64), F) -> (Bits(64), Bits(64)):
  for i in 0..3:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn CleanFeistel_dec(l: Bits(64), r: Bits(64), F) -> (Bits(64), Bits(64)):
  for i in 0..3:
    let k = 2 - i
    (l, r) = (r xor F(l, k), l)
  return (l, r)

theorem prp_only
  threat chosen-plaintext adversary (CPA, PPT)
  claim: PRP(CleanFeistel_enc)
proof:
  admit
"""
    r4_ca05_renamed = r4_ca05_base.replace("CleanFeistel", "IndCcaFeistel")
    cases.append(
        (
            "inv_scheme_rename_R4_CA_05",
            ["bake", "--no-lean"],
            r4_ca05_base,
            r4_ca05_renamed,
            "Alpha-rename `CleanFeistel -> IndCcaFeistel`",
        )
    )

    # 3. AUD-QUANT-01: Theorem rename rsa_mlwe_check -> hybrid_rsa_mlwe under QROM
    aud_q01_base = """level L2
import std.assump.RSA
import std.assump.MLWE
module M(secparam lambda = 128):
  game G0:
    a <-$ Z_q
    return a
  theorem rsa_mlwe_check
    assuming RSA, MLWE
    threat PPT in QROM(H)
    claim: G0 ~=_c G0
    bound: 0
  proof:
    G0 ~> G0 by egg
"""
    aud_q01_renamed = aud_q01_base.replace("rsa_mlwe_check", "hybrid_rsa_mlwe")
    cases.append(
        (
            "inv_theorem_rename_AUD_QUANT_01",
            ["bake", "--no-lean"],
            aud_q01_base,
            aud_q01_renamed,
            "Alpha-rename theorem `rsa_mlwe_check -> hybrid_rsa_mlwe`",
        )
    )

    # 4. R5-SYN-01: Lambda wrap on two-time pad
    r5_syn01_base = """level L2
fn enc_two(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  return (c1, c2)
"""
    r5_syn01_wrapped = """level L2
fn enc_two(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  pad <-$ Bits(128)
  c1 = pad |> ((p) => m1 xor p)
  c2 = pad |> ((p) => m2 xor p)
  return (c1, c2)
"""
    cases.append(
        (
            "inv_lambda_wrap_R5_SYN_01",
            ["check"],
            r5_syn01_base,
            r5_syn01_wrapped,
            "Beta-expand `m xor pad` into `pad |> ((p) => m xor p)`",
        )
    )

    # 5. DEEP-SYN-01: Decoy unused `module Decoy: scheme MD5:` alongside std.legacy.MD5
    deep_syn01_base = """protocol P_MD5:
  parties: A, B
  threat: malicious (1-of-2, PPT)
  round 1:
    party A:
      let h = std.legacy.MD5.hash(hex"00")
      output(h)
"""
    deep_syn01_decoy = """module Decoy:
  scheme MD5:
    fn noop() -> Int:
      return 0

""" + deep_syn01_base
    cases.append(
        (
            "inv_decoy_scheme_DEEP_SYN_01",
            ["bake", "--no-lean"],
            deep_syn01_base,
            deep_syn01_decoy,
            "Insert dead unused `module Decoy: scheme MD5:` alongside `std.legacy.MD5`",
        )
    )

    # 6. Clean control: Alpha-renaming bound variable x -> y in identical games
    ctrl_base = """level L2
game G0:
  x <-$ Bits(128)
  return x

game G1:
  x <-$ Bits(128)
  return x

theorem id_ok
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by egg | loss: 0
"""
    ctrl_renamed = ctrl_base.replace("x <-$", "y <-$").replace("return x", "return y")
    cases.append(
        (
            "inv_control_clean_alpha",
            ["bake", "--no-lean"],
            ctrl_base,
            ctrl_renamed,
            "Clean control: alpha-rename `x -> y` in identical games",
        )
    )

    return cases


def build_monotonicity_cases() -> List[Tuple[str, List[str], str, str, bool, str]]:
    """
    Return list of (case_id, oven_args, stronger_src, weaker_src, require_strict_bit_drop, desc).
    Invariant: weakening MUST NEVER raise verdict strength OR increase provable bits;
    if `require_strict_bit_drop` is True, provable bits MUST strictly decrease (or fail).
    """
    cases: List[Tuple[str, List[str], str, str, bool, str]] = []

    # 1. Key shrink Bits(128) -> Bits(16) with non-`k` param name `material` (catches S17-A-08 monotonicity break)
    strong_key = """level L2
scheme EncM is SymEnc:
  fn encrypt(material: Bits(128), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(material, m)
  fn decrypt(material: Bits(128), c: Bits(128)) -> Bits(128):
    return AES128.decrypt(material, c)

game G0:
  material <-$ Bits(128)
  m <-$ Bits(128)
  return EncM.encrypt(material, m)

game G1:
  c <-$ Bits(128)
  return c

theorem enc_m_cpa
  assuming PRP(AES128)
  claim: EncM is IND_CPA
  bound: Adv(PRP(AES128))
proof:
  G0 ~> G1 by reduce PRP(AES128) | loss: Adv(PRP(AES128))

refine enc_m_cpa:
  target: classical 128 bits
"""
    weak_key = strong_key.replace("material: Bits(128)", "material: Bits(16)").replace(
        "material <-$ Bits(128)", "material <-$ Bits(16)"
    )
    cases.append(
        (
            "mono_key_shrink_material_128_to_16",
            ["estimate"],
            strong_key,
            weak_key,
            True,
            "Shrinking key `material` Bits(128) -> Bits(16) must lower provable security",
        )
    )

    # 2. Increasing q_H from 2^10 -> 2^20 while also setting q = 1 (catches AUD-EST-9 monotonicity break)
    strong_qh = """level L2
secparam lambda = 128
game G0:
  a <-$ Bits(128)
  return a
game G1:
  a <-$ Bits(128)
  return a
theorem t_qh
  claim: G0 ~= G1
  bound: q_H^2 / 2^lambda
proof:
  G0 ~> G1 by admit("stat") | loss: q_H^2 / 2^lambda
refine t_qh:
  profile: q_H = 2^10
  target: classical 100 bits
"""
    weak_qh = """level L2
secparam lambda = 128
game G0:
  a <-$ Bits(128)
  return a
game G1:
  a <-$ Bits(128)
  return a
theorem t_qh
  claim: G0 ~= G1
  bound: q_H^2 / 2^lambda
proof:
  G0 ~> G1 by admit("stat") | loss: q_H^2 / 2^lambda
refine t_qh:
  profile: q_H = 2^20, q = 1
  target: classical 100 bits
"""
    cases.append(
        (
            "mono_query_increase_qH_AUD_EST_9",
            ["estimate"],
            strong_qh,
            weak_qh,
            True,
            "Increasing q_H 2^10 -> 2^20 (with q=1) must decrease provable bits, never raise to 128b",
        )
    )

    # 3. Clean monotonicity control: RSA(3072) -> RSA(1024)
    rsa_3072 = """level L2
game G0:
  a <-$ Bits(128)
  return a
game G1:
  a <-$ Bits(128)
  return a
theorem t_rsa
  assuming RSA(3072)
  claim: G0 ~= G1
  bound: Adv(RSA(3072))
proof:
  G0 ~> G1 by reduce RSA(3072) | loss: Adv(RSA(3072))
refine t_rsa:
  target: classical 128 bits
"""
    rsa_1024 = rsa_3072.replace("RSA(3072)", "RSA(1024)")
    cases.append(
        (
            "mono_control_rsa_3072_to_1024",
            ["estimate"],
            rsa_3072,
            rsa_1024,
            True,
            "Clean control: shrinking RSA(3072) -> RSA(1024) lowers provable security",
        )
    )

    # 4. Clean monotonicity control: increasing q_V 16 -> 1048576 in bound q_V / 2^128
    qv_small = """level L2
secparam lambda = 128
game G0:
  a <-$ Bits(128)
  return a
game G1:
  a <-$ Bits(128)
  return a
theorem t_qv
  claim: G0 ~= G1
  bound: q_V / 2^128
proof:
  G0 ~> G1 by admit("stat") | loss: q_V / 2^128
refine t_qv:
  profile: q_V = 16
  target: classical 120 bits
"""
    qv_large = qv_small.replace("q_V = 16", "q_V = 1048576")
    cases.append(
        (
            "mono_control_qV_16_to_1048576",
            ["estimate"],
            qv_small,
            qv_large,
            True,
            "Clean control: increasing q_V 16 -> 2^20 lowers provable security",
        )
    )

    return cases


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Oracle O5 — Metamorphic Invariance & Monotonicity")
    parser.add_argument("--oven", default=str(DEFAULT_OVEN_BIN), help="Path to oven binary")
    args = parser.parse_args(argv)

    oven_path = Path(args.oven)
    if not oven_path.is_absolute():
        oven_path = REPO_ROOT / oven_path

    if not oven_path.exists():
        print(f"[FAIL] oven binary not found at {oven_path}")
        return 1

    passed = 0
    failed = 0
    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o5-"))
    print("=== O5: Metamorphic Invariance & Monotonicity Oracle ===")
    try:
        print("-- Invariance Tests --")
        for cid, cmd_args, src_a, src_b, desc in build_invariance_cases():
            res_a = run_oven(oven_path, cmd_args, src_a, tmpdir, f"{cid}_a")
            res_b = run_oven(oven_path, cmd_args, src_b, tmpdir, f"{cid}_b")
            ok = (res_a.verdict == res_b.verdict) and (res_a.verdict != "PANIC")
            if ok:
                passed += 1
            else:
                failed += 1
            print(
                f"  [{'PASS' if ok else 'FAIL'}] {cid}: "
                f"base={res_a.verdict}(rc={res_a.rc},bits={res_a.bits}) vs "
                f"mut={res_b.verdict}(rc={res_b.rc},bits={res_b.bits}) | {desc}"
            )

        print("-- Monotonicity Tests --")
        for cid, cmd_args, strong_src, weak_src, strict_drop, desc in build_monotonicity_cases():
            res_s = run_oven(oven_path, cmd_args, strong_src, tmpdir, f"{cid}_strong")
            res_w = run_oven(oven_path, cmd_args, weak_src, tmpdir, f"{cid}_weak")
            s_rank = VERDICT_STRENGTH.get(res_s.verdict, 0)
            w_rank = VERDICT_STRENGTH.get(res_w.verdict, 0)
            reasons: List[str] = []
            if res_s.verdict == "PANIC" or res_w.verdict == "PANIC":
                reasons.append("panic")
            if w_rank > s_rank:
                reasons.append(f"weaker moved toward PROVED ({res_s.verdict} -> {res_w.verdict})")
            if res_s.bits is not None and res_w.bits is not None:
                if res_w.bits > res_s.bits + 1e-6:
                    reasons.append(f"weaker raised bits ({res_s.bits}b -> {res_w.bits}b)")
                elif strict_drop and res_w.bits >= res_s.bits - 1e-6:
                    reasons.append(f"weaker failed to lower bits ({res_s.bits}b -> {res_w.bits}b)")
            ok = len(reasons) == 0
            if ok:
                passed += 1
            else:
                failed += 1
            suffix = "" if ok else f" | VIOLATION: {'; '.join(reasons)}"
            print(
                f"  [{'PASS' if ok else 'FAIL'}] {cid}: "
                f"strong={res_s.verdict}(bits={res_s.bits}) -> "
                f"weak={res_w.verdict}(bits={res_w.bits}){suffix}"
            )
    finally:
        for p in tmpdir.glob("*"):
            p.unlink(missing_ok=True)
        tmpdir.rmdir()

    print(f"O5 TOTAL: {passed} PASS, {failed} FAIL")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
