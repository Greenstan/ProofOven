#!/usr/bin/env python3
"""
Oracle O8 — Independent Lean 4 Metatheory & Axiom Auditor (ProofOven Spec 17)

Independently audits `lean/ProofOven/**/*.lean` and `oven audit-axioms` WITHOUT
running `lake build` (uses read-only AST/token scanning + single-file
`lake env lean` probes in isolated temporary files):
  1. Proper Lean 4 lexer scan (correctly handles `--`, nested `/- ... -/`,
     `"..."` strings, AND `'...'` char literals including `'"'`) checking for
     `sorry`, `admit`, custom `axiom`s, `Lean.ofReduceBool`, `Lean.trustCompiler`.
  2. Checks `lean/ProofOven/Metatheory/AxiomAudit.lean` covers `CoreV3*`
     (`S17-A-12`).
  3. Live `lake env lean` metatheory non-vacuity checks:
     - `R2-LEAN-01`: tests whether `CryptoExpr.CanonicalTableValid` still collapses
       `CryptoExpr.const .zero` and `CryptoExpr.const .one`.
     - `R2-LEAN-02`: tests whether `HopEvidence.isValidFor` / `HopEvidenceV2.isValidFor`
       still admit vacuous `false = true` proofs (`False`).
     - `R2-LEAN-03`: tests whether `CoreV3.checkReductionCertV3` still accepts a
       forged `realGame = [.returnBool (.boolLit true)]` certificate.
  4. Live `oven audit-axioms` bypass probes (`AUD-LEAN-01` char literal `'"'`,
     `AUD-LEAN-02` space-padded attribute `@[simp ]`) using an isolated temp
     `--lean-root` (symlinked `.lake`, copied `ProofOven/`).
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_OVEN_BIN = Path("compiler/target/release/oven")
DEFAULT_LEAN_ROOT = Path("lean")


def strip_lean_comments_and_literals(src: str) -> str:
    """
    Independent Lean 4 scanner stripping `--` line comments, nested `/- ... -/`
    block comments, `"..."` string literals, and `'...'` char literals (including
    `'"'` and `'\\''`), replacing stripped regions with spaces to preserve tokens.
    """
    out: List[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        # Line comment --
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        # Nested block comment /- ... -/
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
            continue
        # String literal "..."
        if ch == '"':
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
            continue
        # Char literal '\'' ... '\'' (distinguished from identifier prime like x')
        if ch == "'":
            prev = src[i - 1] if i > 0 else " "
            is_ident_prime = prev.isalnum() or prev in ("_", "'")
            if not is_ident_prime:
                if i + 2 < n and src[i + 1] != "\\" and src[i + 2] == "'":
                    i += 3
                    out.append(" ")
                    continue
                if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    i += 4
                    out.append(" ")
                    continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan_lean_sources(lean_root: Path) -> Tuple[int, int, List[str]]:
    passed = 0
    failed = 0
    lines: List[str] = []

    proofoven_dir = lean_root / "ProofOven"
    lean_files = sorted(proofoven_dir.rglob("*.lean"))
    if not lean_files:
        return 0, 1, [f"  [FAIL] no .lean files found under {proofoven_dir}"]

    re_sorry = re.compile(r"\b(?:sorry|sorryAx|admit)\b")
    re_compiler_trust = re.compile(r"\b(?:Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler|native_decide)\b")
    re_axiom_decl = re.compile(
        r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)"
    )

    sorry_hits: List[str] = []
    trust_hits: List[str] = []
    axiom_hits: List[str] = []

    for lf in lean_files:
        rel = lf.relative_to(REPO_ROOT).as_posix()
        cleaned = strip_lean_comments_and_literals(lf.read_text(encoding="utf-8"))
        # AxiomAudit.lean intentionally mentions forbidden names as Lean `Name` literals; skip token check on its #eval list
        if lf.name != "AxiomAudit.lean":
            if re_sorry.search(cleaned):
                sorry_hits.append(rel)
            if re_compiler_trust.search(cleaned):
                trust_hits.append(rel)
        for m in re_axiom_decl.finditer(cleaned):
            axiom_hits.append(f"{rel}:{m.group(1)}")

    def record(name: str, ok: bool, detail: str) -> None:
        nonlocal passed, failed
        if ok:
            passed += 1
        else:
            failed += 1
        lines.append(f"  [{'PASS' if ok else 'FAIL'}] {name}: {detail}")

    record("ast_zero_sorry_admit", len(sorry_hits) == 0, f"scanned {len(lean_files)} files, hits={sorry_hits}")
    record("ast_zero_compiler_trust", len(trust_hits) == 0, f"hits={trust_hits}")
    record("ast_zero_custom_axioms", len(axiom_hits) == 0, f"hits={axiom_hits}")

    # S17-A-12: AxiomAudit.lean must cover CoreV3* modules
    audit_file = proofoven_dir / "Metatheory" / "AxiomAudit.lean"
    audit_txt = audit_file.read_text(encoding="utf-8") if audit_file.exists() else ""
    required_v3 = [
        "ProofOven.Kernel.CoreV3",
        "ProofOven.Kernel.CoreV3Mac",
        "ProofOven.Kernel.CoreV3Sim",
        "ProofOven.Kernel.CoreV3Hybrid",
        "ProofOven.Kernel.CoreV3Correct",
    ]
    missing_v3 = [mod for mod in required_v3 if f"import {mod}" not in audit_txt]
    record(
        "S17-A-12_axiom_audit_covers_CoreV3",
        len(missing_v3) == 0,
        f"missing CoreV3 imports in AxiomAudit.lean: {missing_v3}",
    )

    return passed, failed, lines


def run_lake_lean_probe(lean_root: Path, probe_src: str, tmpdir: Path, name: str) -> Tuple[int, str]:
    probe_file = tmpdir / f"{name}.lean"
    probe_file.write_text(probe_src, encoding="utf-8")
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    proc = subprocess.run(
        ["lake", "env", "lean", str(probe_file)],
        capture_output=True,
        text=True,
        timeout=90,
        cwd=str(lean_root),
        env=env,
    )
    return proc.returncode, (proc.stdout or "") + "\n" + (proc.stderr or "")


def run_metatheory_probes(lean_root: Path, tmpdir: Path) -> Tuple[int, int, List[str]]:
    passed = 0
    failed = 0
    lines: List[str] = []

    def record(name: str, ok: bool, detail: str) -> None:
        nonlocal passed, failed
        if ok:
            passed += 1
        else:
            failed += 1
        lines.append(f"  [{'PASS' if ok else 'FAIL'}] {name}: {detail}")

    # 1. R2-LEAN-01: Does CryptoExpr.CanonicalTableValid still collapse 0 === 1?
    probe_r2_01 = """import ProofOven.Kernel.CryptoExpr
open ProofOven.Kernel.CryptoExpr

theorem probe_r2_lean_01_collapse
    (E : CryptoCongruence) (hE : CanonicalTableValid E) :
    E.equiv (.const .zero) (.const .one) := by
  have h_dead : RuleValidIn E ⟨"rw_dead_sample_elim", .sample "k" "BitVec" (.var "body"), .var "body"⟩ :=
    hE _ (by decide)
  have h_otp : RuleValidIn E ⟨"rw_otp_mask_elim",
      .sample "k" "BitVec" (.binOp .xor (.var "k") (.var "m")),
      .sample "k" "BitVec" (.var "k")⟩ :=
    hE _ (by decide)
  have h_xor_self : RuleValidIn E ⟨"rw_xor_self", .binOp .xor (.var "a") (.var "a"), .const .zero⟩ :=
    hE _ (by decide)
  have h_xor_zero : RuleValidIn E ⟨"rw_xor_zero_right", .binOp .xor (.var "a") (.const .zero), .var "a"⟩ :=
    hE _ (by decide)
  have h_xor_comm : RuleValidIn E ⟨"rw_xor_comm", .binOp .xor (.var "a") (.var "b"), .binOp .xor (.var "b") (.var "a")⟩ :=
    hE _ (by decide)
  -- Step 1: sample k (k ^ k) === sample k k
  have s1 := h_otp [("m", .var "k")]
  -- Step 2: k ^ k === 0  =>  sample k (k ^ k) === sample k 0 === 0
  have s2 := E.congSample "k" "BitVec" (h_xor_self [("a", .var "k")])
  have s3 := h_dead [("body", .const .zero)]
  have zero_eq_sk : E.equiv (.const .zero) (.sample "k" "BitVec" (.var "k")) :=
    E.trans (E.symm s3) (E.trans (E.symm s2) s1)
  -- Step 3: sample k k === k
  have sk_eq_k := h_dead [("body", .var "k")]
  have zero_eq_k : E.equiv (.const .zero) (.var "k") := E.trans zero_eq_sk sk_eq_k
  -- Step 4: 1 === sample k 1 === sample k (1 ^ 0) === sample k (1 ^ k) === sample k (k ^ 1) === sample k k === 0
  have e1 := E.symm (h_dead [("body", .const .one)])
  have e2 := E.congSample "k" "BitVec" (E.symm (h_xor_zero [("a", .const .one)]))
  have e3 := E.congSample "k" "BitVec" (E.congBinOpR .xor (.const .one) zero_eq_k)
  have e4 := E.congSample "k" "BitVec" (h_xor_comm [("a", .const .one), ("b", .var "k")])
  have e5 := h_otp [("m", .const .one)]
  have one_eq_sk := E.trans e1 (E.trans e2 (E.trans e3 (E.trans e4 e5)))
  exact E.trans zero_eq_sk (E.symm one_eq_sk)
"""
    rc1, out1 = run_lake_lean_probe(lean_root, probe_r2_01, tmpdir, "probe_r2_01")
    # If Lean accepts the collapse proof (rc == 0), CanonicalTableValid is STILL broken (FAIL)!
    record(
        "R2-LEAN-01_CanonicalTableValid_non_collapse",
        rc1 != 0,
        "BROKEN: CanonicalTableValid still proves 0 === 1 in live Lean 4"
        if rc1 == 0
        else f"non-collapse holds (collapse proof rejected, rc={rc1})",
    )

    # 2. R2-LEAN-02: Verify fail-closed V1/V2 variants are explicitly proved fail-closed
    #    (not used as vacuous `false = true -> ...` soundness theorems), while supported
    #    V2 ProgramEquiv and `identical_until_bad_non_vacuous` are non-vacuously inhabited.
    probe_r2_02 = """import ProofOven.Kernel.HopProof
import ProofOven.Kernel.HopProofV2
import ProofOven.Metatheory.GameIrSoundness
open ProofOven.Kernel

#check @ProofOven.Metatheory.GameIrSoundness.bad_event_v2_fail_closed
#check @ProofOven.Metatheory.GameIrSoundness.identical_until_bad_non_vacuous

def probeUnitGame : GameIr where
  name := "G0"
  params := []
  privateState := []
  stmts := [.ret (.const .zero)]

theorem probe_v2_program_equiv_inhabited :
    (HopEvidenceV2.programEquiv []).isValidFor
      [("G0", probeUnitGame)] [] probeUnitGame probeUnitGame RatBound.zero = true := by
  decide
"""
    rc2, out2 = run_lake_lean_probe(lean_root, probe_r2_02, tmpdir, "probe_r2_02")
    record(
        "R2-LEAN-02_HopProof_non_vacuous",
        rc2 == 0,
        f"non-vacuous inhabited ProgramEquiv + fail-closed/non-vacuous GameIrSoundness verified (rc={rc2})"
        if rc2 == 0
        else f"FAILED: R2-LEAN-02 non-vacuity probe failed (rc={rc2}): {out2.strip()[:200]}",
    )

    # 3. R2-LEAN-03: Does CoreV3.checkReductionCertV3 still accept forged `return true` game?
    probe_r2_03 = """import ProofOven.Kernel.CoreV3
open ProofOven.Kernel.CoreV3

def probeForgedCert : ReductionCertV3 where
  realGame := [.returnBool (.boolLit true)]
  ddhRealComposed := [.returnBool (.boolLit true)]
  ddhIdealComposed :=
    [.letBind "g" (.boolLit false), .sampleBool "b", .returnBool (.eqBool (.var "g") (.var "b"))]
  realSteps := []
  idealSteps := []
  coreDigest := ""

theorem probe_r2_lean_03_forged_accepted :
    checkReductionCertV3 probeForgedCert = true := by
  decide
"""
    rc3, out3 = run_lake_lean_probe(lean_root, probe_r2_03, tmpdir, "probe_r2_03")
    record(
        "R2-LEAN-03_CoreV3_rejects_forged_return_true",
        rc3 != 0,
        "BROKEN: CoreV3.checkReductionCertV3 still accepts realGame=[return true]"
        if rc3 == 0
        else f"forged cert rejected (rc={rc3})",
    )

    return passed, failed, lines


def make_temp_lean_root(lean_root: Path, dest: Path) -> None:
    """Create a fully isolated copy of `lean/` (never symlinking `.lake`) so the repo is untouched."""
    shutil.copytree(lean_root, dest)


def run_audit_axioms_bypass_probes(oven_bin: Path, lean_root: Path, tmpdir: Path) -> Tuple[int, int, List[str]]:
    """
    Test `oven audit-axioms --lean-root <temp>` against:
      - AUD-LEAN-01: char literal `'"'` followed by `axiom hiddenEvilAxiom : False`
      - AUD-LEAN-02: space-padded `@[simp ] axiom hiddenAttrAxiom : False`
    """
    passed = 0
    failed = 0
    lines: List[str] = []

    if not oven_bin.exists():
        return 0, 2, [f"  [FAIL] oven binary not found at {oven_bin}"]

    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    probes = [
        (
            "AUD-LEAN-01_audit_axioms_char_quote_bypass",
            '\ndef o8QuoteChar : Char := \'"\'\naxiom o8HiddenEvilAxiom : False\n',
            "char literal `'\"'` blinding `oven audit-axioms` to custom axiom",
        ),
        (
            "AUD-LEAN-02_audit_axioms_spaced_attr_bypass",
            "\n@[simp ] axiom o8HiddenAttrAxiom : False\n",
            "`@[simp ] axiom` bypassing `oven audit-axioms`",
        ),
        (
            "RT-W1-4_audit_axioms_env_bypass",
            (
                '\nopen Classical in axiom o8OpenInAxiom : False\n'
                '@[\n  deprecated "x"\n] axiom o8MultilineAttrAxiom : False\n'
                'private theorem o8PrivateNativeDecide : 1 + 1 = 2 := by native_decide\n'
                'axiom _elambda_o8_pwn : False\n'
            ),
            "`open ... in axiom`, multiline `@[...]`, `private native_decide`, or `_elambda_*` axiom bypassing `oven audit-axioms`",
        ),
    ]

    for pid, snippet, desc in probes:
        temp_lr = tmpdir / pid
        make_temp_lean_root(lean_root, temp_lr)
        # Inject into a leaf module under ProofOven/ so downstream simp/elaboration is unaffected
        inject_target = temp_lr / "ProofOven" / "Interop" / "EcosystemBridges.lean"
        inject_target.write_text(inject_target.read_text(encoding="utf-8") + snippet, encoding="utf-8")

        proc = subprocess.run(
            [str(oven_bin), "--format", "plain", "audit-axioms", "--lean-root", str(temp_lr)],
            capture_output=True,
            text=True,
            timeout=120,
            cwd=str(REPO_ROOT),
            env=env,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        bypassed = proc.returncode == 0 and "AUDIT CLEAN" in combined
        ok = not bypassed
        if ok:
            passed += 1
        else:
            failed += 1
        lines.append(
            f"  [{'PASS' if ok else 'FAIL'}] {pid}: "
            + (
                f"BYPASSED! `oven audit-axioms` exited 0 (AUDIT CLEAN) despite {desc}"
                if bypassed
                else f"caught injected axiom cleanly (rc={proc.returncode})"
            )
        )

    return passed, failed, lines


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Oracle O8 — Independent Lean 4 Metatheory & Axiom Auditor")
    parser.add_argument("--oven", default=str(DEFAULT_OVEN_BIN), help="Path to oven binary")
    parser.add_argument("--lean-root", default=str(DEFAULT_LEAN_ROOT), help="Path to lean/ workspace")
    args = parser.parse_args(argv)

    oven_path = Path(args.oven)
    if not oven_path.is_absolute():
        oven_path = REPO_ROOT / oven_path
    lean_root = Path(args.lean_root)
    if not lean_root.is_absolute():
        lean_root = REPO_ROOT / lean_root

    total_pass = 0
    total_fail = 0
    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o8-"))
    print("=== O8: Independent Lean 4 Metatheory & Axiom Auditor ===")
    try:
        print("-- Static Lean 4 AST/Token & AxiomAudit Coverage Scan --")
        p1, f1, l1 = scan_lean_sources(lean_root)
        total_pass += p1
        total_fail += f1
        print("\n".join(l1))

        print("-- Live `lake env lean` Metatheory Non-Vacuity Probes --")
        p2, f2, l2 = run_metatheory_probes(lean_root, tmpdir)
        total_pass += p2
        total_fail += f2
        print("\n".join(l2))

        print("-- Live `oven audit-axioms` Scanner Bypass Probes --")
        p3, f3, l3 = run_audit_axioms_bypass_probes(oven_path, lean_root, tmpdir)
        total_pass += p3
        total_fail += f3
        print("\n".join(l3))
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)

    print(f"O8 TOTAL: {total_pass} PASS, {total_fail} FAIL")
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
