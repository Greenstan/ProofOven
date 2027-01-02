#!/usr/bin/env python3
"""
Oracle O6 — Generic Verifier Mutation Testing Harness (ProofOven Spec 17)

Reusable runner that injects targeted Rust/Lean code mutants inside an isolated
temporary copy/worktree (NEVER touching the main repository), runs a specified
build + oracle command to measure exact kill rate, reverts each mutant cleanly,
and removes its temporary workspace on exit.

Replaces ProofOven's broken self-referential `oven mutate --suite soundness`
(`DEEP-AUX-15`).

Modes:
  - `--self-test`: dry-run self-validation copying 5 real security-critical
    Rust/Lean verifier source files into a temporary directory, applying 5
    realistic security mutants, running a deterministic dry-run oracle verifying
    both KILLED and SURVIVED classification, reverting byte-for-byte, and
    reporting exact kill rate (never runs `cargo build` or `lake build`).
  - `--mutants <spec.json> --oracle-cmd "<cmd>" [--build-cmd "<cmd>"]`:
    runs a user-defined mutant suite inside an isolated temporary worktree copy.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]


@dataclass(frozen=True)
class MutantSpec:
    mutant_id: str
    rel_path: str
    target: str
    replacement: str
    description: str
    oracle_cmd: Optional[str] = None


@dataclass(frozen=True)
class MutantResult:
    mutant_id: str
    rel_path: str
    status: str  # KILLED | SURVIVED | BUILD_ERROR | APPLY_ERROR | TIMEOUT
    detail: str
    diff_preview: str


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def apply_mutant_in_place(file_path: Path, target: str, replacement: str) -> Tuple[bool, str, str]:
    """
    Apply a single unique substring replacement to `file_path` inside the isolated
    workspace. Returns `(ok, message, unified_diff_preview)`.
    """
    original = file_path.read_text(encoding="utf-8")
    count = original.count(target)
    if count != 1:
        return False, f"expected 1 match for target snippet, found {count}", ""
    mutated = original.replace(target, replacement, 1)
    file_path.write_text(mutated, encoding="utf-8")
    diff_lines = list(
        difflib.unified_diff(
            original.splitlines(),
            mutated.splitlines(),
            fromfile=f"a/{file_path.name}",
            tofile=f"b/{file_path.name}",
            lineterm="",
            n=1,
        )
    )
    preview = " | ".join(diff_lines[2:8])
    return True, "applied", preview


def run_mutation_campaign(
    mutants: List[MutantSpec],
    workspace_dir: Path,
    evaluator: Callable[[MutantSpec, Path], Tuple[str, str]],
) -> Tuple[List[MutantResult], bool]:
    """
    Apply each mutant inside `workspace_dir`, invoke `evaluator(mutant, workspace_dir)`,
    revert the file, and verify byte-for-byte restoration via SHA-256.
    Returns `(results, all_reverts_clean)`.
    """
    results: List[MutantResult] = []
    all_reverts_clean = True

    for m in mutants:
        target_file = workspace_dir / m.rel_path
        if not target_file.exists():
            results.append(
                MutantResult(m.mutant_id, m.rel_path, "APPLY_ERROR", f"file missing: {m.rel_path}", "")
            )
            continue

        orig_bytes = target_file.read_bytes()
        orig_hash = sha256_bytes(orig_bytes)
        try:
            ok, msg, preview = apply_mutant_in_place(target_file, m.target, m.replacement)
            if not ok:
                results.append(MutantResult(m.mutant_id, m.rel_path, "APPLY_ERROR", msg, ""))
                continue

            status, detail = evaluator(m, workspace_dir)
            results.append(MutantResult(m.mutant_id, m.rel_path, status, detail, preview))
        finally:
            target_file.write_bytes(orig_bytes)
            if sha256_bytes(target_file.read_bytes()) != orig_hash:
                all_reverts_clean = False

    return results, all_reverts_clean


def build_selftest_mutants() -> List[MutantSpec]:
    """5 real security-critical verifier mutants targeting existing Rust & Lean files."""
    return [
        MutantSpec(
            mutant_id="MUT-O6-01-V2-SCHEMA",
            rel_path="compiler/crates/proofoven-certcheck/src/cert_v2.rs",
            target="if cert.schema_version != 2 {",
            replacement="if cert.schema_version == 999 {",
            description="Disable V2 schema_version check",
        ),
        MutantSpec(
            mutant_id="MUT-O6-02-V2-DIGEST",
            rel_path="compiler/crates/proofoven-certcheck/src/cert_v2.rs",
            target="if !is_valid_blake3_hex(&cert.proof_pure_digest) || cert.proof_pure_digest != computed_pure {",
            replacement="if false && !is_valid_blake3_hex(&cert.proof_pure_digest) {",
            description="Drop proof_pure_digest equality check",
        ),
        MutantSpec(
            mutant_id="MUT-O6-03-V2-PRBAD-LE",
            rel_path="compiler/crates/proofoven-certcheck/src/hop_v2/pr_bad.rs",
            target="if RatBound::of_rat(min_rat.clone()).le_bound(claimed) {",
            replacement="if true || RatBound::of_rat(min_rat.clone()).le_bound(claimed) {",
            description="Drop PrBadProof min_rat <= claimed check",
        ),
        MutantSpec(
            mutant_id="MUT-O6-04-CORRECT-LIMIT",
            rel_path="compiler/crates/proofoven-certcheck/src/core_v3_correct/types.rs",
            target="pub const MAX_CORRECT_LIST_LEN: u64 = 10_000;",
            replacement="pub const MAX_CORRECT_LIST_LEN: u64 = 100_000_000;",
            description="Relax list_cartesian bound guard",
        ),
        MutantSpec(
            mutant_id="MUT-O6-05-LEAN-AXIOM-AUDIT",
            rel_path="lean/ProofOven/Metatheory/AxiomAudit.lean",
            target="let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
            replacement="let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]",
            description="Allow sorryAx in Lean AxiomAudit allowlist",
        ),
    ]


def run_self_test() -> int:
    """
    Dry-run self-validation:
      1. Copies the target files into an isolated `/tmp/po-c3-o6-*` directory.
      2. Verifies every mutant applies cleanly with unique match == 1.
      3. Exercises a deterministic dry-run oracle that kills 4/5 mutants and
         deliberately lets 1/5 survive to verify exact kill-rate reporting.
      4. Verifies byte-for-byte revert & untouched main repository.
    """
    mutants = build_selftest_mutants()
    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o6-"))
    print("=== O6: Generic Verifier Mutation Harness (--self-test dry-run) ===")
    try:
        # Copy only the target files into the isolated workspace preserving repo-relative layout
        unique_paths = sorted({m.rel_path for m in mutants})
        repo_hashes_before: Dict[str, str] = {}
        for rel in unique_paths:
            src = REPO_ROOT / rel
            if not src.exists():
                print(f"  [FAIL] missing source file in repo: {rel}")
                return 1
            repo_hashes_before[rel] = sha256_bytes(src.read_bytes())
            dst = tmpdir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)

        def dry_run_oracle(m: MutantSpec, ws: Path) -> Tuple[str, str]:
            content = (ws / m.rel_path).read_text(encoding="utf-8")
            # Confirm mutation actually landed on disk
            if m.replacement not in content:
                return "APPLY_ERROR", "replacement text not found after write"
            # Simulate realistic oracle detecting 4/5 mutants and missing 1/5 (MUT-O6-04)
            if m.mutant_id == "MUT-O6-04-CORRECT-LIMIT":
                return "SURVIVED", "dry-run oracle simulated missed mutant (verifies SURVIVED path)"
            return "KILLED", "dry-run oracle detected security check removal"

        results, reverts_clean = run_mutation_campaign(mutants, tmpdir, dry_run_oracle)

        # Verify main repo files are 100% untouched
        repo_untouched = all(
            sha256_bytes((REPO_ROOT / rel).read_bytes()) == h
            for rel, h in repo_hashes_before.items()
        )

        killed = sum(1 for r in results if r.status == "KILLED")
        survived = sum(1 for r in results if r.status == "SURVIVED")
        apply_err = sum(1 for r in results if r.status == "APPLY_ERROR")
        total = len(results)
        kill_rate = (100.0 * killed / total) if total else 0.0

        for r in results:
            print(f"  [{r.status}] {r.mutant_id} ({r.rel_path}): {r.detail}")

        checks = [
            ("all_mutants_applied", apply_err == 0, f"apply_errors={apply_err}"),
            ("killed_count_accurate", killed == 4, f"killed={killed}/5"),
            ("survived_count_accurate", survived == 1, f"survived={survived}/5"),
            ("kill_rate_exact", abs(kill_rate - 80.0) < 1e-9, f"kill_rate={kill_rate:.1f}%"),
            ("reverts_byte_identical", reverts_clean, f"reverts_clean={reverts_clean}"),
            ("main_repo_untouched", repo_untouched, f"repo_untouched={repo_untouched}"),
        ]

        passed = 0
        failed = 0
        print("-- Harness Integrity Checks --")
        for name, ok, detail in checks:
            if ok:
                passed += 1
            else:
                failed += 1
            print(f"  [{'PASS' if ok else 'FAIL'}] {name}: {detail}")

        print(f"O6 SELF-TEST TOTAL: {passed} PASS, {failed} FAIL (dry-run kill rate: {killed}/{total} = {kill_rate:.1f}%)")
        return 0 if failed == 0 else 1
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)


def run_live_campaign(
    mutants_json: Path,
    oracle_cmd: Optional[str],
    build_cmd: Optional[str],
    min_kill_rate: float,
    target_dir: Optional[Path] = None,
    from_working_tree: bool = False,
) -> int:
    """Run a real mutation campaign inside an isolated git worktree / temp copy."""
    raw = json.loads(mutants_json.read_text(encoding="utf-8"))
    mutants = [
        MutantSpec(
            mutant_id=item["id"],
            rel_path=item["file"],
            target=item["target"],
            replacement=item["replacement"],
            description=item.get("description", ""),
            oracle_cmd=item.get("oracle_cmd"),
        )
        for item in raw
    ]

    missing_oracle = [m.mutant_id for m in mutants if not (m.oracle_cmd or oracle_cmd)]
    if missing_oracle:
        print(
            "[FAIL] no oracle command configured (pass --oracle-cmd or set per-mutant "
            f"`oracle_cmd`) for: {', '.join(missing_oracle)}"
        )
        return 1

    env = os.environ.copy()
    if target_dir is not None:
        resolved_target_dir = target_dir.expanduser().resolve()
        resolved_target_dir.mkdir(parents=True, exist_ok=True)
        env["CARGO_TARGET_DIR"] = str(resolved_target_dir)

    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o6-wt-"))
    wt_added = False
    print(f"=== O6: Verifier Mutation Campaign ({len(mutants)} mutants) ===")
    try:
        # Create a detached git worktree so the main working tree is never touched
        wt_proc = subprocess.run(
            ["git", "worktree", "add", "--detach", str(tmpdir), "HEAD"],
            capture_output=True,
            text=True,
            cwd=str(REPO_ROOT),
        )
        if wt_proc.returncode == 0:
            wt_added = True
            ws = tmpdir
            if from_working_tree:
                st = subprocess.run(
                    ["git", "status", "--porcelain", "-z", "--", "compiler"],
                    capture_output=True,
                    cwd=str(REPO_ROOT),
                )
                if st.returncode != 0:
                    print(f"[FAIL] git status failed (rc={st.returncode}) with --from-working-tree")
                    return 1
                entries = st.stdout.split(b"\x00")
                i = 0
                while i < len(entries):
                    ent = entries[i]
                    i += 1
                    if len(ent) < 4:
                        continue
                    status_code = ent[:2].decode("ascii", errors="ignore")
                    rel = ent[3:].decode("utf-8", errors="ignore")
                    if status_code.startswith("R") or status_code.startswith("C"):
                        old_rel = (
                            entries[i].decode("utf-8", errors="ignore")
                            if i < len(entries)
                            else None
                        )
                        i += 1
                        if status_code.startswith("R") and old_rel:
                            (ws / old_rel).unlink(missing_ok=True)
                    src = REPO_ROOT / rel
                    dst = ws / rel
                    if "D" in status_code and not src.exists():
                        dst.unlink(missing_ok=True)
                    elif src.is_file():
                        dst.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(src, dst)
        else:
            # Fallback: copy only the targeted files if git worktree is unavailable
            ws = tmpdir
            for m in mutants:
                src = REPO_ROOT / m.rel_path
                dst = ws / m.rel_path
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)

        def live_eval(m: MutantSpec, workdir: Path) -> Tuple[str, str]:
            cmd = m.oracle_cmd or oracle_cmd
            if not cmd:
                return "APPLY_ERROR", f"no oracle_cmd configured for {m.mutant_id}"
            if build_cmd:
                try:
                    b = subprocess.run(
                        build_cmd,
                        shell=True,
                        cwd=str(workdir),
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=600,
                    )
                except subprocess.TimeoutExpired:
                    return "TIMEOUT", "build timed out after 600s"
                if b.returncode != 0:
                    return "BUILD_ERROR", f"build failed rc={b.returncode}"
            try:
                o = subprocess.run(
                    cmd,
                    shell=True,
                    cwd=str(workdir),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=300,
                )
            except subprocess.TimeoutExpired:
                return "TIMEOUT", "oracle timed out after 300s"
            if o.returncode != 0:
                return "KILLED", f"oracle failed rc={o.returncode}"
            return "SURVIVED", "oracle exited 0 despite mutant"

        results, reverts_clean = run_mutation_campaign(mutants, ws, live_eval)
        killed = sum(1 for r in results if r.status == "KILLED")
        evaluated = sum(1 for r in results if r.status in ("KILLED", "SURVIVED"))
        non_evaluated = sum(1 for r in results if r.status not in ("KILLED", "SURVIVED"))
        total = len(results)
        kill_rate = (100.0 * killed / evaluated) if evaluated else 0.0
        for r in results:
            print(f"  [{r.status}] {r.mutant_id} ({r.rel_path}): {r.detail}")
        print(
            f"O6 CAMPAIGN TOTAL: killed={killed}/{total} (evaluated={evaluated}, "
            f"non_evaluated={non_evaluated}, rate={kill_rate:.1f}%), "
            f"target>={min_kill_rate:.1f}%, reverts_clean={reverts_clean}"
        )
        return (
            0
            if (
                reverts_clean
                and total > 0
                and non_evaluated == 0
                and kill_rate >= min_kill_rate
            )
            else 1
        )
    finally:
        if wt_added:
            subprocess.run(
                ["git", "worktree", "remove", "--force", str(tmpdir)],
                capture_output=True,
                text=True,
                cwd=str(REPO_ROOT),
            )
        shutil.rmtree(tmpdir, ignore_errors=True)


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Oracle O6 — Verifier Mutation Testing Harness")
    parser.add_argument("--self-test", action="store_true", help="Run isolated dry-run self-validation")
    parser.add_argument("--mutants", type=str, help="Path to JSON list of mutant specs")
    parser.add_argument(
        "--oracle-cmd",
        type=str,
        default=None,
        help="Default oracle shell command executed in worktree (optional if every mutant sets oracle_cmd)",
    )
    parser.add_argument("--build-cmd", type=str, default=None, help="Optional build command per mutant")
    parser.add_argument(
        "--target-dir",
        type=str,
        default=None,
        help="Optional CARGO_TARGET_DIR shared across build and oracle subprocesses",
    )
    parser.add_argument(
        "--from-working-tree",
        action="store_true",
        help="Overlay modified/untracked files under compiler/ from the working tree into the detached worktree",
    )
    parser.add_argument("--min-kill-rate", type=float, default=90.0, help="Minimum required kill rate (%%)")
    args = parser.parse_args(argv)

    if args.self_test or not args.mutants:
        return run_self_test()

    mpath = Path(args.mutants)
    if not mpath.is_absolute():
        mpath = REPO_ROOT / mpath
    target_dir = Path(args.target_dir) if args.target_dir else None
    return run_live_campaign(
        mpath,
        args.oracle_cmd,
        args.build_cmd,
        args.min_kill_rate,
        target_dir,
        args.from_working_tree,
    )


if __name__ == "__main__":
    sys.exit(main())
