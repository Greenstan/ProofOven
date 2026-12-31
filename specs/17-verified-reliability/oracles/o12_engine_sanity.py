#!/usr/bin/env python3
"""
Oracle O12 — Engine Status-Mapping & Sanity Test Suite (ProofOven Spec 17)

Implements the exact fail-closed §1.1 status parsers specified in
`specs/17-verified-reliability/models/status_vocabulary.md` for:
  1. Tamarin Prover (1.12.0)
  2. ProVerif (2.05)
  3. CryptoVerif (>= 2.10)
  4. Lean 4 (v4.16.0)
  5. EasyCrypt (r2026.05+)
  6. SMT-LIB 2.6 (Z3 / cvc5 / Alt-Ergo SMT2)

Enforces all fail-closed invariants:
  - Exit code 0 is NEVER sufficient for PROVED; non-zero ALWAYS blocks PROVED.
  - 1-to-1 obligation accounting (missing or duplicate obligations fail closed).
  - Unrecognized, truncated, warning-tainted, or vacuous outputs fail closed.
  - Runs 30 unit tests against captured/verbatim status strings PLUS 5 live
    Z3 SMT-LIB 2.6 sanity checks using installed `z3`.
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Set, Tuple

STANDARD_LEAN_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_LEAN_COMPILER_AXIOMS: Set[str] = {
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
}


@dataclass(frozen=True)
class EngineVerdict:
    status: str  # PROVED | CANDIDATE_BURNT | ADMITTED | UNKNOWN | MODEL_ILLFORMED | UNSUPPORTED
    detail: str


# ---------------------------------------------------------------------------
# 1. Tamarin Prover fail-closed parser
# ---------------------------------------------------------------------------

RE_TAMARIN_LEMMA = re.compile(
    r"^\s*([A-Za-z0-9_]+)\s+\((all-traces|exists-trace)\):\s+"
    r"(verified|falsified - found trace|falsified - no trace found|analysis incomplete)"
    r"(?:\s+\(\d+\s+steps?\))?\s*$"
)
RE_TAMARIN_OBS = re.compile(
    r"^\s*(?:DiffLemma:\s+)?Observational_equivalence\s*:\s+"
    r"(verified|falsified - found trace|analysis incomplete)"
    r"(?:\s+\(\d+\s+steps?\))?\s*$"
)


def parse_tamarin_status(
    stdout: str,
    stderr: str,
    returncode: int,
    expected_lemmas: List[str],
    sanity_lemmas: Optional[List[str]] = None,
) -> EngineVerdict:
    sanity_lemmas = sanity_lemmas or []
    combined = stdout + "\n" + stderr

    if (
        "WARNING:" in combined
        or "wellformedness checks failed" in combined
        or "wellformedness check failed" in combined
        or "The analysis results might be wrong!" in combined
    ):
        return EngineVerdict("MODEL_ILLFORMED", "Tamarin wellformedness warning")
    if returncode != 0:
        low = combined.lower()
        if "parse error" in low or "syntax" in low or "unexpected " in low or "line " in low:
            return EngineVerdict("MODEL_ILLFORMED", f"Tamarin parse error (rc={returncode})")
        return EngineVerdict("UNKNOWN", f"Tamarin non-zero exit rc={returncode}")
    if "summary of summaries:" not in stdout:
        return EngineVerdict("UNKNOWN", "Tamarin output truncated (missing summary of summaries)")

    summary_part = stdout.split("summary of summaries:", 1)[1]
    parsed: Dict[str, Tuple[str, str]] = {}
    for line in summary_part.splitlines():
        m = RE_TAMARIN_LEMMA.match(line)
        if m:
            name, quant, outcome = m.group(1), m.group(2), m.group(3)
            if name in parsed:
                return EngineVerdict("UNKNOWN", f"duplicate lemma {name}")
            parsed[name] = (quant, outcome)
            continue
        m_obs = RE_TAMARIN_OBS.match(line)
        if m_obs:
            parsed["Observational_equivalence"] = ("diff", m_obs.group(1))

    # Sanity exists-trace lemmas MUST be verified; falsified - no trace found => MODEL_ILLFORMED
    for sl in sanity_lemmas:
        if sl not in parsed:
            return EngineVerdict("UNKNOWN", f"missing sanity lemma {sl}")
        quant, outcome = parsed[sl]
        if outcome == "falsified - no trace found":
            return EngineVerdict("MODEL_ILLFORMED", f"vacuous sanity lemma {sl} (no trace found)")
        if outcome != "verified":
            return EngineVerdict("UNKNOWN", f"sanity lemma {sl} not verified: {outcome}")

    if not expected_lemmas:
        return EngineVerdict("UNKNOWN", "no expected lemmas specified")

    has_falsified = False
    for lem in expected_lemmas:
        if lem not in parsed:
            return EngineVerdict("UNKNOWN", f"missing expected lemma {lem}")
        quant, outcome = parsed[lem]
        if outcome == "analysis incomplete":
            return EngineVerdict("UNKNOWN", f"INCONCLUSIVE(analysis incomplete) on {lem}")
        if outcome == "falsified - found trace":
            if quant == "diff":
                return EngineVerdict("UNKNOWN", f"diff falsified (requires observational replay): {lem}")
            has_falsified = True
        elif outcome == "falsified - no trace found":
            return EngineVerdict("MODEL_ILLFORMED", f"no trace found for {lem}")
        elif outcome != "verified":
            return EngineVerdict("UNKNOWN", f"unrecognized outcome {outcome!r} for {lem}")

    if has_falsified:
        return EngineVerdict("CANDIDATE_BURNT", "all-traces falsified with concrete trace (replay required)")
    return EngineVerdict("PROVED", f"verified {len(expected_lemmas)} lemma(s) + {len(sanity_lemmas)} sanity")


# ---------------------------------------------------------------------------
# 2. ProVerif fail-closed parser
# ---------------------------------------------------------------------------

RE_PV_RESULT = re.compile(
    r"^\s*(?:RESULT|Query)\s+(.+?)\s+(is true|is false|cannot be proved)\.\s*$"
)


def parse_proverif_status(
    stdout: str,
    stderr: str,
    returncode: int,
    expected_queries: List[str],
    reachability_queries: Optional[List[str]] = None,
    has_unverified_axioms: bool = False,
) -> EngineVerdict:
    reachability_queries = reachability_queries or []
    combined = stdout + "\n" + stderr

    if "Syntax error" in combined or "Error:" in combined:
        return EngineVerdict("MODEL_ILLFORMED", "ProVerif syntax/model error")
    if re.search(r"(?m)^Warning:", combined):
        return EngineVerdict("MODEL_ILLFORMED", "ProVerif non-allowlisted warning")
    if returncode != 0:
        return EngineVerdict("UNKNOWN", f"ProVerif non-zero exit rc={returncode}")
    if has_unverified_axioms:
        return EngineVerdict("ADMITTED", "ProVerif unverified axiom(s) present")

    # Prefer Verification summary block if present
    scan_text = stdout.split("Verification summary:", 1)[1] if "Verification summary:" in stdout else stdout
    outcomes: Dict[str, str] = {}
    for line in scan_text.splitlines():
        m = RE_PV_RESULT.match(line)
        if m:
            q_name, res = m.group(1).strip(), m.group(2)
            outcomes[q_name] = res

    # Reachability sanity queries: `event(reached)` must be `is false.` (reachable!)
    for rq in reachability_queries:
        if rq not in outcomes:
            return EngineVerdict("UNKNOWN", f"missing reachability query {rq}")
        if outcomes[rq] != "is false":
            return EngineVerdict("MODEL_ILLFORMED", f"unreachable sanity check {rq}: {outcomes[rq]}")

    if not expected_queries:
        return EngineVerdict("UNKNOWN", "no expected ProVerif queries")

    has_false = False
    for q in expected_queries:
        if q not in outcomes:
            return EngineVerdict("UNKNOWN", f"missing query result for {q}")
        res = outcomes[q]
        if res == "cannot be proved":
            return EngineVerdict("UNKNOWN", f"NO-PROOF: {q} cannot be proved")
        if res == "is false":
            has_false = True
        elif res != "is true":
            return EngineVerdict("UNKNOWN", f"unrecognized result {res!r}")

    if has_false:
        return EngineVerdict("CANDIDATE_BURNT", "ProVerif reconstructed attack trace (replay required)")
    return EngineVerdict("PROVED", f"ProVerif proved {len(expected_queries)} query(ies)")


# ---------------------------------------------------------------------------
# 3. CryptoVerif fail-closed parser
# ---------------------------------------------------------------------------

RE_CV_PROVED = re.compile(r"^\s*RESULT Proved\s+(.+?)\s+up to probability\s+(.+?)\s*$")
RE_CV_COULD_NOT = re.compile(r"^\s*RESULT Could not prove\s+(.+?)\s*$")


def parse_cryptoverif_status(
    stdout: str,
    stderr: str,
    returncode: int,
    expected_queries: List[str],
) -> EngineVerdict:
    combined = stdout + "\n" + stderr
    if "Error:" in combined:
        return EngineVerdict("MODEL_ILLFORMED", "CryptoVerif syntax/model error")
    if returncode != 0:
        return EngineVerdict("UNKNOWN", f"CryptoVerif non-zero exit rc={returncode}")

    proved: Dict[str, str] = {}
    failed: List[str] = []
    for line in stdout.splitlines():
        mp = RE_CV_PROVED.match(line)
        if mp:
            proved[mp.group(1).strip()] = mp.group(2).strip()
            continue
        mf = RE_CV_COULD_NOT.match(line)
        if mf:
            failed.append(mf.group(1).strip())

    if failed:
        return EngineVerdict("UNKNOWN", f"NO-PROOF: Could not prove {failed[0]}")
    if not expected_queries:
        return EngineVerdict("UNKNOWN", "no expected CryptoVerif queries")

    for q in expected_queries:
        if q not in proved:
            return EngineVerdict("UNKNOWN", f"missing CryptoVerif query {q}")

    return EngineVerdict("PROVED", f"CryptoVerif proved {len(expected_queries)} query(ies)")


# ---------------------------------------------------------------------------
# 4. Lean 4 fail-closed parser
# ---------------------------------------------------------------------------

RE_LEAN_NO_AXIOMS = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
RE_LEAN_AXIOMS = re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$")


def parse_lean4_status(
    stdout: str,
    stderr: str,
    returncode: int,
    expected_decl: str,
    allowed_extra_axioms: Optional[Set[str]] = None,
) -> EngineVerdict:
    allowed = set(STANDARD_LEAN_AXIOMS) | (allowed_extra_axioms or set())
    combined = stdout + "\n" + stderr

    if "(deterministic) timeout" in combined or "maximum number of heartbeats" in combined:
        return EngineVerdict("UNKNOWN", "INCONCLUSIVE(timeout)")
    if "declaration uses 'sorry'" in combined or "depends on the 'sorry' axiom" in combined:
        return EngineVerdict("ADMITTED", "ADMITTED(sorryAx) via warning/eval")
    if returncode != 0 or re.search(r"(?m)^.*error:", combined):
        return EngineVerdict("UNKNOWN", f"Lean 4 error (rc={returncode})")
    if re.search(r"(?m)^.*warning:", combined):
        return EngineVerdict("UNKNOWN", "Lean 4 warning present (fail-closed)")

    found_decl = False
    used_axioms: Set[str] = set()
    for line in stdout.splitlines():
        s = line.strip()
        m0 = RE_LEAN_NO_AXIOMS.match(s)
        if m0 and m0.group(1) == expected_decl:
            found_decl = True
            used_axioms = set()
            break
        m1 = RE_LEAN_AXIOMS.match(s)
        if m1 and m1.group(1) == expected_decl:
            found_decl = True
            raw = m1.group(2).strip()
            used_axioms = {a.strip() for a in raw.split(",") if a.strip()}
            break

    if not found_decl:
        return EngineVerdict("UNKNOWN", f"missing `#print axioms {expected_decl}` output (S17-A-12)")

    if "sorryAx" in used_axioms:
        return EngineVerdict("ADMITTED", "ADMITTED(sorryAx)")
    compiler_ax = used_axioms & (FORBIDDEN_LEAN_COMPILER_AXIOMS - {"sorryAx"})
    if compiler_ax:
        return EngineVerdict("ADMITTED", f"ADMITTED(native_decide: {sorted(compiler_ax)})")
    unlisted = used_axioms - allowed
    if unlisted:
        return EngineVerdict("ADMITTED", f"ADMITTED(unlisted axioms: {sorted(unlisted)})")

    return EngineVerdict("PROVED", f"Lean 4 verified {expected_decl} with axioms {sorted(used_axioms)}")


# ---------------------------------------------------------------------------
# 5. EasyCrypt fail-closed parser
# ---------------------------------------------------------------------------

RE_EC_ADMIT = re.compile(r"\b(?:admit|admitted)\b")
RE_EC_AXIOM = re.compile(r"(?m)^\s*axiom\s+([A-Za-z0-9_']+)")


def parse_easycrypt_status(
    stdout: str,
    stderr: str,
    returncode: int,
    source_text: str,
    allowed_axioms: Optional[Set[str]] = None,
) -> EngineVerdict:
    allowed_axioms = allowed_axioms or set()
    combined = stdout + "\n" + stderr

    if "[critical] anomaly" in combined:
        return EngineVerdict("UNKNOWN", "INCONCLUSIVE(EasyCrypt critical anomaly)")
    if "cannot prove goal" in combined or "[error-" in combined:
        return EngineVerdict("UNKNOWN", "NO-PROOF: EasyCrypt proof error")
    if "timeout" in combined.lower():
        return EngineVerdict("UNKNOWN", "INCONCLUSIVE(timeout)")
    if returncode != 0:
        return EngineVerdict("UNKNOWN", f"EasyCrypt non-zero exit rc={returncode}")

    # Strip (* ... *) comments before static AST audit
    stripped = re.sub(r"\(\*.*?\*\)", " ", source_text, flags=re.S)
    if RE_EC_ADMIT.search(stripped):
        return EngineVerdict("ADMITTED", "ADMITTED(admit/admitted in EasyCrypt source)")
    declared_axioms = set(RE_EC_AXIOM.findall(stripped))
    unlisted = declared_axioms - allowed_axioms
    if unlisted:
        return EngineVerdict("ADMITTED", f"ADMITTED(uncatalogued EasyCrypt axioms: {sorted(unlisted)})")

    return EngineVerdict("PROVED", "EasyCrypt exit 0 + 0 admits + catalogued axioms only")


# ---------------------------------------------------------------------------
# 6. SMT-LIB 2.6 fail-closed parser
# ---------------------------------------------------------------------------


def parse_smtlib2_status(
    stdout: str,
    stderr: str,
    returncode: int,
    context_consistent: bool = True,
) -> EngineVerdict:
    combined = stdout + "\n" + stderr
    if "(error " in combined or re.search(r"(?m)^\(error\b", combined):
        return EngineVerdict("MODEL_ILLFORMED", "SMT-LIB 2.6 (error ...)")
    if returncode != 0:
        return EngineVerdict("UNKNOWN", f"SMT solver non-zero exit rc={returncode}")

    tokens = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    if not tokens:
        return EngineVerdict("UNKNOWN", "empty SMT solver output")

    first = tokens[0]
    if first == "unsupported":
        return EngineVerdict("UNSUPPORTED", "SMT-LIB 2.6 unsupported")
    if first == "unsat":
        if not context_consistent:
            return EngineVerdict("MODEL_ILLFORMED", "vacuous unsat: inconsistent context Gamma")
        return EngineVerdict("PROVED", "SMT-LIB 2.6 unsat (consistent context)")
    if first == "sat":
        return EngineVerdict("CANDIDATE_BURNT", "SMT-LIB 2.6 sat (counterexample replay required)")
    if first == "unknown":
        reason_text = " ".join(tokens[1:]).lower()
        for r in ("timeout", "canceled", "interrupted"):
            if r in reason_text:
                return EngineVerdict("UNKNOWN", f"INCONCLUSIVE(timeout:{r})")
        for r in ("resourceout", "memout"):
            if r in reason_text:
                return EngineVerdict("UNKNOWN", f"INCONCLUSIVE(budget:{r})")
        return EngineVerdict("UNKNOWN", f"INCONCLUSIVE({reason_text or 'unknown'})")

    return EngineVerdict("UNKNOWN", f"unrecognized SMT output {first!r}")


# ---------------------------------------------------------------------------
# Unit tests (>= 25 tests covering status_vocabulary.md)
# ---------------------------------------------------------------------------


def run_status_parser_unit_tests() -> Tuple[int, int, List[str]]:
    tests: List[Tuple[str, EngineVerdict, str]] = [
        # --- Tamarin (8 tests) ---
        (
            "tamarin_verified_with_sanity",
            parse_tamarin_status(
                "summary of summaries:\n"
                "  analyzed: proto.spthy\n"
                "  exec (exists-trace): verified (5 steps)\n"
                "  secrecy (all-traces): verified (12 steps)\n",
                "",
                0,
                ["secrecy"],
                ["exec"],
            ),
            "PROVED",
        ),
        (
            "tamarin_falsified_exit0_pitfall",
            parse_tamarin_status(
                "summary of summaries:\n"
                "  exec (exists-trace): verified (4 steps)\n"
                "  secrecy (all-traces): falsified - found trace (9 steps)\n",
                "",
                0,
                ["secrecy"],
                ["exec"],
            ),
            "CANDIDATE_BURNT",
        ),
        (
            "tamarin_analysis_incomplete_exit0",
            parse_tamarin_status(
                "summary of summaries:\n"
                "  secrecy (all-traces): analysis incomplete (1 step)\n",
                "",
                0,
                ["secrecy"],
            ),
            "UNKNOWN",
        ),
        (
            "tamarin_warning_exit0_illformed",
            parse_tamarin_status(
                "WARNING: the following wellformedness checks failed!\n"
                "summary of summaries:\n"
                "  secrecy (all-traces): verified (2 steps)\n",
                "",
                0,
                ["secrecy"],
            ),
            "MODEL_ILLFORMED",
        ),
        (
            "tamarin_vacuous_sanity_no_trace",
            parse_tamarin_status(
                "summary of summaries:\n"
                "  exec (exists-trace): falsified - no trace found (1 step)\n"
                "  secrecy (all-traces): verified (1 step)\n",
                "",
                0,
                ["secrecy"],
                ["exec"],
            ),
            "MODEL_ILLFORMED",
        ),
        (
            "tamarin_truncated_output",
            parse_tamarin_status("analyzing proto.spthy...\n", "", 0, ["secrecy"]),
            "UNKNOWN",
        ),
        (
            "tamarin_missing_obligation",
            parse_tamarin_status(
                "summary of summaries:\n  lemma_a (all-traces): verified (3 steps)\n",
                "",
                0,
                ["lemma_a", "lemma_b"],
            ),
            "UNKNOWN",
        ),
        (
            "tamarin_diff_falsified_not_auto_burnt",
            parse_tamarin_status(
                "summary of summaries:\n  Observational_equivalence : falsified - found trace (7 steps)\n",
                "",
                0,
                ["Observational_equivalence"],
            ),
            "UNKNOWN",
        ),
        # --- ProVerif (7 tests) ---
        (
            "proverif_query_true_with_reachability",
            parse_proverif_status(
                "Verification summary:\n"
                "Query not attacker(s[]) is true.\n"
                "Query event(reached) is false.\n",
                "",
                0,
                ["not attacker(s[])"],
                ["event(reached)"],
            ),
            "PROVED",
        ),
        (
            "proverif_query_false_exit0",
            parse_proverif_status(
                "Verification summary:\nQuery not attacker(s[]) is false.\n",
                "",
                0,
                ["not attacker(s[])"],
            ),
            "CANDIDATE_BURNT",
        ),
        (
            "proverif_cannot_be_proved_exit0",
            parse_proverif_status(
                "Verification summary:\nQuery not attacker(s[]) cannot be proved.\n",
                "",
                0,
                ["not attacker(s[])"],
            ),
            "UNKNOWN",
        ),
        (
            "proverif_obs_equiv_true",
            parse_proverif_status(
                "RESULT Observational equivalence is true.\n",
                "",
                0,
                ["Observational equivalence"],
            ),
            "PROVED",
        ),
        (
            "proverif_obs_equiv_cannot_be_proved",
            parse_proverif_status(
                "RESULT Observational equivalence cannot be proved.\n",
                "",
                0,
                ["Observational equivalence"],
            ),
            "UNKNOWN",
        ),
        (
            "proverif_unreachable_sanity_illformed",
            parse_proverif_status(
                "Verification summary:\n"
                "Query not attacker(s[]) is true.\n"
                "Query event(reached) is true.\n",
                "",
                0,
                ["not attacker(s[])"],
                ["event(reached)"],
            ),
            "MODEL_ILLFORMED",
        ),
        (
            "proverif_syntax_error",
            parse_proverif_status("", "Syntax error at line 3\n", 2, ["not attacker(s[])"]),
            "MODEL_ILLFORMED",
        ),
        # --- CryptoVerif (4 tests) ---
        (
            "cryptoverif_proved_secrecy",
            parse_cryptoverif_status(
                "RESULT Proved secrecy of s up to probability 2 * Adv_DDH(time)\n"
                "All queries proved. 0.05s\n",
                "",
                0,
                ["secrecy of s"],
            ),
            "PROVED",
        ),
        (
            "cryptoverif_could_not_prove_exit0",
            parse_cryptoverif_status("RESULT Could not prove secrecy of s\n", "", 0, ["secrecy of s"]),
            "UNKNOWN",
        ),
        (
            "cryptoverif_syntax_error",
            parse_cryptoverif_status("", "Error: syntax error\n", 2, ["secrecy of s"]),
            "MODEL_ILLFORMED",
        ),
        (
            "cryptoverif_missing_query_truncated",
            parse_cryptoverif_status("All queries proved. 0.01s\n", "", 0, ["secrecy of s"]),
            "UNKNOWN",
        ),
        # --- Lean 4 (7 tests) ---
        (
            "lean4_clean_standard_axioms",
            parse_lean4_status(
                "'my_thm' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
                "",
                0,
                "my_thm",
            ),
            "PROVED",
        ),
        (
            "lean4_clean_no_axioms",
            parse_lean4_status("'my_thm' does not depend on any axioms\n", "", 0, "my_thm"),
            "PROVED",
        ),
        (
            "lean4_sorryAx_exit0_pitfall",
            parse_lean4_status(
                "'my_thm' depends on axioms: [propext, sorryAx]\n",
                "",
                0,
                "my_thm",
            ),
            "ADMITTED",
        ),
        (
            "lean4_native_decide_ofReduceBool_exit0",
            parse_lean4_status(
                "'my_thm' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler]\n",
                "",
                0,
                "my_thm",
            ),
            "ADMITTED",
        ),
        (
            "lean4_custom_unlisted_axiom_exit0",
            parse_lean4_status(
                "'my_thm' depends on axioms: [propext, EvilAxiom]\n",
                "",
                0,
                "my_thm",
            ),
            "ADMITTED",
        ),
        (
            "lean4_missing_print_axioms_S17_A_12",
            parse_lean4_status("", "", 0, "my_thm"),
            "UNKNOWN",
        ),
        (
            "lean4_timeout_heartbeats",
            parse_lean4_status("", "error: (deterministic) timeout at whnf\n", 1, "my_thm"),
            "UNKNOWN",
        ),
        # --- EasyCrypt (4 tests) ---
        (
            "easycrypt_clean_proved",
            parse_easycrypt_status("", "", 0, "lemma ok : true. proof. trivial. qed.\n"),
            "PROVED",
        ),
        (
            "easycrypt_admit_exit0_pitfall",
            parse_easycrypt_status("", "", 0, "lemma bad : false. proof. admit. qed.\n"),
            "ADMITTED",
        ),
        (
            "easycrypt_uncatalogued_axiom_exit0",
            parse_easycrypt_status("", "", 0, "axiom bogus : false.\nlemma bad : false. proof. exact bogus. qed.\n"),
            "ADMITTED",
        ),
        (
            "easycrypt_critical_anomaly",
            parse_easycrypt_status("", '[critical] anomaly: File "x.ml", line 1: Assertion failed.\n', 1, ""),
            "UNKNOWN",
        ),
        # --- SMT-LIB 2.6 (6 tests) ---
        (
            "smt_unsat_consistent",
            parse_smtlib2_status("unsat\n", "", 0, context_consistent=True),
            "PROVED",
        ),
        (
            "smt_unsat_vacuous_inconsistent_context",
            parse_smtlib2_status("unsat\n", "", 0, context_consistent=False),
            "MODEL_ILLFORMED",
        ),
        (
            "smt_sat_counterexample",
            parse_smtlib2_status("sat\n(model (define-fun x () Int 1))\n", "", 0),
            "CANDIDATE_BURNT",
        ),
        (
            "smt_unknown_timeout",
            parse_smtlib2_status('unknown\n(:reason-unknown "timeout")\n', "", 0),
            "UNKNOWN",
        ),
        (
            "smt_error_illformed",
            parse_smtlib2_status('(error "line 1 column 5: unknown constant foo")\n', "", 1),
            "MODEL_ILLFORMED",
        ),
        (
            "smt_truncated_empty",
            parse_smtlib2_status("", "", 0),
            "UNKNOWN",
        ),
    ]

    passed = 0
    failed = 0
    lines: List[str] = []
    for name, got, expected in tests:
        ok = got.status == expected
        if ok:
            passed += 1
        else:
            failed += 1
        lines.append(
            f"  [{'PASS' if ok else 'FAIL'}] {name}: got={got.status} expected={expected} ({got.detail})"
        )
    return passed, failed, lines


def find_z3_binary() -> Optional[str]:
    found = shutil.which("z3")
    if found:
        return found
    local_z3 = Path.home() / ".local" / "bin" / "z3"
    if local_z3.exists() and local_z3.is_file():
        return str(local_z3)
    return None


def run_z3_script(z3_bin: str, smt2: str) -> Tuple[int, str, str]:
    proc = subprocess.run(
        [z3_bin, "-in", "-smt2"],
        input=smt2,
        capture_output=True,
        text=True,
        timeout=15,
    )
    return proc.returncode, proc.stdout, proc.stderr


def run_live_z3_sanity() -> Tuple[int, int, List[str]]:
    passed = 0
    failed = 0
    lines: List[str] = []

    z3_bin = find_z3_binary()
    if not z3_bin:
        return 0, 1, ["  [FAIL] z3 binary not found in PATH or ~/.local/bin/z3"]

    def check(name: str, got: EngineVerdict, expected: str) -> None:
        nonlocal passed, failed
        ok = got.status == expected
        if ok:
            passed += 1
        else:
            failed += 1
        lines.append(f"  [{'PASS' if ok else 'FAIL'}] z3_live/{name}: got={got.status} expected={expected} ({got.detail})")

    # 1. Valid OTP XOR cancellation tautology (negation is unsat; context is sat)
    ctx_rc, ctx_out, _ = run_z3_script(
        z3_bin,
        "(set-logic QF_BV)\n(declare-const m (_ BitVec 8))\n(declare-const k (_ BitVec 8))\n(check-sat)\n",
    )
    ctx_consistent = ctx_rc == 0 and ctx_out.strip() == "sat"
    rc, out, err = run_z3_script(
        z3_bin,
        "(set-logic QF_BV)\n"
        "(declare-const m (_ BitVec 8))\n(declare-const k (_ BitVec 8))\n"
        "(assert (not (= (bvxor (bvxor m k) k) m)))\n(check-sat)\n",
    )
    check("otp_xor_cancel_proved", parse_smtlib2_status(out, err, rc, context_consistent=ctx_consistent), "PROVED")

    # 2. Invalid equality x + y == x xor y -> sat counterexample -> CANDIDATE_BURNT
    rc, out, err = run_z3_script(
        z3_bin,
        "(set-logic QF_BV)\n"
        "(declare-const x (_ BitVec 8))\n(declare-const y (_ BitVec 8))\n"
        "(assert (not (= (bvadd x y) (bvxor x y))))\n(check-sat)\n(get-model)\n",
    )
    check("add_ne_xor_counterexample", parse_smtlib2_status(out, err, rc, context_consistent=True), "CANDIDATE_BURNT")

    # 3. Vacuity / inconsistent context guard: Gamma = {x=1, x=2} -> context unsat -> MODEL_ILLFORMED
    rc_ctx, out_ctx, _ = run_z3_script(
        z3_bin,
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 1))\n(assert (= x 2))\n(check-sat)\n",
    )
    inconsistent_ctx = not (rc_ctx == 0 and out_ctx.strip() == "sat")
    rc, out, err = run_z3_script(
        z3_bin,
        "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 1))\n(assert (= x 2))\n"
        "(assert (not (= 0 1)))\n(check-sat)\n",
    )
    check(
        "inconsistent_context_vacuity_guard",
        parse_smtlib2_status(out, err, rc, context_consistent=not inconsistent_ctx),
        "MODEL_ILLFORMED",
    )

    # 4. Self-consistency: phi and not phi cannot both be unsat (on consistent context)
    rc_a, out_a, _ = run_z3_script(
        z3_bin, "(set-logic QF_BV)\n(declare-const b Bool)\n(assert b)\n(check-sat)\n"
    )
    rc_b, out_b, _ = run_z3_script(
        z3_bin, "(set-logic QF_BV)\n(declare-const b Bool)\n(assert (not b))\n(check-sat)\n"
    )
    ok_sym = rc_a == 0 and rc_b == 0 and out_a.strip() == "sat" and out_b.strip() == "sat"
    if ok_sym:
        passed += 1
    else:
        failed += 1
    lines.append(
        f"  [{'PASS' if ok_sym else 'FAIL'}] z3_live/consistency_phi_and_not_phi: "
        f"phi={out_a.strip()!r}, not_phi={out_b.strip()!r}"
    )

    # 5. Malformed SMT-LIB 2.6 input -> MODEL_ILLFORMED
    rc, out, err = run_z3_script(z3_bin, "(assert (= undeclared_var 1))\n(check-sat)\n")
    check("malformed_smt2_illformed", parse_smtlib2_status(out, err, rc), "MODEL_ILLFORMED")

    return passed, failed, lines


def find_local_tool(name: str) -> Optional[str]:
    found = shutil.which(name)
    if found:
        return found
    for sub in (".local/bin", ".opam/proverif-205/bin"):
        cand = Path.home() / sub / name
        if cand.exists() and cand.is_file():
            return str(cand)
    return None


def run_live_symbolic_sanity() -> Tuple[int, int, List[str]]:
    import os
    import tempfile

    passed = 0
    failed = 0
    lines: List[str] = []
    tam_bin = find_local_tool("tamarin-prover")
    pv_bin = find_local_tool("proverif")
    env = dict(os.environ)
    env["PATH"] = f"{Path.home() / '.local/bin'}:{Path.home() / '.opam/proverif-205/bin'}:{env.get('PATH', '')}"

    def check(name: str, ok: bool, detail: str) -> None:
        nonlocal passed, failed
        if ok:
            passed += 1
        else:
            failed += 1
        lines.append(f"  [{'PASS' if ok else 'FAIL'}] {name}: {detail}")

    if not tam_bin or not pv_bin:
        check("symbolic_tools_installed", False, f"tamarin={tam_bin}, proverif={pv_bin}")
        return passed, failed, lines

    with tempfile.TemporaryDirectory(prefix="po-o12-sym-") as td:
        td_path = Path(td)

        f_vac = td_path / "vac.spthy"
        f_vac.write_text(
            "theory Vac\nbegin\n"
            "rule R: [ Fr(~s) ] --[ Secret(~s), Done() ]-> [ Out('ok') ]\n"
            "lemma exec_ok: exists-trace \"Ex #i. Done()@i\"\n"
            "lemma sec_ok: all-traces \"All s #i. Secret(s)@i ==> not (Ex #j. K(s)@j)\"\n"
            "lemma vac_fail: exists-trace \"Ex #i. Never()@i\"\n"
            "end\n",
            encoding="utf-8",
        )
        p = subprocess.run([tam_bin, "--prove", "--quit-on-warning", "--derivcheck-timeout=60", str(f_vac)],
                           capture_output=True, text=True, timeout=30, env=env)
        v_ok = parse_tamarin_status(p.stdout, p.stderr, p.returncode, ["sec_ok"], ["exec_ok"])
        v_vac = parse_tamarin_status(p.stdout, p.stderr, p.returncode, ["sec_ok"], ["vac_fail"])
        check("tamarin_live/clean_with_wellformedness_banner", v_ok.status == "PROVED", f"{v_ok.status}: {v_ok.detail}")
        check("tamarin_live/vacuity_rejected", v_vac.status == "MODEL_ILLFORMED", f"{v_vac.status}: {v_vac.detail}")

        f_dl = td_path / "dl.spthy"
        f_dr = td_path / "dr.spthy"
        f_dl.write_text("theory DL\nbegin\nrule R: [ Fr(~a), Fr(~b) ] --[]-> [ Out(diff(~a, ~b)) ]\nend\n", encoding="utf-8")
        f_dr.write_text("theory DR\nbegin\nrule R: [ Fr(~a), Fr(~b) ] --[]-> [ Out(diff(~b, ~a)) ]\nend\n", encoding="utf-8")
        pl = subprocess.run([tam_bin, "--diff", "--prove", "--quit-on-warning", "--derivcheck-timeout=60", str(f_dl)],
                            capture_output=True, text=True, timeout=30, env=env)
        pr = subprocess.run([tam_bin, "--diff", "--prove", "--quit-on-warning", "--derivcheck-timeout=60", str(f_dr)],
                            capture_output=True, text=True, timeout=30, env=env)
        vl = parse_tamarin_status(pl.stdout, pl.stderr, pl.returncode, ["Observational_equivalence"])
        vr = parse_tamarin_status(pr.stdout, pr.stderr, pr.returncode, ["Observational_equivalence"])
        check("tamarin_live/diff_symmetry", vl.status == "PROVED" and vr.status == "PROVED", f"L={vl.status}, R={vr.status}")

        heur_statuses = []
        for h in ("S", "s", "C"):
            ph = subprocess.run([tam_bin, "--prove", f"--heuristic={h}", "--quit-on-warning", "--derivcheck-timeout=60", str(f_vac)],
                                capture_output=True, text=True, timeout=30, env=env)
            heur_statuses.append(parse_tamarin_status(ph.stdout, ph.stderr, ph.returncode, ["sec_ok"], ["exec_ok"]).status)
        check("tamarin_live/heuristic_invariance_SsC", heur_statuses == ["PROVED", "PROVED", "PROVED"], f"statuses={heur_statuses}")

        f_leak = td_path / "leak.spthy"
        f_leak.write_text(
            "theory Leak\nbegin\nrule R: [ Fr(~s) ] --[ Secret(~s) ]-> [ Out(~s) ]\n"
            "lemma sec: all-traces \"All s #i. Secret(s)@i ==> not (Ex #j. K(s)@j)\"\n"
            "lemma neg_sec: exists-trace \"Ex s #i #j. Secret(s)@i & K(s)@j\"\n"
            "end\n",
            encoding="utf-8",
        )
        pleak = subprocess.run([tam_bin, "--prove", "--quit-on-warning", "--derivcheck-timeout=60", str(f_leak)],
                               capture_output=True, text=True, timeout=30, env=env)
        v_all = parse_tamarin_status(pleak.stdout, pleak.stderr, pleak.returncode, ["sec"])
        v_ex = parse_tamarin_status(pleak.stdout, pleak.stderr, pleak.returncode, ["neg_sec"])
        check("tamarin_live/duality_all_vs_exists", v_all.status == "CANDIDATE_BURNT" and v_ex.status == "PROVED", f"all={v_all.status}, exists={v_ex.status}")

        f_pv = td_path / "pv.pv"
        f_pv.write_text(
            "free c: channel.\nfree s: bitstring [private].\nevent Done().\nevent Never().\n"
            "query attacker(s).\nquery event(Done()).\nquery event(Never()).\n"
            "process (event Done(); out(c, c))\n",
            encoding="utf-8",
        )
        ppv = subprocess.run([pv_bin, str(f_pv)], capture_output=True, text=True, timeout=30, env=env)
        vpv_ok = parse_proverif_status(ppv.stdout, ppv.stderr, ppv.returncode, ["not attacker(s[])"], ["not event(Done)"])
        vpv_vac = parse_proverif_status(ppv.stdout, ppv.stderr, ppv.returncode, ["not attacker(s[])"], ["not event(Never)"])
        check("proverif_live/clean_with_reachability", vpv_ok.status == "PROVED", f"{vpv_ok.status}: {vpv_ok.detail}")
        check("proverif_live/vacuity_rejected", vpv_vac.status == "MODEL_ILLFORMED", f"{vpv_vac.status}: {vpv_vac.detail}")

        f_pvc = td_path / "pvc.pv"
        f_pvc.write_text("free c: channel.\nprocess new a: bitstring; new b: bitstring; out(c, choice[a, b])\n", encoding="utf-8")
        f_pvc2 = td_path / "pvc2.pv"
        f_pvc2.write_text("free c: channel.\nprocess new a: bitstring; new b: bitstring; out(c, choice[b, a])\n", encoding="utf-8")
        p1 = subprocess.run([pv_bin, str(f_pvc)], capture_output=True, text=True, timeout=30, env=env)
        p2 = subprocess.run([pv_bin, str(f_pvc2)], capture_output=True, text=True, timeout=30, env=env)
        obs_ok = (
            p1.returncode == 0 and p2.returncode == 0
            and "Observational equivalence is true." in p1.stdout
            and "Observational equivalence is true." in p2.stdout
        )
        check("proverif_live/choice_symmetry_and_term_warn", obs_ok, f"rc=({p1.returncode},{p2.returncode})")

        f_pvs = td_path / "pvs.pv"
        f_pvs.write_text("free c: channel\nprocess out(c\n", encoding="utf-8")
        ps = subprocess.run([pv_bin, str(f_pvs)], capture_output=True, text=True, timeout=30, env=env)
        vs = parse_proverif_status(ps.stdout, ps.stderr, ps.returncode, ["not attacker(s[])"])
        check("proverif_live/syntax_error_exit2", vs.status == "MODEL_ILLFORMED" and ps.returncode == 2, f"{vs.status}, rc={ps.returncode}")

    return passed, failed, lines


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Oracle O12 — Engine Status-Mapping & Sanity Suite")
    parser.add_argument("--skip-z3", action="store_true", help="Skip live Z3 sanity checks")
    parser.add_argument("--skip-symbolic", action="store_true", help="Skip live Tamarin/ProVerif sanity checks")
    args = parser.parse_args(argv)

    total_pass = 0
    total_fail = 0

    print("=== O12: Engine Status-Mapping & Sanity Test Suite ===")
    print("-- Fail-Closed Status Parser Unit Tests (36 cases across 6 engines) --")
    p1, f1, l1 = run_status_parser_unit_tests()
    total_pass += p1
    total_fail += f1
    print("\n".join(l1))
    print(f"Status parser unit tests: {p1} PASS, {f1} FAIL")

    if not args.skip_z3:
        print("-- Live Z3 SMT-LIB 2.6 Sanity Checks --")
        p2, f2, l2 = run_live_z3_sanity()
        total_pass += p2
        total_fail += f2
        print("\n".join(l2))
        print(f"Live Z3 sanity checks: {p2} PASS, {f2} FAIL")

    if not args.skip_symbolic:
        print("-- Live Tamarin 1.12.0 & ProVerif 2.05 Sanity Checks --")
        p3, f3, l3 = run_live_symbolic_sanity()
        total_pass += p3
        total_fail += f3
        print("\n".join(l3))
        print(f"Live symbolic sanity checks: {p3} PASS, {f3} FAIL")

    print(f"O12 TOTAL: {total_pass} PASS, {total_fail} FAIL")
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
