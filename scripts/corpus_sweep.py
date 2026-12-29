#!/usr/bin/env python3
"""ProofOven Corpus Sweep Harness (Spec 14 §K.3-1 / §K.3-2).

Enumerates all ProofOven corpora from Spec 14 §K.1, runs `oven check --format json`
in parallel, supports §K.3-2 snippet tags (`oven`, `oven fragment`,
`oven expect-error=...`, `oven output`, `oven planned`), and generates or verifies
the deterministic baseline at `tests/corpus/baseline.json`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import textwrap
from typing import Any


SCHEMA_VERSION = 1

ALL_CORPORA = (
    "tests",
    "audit_repros",
    "benchmarks",
    "examples",
    "stdlib",
    "docs",
    "specs",
    "website",
    "editors",
)

FENCE_OPEN_RE = re.compile(r"^([ \t]*)(`{3,}|~{3,})[ \t]*(.*)$")
SNIPPET_TAG_COMMENT_RE = re.compile(r"^\s*//\s*@snippet\s+(.+)$")


@dataclass(frozen=True)
class CorpusItem:
    corpus: str
    key: str
    file_path: Path | None  # Existing .oven file on disk, or None for extracted snippets
    source: str | None      # Extracted snippet text when file_path is None
    tag: str | None         # Snippet tag (oven, fragment, expect-error, output, planned)
    expected_error: str | None = None


def parse_snippet_tags(tokens: list[str], default_tag: str) -> tuple[str, str | None]:
    """Parse §K.3-2 fence info tokens (after the leading `oven` language token)."""
    if not tokens:
        return default_tag, None

    for tok in tokens:
        if tok == "planned":
            return "planned", None
        if tok.startswith("expect-error="):
            code = tok.split("=", 1)[1].strip()
            return "expect-error", code or None
        if tok == "fragment":
            return "fragment", None
        if tok == "output":
            return "output", None
        if tok in ("strict", "check"):
            return "oven", None

    return default_tag, None


def extract_markdown_oven_blocks(
    md_path: Path,
    repo_root: Path,
    corpus: str,
    default_tag: str,
) -> list[CorpusItem]:
    """Extract fenced `oven` code blocks from a Markdown file."""
    rel = md_path.relative_to(repo_root).as_posix()
    lines = md_path.read_text(encoding="utf-8").splitlines()
    items: list[CorpusItem] = []
    block_idx = 0
    i = 0

    while i < len(lines):
        m = FENCE_OPEN_RE.match(lines[i])
        if not m:
            i += 1
            continue

        indent_str, marker, info_raw = m.group(1), m.group(2), m.group(3).strip()
        fence_char = marker[0]
        fence_len = len(marker)
        close_re = re.compile(rf"^[ \t]*{re.escape(fence_char)}{{{fence_len},}}[ \t]*$")

        tokens = info_raw.split()
        lang = tokens[0] if tokens else ""
        body_lines: list[str] = []
        i += 1
        while i < len(lines) and not close_re.match(lines[i]):
            body_lines.append(lines[i])
            i += 1
        i += 1  # consume closing fence if present

        if lang != "oven":
            continue

        block_idx += 1
        tag, expected_error = parse_snippet_tags(tokens[1:], default_tag)
        # Strip fence indentation if the block was nested inside a markdown list item.
        if indent_str:
            stripped = [
                line[len(indent_str) :] if line.startswith(indent_str) else line
                for line in body_lines
            ]
            source = textwrap.dedent("\n".join(stripped))
        else:
            source = "\n".join(body_lines)
        if not source.endswith("\n"):
            source += "\n"

        items.append(
            CorpusItem(
                corpus=corpus,
                key=f"{rel}#block{block_idx:02d}",
                file_path=None,
                source=source,
                tag=tag,
                expected_error=expected_error,
            )
        )

    return items


def unescape_js_template(raw: str) -> str:
    """Unescape standard JS template literal escape sequences."""
    out: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == "\\" and i + 1 < n:
            nxt = raw[i + 1]
            if nxt in ("`", "$", "\\"):
                out.append(nxt)
                i += 2
                continue
            if nxt == "n":
                out.append("\n")
                i += 2
                continue
            if nxt == "t":
                out.append("\t")
                i += 2
                continue
            if nxt == "r":
                out.append("\r")
                i += 2
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def read_js_template_literal(text: str, start_backtick: int) -> tuple[str, int]:
    """Read a JS template literal starting at `start_backtick`, returning (decoded, end_pos)."""
    assert text[start_backtick] == "`"
    i = start_backtick + 1
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "\\":
            i += 2
            continue
        if ch == "`":
            return unescape_js_template(text[start_backtick + 1 : i]), i + 1
        i += 1
    raise ValueError(f"unterminated template literal at offset {start_backtick}")


def detect_inline_snippet_tag(source: str, default_tag: str = "oven") -> tuple[str, str | None]:
    """Check first non-empty line for an optional `// @snippet <tag>` directive."""
    for line in source.splitlines():
        if not line.strip():
            continue
        m = SNIPPET_TAG_COMMENT_RE.match(line)
        if m:
            return parse_snippet_tags(m.group(1).strip().split(), default_tag)
        break
    return default_tag, None


def extract_ts_snippets(
    ts_path: Path,
    repo_root: Path,
    id_field: str,
    code_field: str,
    default_tag: str = "oven",
) -> list[CorpusItem]:
    """Extract embedded template-literal `.oven` snippets from a TypeScript data module."""
    if not ts_path.is_file():
        return []
    rel = ts_path.relative_to(repo_root).as_posix()
    text = ts_path.read_text(encoding="utf-8")

    id_re = re.compile(rf"\b{re.escape(id_field)}\s*:\s*['\"]([^'\"]+)['\"]")
    code_re = re.compile(rf"\b{re.escape(code_field)}\s*:\s*`")

    items: list[CorpusItem] = []
    id_matches = list(id_re.finditer(text))
    for idx, im in enumerate(id_matches):
        entry_id = im.group(1)
        window_start = im.end()
        window_end = id_matches[idx + 1].start() if idx + 1 < len(id_matches) else len(text)
        cm = code_re.search(text, window_start, window_end)
        if not cm:
            continue
        backtick_pos = cm.end() - 1
        source, _ = read_js_template_literal(text, backtick_pos)
        if not source.endswith("\n"):
            source += "\n"
        tag, expected_error = detect_inline_snippet_tag(source, default_tag=default_tag)
        items.append(
            CorpusItem(
                corpus="website",
                key=f"{rel}#{entry_id}",
                file_path=None,
                source=source,
                tag=tag,
                expected_error=expected_error,
            )
        )

    return items


def enumerate_corpus(repo_root: Path, selected: set[str]) -> list[CorpusItem]:
    """Enumerate all requested corpora in deterministic sorted order."""
    items: list[CorpusItem] = []

    if "tests" in selected:
        tests_dir = repo_root / "tests"
        audit_dir = tests_dir / "audit"
        if tests_dir.is_dir():
            for p in sorted(tests_dir.rglob("*.oven")):
                try:
                    p.relative_to(audit_dir)
                    continue  # tracked separately in audit_repros
                except ValueError:
                    pass
                items.append(
                    CorpusItem(
                        corpus="tests",
                        key=p.relative_to(repo_root).as_posix(),
                        file_path=p,
                        source=None,
                        tag=None,
                    )
                )

    if "audit_repros" in selected:
        audit_dir = repo_root / "tests" / "audit"
        if audit_dir.is_dir():
            for p in sorted(audit_dir.rglob("*.oven")):
                items.append(
                    CorpusItem(
                        corpus="audit_repros",
                        key=p.relative_to(repo_root).as_posix(),
                        file_path=p,
                        source=None,
                        tag=None,
                    )
                )

    if "benchmarks" in selected:
        bench_dir = repo_root / "benchmarks"
        if bench_dir.is_dir():
            for p in sorted(bench_dir.rglob("*.oven")):
                items.append(
                    CorpusItem(
                        corpus="benchmarks",
                        key=p.relative_to(repo_root).as_posix(),
                        file_path=p,
                        source=None,
                        tag=None,
                    )
                )

    if "examples" in selected:
        ex_dir = repo_root / "examples"
        if ex_dir.is_dir():
            for p in sorted(ex_dir.rglob("*.oven")):
                items.append(
                    CorpusItem(
                        corpus="examples",
                        key=p.relative_to(repo_root).as_posix(),
                        file_path=p,
                        source=None,
                        tag=None,
                    )
                )

    if "stdlib" in selected:
        stdlib_dir = repo_root / "compiler" / "crates" / "proofoven-eval" / "stdlib"
        if stdlib_dir.is_dir():
            for p in sorted(stdlib_dir.glob("*.oven")):
                items.append(
                    CorpusItem(
                        corpus="stdlib",
                        key=p.relative_to(repo_root).as_posix(),
                        file_path=p,
                        source=None,
                        tag=None,
                    )
                )

    if "docs" in selected:
        docs_dir = repo_root / "docs"
        if docs_dir.is_dir():
            for md in sorted(docs_dir.rglob("*.md")):
                items.extend(
                    extract_markdown_oven_blocks(
                        md, repo_root, corpus="docs", default_tag="oven"
                    )
                )

    if "specs" in selected:
        specs_dir = repo_root / "specs"
        if specs_dir.is_dir():
            for md in sorted(specs_dir.rglob("*.md")):
                items.extend(
                    extract_markdown_oven_blocks(
                        md, repo_root, corpus="specs", default_tag="planned"
                    )
                )

    if "website" in selected:
        items.extend(
            extract_ts_snippets(
                repo_root / "website" / "src" / "lib" / "playground-presets.ts",
                repo_root,
                id_field="id",
                code_field="code",
            )
        )
        items.extend(
            extract_ts_snippets(
                repo_root / "website" / "src" / "lib" / "keyword-reference.ts",
                repo_root,
                id_field="name",
                code_field="example",
                default_tag="fragment",
            )
        )

    if "editors" in selected:
        highlight_file = repo_root / "editors" / "test" / "highlight.test.oven"
        if highlight_file.is_file():
            items.append(
                CorpusItem(
                    corpus="editors",
                    key=highlight_file.relative_to(repo_root).as_posix(),
                    file_path=highlight_file,
                    source=None,
                    tag=None,
                )
            )

    items.sort(key=lambda it: (ALL_CORPORA.index(it.corpus), it.key))
    return items


def run_oven_check(
    oven_bin: Path,
    item: CorpusItem,
    tmp_dir: Path,
    idx: int,
    timeout_sec: int,
) -> tuple[CorpusItem, dict[str, Any]]:
    """Run `oven check <file> --format json` for a single corpus item."""
    if item.tag == "planned":
        return item, {"status": "planned", "tag": "planned"}

    temp_file: Path | None = None
    if item.file_path is not None:
        target_path = item.file_path
    else:
        temp_file = tmp_dir / f"snippet_{idx:05d}.oven"
        source = item.source or ""
        # §K.3-2 / spec 15 §3.6: a `fragment` is an illustrative excerpt with free names,
        # so it is checked at L0 (sketch) unless it declares its own level.
        if item.tag == "fragment" and not re.search(r"^\s*level\s+L[0-3]\b", source, re.M):
            source = "level L0\n" + source
        temp_file.write_text(source, encoding="utf-8")
        target_path = temp_file

    try:
        proc = subprocess.run(
            [str(oven_bin), "check", str(target_path), "--format", "json"],
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    except subprocess.TimeoutExpired:
        entry: dict[str, Any] = {
            "error_codes": ["E_HARNESS_TIMEOUT"],
            "exit_code": -1,
            "ok": False,
            "parse_error_count": 0,
            "status": "fail",
            "verdict": None,
            "warning_codes": [],
        }
        if item.tag is not None:
            entry["tag"] = item.tag
        if item.expected_error is not None:
            entry["expected_error"] = item.expected_error
        return item, entry

    stdout = proc.stdout.strip()
    parse_error_count = 0
    error_codes: set[str] = set()
    warning_codes: set[str] = set()
    verdict: str | None = None
    cli_ok = False

    try:
        payload = json.loads(stdout) if stdout else {}
    except json.JSONDecodeError:
        payload = {}
        error_codes.add("E_HARNESS_INVALID_JSON")

    if isinstance(payload, dict):
        cli_ok = bool(payload.get("ok", False))
        raw_verdict = payload.get("verdict")
        verdict = raw_verdict if isinstance(raw_verdict, str) else None

        parse_errors = payload.get("parse_errors")
        if isinstance(parse_errors, list):
            parse_error_count = len(parse_errors)
            for pe in parse_errors:
                if isinstance(pe, dict) and isinstance(pe.get("code"), str):
                    error_codes.add(pe["code"])

        diagnostics = payload.get("diagnostics")
        if isinstance(diagnostics, list):
            for diag in diagnostics:
                if not isinstance(diag, dict):
                    continue
                code = diag.get("code")
                sev = diag.get("severity")
                if not isinstance(code, str):
                    continue
                if sev == "Warning":
                    warning_codes.add(code)
                else:
                    error_codes.add(code)

    if item.tag == "expect-error" and item.expected_error:
        wanted = {c.strip() for c in item.expected_error.split(",") if c.strip()}
        matched = bool(wanted) and wanted.issubset(error_codes)
        status = "expected_error" if matched else "unexpected_result"
        ok_flag = matched
    else:
        ok_flag = cli_ok and proc.returncode == 0
        status = "ok" if ok_flag else "fail"

    entry = {
        "error_codes": sorted(error_codes),
        "exit_code": proc.returncode,
        "ok": ok_flag,
        "parse_error_count": parse_error_count,
        "status": status,
        "verdict": verdict,
        "warning_codes": sorted(warning_codes),
    }
    if item.tag is not None:
        entry["tag"] = item.tag
    if item.expected_error is not None:
        entry["expected_error"] = item.expected_error

    return item, entry


def build_report(
    oven_bin: Path,
    items: list[CorpusItem],
    selected_corpora: list[str],
    jobs: int,
    timeout_sec: int,
) -> dict[str, Any]:
    """Execute the sweep in parallel and assemble a deterministic JSON report."""
    corpora: dict[str, dict[str, dict[str, Any]]] = {c: {} for c in selected_corpora}

    with tempfile.TemporaryDirectory(prefix="proofoven_corpus_sweep_") as tmp:
        tmp_dir = Path(tmp)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = [
                pool.submit(run_oven_check, oven_bin, item, tmp_dir, idx, timeout_sec)
                for idx, item in enumerate(items)
            ]
            for fut in as_completed(futures):
                item, entry = fut.result()
                corpora[item.corpus][item.key] = entry

    # Deterministically sort keys within every corpus.
    sorted_corpora: dict[str, dict[str, dict[str, Any]]] = {}
    by_corpus_summary: dict[str, dict[str, int]] = {}
    total_all = 0
    checked_all = 0
    ok_all = 0
    failed_all = 0
    planned_all = 0

    for corpus in selected_corpora:
        entries = dict(sorted(corpora[corpus].items()))
        sorted_corpora[corpus] = entries
        c_total = len(entries)
        c_planned = sum(1 for e in entries.values() if e.get("status") == "planned")
        c_ok = sum(
            1 for e in entries.values() if e.get("status") in ("ok", "expected_error")
        )
        c_failed = c_total - c_planned - c_ok
        c_checked = c_total - c_planned

        by_corpus_summary[corpus] = {
            "checked": c_checked,
            "failed": c_failed,
            "ok": c_ok,
            "planned": c_planned,
            "total": c_total,
        }
        total_all += c_total
        checked_all += c_checked
        ok_all += c_ok
        failed_all += c_failed
        planned_all += c_planned

    return {
        "schema_version": SCHEMA_VERSION,
        "summary": {
            "by_corpus": by_corpus_summary,
            "checked": checked_all,
            "failed": failed_all,
            "ok": ok_all,
            "planned": planned_all,
            "total": total_all,
        },
        "corpora": sorted_corpora,
    }


def is_passing(entry: dict[str, Any]) -> bool:
    return entry.get("status") in ("ok", "expected_error")


def is_failing(entry: dict[str, Any]) -> bool:
    return entry.get("status") in ("fail", "unexpected_result")


def diff_baseline(
    baseline: dict[str, Any],
    current: dict[str, Any],
) -> tuple[list[str], dict[str, int]]:
    """Compute exact categorized diffs between baseline and current reports."""
    b_corpora: dict[str, dict[str, Any]] = baseline.get("corpora", {})
    c_corpora: dict[str, dict[str, Any]] = current.get("corpora", {})

    all_corpus_names = sorted(set(b_corpora.keys()) | set(c_corpora.keys()))
    lines: list[str] = []
    counts = {"added": 0, "removed": 0, "fixed": 0, "regressed": 0, "changed": 0}

    for corpus in all_corpus_names:
        b_map = b_corpora.get(corpus, {})
        c_map = c_corpora.get(corpus, {})
        all_keys = sorted(set(b_map.keys()) | set(c_map.keys()))

        for key in all_keys:
            in_b = key in b_map
            in_c = key in c_map
            if in_c and not in_b:
                counts["added"] += 1
                lines.append(
                    f"{'[ADDED]':<12} {corpus}:{key} -> {json.dumps(c_map[key], sort_keys=True)}"
                )
            elif in_b and not in_c:
                counts["removed"] += 1
                lines.append(
                    f"{'[REMOVED]':<12} {corpus}:{key} (was {json.dumps(b_map[key], sort_keys=True)})"
                )
            elif b_map[key] != c_map[key]:
                old_e = b_map[key]
                new_e = c_map[key]
                if is_failing(old_e) and is_passing(new_e):
                    counts["fixed"] += 1
                    tag = "FIXED"
                elif is_passing(old_e) and is_failing(new_e):
                    counts["regressed"] += 1
                    tag = "REGRESSED"
                else:
                    counts["changed"] += 1
                    tag = "CHANGED"
                label = f"[{tag}]"
                lines.append(
                    f"{label:<12} {corpus}:{key}\n"
                    f"  baseline: {json.dumps(old_e, sort_keys=True)}\n"
                    f"  current:  {json.dumps(new_e, sort_keys=True)}"
                )

    return lines, counts


def print_summary(report: dict[str, Any]) -> None:
    summary = report["summary"]
    print(f"{'Corpus':<16} {'Total':>6} {'Checked':>8} {'OK':>6} {'Fail':>6} {'Planned':>8}")
    print("-" * 56)
    for corpus, stats in summary["by_corpus"].items():
        print(
            f"{corpus:<16} {stats['total']:>6} {stats['checked']:>8} "
            f"{stats['ok']:>6} {stats['failed']:>6} {stats['planned']:>8}"
        )
    print("-" * 56)
    print(
        f"{'TOTAL':<16} {summary['total']:>6} {summary['checked']:>8} "
        f"{summary['ok']:>6} {summary['failed']:>6} {summary['planned']:>8}"
    )


def main(argv: list[str] | None = None) -> int:
    default_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(
        description="ProofOven §K.3 corpus sweep harness and baseline checker."
    )
    parser.add_argument(
        "--oven",
        type=Path,
        default=None,
        help="Path to the `oven` CLI binary (default: compiler/target/release/oven).",
    )
    parser.add_argument(
        "--baseline",
        type=Path,
        default=None,
        help="Path to baseline JSON (default: tests/corpus/baseline.json).",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=default_root,
        help="Repository root directory.",
    )
    parser.add_argument(
        "--update-baseline",
        action="store_true",
        help="Write the current sweep results to the baseline JSON file.",
    )
    parser.add_argument(
        "--check-baseline",
        action="store_true",
        help="Diff current sweep results against the baseline JSON file (exit 1 on any diff).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print the full sweep JSON report to stdout.",
    )
    parser.add_argument(
        "--corpus",
        action="append",
        choices=ALL_CORPORA,
        help="Restrict sweep to one or more corpora (repeatable).",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(32, max(4, (os.cpu_count() or 4) * 2)),
        help="Number of parallel `oven check` worker threads.",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=30,
        help="Per-item `oven check` timeout in seconds.",
    )

    args = parser.parse_args(argv)
    if args.update_baseline and args.check_baseline:
        parser.error("--update-baseline and --check-baseline are mutually exclusive")

    repo_root = args.root.resolve()
    oven_bin = (
        args.oven.resolve()
        if args.oven is not None
        else (repo_root / "compiler" / "target" / "release" / "oven")
    )
    baseline_path = (
        args.baseline.resolve()
        if args.baseline is not None
        else (repo_root / "tests" / "corpus" / "baseline.json")
    )

    if not oven_bin.is_file():
        print(f"error: oven binary not found at {oven_bin}", file=sys.stderr)
        return 2

    selected_corpora = (
        [c for c in ALL_CORPORA if c in set(args.corpus)]
        if args.corpus
        else list(ALL_CORPORA)
    )
    items = enumerate_corpus(repo_root, set(selected_corpora))
    report = build_report(
        oven_bin=oven_bin,
        items=items,
        selected_corpora=selected_corpora,
        jobs=max(1, args.jobs),
        timeout_sec=max(1, args.timeout),
    )

    if args.update_baseline:
        baseline_path.parent.mkdir(parents=True, exist_ok=True)
        baseline_path.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
        print(f"Updated baseline: {baseline_path}")
        print_summary(report)
        return 0

    if args.check_baseline:
        if not baseline_path.is_file():
            print(
                f"error: baseline not found at {baseline_path} (run with --update-baseline)",
                file=sys.stderr,
            )
            return 1
        baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
        # If --corpus subset was requested, compare only those corpora.
        if args.corpus:
            baseline = {
                "schema_version": baseline.get("schema_version"),
                "corpora": {
                    c: baseline.get("corpora", {}).get(c, {})
                    for c in selected_corpora
                },
            }
        diff_lines, counts = diff_baseline(baseline, report)
        if diff_lines:
            print(
                "Corpus baseline mismatch: "
                f"added={counts['added']} removed={counts['removed']} "
                f"fixed={counts['fixed']} regressed={counts['regressed']} "
                f"changed={counts['changed']}",
                file=sys.stderr,
            )
            for line in diff_lines:
                print(line, file=sys.stderr)
            return 1
        print(f"Corpus baseline OK ({baseline_path.relative_to(repo_root).as_posix()})")
        print_summary(report)
        return 0

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print_summary(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
