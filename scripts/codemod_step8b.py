#!/usr/bin/env python3
"""Phase 11 Step 8b codemods (Spec 14 STD-25, STD-26, §K.3-4).

Rules:
  arg-order-8b       Rewrite positional calls to ambiguous/key-reordered stdlib
                     secret-key APIs into explicit named arguments according to
                     their pre-Step-8b (current) semantics.
  elgamal-keygen-8b  Swap `(sk, pk) = ElGamal.keygen(...)` destructuring to
                     `(pk, sk)` after the Step 8b `(pk, sk)` return-order change.
  all                Run both rules (default).

The script is token-aware for Oven source (strings/comments ignored), rewrites
Rust string/raw-string literals, Markdown ```oven fences, and website TS template
/string snippets. It is idempotent and supports `--check` (exits non-zero if any
applicable pre-migration call site remains).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import sys
from typing import Iterable

# Current pre-8b positional parameter order for every affected API.
# Keep in sync with compiler/crates/proofoven-ir/src/stdlib_api.rs.
ARG_ORDER_SPECS: dict[str, list[str]] = {
    "AES128.encrypt": ["pt", "key"],
    "AES128.decrypt": ["ct", "key"],
    "AES256.encrypt": ["pt", "key"],
    "AES256.decrypt": ["ct", "key"],
    "AES128_trace": ["pt", "key"],
    "AES_CTR.encrypt": ["data", "key", "iv"],
    "AES_CTR.decrypt": ["data", "key", "iv"],
    "AES_CFB.encrypt": ["data", "key", "iv"],
    "AES_CFB.decrypt": ["data", "key", "iv"],
    "AES_OFB.encrypt": ["data", "key", "iv"],
    "AES_OFB.decrypt": ["data", "key", "iv"],
    "SPECK.encrypt": ["key", "pt"],
    "SPECK.decrypt": ["key", "ct"],
    "SPECK.encrypt_32_64": ["key", "pt"],
    "SPECK.decrypt_32_64": ["key", "ct"],
    "SPECK.encrypt_64_128": ["key", "pt"],
    "SPECK.decrypt_64_128": ["key", "ct"],
    "SPECK.encrypt_128_128": ["key", "pt"],
    "SPECK.decrypt_128_128": ["key", "ct"],
    "AES_CMAC.mac": ["key", "msg"],
    "AES_CMAC.verify": ["key", "msg", "tag"],
}
SINGLE_NAME_SPECS = {k for k in ARG_ORDER_SPECS if "." not in k}
TWO_PART_SPECS = {k for k in ARG_ORDER_SPECS if "." in k}

NAMED_ARG_RE = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*=(?!=)")
# Explicit opt-out for negative fixtures that intentionally contain pre-migration calls.
IGNORE_MARKER = "@allow-deprecated-arg-order"
ELGAMAL_DESTRUCTURE_RE = re.compile(
    r"(?P<head>(?:^|\n)[ \t]*(?:let[ \t]+)?)"
    r"\([ \t]*(?P<a>[A-Za-z_][A-Za-z0-9_]*)[ \t]*,[ \t]*(?P<b>[A-Za-z_][A-Za-z0-9_]*)[ \t]*\)"
    r"[ \t]*=[ \t]*(?P<rhs>(?:std\.(?:crypto|pk)\.)?ElGamal\.keygen[ \t]*\()"
)


@dataclass
class Token:
    kind: str
    start: int
    end: int
    text: str


def tokenize_oven(src: str) -> list[Token]:
    """Minimal Oven lexer sufficient for call-site discovery."""
    tokens: list[Token] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch.isspace():
            i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            j = src.find("\n", i + 2)
            i = n if j < 0 else j + 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            j = src.find("*/", i + 2)
            i = n if j < 0 else j + 2
            continue
        if ch == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    break
                j += 1
            tokens.append(Token("string", i, min(j, n), src[i:min(j, n)]))
            i = min(j, n)
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            tokens.append(Token("ident", i, j, src[i:j]))
            i = j
            continue
        if ch.isdigit():
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] in "._"):
                j += 1
            tokens.append(Token("number", i, j, src[i:j]))
            i = j
            continue
        tokens.append(Token("punct", i, i + 1, ch))
        i += 1
    return tokens


def find_matching(tokens: list[Token], open_idx: int, open_ch: str, close_ch: str) -> int | None:
    depth = 0
    for idx in range(open_idx, len(tokens)):
        t = tokens[idx]
        if t.kind == "punct" and t.text == open_ch:
            depth += 1
        elif t.kind == "punct" and t.text == close_ch:
            depth -= 1
            if depth == 0:
                return idx
    return None


def top_level_arg_ranges(src: str, tokens: list[Token], open_idx: int, close_idx: int) -> list[tuple[int, int]]:
    """Return (start, end) source offsets of top-level call arguments."""
    start = tokens[open_idx].end
    end = tokens[close_idx].start
    ranges: list[tuple[int, int]] = []
    depth = 0
    seg_start = start
    for t in tokens[open_idx + 1 : close_idx]:
        if t.kind == "punct":
            if t.text in "([{":
                depth += 1
            elif t.text in ")]}":
                depth -= 1
            elif t.text == "," and depth == 0:
                ranges.append((seg_start, t.start))
                seg_start = t.end
    ranges.append((seg_start, end))
    # Empty call `f()` produces one blank range.
    if not any(src[s:e].strip() for s, e in ranges):
        return []
    return ranges


def target_spec_for_path(path: list[str]) -> str | None:
    if len(path) >= 2:
        two = f"{path[-2]}.{path[-1]}"
        if two in TWO_PART_SPECS:
            return two
    if path and path[-1] in SINGLE_NAME_SPECS:
        return path[-1]
    return None


def rewrite_arg_order_oven(src: str) -> tuple[str, int, list[str]]:
    """Insert named-arg labels for positional calls to affected APIs.

    Returns (new_source, edits_count, issues). `issues` are positional calls
    that could not be rewritten (reported by --check).
    """
    tokens = tokenize_oven(src)
    edits: list[tuple[int, str]] = []
    issues: list[str] = []
    seen_call_offsets: set[int] = set()
    for idx, tok in enumerate(tokens):
        if tok.kind != "punct" or tok.text != "(":
            continue
        if idx == 0:
            continue
        # Collect dotted path immediately before '('.
        path_parts: list[str] = []
        j = idx - 1
        if tokens[j].kind != "ident":
            continue
        path_parts.append(tokens[j].text)
        j -= 1
        while j >= 1 and tokens[j].kind == "punct" and tokens[j].text == "." and tokens[j - 1].kind == "ident":
            path_parts.append(tokens[j - 1].text)
            j -= 2
        path_parts.reverse()
        canonical = target_spec_for_path(path_parts)
        if not canonical:
            continue
        close_idx = find_matching(tokens, idx, "(", ")")
        if close_idx is None:
            continue
        if tok.start in seen_call_offsets:
            continue
        seen_call_offsets.add(tok.start)
        current_params = ARG_ORDER_SPECS[canonical]
        arg_ranges = top_level_arg_ranges(src, tokens, idx, close_idx)
        positional_seen = 0
        for start, end in arg_ranges:
            raw = src[start:end]
            if not raw.strip():
                continue
            stripped = raw.lstrip()
            leading = len(raw) - len(stripped)
            if NAMED_ARG_RE.match(raw):
                continue
            if positional_seen >= len(current_params):
                issues.append(
                    f"{canonical}: too many positional arguments ({positional_seen + 1})"
                )
                positional_seen += 1
                continue
            param = current_params[positional_seen]
            positional_seen += 1
            expr_offset = start + leading
            edits.append((expr_offset, f"{param} = "))
    if not edits:
        return src, 0, issues
    out = src
    for offset, text in sorted(edits, key=lambda x: x[0], reverse=True):
        out = out[:offset] + text + out[offset:]
    return out, len(edits), issues


def rewrite_elgamal_keygen_oven(src: str) -> tuple[str, int, list[str]]:
    issues: list[str] = []
    count = 0

    def repl(m: re.Match[str]) -> str:
        nonlocal count
        a = m.group("a")
        b = m.group("b")
        # Idempotence: only swap legacy `(sk..., pk...)` names; after the swap the
        # first name contains `pk` and the second contains `sk`.
        if "sk" in a.lower() and "pk" in b.lower() and "pk" not in a.lower() and "sk" not in b.lower():
            count += 1
            return f"{m.group('head')}({b}, {a}) = {m.group('rhs')}"
        if "sk" in a.lower() or "pk" in b.lower():
            issues.append(f"ElGamal.keygen destructuring `({a}, {b})` may still use old (sk, pk) order")
        return m.group(0)

    out = ELGAMAL_DESTRUCTURE_RE.sub(repl, src)
    return out, count, issues


def rewrite_oven(src: str, rules: set[str]) -> tuple[str, dict[str, int], list[str]]:
    counts = {"arg-order-8b": 0, "elgamal-keygen-8b": 0}
    issues: list[str] = []
    out = src
    if "arg-order-8b" in rules:
        out, c, iss = rewrite_arg_order_oven(out)
        counts["arg-order-8b"] += c
        issues.extend(iss)
    if "elgamal-keygen-8b" in rules:
        out, c, iss = rewrite_elgamal_keygen_oven(out)
        counts["elgamal-keygen-8b"] += c
        issues.extend(iss)
    return out, counts, issues


def iter_markdown_oven_ranges(text: str, whole_file: bool) -> Iterable[tuple[int, int]]:
    if whole_file:
        yield 0, len(text)
        return
    lines = text.splitlines(keepends=True)
    offsets: list[int] = []
    pos = 0
    for ln in lines:
        offsets.append(pos)
        pos += len(ln)
    i = 0
    while i < len(lines):
        m = re.match(r"^([ \t]*)(`{3,}|~{3,})[ \t]*(.*)$", lines[i].rstrip("\r\n"))
        if not m:
            i += 1
            continue
        indent, fence, info = m.group(1), m.group(2), m.group(3).strip()
        lang = info.split()[0] if info.split() else ""
        start_idx = i + 1
        i += 1
        while i < len(lines):
            if re.match(rf"^[ \t]*{re.escape(fence[0])}{{{len(fence)},}}[ \t]*$", lines[i].rstrip("\r\n")):
                break
            i += 1
        end_idx = i  # exclusive body line index
        if lang == "oven" and start_idx < len(lines):
            body_start = offsets[start_idx]
            body_end = offsets[end_idx] if end_idx < len(offsets) else len(text)
            yield body_start, body_end
        i += 1


def rewrite_rust_file(text: str, rules: set[str]) -> tuple[str, dict[str, int], list[str]]:
    """Rewrite Oven snippets inside Rust string and raw-string literals."""
    edits: list[tuple[int, int, str]] = []
    counts = {"arg-order-8b": 0, "elgamal-keygen-8b": 0}
    issues: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            j = text.find("\n", i + 2)
            i = n if j < 0 else j + 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if text[j] == "/" and j + 1 < n and text[j + 1] == "*":
                    depth += 1
                    j += 2
                elif text[j] == "*" and j + 1 < n and text[j + 1] == "/":
                    depth -= 1
                    j += 2
                else:
                    j += 1
            i = j
            continue
        # Raw string: r#"..."# / br#"..."# etc.
        m = re.match(r'b?r(#*)"', text[i:])
        if m:
            hashes = m.group(1)
            start_content = i + m.end()
            terminator = '"' + hashes
            j = text.find(terminator, start_content)
            if j < 0:
                break
            content = text[start_content:j]
            new_content, cts, iss = rewrite_oven(content, rules)
            for k in counts:
                counts[k] += cts[k]
            issues.extend(iss)
            if new_content != content:
                edits.append((start_content, j, new_content))
            i = j + len(terminator)
            continue
        # Regular Rust string literal.
        if ch == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == '"':
                    break
                j += 1
            if j >= n:
                break
            content = text[i + 1 : j]
            is_label = bool(re.search(r"\.(?:encrypt|decrypt|mac|verify)\(\s*[0-9]+[A-Za-z]+\s*\)", content))
            if not is_label and any(marker in content for marker in (".encrypt(", ".decrypt(", ".mac(", ".verify(", "ElGamal.keygen")):
                new_content, cts, iss = rewrite_oven(content, rules)
                for k in counts:
                    counts[k] += cts[k]
                issues.extend(iss)
                if new_content != content:
                    edits.append((i + 1, j, new_content))
            i = j + 1
            continue
        i += 1
    if edits:
        out = text
        for s, e, rep in sorted(edits, key=lambda x: x[0], reverse=True):
            out = out[:s] + rep + out[e:]
    else:
        out = text
    return out, counts, issues


def rewrite_ts_file(text: str, rules: set[str]) -> tuple[str, dict[str, int], list[str]]:
    """Rewrite Oven snippets inside TypeScript template/string literals."""
    edits: list[tuple[int, int, str]] = []
    counts = {"arg-order-8b": 0, "elgamal-keygen-8b": 0}
    issues: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            j = text.find("\n", i + 2)
            i = n if j < 0 else j + 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            j = text.find("*/", i + 2)
            i = n if j < 0 else j + 2
            continue
        if ch in ("`", '"', "'"):
            quote = ch
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == quote:
                    break
                j += 1
            if j >= n:
                break
            content = text[i + 1 : j]
            if any(marker in content for marker in (".encrypt(", ".decrypt(", ".mac(", ".verify(", "ElGamal.keygen")):
                new_content, cts, iss = rewrite_oven(content, rules)
                for k in counts:
                    counts[k] += cts[k]
                issues.extend(iss)
                if new_content != content:
                    edits.append((i + 1, j, new_content))
            i = j + 1
            continue
        i += 1
    if edits:
        out = text
        for s, e, rep in sorted(edits, key=lambda x: x[0], reverse=True):
            out = out[:s] + rep + out[e:]
    else:
        out = text
    return out, counts, issues


def corpus_for(path: Path, root: Path) -> str:
    rel = path.relative_to(root).as_posix()
    if rel.startswith("tests/"):
        return "tests"
    if rel.startswith("benchmarks/"):
        return "benchmarks"
    if rel.startswith("compiler/crates/proofoven-eval/stdlib/"):
        return "stdlib"
    if rel.endswith(".rs") or rel.endswith(".rs.in"):
        return "rust_inline"
    if rel.startswith("docs/") or rel == "README.md":
        return "docs"
    if rel.startswith("specs/"):
        return "specs"
    if rel.startswith("website/src/"):
        return "website"
    if rel.startswith("editors/"):
        return "editors"
    return "other"


def discover_files(root: Path) -> list[Path]:
    files: set[Path] = set()
    skip_dirs = {".git", "target", "node_modules", "lean", ".lake", "dist", "build"}
    for base in [
        root / "tests",
        root / "benchmarks",
        root / "examples",
        root / "compiler" / "crates",
        root / "docs",
        root / "specs",
        root / "website" / "src",
        root / "editors",
    ]:
        if not base.exists():
            continue
        for p in base.rglob("*"):
            if not p.is_file():
                continue
            if any(part in skip_dirs for part in p.parts):
                continue
            relp = p.as_posix()
            if p.suffix == ".rs" and "/tests/" not in relp and "/benches/" not in relp and "benchmarks/" not in relp:
                continue
            if p.suffix in {".oven", ".rs", ".md", ".ts", ".tsx"} or p.name.endswith(".oven.md"):
                files.add(p)
    readme = root / "README.md"
    if readme.is_file():
        files.add(readme)
    return sorted(files)


def process_file(path: Path, root: Path, rules: set[str], write: bool = True) -> tuple[dict[str, int], list[str], bool]:
    text = path.read_text(encoding="utf-8")
    total = {"arg-order-8b": 0, "elgamal-keygen-8b": 0}
    if IGNORE_MARKER in text:
        return total, [], False
    issues: list[str] = []
    changed = False
    name = path.name
    if name.endswith(".oven.md"):
        new_text, cts, iss = rewrite_oven(text, rules)
        for k in total:
            total[k] += cts[k]
        issues.extend(iss)
        changed = new_text != text
        if changed and write:
            path.write_text(new_text, encoding="utf-8")
    elif path.suffix == ".oven":
        new_text, cts, iss = rewrite_oven(text, rules)
        for k in total:
            total[k] += cts[k]
        issues.extend(iss)
        changed = new_text != text
        if changed and write:
            path.write_text(new_text, encoding="utf-8")
    elif path.suffix == ".md":
        new_parts: list[str] = []
        last = 0
        changed_any = False
        for s, e in iter_markdown_oven_ranges(text, whole_file=False):
            new_parts.append(text[last:s])
            body = text[s:e]
            new_body, cts, iss = rewrite_oven(body, rules)
            for k in total:
                total[k] += cts[k]
            issues.extend(iss)
            if new_body != body:
                changed_any = True
            new_parts.append(new_body)
            last = e
        new_parts.append(text[last:])
        new_text = "".join(new_parts)
        changed = changed_any
        if changed and write:
            path.write_text(new_text, encoding="utf-8")
    elif path.suffix == ".rs":
        new_text, cts, iss = rewrite_rust_file(text, rules)
        for k in total:
            total[k] += cts[k]
        issues.extend(iss)
        changed = new_text != text
        if changed and write:
            path.write_text(new_text, encoding="utf-8")
    elif path.suffix in {".ts", ".tsx"}:
        new_text, cts, iss = rewrite_ts_file(text, rules)
        for k in total:
            total[k] += cts[k]
        issues.extend(iss)
        changed = new_text != text
        if changed and write:
            path.write_text(new_text, encoding="utf-8")
    return total, issues, changed


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rule",
        choices=["all", "arg-order-8b", "elgamal-keygen-8b"],
        default="all",
    )
    parser.add_argument("--check", action="store_true", help="report remaining sites without writing")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args(argv)
    rules = {"arg-order-8b", "elgamal-keygen-8b"} if args.rule == "all" else {args.rule}
    root = args.root.resolve()
    files = discover_files(root)

    totals_by_corpus: dict[str, dict[str, int]] = {}
    changed_files: list[str] = []
    all_issues: list[tuple[str, str]] = []

    for path in files:
        corpus = corpus_for(path, root)
        cts, issues, changed = process_file(path, root, rules, write=not args.check)
        rel = path.relative_to(root).as_posix()
        if changed:
            changed_files.append(rel)
        if any(cts.values()):
            bucket = totals_by_corpus.setdefault(corpus, {"files": 0, "arg-order-8b": 0, "elgamal-keygen-8b": 0})
            bucket["files"] += 1
            for k in ("arg-order-8b", "elgamal-keygen-8b"):
                bucket[k] += cts[k]
        for iss in issues:
            all_issues.append((rel, iss))

    if args.check:
        if changed_files or all_issues:
            print(
                f"codemod_step8b --check: {len(changed_files)} file(s) need migration, "
                f"{len(all_issues)} issue(s)"
            )
            for rel in changed_files:
                print(f"  {rel}: contains pre-migration call site(s)")
            for rel, msg in all_issues:
                print(f"  {rel}: {msg}")
            return 1
        print("codemod_step8b --check: OK (no positional ambiguous calls / old ElGamal destructuring remain)")
        return 0

    print("codemod_step8b summary:")
    total_files = sum(v["files"] for v in totals_by_corpus.values())
    total_arg = sum(v["arg-order-8b"] for v in totals_by_corpus.values())
    total_eg = sum(v["elgamal-keygen-8b"] for v in totals_by_corpus.values())
    for corpus in sorted(totals_by_corpus):
        v = totals_by_corpus[corpus]
        print(
            f"  {corpus:<12} files={v['files']:<4} arg-order-8b={v['arg-order-8b']:<6} elgamal-keygen-8b={v['elgamal-keygen-8b']}"
        )
    print(f"  TOTAL        files={total_files:<4} arg-order-8b={total_arg:<6} elgamal-keygen-8b={total_eg}")
    if all_issues:
        print(f"  issues: {len(all_issues)}")
        for rel, msg in all_issues[:50]:
            print(f"    {rel}: {msg}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
