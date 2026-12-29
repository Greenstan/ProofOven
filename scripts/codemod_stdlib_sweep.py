#!/usr/bin/env python3
"""Stdlib cleanup codemods for Spec 14 STD-30/31/32.

Rules:
  adv-imports    Add explicit `import std.adv.*` for frontier namespaces used
                 without an import (STD-31).
  set-ops        Rewrite deprecated set-operation aliases to canonical operators
                 (STD-32): sym_diff -> xor, is_subset/is_superset -> <= / >=.
  oracle-rom     (opt-in, not in `all`) `oracles H: ROM(...)` -> `RandomOracle(...)`.
  stdlib-aliases Rewrite deprecated stdlib namespace duplicates to canonical
                 spellings (STD-30, STD-32).

Supports idempotent re-runs and `--check` (exits non-zero when a fix is needed).
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

FRONTIER_NAMES = [
    "TraitorTracing",
    "BroadcastEnc",
    "IPFE",
    "ABE",
    "PuncturedPRF",
    "iO",
    "VDF",
    "TLP",
    "LatticeTLP",
    "PQ_TLP",
    "FROST",
    "AdaptorSig",
    "PathORAM",
]
FRONTIER_SET = set(FRONTIER_NAMES)
IGNORE_MARKER = "@allow-missing-adv-import"
ALIAS_IGNORE_MARKER = "@allow-deprecated-stdlib-alias"

# Canonical rewrites for duplicate global/namespace exports (STD-30). Global
# top-level hash/curve names and the global `Lattice` namespace are canonical.
ALIAS_PATH_REWRITES: dict[str, str] = {
    "std.crypto.SHA256": "SHA256",
    "std.crypto.SHA3_256": "SHA3_256",
    "std.crypto.HMAC_SHA256": "HMAC_SHA256",
    "std.crypto.BLAKE3": "BLAKE3",
    "std.crypto.Poseidon2": "Poseidon2",
    "std.hash.SHA256": "SHA256",
    "std.hash.SHA3_256": "SHA3_256",
    "std.hash.HMAC_SHA256": "HMAC_SHA256",
    "std.hash.BLAKE3": "BLAKE3",
    "std.hash.Poseidon2": "Poseidon2",
    "std.ec.P256": "P256",
    "std.ec.P384": "P384",
    "std.ec.Ristretto255": "Ristretto255",
    "std.ec.BLS12_381": "BLS12_381",
    "std.ec.batch_ec_mul": "batch_ec_mul",
    "Curve.P256": "P256",
    "Curve.P384": "P384",
    "Curve.Ristretto255": "Ristretto255",
    "Curve.BLS12_381": "BLS12_381",
    "std.lattice.Lattice": "Lattice",
    "std.lattice.from_generating_set": "Lattice.from_generating_set",
    "std.lattice.q_ary_perp": "Lattice.q_ary_perp",
    "std.lattice.q_ary_image": "Lattice.q_ary_image",
    "std.lattice.ntru": "Lattice.ntru",
    "std.lattice.knapsack": "Lattice.knapsack",
    "std.lattice.kannan": "Lattice.kannan",
    "std.lattice.hnp": "Lattice.hnp",
}
# `oracle-rom` is opt-in (not part of `all`): `ROM` is still an accepted
# deprecated alias, and compiler tests deliberately exercise it. Apply it to
# user-facing material with `--rule oracle-rom --only examples docs website`.
ENABLE_ORACLE_ROM = False

ALIAS_KEYS_LONGEST_FIRST = sorted(ALIAS_PATH_REWRITES, key=len, reverse=True)

# Set-operation deprecations (STD-32); function calls are rewritten to operators.
SET_OP_CALL_REWRITES = {
    "sym_diff": "xor",
    "is_subset": "<=",
    "is_superset": ">=",
}


class Token:
    __slots__ = ("kind", "start", "end", "text")

    def __init__(self, kind: str, start: int, end: int, text: str):
        self.kind = kind
        self.start = start
        self.end = end
        self.text = text


def tokenize_oven(src: str) -> list[Token]:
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


def line_of(src: str, offset: int) -> int:
    return src.count("\n", 0, offset)


def aw_indent(line: str) -> str:
    return line[: len(line) - len(line.lstrip())]


def already_imported_adv(src: str) -> set[str]:
    imported: set[str] = set()
    for m in re.finditer(r"^[ \t]*import[ \t]+std\.adv\.([A-Za-z_][A-Za-z0-9_]*)", src, re.M):
        imported.add(m.group(1))
    for m in re.finditer(r"^[ \t]*import[ \t]+std\.adv\.\{([^}]*)\}", src, re.M):
        for part in m.group(1).split(","):
            part = part.strip()
            if not part:
                continue
            # tolerate `Name as Alias`
            name = part.split()[0]
            imported.add(name)
    return imported


def declared_frontier_names(src: str) -> set[str]:
    declared: set[str] = set()
    for name in FRONTIER_NAMES:
        if re.search(
            rf"^[ \t]*(?:fn|scheme|module|const|type|struct|enum)[ \t]+{re.escape(name)}\b",
            src,
            re.M,
        ):
            declared.add(name)
    return declared


def used_bare_frontier_names(src: str) -> set[str]:
    toks = tokenize_oven(src)
    lines = src.splitlines()
    import_line_idx: set[int] = set()
    for i, line in enumerate(lines):
        if line.lstrip().startswith("import "):
            import_line_idx.add(i)
            # Mark continuation lines of grouped import if any.
            if "{" in line and "}" not in line:
                j = i + 1
                while j < len(lines) and "}" not in lines[j]:
                    import_line_idx.add(j)
                    j += 1
                if j < len(lines):
                    import_line_idx.add(j)
    used: set[str] = set()
    for idx, tok in enumerate(toks):
        if tok.kind != "ident" or tok.text not in FRONTIER_SET:
            continue
        ln = line_of(src, tok.start)
        if ln in import_line_idx:
            continue
        # Check previous non-space token: skip field accesses (`std.adv.FROST`) and declarations.
        prev_idx = idx - 1
        while prev_idx >= 0 and toks[prev_idx].kind == "punct" and toks[prev_idx].text in " \t":
            prev_idx -= 1
        if prev_idx >= 0 and toks[prev_idx].kind == "punct" and toks[prev_idx].text == ".":
            continue
        if prev_idx >= 0 and toks[prev_idx].kind == "ident" and toks[prev_idx].text in (
            "fn",
            "scheme",
            "module",
            "const",
            "type",
            "struct",
            "enum",
        ):
            continue
        # Only count namespace-style method calls (`Name.method(` or `Name(`),
        # not assumption descriptor field reads such as `PQ_TLP.__type`.
        next_idx = idx + 1
        if next_idx >= len(toks):
            continue
        if toks[next_idx].kind == "punct" and toks[next_idx].text == "(":
            used.add(tok.text)
        elif (
            toks[next_idx].kind == "punct"
            and toks[next_idx].text == "."
            and next_idx + 2 < len(toks)
            and toks[next_idx + 1].kind == "ident"
            and not toks[next_idx + 1].text.startswith("__")
            and toks[next_idx + 2].kind == "punct"
            and toks[next_idx + 2].text == "("
        ):
            used.add(tok.text)
    return used


def add_adv_imports(src: str) -> tuple[str, int]:
    if IGNORE_MARKER in src:
        return src, 0
    used = used_bare_frontier_names(src)
    if not used:
        return src, 0
    missing = sorted(used - already_imported_adv(src) - declared_frontier_names(src))
    if not missing:
        return src, 0
    if len(missing) == 1:
        import_line = f"import std.adv.{missing[0]}"
    else:
        import_line = "import std.adv.{" + ", ".join(missing) + "}"

    lines = src.splitlines(keepends=True)
    insert_idx = 0
    i = 0
    while i < len(lines):
        stripped = lines[i].strip()
        if stripped == "" or stripped.startswith("//") or stripped.startswith("/*"):
            i += 1
            continue
        if stripped.startswith("level ") or stripped.startswith("import "):
            i += 1
            insert_idx = i
            continue
        break
    # If the file begins with code (no header), insert at top; comments remain above if present.
    if insert_idx == 0:
        # preserve leading comment/blank lines
        i = 0
        while i < len(lines):
            stripped = lines[i].strip()
            if stripped == "" or stripped.startswith("//") or stripped.startswith("/*"):
                i += 1
                continue
            break
        insert_idx = i
    if insert_idx > 0 and lines[insert_idx - 1] and not lines[insert_idx - 1].endswith("\n"):
        lines[insert_idx - 1] += "\n"
    lines.insert(insert_idx, import_line + "\n")
    return "".join(lines), len(missing)


def canonicalize_import_lines(src: str) -> tuple[str, int]:
    """Drop imports of deprecated aliases whose canonical spelling is in scope
    (global prelude names / the global `Lattice` namespace)."""
    out_lines: list[str] = []
    changed = 0
    for line in src.splitlines(keepends=True):
        nl = "\n" if line.endswith("\n") else ""
        body = line[:-1] if nl else line
        m = re.match(r"^(\s*)import\s+(.*)$", body)
        if not m:
            out_lines.append(line)
            continue
        indent, rest = m.group(1), m.group(2).strip()
        # Preserve trailing line comment, if any.
        comment = ""
        if "//" in rest:
            code, comment = rest.split("//", 1)
            rest = code.strip()
            comment = "//" + comment
        # Split top-level comma-separated import items (respecting braces).
        items: list[str] = []
        depth = 0
        cur = ""
        for ch in rest:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
            if ch == "," and depth == 0:
                items.append(cur.strip())
                cur = ""
            else:
                cur += ch
        if cur.strip():
            items.append(cur.strip())
        kept: list[str] = []
        for item in items:
            gm = re.match(r"^([A-Za-z0-9_.]+)\.\{([^}]*)\}$", item)
            if gm:
                prefix = gm.group(1)
                members = [x.strip() for x in gm.group(2).split(",") if x.strip()]
                kept_members = []
                for member in members:
                    full = f"{prefix}.{member}"
                    if full in ALIAS_PATH_REWRITES:
                        changed += 1
                    else:
                        kept_members.append(member)
                if len(kept_members) == len(members):
                    kept.append(item)
                elif not kept_members:
                    changed += 1
                elif len(kept_members) == 1:
                    kept.append(f"{prefix}.{kept_members[0]}")
                    changed += 1
                else:
                    kept.append(f"{prefix}.{{{', '.join(kept_members)}}}")
                    changed += 1
            elif item in ALIAS_PATH_REWRITES:
                changed += 1
            else:
                kept.append(item)
        if not kept:
            continue
        rebuilt = indent + "import " + ", ".join(kept)
        if comment:
            rebuilt += " " + comment
        out_lines.append(rebuilt + nl)
    return "".join(out_lines), changed


def rewrite_aliases_in_oven(src: str) -> tuple[str, int]:
    src, import_changes = canonicalize_import_lines(src)
    """Rewrite dotted stdlib duplicate paths token-wise and set-operator call aliases."""
    toks = tokenize_oven(src)
    # Build identifier token spans joined by dots -> path spans.
    edits: list[tuple[int, int, str]] = []
    i = 0
    while i < len(toks):
        # Match dotted path starting at ident.
        if toks[i].kind != "ident":
            i += 1
            continue
        parts = [toks[i]]
        j = i + 1
        while (
            j + 1 < len(toks)
            and toks[j].kind == "punct"
            and toks[j].text == "."
            and toks[j + 1].kind == "ident"
        ):
            parts.append(toks[j + 1])
            j += 2
        if len(parts) >= 2:
            path = ".".join(p.text for p in parts)
            replaced = False
            for old in ALIAS_KEYS_LONGEST_FIRST:
                if path == old or path.startswith(old + "."):
                    suffix = path[len(old):]
                    edits.append((parts[0].start, parts[-1].end, ALIAS_PATH_REWRITES[old] + suffix))
                    replaced = True
                    break
            if replaced:
                i = j if j > i else i + 1
                continue
        i = j if j > i else i + 1

    # Deprecated oracle model alias in protocol `oracles` clauses:
    # `oracles H: ROM("tag")` -> `oracles H: RandomOracle("tag")`. Only clause
    # entries are rewritten; threat clauses (`... in ROM(H)`) are a different
    # construct and are left alone.
    src_lines = src.splitlines()
    for idx, tok in enumerate(toks if ENABLE_ORACLE_ROM else []):
        if tok.kind != "ident" or tok.text != "ROM":
            continue
        nxt = toks[idx + 1] if idx + 1 < len(toks) else None
        if nxt is None or nxt.kind != "punct" or nxt.text != "(":
            continue
        ln = line_of(src, tok.start)
        if ln < 0 or ln >= len(src_lines):
            continue
        stripped = src_lines[ln].lstrip()
        in_clause = stripped.startswith("oracles")
        if not in_clause and re.match(r"[A-Za-z_]\w*\s*:\s*ROM\s*\(", stripped):
            for back in range(ln - 1, max(-1, ln - 8), -1):
                prev = src_lines[back].lstrip()
                if prev.startswith("oracles"):
                    in_clause = True
                    break
                if not re.match(r"[A-Za-z_]\w*\s*:", prev):
                    break
        if in_clause:
            edits.append((tok.start, tok.end, "RandomOracle"))

    # Set operator call aliases: `sym_diff(A, B)` -> `(A xor B)`, etc.
    toks2 = tokenize_oven(src)
    paren_stack: list[int] = []
    for idx, tok in enumerate(toks2):
        if tok.kind == "punct" and tok.text == "(":
            paren_stack.append(idx)
        elif tok.kind == "punct" and tok.text == ")":
            if paren_stack:
                paren_stack.pop()
    # Find call tokens and matching paren + top-level comma.
    def find_matching(open_idx: int) -> int | None:
        depth = 0
        for k in range(open_idx, len(toks2)):
            t = toks2[k]
            if t.kind == "punct" and t.text == "(":
                depth += 1
            elif t.kind == "punct" and t.text == ")":
                depth -= 1
                if depth == 0:
                    return k
        return None

    def split_args(open_idx: int, close_idx: int) -> list[tuple[int, int]] | None:
        ranges = []
        depth = 0
        seg_start = toks2[open_idx].end
        for k in range(open_idx + 1, close_idx):
            t = toks2[k]
            if t.kind == "punct" and t.text in "([{":
                depth += 1
            elif t.kind == "punct" and t.text in ")]}":
                depth -= 1
            elif t.kind == "punct" and t.text == "," and depth == 0:
                ranges.append((seg_start, t.start))
                seg_start = t.end
        ranges.append((seg_start, toks2[close_idx].start))
        if any(src[s:e].strip() for s, e in ranges):
            return ranges
        return []

    for idx, tok in enumerate(toks2):
        if tok.kind != "ident" or tok.text not in SET_OP_CALL_REWRITES:
            continue
        # must be a bare call (not field/method access, not declaration)
        if idx > 0 and toks2[idx - 1].kind == "punct" and toks2[idx - 1].text == ".":
            continue
        if idx > 0 and toks2[idx - 1].kind == "ident" and toks2[idx - 1].text in ("fn", "scheme"):
            continue
        if idx + 1 >= len(toks2) or not (toks2[idx + 1].kind == "punct" and toks2[idx + 1].text == "("):
            continue
        close_idx = find_matching(idx + 1)
        if close_idx is None:
            continue
        args = split_args(idx + 1, close_idx)
        if args is None or len(args) != 2:
            continue
        a = src[args[0][0] : args[0][1]].strip()
        b = src[args[1][0] : args[1][1]].strip()
        op = SET_OP_CALL_REWRITES[tok.text]
        edits.append((tok.start, toks2[close_idx].end, f"({a} {op} {b})"))

    if not edits:
        return src, import_changes
    out = src
    for start, end, rep in sorted(edits, key=lambda x: x[0], reverse=True):
        out = out[:start] + rep + out[end:]
    return out, import_changes + len(edits)


def looks_like_oven(content: str, markers: tuple[str, ...]) -> bool:
    if "\n" in content:
        return True
    if "\\n" in content:
        # Rust string with escaped newlines: require an Oven statement keyword
        # so human-readable assertion messages are not rewritten.
        return any(
            k in content
            for k in (
                "theorem ",
                "lemma ",
                "refine ",
                "proof:",
                "claim:",
                "bound:",
                "params:",
                "test ",
                "protocol ",
                "module ",
                "scheme ",
                "fn ",
                "let ",
                "import ",
                "level ",
                "assert(",
                "zk_tx ",
            )
        )
    stripped = content.lstrip()
    if stripped.startswith(
        (
            "import ",
            "level ",
            "fn ",
            "test ",
            "protocol ",
            "module ",
            "scheme ",
            "let ",
            "assert(",
            "zk_tx ",
            "const ",
            "type ",
            "struct ",
        )
    ):
        return True
    # Single-line Oven call snippets (e.g. `std.crypto.SHA3_256("abc")`) have a
    # call parenthesis; bare expected-output strings (`"Curve.P256"`) do not.
    return "(" in content and any(m in content for m in markers)


def rewrite_rust_file(text: str, rules: set[str]) -> tuple[str, int, int]:
    """Rewrite Oven snippets inside Rust string and raw-string literals."""
    edits: list[tuple[int, int, str]] = []
    adv_count = 0
    alias_count = 0
    markers = (
        ".keygen(",
        ".setup(",
        ".eval(",
        ".lock(",
        ".unlock(",
        ".encrypt(",
        ".decrypt(",
        "sym_diff(",
        "is_subset(",
        "is_superset(",
        "std.crypto.",
        "std.hash.",
        "std.ec.",
        "std.lattice.",
        "Curve.",
    )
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
        m = re.match(r'b?r(#*)"', text[i:])
        if m:
            hashes = m.group(1)
            start_content = i + m.end()
            terminator = '"' + hashes
            j = text.find(terminator, start_content)
            if j < 0:
                break
            content = text[start_content:j]
            if looks_like_oven(content, markers):
                new_content = content
                if "alias-8b" in rules or "stdlib-aliases" in rules or "set-ops" in rules:
                    new_content, c = rewrite_aliases_in_oven(new_content)
                    alias_count += c
                if "adv-imports" in rules and ("\n" in content):
                    new_content, c = add_adv_imports(new_content)
                    adv_count += c
                if new_content != content:
                    edits.append((start_content, j, new_content))
            i = j + len(terminator)
            continue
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
            if looks_like_oven(content, markers):
                new_content = content
                if "stdlib-aliases" in rules or "set-ops" in rules:
                    new_content, c = rewrite_aliases_in_oven(new_content)
                    alias_count += c
                if "adv-imports" in rules and ("\n" in content):
                    new_content, c = add_adv_imports(new_content)
                    adv_count += c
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
    return out, adv_count, alias_count


def rewrite_ts_file(text: str, rules: set[str]) -> tuple[str, int, int]:
    edits: list[tuple[int, int, str]] = []
    adv_count = 0
    alias_count = 0
    markers = (
        ".keygen(",
        ".setup(",
        ".eval(",
        ".lock(",
        ".unlock(",
        ".encrypt(",
        ".decrypt(",
        "std.crypto.",
        "std.hash.",
        "std.ec.",
        "std.lattice.",
        "Curve.",
    )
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
            if looks_like_oven(content, markers):
                new_content = content
                if "stdlib-aliases" in rules or "set-ops" in rules:
                    new_content, c = rewrite_aliases_in_oven(new_content)
                    alias_count += c
                if "adv-imports" in rules:
                    new_content, c = add_adv_imports(new_content)
                    adv_count += c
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
    return out, adv_count, alias_count


def iter_markdown_oven_ranges(text: str):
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
        fence, info = m.group(2), m.group(3).strip()
        lang = info.split()[0] if info.split() else ""
        start_idx = i + 1
        i += 1
        while i < len(lines):
            if re.match(rf"^[ \t]*{re.escape(fence[0])}{{{len(fence)},}}[ \t]*$", lines[i].rstrip("\r\n")):
                break
            i += 1
        end_idx = i
        if lang == "oven" and start_idx < len(lines):
            body_start = offsets[start_idx]
            body_end = offsets[end_idx] if end_idx < len(offsets) else len(text)
            yield body_start, body_end
        i += 1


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
            if not p.is_file() or any(part in skip_dirs for part in p.parts):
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


def process_file(path: Path, rules: set[str]) -> tuple[int, int, bool]:
    text = path.read_text(encoding="utf-8")
    if IGNORE_MARKER in text:
        return 0, 0, False
    if ALIAS_IGNORE_MARKER in text:
        # Negative tests intentionally exercise deprecated aliases.
        rules = rules - {"stdlib-aliases", "set-ops"}
    adv = 0
    aliases = 0
    changed = False
    if path.name.endswith(".oven.md") or path.suffix == ".oven":
        new_text = text
        if "stdlib-aliases" in rules or "set-ops" in rules:
            new_text, c = rewrite_aliases_in_oven(new_text)
            aliases += c
        if "adv-imports" in rules:
            new_text, c = add_adv_imports(new_text)
            adv += c
        changed = new_text != text
        if changed:
            path.write_text(new_text, encoding="utf-8")
    elif path.suffix == ".md":
        parts: list[str] = []
        last = 0
        changed_any = False
        for s, e in iter_markdown_oven_ranges(text):
            parts.append(text[last:s])
            body = text[s:e]
            new_body = body
            if "stdlib-aliases" in rules or "set-ops" in rules:
                new_body, c = rewrite_aliases_in_oven(new_body)
                aliases += c
            if "adv-imports" in rules and ("\n" in body):
                new_body, c = add_adv_imports(new_body)
                adv += c
            if new_body != body:
                changed_any = True
            parts.append(new_body)
            last = e
        parts.append(text[last:])
        new_text = "".join(parts)
        changed = changed_any
        if changed:
            path.write_text(new_text, encoding="utf-8")
    elif path.suffix == ".rs":
        new_text, adv, aliases = rewrite_rust_file(text, rules)
        changed = new_text != text
        if changed:
            path.write_text(new_text, encoding="utf-8")
    elif path.suffix in {".ts", ".tsx"}:
        new_text, adv, aliases = rewrite_ts_file(text, rules)
        changed = new_text != text
        if changed:
            path.write_text(new_text, encoding="utf-8")
    return adv, aliases, changed


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rule",
        choices=["all", "adv-imports", "set-ops", "stdlib-aliases", "oracle-rom"],
        default="all",
    )
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument(
        "--only",
        nargs="+",
        default=None,
        help="restrict to these repo-relative top-level paths (e.g. examples docs website)",
    )
    args = parser.parse_args(argv)
    global ENABLE_ORACLE_ROM
    if args.rule == "all":
        rules = {"adv-imports", "stdlib-aliases", "set-ops"}
    elif args.rule == "set-ops":
        rules = {"stdlib-aliases", "set-ops"}
    elif args.rule == "oracle-rom":
        ENABLE_ORACLE_ROM = True
        rules = {"stdlib-aliases"}
    else:
        rules = {args.rule}
    root = args.root.resolve()
    files = discover_files(root)
    if args.only:
        prefixes = tuple(o.rstrip("/") + "/" for o in args.only)
        files = [f for f in files if f.relative_to(root).as_posix().startswith(prefixes)]
    # --check must not mutate files; use a temporary copy of each file?
    # process_file writes when changes happen; implement save/restore for check.
    changed_files: list[str] = []
    adv_total = 0
    alias_total = 0
    for path in files:
        original = path.read_text(encoding="utf-8") if args.check else None
        a, al, changed = process_file(path, rules)
        if args.check and original is not None:
            now = path.read_text(encoding="utf-8")
            if now != original:
                path.write_text(original, encoding="utf-8")
                changed = True
        if changed:
            changed_files.append(path.relative_to(root).as_posix())
        adv_total += a
        alias_total += al
    if args.check:
        if changed_files:
            print(f"codemod_stdlib_sweep --check: {len(changed_files)} file(s) need migration")
            for rel in changed_files[:200]:
                print(f"  {rel}")
            return 1
        print("codemod_stdlib_sweep --check: OK")
        return 0
    print(
        f"codemod_stdlib_sweep: files={len(changed_files)} adv_imports={adv_total} aliases={alias_total}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
