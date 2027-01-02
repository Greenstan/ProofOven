#!/usr/bin/env python3
"""Canonical keyword parity checker and synchronizer (Spec 14 J.7-6, TOOL-20, SYN-16, Spec 15 D12).

Parses `compiler/crates/proofoven-syntax/src/keywords.rs` as the single source of truth and
verifies 100% parity across:
  1. compiler/crates/proofoven-syntax/src/lexer/keywords.rs
  2. editors/vscode/syntaxes/oven.tmLanguage.json
  3. editors/neovim/syntax/oven.vim
  4. editors/git/ProofOven.sublime-syntax
  5. website/src/lib/oven-highlight.ts
  6. website/src/lib/keyword-reference.ts

Usage:
  python3 scripts/sync_keywords.py --check   # exit 0 on parity, non-zero with exact diff on drift
  python3 scripts/sync_keywords.py --write   # sync generated keyword sets in the 4 highlighters
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KEYWORDS_RS = ROOT / "compiler/crates/proofoven-syntax/src/keywords.rs"
LEXER_RS = ROOT / "compiler/crates/proofoven-syntax/src/lexer/keywords.rs"
TM_GRAMMAR = ROOT / "editors/vscode/syntaxes/oven.tmLanguage.json"
VIM_SYNTAX = ROOT / "editors/neovim/syntax/oven.vim"
SUBLIME_SYNTAX = ROOT / "editors/git/ProofOven.sublime-syntax"
WEB_HIGHLIGHT = ROOT / "website/src/lib/oven-highlight.ts"
KEYWORD_REF = ROOT / "website/src/lib/keyword-reference.ts"

FORBIDDEN_PHANTOMS = ("oracle_model",)


@dataclass(frozen=True)
class HardKw:
    lexeme: str
    kind: str
    role: str


@dataclass(frozen=True)
class ContextualKw:
    lexeme: str
    position_rule: str
    highlight_group: str


@dataclass(frozen=True)
class CanonicalTables:
    hard: list[HardKw]
    declarations: list[ContextualKw]
    contextual: list[ContextualKw]
    operator_words: list[str]
    scheme_kinds: list[str]

    @property
    def hard_set(self) -> set[str]:
        return {k.lexeme for k in self.hard}

    @property
    def unconditional_decls(self) -> list[str]:
        return [d.lexeme for d in self.declarations if d.highlight_group == "Declaration"]

    @property
    def contextual_decls(self) -> list[str]:
        return [d.lexeme for d in self.declarations if d.highlight_group == "ContextualDeclaration"]

    @property
    def operator_and_quantifier_words(self) -> list[str]:
        quants = [k.lexeme for k in self.hard if k.role == "ReservedUnsupportedQuantifier"]
        out = list(self.operator_words)
        for q in quants:
            if q not in out:
                out.append(q)
        return out

    @property
    def control_keywords(self) -> list[str]:
        excluded_hard_roles = {"BooleanLiteral", "ReservedUnsupportedQuantifier"}
        op_set = set(self.operator_words)
        hard_control = [
            k.lexeme
            for k in self.hard
            if k.lexeme != "module"
            and k.role not in excluded_hard_roles
            and k.lexeme not in op_set
        ]
        ctx_control = [
            c.lexeme for c in self.contextual if c.highlight_group == "Control"
        ]
        return hard_control + ctx_control

    @property
    def contextual_only(self) -> list[str]:
        return [c.lexeme for c in self.contextual if c.highlight_group == "ContextualOnly"]

    @property
    def web_keyword_words(self) -> list[str]:
        return self.control_keywords + self.operator_and_quantifier_words

    @property
    def required_contextual_ref_entries(self) -> set[str]:
        hard = self.hard_set
        decls = {d.lexeme for d in self.declarations} - hard
        ctxs = {c.lexeme for c in self.contextual}
        ops = set(self.operator_words) - hard
        kinds = set(self.scheme_kinds)
        return decls | ctxs | ops | kinds


def _extract_array_block(src: str, const_name: str) -> str:
    m = re.search(
        rf"pub const {re.escape(const_name)}\s*:\s*&\[[^\]]+\]\s*=\s*&\[(.*?)\];",
        src,
        re.S,
    )
    if not m:
        raise ValueError(f"Could not find `pub const {const_name}` in {KEYWORDS_RS}")
    return m.group(1)


def parse_keywords_rs(path: Path = KEYWORDS_RS) -> CanonicalTables:
    src = path.read_text(encoding="utf-8")

    hard_block = _extract_array_block(src, "HARD_KEYWORDS")
    hard = [
        HardKw(lexeme=m.group(1), kind=m.group(2), role=m.group(3))
        for m in re.finditer(
            r'HardKeywordSpec\s*\{\s*lexeme:\s*"([^"]+)"\s*,\s*kind:\s*HardKeywordKind::([A-Za-z0-9_]+)\s*,\s*role:\s*KeywordRole::([A-Za-z0-9_]+)\s*,?\s*\}',
            hard_block,
        )
    ]

    def parse_ctx_specs(const_name: str) -> list[ContextualKw]:
        block = _extract_array_block(src, const_name)
        return [
            ContextualKw(lexeme=m.group(1), position_rule=m.group(2), highlight_group=m.group(3))
            for m in re.finditer(
                r'ContextualKeywordSpec\s*\{\s*lexeme:\s*"([^"]+)"\s*,\s*position_rule:\s*"((?:\\.|[^"\\])*)"\s*,\s*highlight_group:\s*HighlightGroup::([A-Za-z0-9_]+)\s*,?\s*\}',
                block,
            )
        ]

    declarations = parse_ctx_specs("DECLARATION_KEYWORDS")
    contextual = parse_ctx_specs("CONTEXTUAL_KEYWORDS")

    op_block = _extract_array_block(src, "OPERATOR_WORDS")
    operator_words = re.findall(r'"([^"]+)"', op_block)

    kind_block = _extract_array_block(src, "SCHEME_KINDS")
    scheme_kinds = re.findall(r'"([^"]+)"', kind_block)

    if not hard or not declarations or not contextual or not operator_words or not scheme_kinds:
        raise ValueError(f"Parsed incomplete canonical keyword tables from {path}")

    return CanonicalTables(
        hard=hard,
        declarations=declarations,
        contextual=contextual,
        operator_words=operator_words,
        scheme_kinds=scheme_kinds,
    )


def _diff_sets(label: str, expected: set[str], actual: set[str]) -> list[str]:
    errors: list[str] = []
    missing = sorted(expected - actual)
    extra = sorted(actual - expected)
    if missing:
        errors.append(f"{label}: missing {len(missing)} item(s): {', '.join(missing)}")
    if extra:
        errors.append(f"{label}: unexpected {len(extra)} item(s): {', '.join(extra)}")
    return errors


def _extract_word_alternation(regex: str, label: str) -> set[str]:
    m = re.fullmatch(r"\\b\(([A-Za-z0-9_|]+)\)\\b", regex)
    if not m:
        raise ValueError(f"{label}: expected `\\b(a|b|...)\\b`, got {regex!r}")
    return set(m.group(1).split("|"))


def check_lexer(tables: CanonicalTables) -> list[str]:
    errors: list[str] = []
    src = LEXER_RS.read_text(encoding="utf-8")
    m = re.search(r"pub fn keyword_or_ident\(text:\s*&str\)\s*->\s*TokenKind\s*\{(.*?)\}", src, re.S)
    if not m:
        errors.append("lexer/keywords.rs: `pub fn keyword_or_ident` not found")
        return errors
    body = m.group(1)
    if "crate::keywords::hard_keyword_token" not in body:
        errors.append("lexer/keywords.rs: `keyword_or_ident` does not delegate to `crate::keywords::hard_keyword_token`")

    kw_src = KEYWORDS_RS.read_text(encoding="utf-8")
    lookup_m = re.search(r"pub fn lookup_hard_keyword\(text:\s*&str\).*?match text \{(.*?)\}", kw_src, re.S)
    if not lookup_m:
        errors.append("keywords.rs: `lookup_hard_keyword` match table not found")
    else:
        matched = {m2.group(1) for m2 in re.finditer(r'"([a-z_]+)"\s*=>\s*\d+', lookup_m.group(1))}
        errors.extend(_diff_sets("keywords.rs::lookup_hard_keyword", tables.hard_set, matched))
    return errors


def check_tm_grammar(tables: CanonicalTables) -> list[str]:
    errors: list[str] = []
    raw = TM_GRAMMAR.read_text(encoding="utf-8")
    for phantom in FORBIDDEN_PHANTOMS:
        if phantom in raw:
            errors.append(f"oven.tmLanguage.json: forbidden phantom `{phantom}` still present")

    doc = json.loads(raw)
    repo = doc["repository"]

    decl_words = _extract_word_alternation(repo["declarations"]["match"], "tm.declarations")
    errors.extend(_diff_sets("oven.tmLanguage.json#declarations", set(tables.unconditional_decls), decl_words))

    kw_patterns = repo["keywords"]["patterns"]
    ctrl_pat = next(p for p in kw_patterns if p["name"] == "keyword.control.oven")
    op_pat = next(p for p in kw_patterns if p["name"] == "keyword.operator.word.oven")
    bool_pat = next(p for p in kw_patterns if p["name"] == "constant.language.boolean.oven")

    ctrl_words = _extract_word_alternation(ctrl_pat["match"], "tm.keywords.control")
    errors.extend(_diff_sets("oven.tmLanguage.json#keywords(control)", set(tables.control_keywords), ctrl_words))

    op_words = _extract_word_alternation(op_pat["match"], "tm.keywords.operator")
    errors.extend(
        _diff_sets("oven.tmLanguage.json#keywords(operator)", set(tables.operator_and_quantifier_words), op_words)
    )

    bool_words = _extract_word_alternation(bool_pat["match"], "tm.keywords.boolean")
    for b in ("true", "false"):
        if b not in bool_words:
            errors.append(f"oven.tmLanguage.json#keywords(boolean): missing `{b}`")

    for ctx_only in tables.contextual_only:
        if ctx_only in ctrl_words or ctx_only in decl_words:
            errors.append(f"oven.tmLanguage.json: contextual-only `{ctx_only}` must not be in unconditional keywords/declarations")

    # Contextual `reduction` rule
    if "reduction" not in repo or r"\b(reduction)\s+" not in repo["reduction"]["begin"]:
        errors.append("oven.tmLanguage.json: missing contextual #reduction rule")

    # Contextual `is` + SCHEME_KINDS in #scheme
    scheme_rule = repo.get("scheme")
    if not scheme_rule:
        errors.append("oven.tmLanguage.json: missing #scheme contextual rule")
    else:
        is_sub = next((p for p in scheme_rule.get("patterns", []) if r"\b(is)\b" in p.get("begin", "")), None)
        if not is_sub:
            errors.append("oven.tmLanguage.json#scheme: missing contextual `is` begin rule")
        else:
            kind_pat = next(
                (p for p in is_sub.get("patterns", []) if p.get("name") == "support.type.scheme-kind.oven"),
                None,
            )
            if not kind_pat:
                errors.append("oven.tmLanguage.json#scheme: missing support.type.scheme-kind.oven pattern")
            else:
                got_kinds = _extract_word_alternation(kind_pat["match"], "tm.scheme-kinds")
                errors.extend(_diff_sets("oven.tmLanguage.json#scheme-kinds", set(tables.scheme_kinds), got_kinds))

    # Contextual `is` in #claim (Spec 15 D12)
    claim_patterns = repo.get("claim", {}).get("patterns", [])
    if not any(r"\b(is)\s+" in p.get("match", "") for p in claim_patterns):
        errors.append("oven.tmLanguage.json#claim: missing contextual `is` rule (Spec 15 D12)")

    # Shorthand scheme method head rule (Spec 13 Step 1)
    shorthand_rule = repo.get("shorthand-method")
    if not shorthand_rule or shorthand_rule.get("captures", {}).get("1", {}).get("name") != "entity.name.function.oven":
        errors.append("oven.tmLanguage.json: missing #shorthand-method rule (Spec 13 Step 1)")

    return errors


def check_sublime_syntax(tables: CanonicalTables) -> list[str]:
    errors: list[str] = []
    raw = SUBLIME_SYNTAX.read_text(encoding="utf-8")
    for phantom in FORBIDDEN_PHANTOMS:
        if phantom in raw:
            errors.append(f"ProofOven.sublime-syntax: forbidden phantom `{phantom}` still present")

    try:
        import yaml  # type: ignore

        doc = yaml.safe_load(raw)
        contexts = doc["contexts"]
        decl_match = contexts["declarations"][0]["match"]
        ctrl_match = next(r["match"] for r in contexts["keywords"] if r.get("scope") == "keyword.control.oven")
        op_match = next(r["match"] for r in contexts["keywords"] if r.get("scope") == "keyword.operator.word.oven")
        bool_match = next(
            r["match"] for r in contexts["keywords"] if r.get("scope") == "constant.language.boolean.oven"
        )
        scheme_is_rules = contexts.get("scheme-is-body", [])
        kind_match = next(
            (r["match"] for r in scheme_is_rules if r.get("scope") == "support.type.scheme-kind.oven"),
            None,
        )
        has_scheme_is = any(r.get("match") == r"\b(is)\b" for r in contexts.get("scheme-body", []))
        has_claim_is = any(r"\b(is)\s+" in r.get("match", "") for r in contexts.get("claim-body", []))
        has_reduction = any(r"\b(reduction)\s+" in r.get("match", "") for r in contexts.get("reduction", []))
        has_shorthand_method = any(
            r.get("captures", {}).get(1) == "entity.name.function.oven"
            for r in contexts.get("shorthand-method", [])
        )
    except ImportError:
        # Stdlib fallback if PyYAML is unavailable.
        m_decl = re.search(r"declarations:\s*\n\s*-\s*match:\s*'([^']+)'", raw)
        m_ctrl = re.search(r"keywords:\s*\n\s*-\s*match:\s*'([^']+)'", raw)
        m_op = re.search(r"-\s*match:\s*'([^']+)'\s*\n\s*scope:\s*keyword\.operator\.word\.oven", raw)
        m_bool = re.search(r"-\s*match:\s*'([^']+)'\s*\n\s*scope:\s*constant\.language\.boolean\.oven", raw)
        m_kind = re.search(r"-\s*match:\s*'([^']+)'\s*\n\s*scope:\s*support\.type\.scheme-kind\.oven", raw)
        decl_match = m_decl.group(1) if m_decl else ""
        ctrl_match = m_ctrl.group(1) if m_ctrl else ""
        op_match = m_op.group(1) if m_op else ""
        bool_match = m_bool.group(1) if m_bool else ""
        kind_match = m_kind.group(1) if m_kind else None
        has_scheme_is = r"match: '\b(is)\b'" in raw and "scheme-is-body:" in raw
        has_claim_is = r"match: '\b(is)\s+({{dotted}})'" in raw
        has_reduction = r"match: '\b(reduction)\s+({{ident}})'" in raw
        has_shorthand_method = "shorthand-method:" in raw and "1: entity.name.function.oven" in raw

    decl_words = _extract_word_alternation(decl_match, "sublime.declarations")
    errors.extend(_diff_sets("ProofOven.sublime-syntax#declarations", set(tables.unconditional_decls), decl_words))

    ctrl_words = _extract_word_alternation(ctrl_match, "sublime.keywords.control")
    errors.extend(_diff_sets("ProofOven.sublime-syntax#keywords(control)", set(tables.control_keywords), ctrl_words))

    op_words = _extract_word_alternation(op_match, "sublime.keywords.operator")
    errors.extend(
        _diff_sets("ProofOven.sublime-syntax#keywords(operator)", set(tables.operator_and_quantifier_words), op_words)
    )

    bool_words = _extract_word_alternation(bool_match, "sublime.keywords.boolean")
    for b in ("true", "false"):
        if b not in bool_words:
            errors.append(f"ProofOven.sublime-syntax#keywords(boolean): missing `{b}`")

    for ctx_only in tables.contextual_only:
        if ctx_only in ctrl_words or ctx_only in decl_words:
            errors.append(
                f"ProofOven.sublime-syntax: contextual-only `{ctx_only}` must not be in unconditional keywords/declarations"
            )

    if not has_reduction:
        errors.append("ProofOven.sublime-syntax: missing contextual reduction rule")
    if not has_scheme_is:
        errors.append("ProofOven.sublime-syntax: missing contextual `is` in scheme-body")
    if not has_claim_is:
        errors.append("ProofOven.sublime-syntax: missing contextual `is` in claim-body (Spec 15 D12)")
    if not has_shorthand_method:
        errors.append("ProofOven.sublime-syntax: missing shorthand-method context (Spec 13 Step 1)")
    if not kind_match:
        errors.append("ProofOven.sublime-syntax: missing support.type.scheme-kind.oven in scheme-is-body")
    else:
        got_kinds = _extract_word_alternation(kind_match, "sublime.scheme-kinds")
        errors.extend(_diff_sets("ProofOven.sublime-syntax#scheme-kinds", set(tables.scheme_kinds), got_kinds))

    return errors


def _extract_vim_word_group(raw: str, group: str) -> set[str]:
    words: set[str] = set()
    for m in re.finditer(rf"^syn keyword {re.escape(group)}\s+(.+)$", raw, re.M):
        words.update(m.group(1).strip().split())
    for m in re.finditer(rf"^syn match {re.escape(group)}\s+/\\<([^/]+)\\>/\s*$", raw, re.M):
        pat = m.group(1)
        if pat.startswith(r"\(") and pat.endswith(r"\)"):
            pat = pat[2:-2]
        words.update(pat.split(r"\|"))
    return words


def check_vim_syntax(tables: CanonicalTables) -> list[str]:
    errors: list[str] = []
    raw = VIM_SYNTAX.read_text(encoding="utf-8")
    for phantom in FORBIDDEN_PHANTOMS:
        if phantom in raw:
            errors.append(f"oven.vim: forbidden phantom `{phantom}` still present")

    decl_words = _extract_vim_word_group(raw, "ovenDecl")
    errors.extend(_diff_sets("oven.vim#ovenDecl", set(tables.unconditional_decls), decl_words))

    ctrl_words = _extract_vim_word_group(raw, "ovenKeyword")
    errors.extend(_diff_sets("oven.vim#ovenKeyword", set(tables.control_keywords), ctrl_words))

    op_words = _extract_vim_word_group(raw, "ovenOperatorWord")
    errors.extend(_diff_sets("oven.vim#ovenOperatorWord", set(tables.operator_and_quantifier_words), op_words))

    bool_words = _extract_vim_word_group(raw, "ovenBool")
    for b in ("true", "false"):
        if b not in bool_words:
            errors.append(f"oven.vim#ovenBool: missing `{b}`")

    for ctx_only in tables.contextual_only:
        if ctx_only in ctrl_words or ctx_only in decl_words:
            errors.append(f"oven.vim: contextual-only `{ctx_only}` must not be in top-level ovenKeyword/ovenDecl")

    if "syn region ovenReductionDecl" not in raw:
        errors.append("oven.vim: missing contextual ovenReductionDecl region")
    if "syn region ovenSchemeDecl" not in raw or "syn region ovenSchemeIs" not in raw:
        errors.append("oven.vim: missing contextual ovenSchemeDecl / ovenSchemeIs regions")
    if r"syn match ovenClaimRealizes /\<is\>" not in raw:
        errors.append("oven.vim: missing contextual `is` match inside ovenClaim (Spec 15 D12)")
    if r"syn match ovenFunc /^[ \t]\+\zs" not in raw:
        errors.append("oven.vim: missing indented shorthand method `syn match ovenFunc` rule (Spec 13 Step 1)")

    m_kinds = re.search(r"syn match ovenType /\\<\\\(([^)]+)\\\)\\>/ contained", raw)
    if not m_kinds:
        errors.append("oven.vim: missing contained scheme-kind `syn match ovenType` rule")
    else:
        got_kinds = set(m_kinds.group(1).split(r"\|"))
        errors.extend(_diff_sets("oven.vim#scheme-kinds", set(tables.scheme_kinds), got_kinds))

    return errors


def _extract_ts_set(raw: str, const_name: str) -> set[str]:
    m = re.search(rf"const {re.escape(const_name)}\s*=\s*new Set\(\[(.*?)\]\)", raw, re.S)
    if not m:
        raise ValueError(f"oven-highlight.ts: could not find `const {const_name} = new Set([...])`")
    return set(re.findall(r"'([^']+)'", m.group(1)))


def check_web_highlight(tables: CanonicalTables) -> list[str]:
    errors: list[str] = []
    raw = WEB_HIGHLIGHT.read_text(encoding="utf-8")
    for phantom in FORBIDDEN_PHANTOMS:
        if phantom in raw:
            errors.append(f"oven-highlight.ts: forbidden phantom `{phantom}` still present")

    decl_words = _extract_ts_set(raw, "DECL_WORDS")
    errors.extend(_diff_sets("oven-highlight.ts#DECL_WORDS", set(tables.unconditional_decls), decl_words))

    kw_words = _extract_ts_set(raw, "KEYWORD_WORDS")
    errors.extend(_diff_sets("oven-highlight.ts#KEYWORD_WORDS", set(tables.web_keyword_words), kw_words))

    bool_words = _extract_ts_set(raw, "BOOL_WORDS")
    for b in ("true", "false"):
        if b not in bool_words:
            errors.append(f"oven-highlight.ts#BOOL_WORDS: missing `{b}`")

    scheme_kinds = _extract_ts_set(raw, "SCHEME_KINDS")
    errors.extend(_diff_sets("oven-highlight.ts#SCHEME_KINDS", set(tables.scheme_kinds), scheme_kinds))

    for ctx_only in tables.contextual_only:
        if ctx_only in kw_words or ctx_only in decl_words:
            errors.append(
                f"oven-highlight.ts: contextual-only `{ctx_only}` must not be in KEYWORD_WORDS/DECL_WORDS"
            )

    if "mode === 'scheme'" not in raw or "mode === 'scheme-is'" not in raw:
        errors.append("oven-highlight.ts: missing contextual `scheme` / `scheme-is` modes")
    if "text === 'is'" not in raw or "afterClaimIs" not in raw:
        errors.append("oven-highlight.ts: missing contextual `is` handling in scheme/claim modes")
    if "SHORTHAND_METHOD_RE" not in raw or "SHORTHAND_EXCLUDED" not in raw:
        errors.append("oven-highlight.ts: missing shorthand scheme method head rule (Spec 13 Step 1)")

    return errors


def check_keyword_reference(tables: CanonicalTables) -> list[str]:
    errors: list[str] = []
    raw = KEYWORD_REF.read_text(encoding="utf-8")
    for phantom in FORBIDDEN_PHANTOMS:
        if phantom in raw:
            errors.append(f"keyword-reference.ts: forbidden phantom `{phantom}` still present")

    if "\u2014" in raw:
        errors.append("keyword-reference.ts: em dash (`—`) found; keep prose clean without em dashes")

    entries = dict(
        re.findall(
            r"^\s{2}([A-Za-z_][A-Za-z0-9_]*):\s*\{\s*\n\s*name:\s*'[^']+',\s*\n\s*kind:\s*'(hard|contextual)'",
            raw,
            re.M,
        )
    )
    hard_entries = {k for k, v in entries.items() if v == "hard"}
    ctx_entries = {k for k, v in entries.items() if v == "contextual"}

    errors.extend(_diff_sets("keyword-reference.ts#hard", tables.hard_set, hard_entries))

    missing_ctx = sorted(tables.required_contextual_ref_entries - ctx_entries)
    if missing_ctx:
        errors.append(
            f"keyword-reference.ts#contextual: missing {len(missing_ctx)} canonical entry/entries: {', '.join(missing_ctx)}"
        )

    return errors


def write_highlighters(tables: CanonicalTables) -> None:
    """Synchronize the generated keyword word lists across all 4 highlighters from keywords.rs."""
    decls_pipe = "|".join(tables.unconditional_decls)
    ctrl_pipe = "|".join(tables.control_keywords)
    op_pipe = "|".join(tables.operator_and_quantifier_words)
    kinds_pipe = "|".join(tables.scheme_kinds)

    # 1. VS Code TextMate grammar
    tm_doc = json.loads(TM_GRAMMAR.read_text(encoding="utf-8"))
    tm_doc["repository"]["declarations"]["match"] = rf"\b({decls_pipe})\b"
    for pat in tm_doc["repository"]["keywords"]["patterns"]:
        if pat.get("name") == "keyword.control.oven":
            pat["match"] = rf"\b({ctrl_pipe})\b"
        elif pat.get("name") == "keyword.operator.word.oven":
            pat["match"] = rf"\b({op_pipe})\b"
    for sub in tm_doc["repository"]["scheme"]["patterns"]:
        for sub_pat in sub.get("patterns", []):
            if sub_pat.get("name") == "support.type.scheme-kind.oven":
                sub_pat["match"] = rf"\b({kinds_pipe})\b"
    TM_GRAMMAR.write_text(json.dumps(tm_doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # 2. Sublime Syntax
    sub_raw = SUBLIME_SYNTAX.read_text(encoding="utf-8")
    sub_raw = re.sub(
        r"(declarations:\s*\n\s*-\s*match:\s*')[^']+(')",
        rf"\g<1>\\b({decls_pipe})\\b\g<2>",
        sub_raw,
        count=1,
    )
    sub_raw = re.sub(
        r"(keywords:\s*\n\s*-\s*match:\s*')[^']+(')",
        rf"\g<1>\\b({ctrl_pipe})\\b\g<2>",
        sub_raw,
        count=1,
    )
    sub_raw = re.sub(
        r"(-\s*match:\s*')[^']+('\s*\n\s*scope:\s*keyword\.operator\.word\.oven)",
        rf"\g<1>\\b({op_pipe})\\b\g<2>",
        sub_raw,
        count=1,
    )
    sub_raw = re.sub(
        r"(-\s*match:\s*')[^']+('\s*\n\s*scope:\s*support\.type\.scheme-kind\.oven)",
        rf"\g<1>\\b({kinds_pipe})\\b\g<2>",
        sub_raw,
        count=1,
    )
    SUBLIME_SYNTAX.write_text(sub_raw, encoding="utf-8")

    # 3. Vim syntax
    vim_raw = VIM_SYNTAX.read_text(encoding="utf-8")
    vim_decl_context = {"refine", "scheme"}
    vim_kw_context = {"threat", "assuming", "requires", "claim", "import", "admit"}
    vim_decl_kws = [w for w in tables.unconditional_decls if w not in vim_decl_context]
    vim_ctrl_kws = [w for w in tables.control_keywords if w not in vim_kw_context]
    vim_op_kws = [w for w in tables.operator_and_quantifier_words if w != "xor"]
    vim_kinds_pipe = r"\|".join(tables.scheme_kinds)
    vim_raw = re.sub(r"^syn keyword ovenDecl .*$", f"syn keyword ovenDecl {' '.join(vim_decl_kws)}", vim_raw, count=1, flags=re.M)
    vim_raw = re.sub(r"^syn keyword ovenKeyword .*$", f"syn keyword ovenKeyword {' '.join(vim_ctrl_kws)}", vim_raw, count=1, flags=re.M)
    vim_raw = re.sub(r"^syn keyword ovenOperatorWord .*$", f"syn keyword ovenOperatorWord {' '.join(vim_op_kws)}", vim_raw, count=1, flags=re.M)
    vim_raw = re.sub(
        r"^syn match ovenType /\\<\\\([^)]+\\\)\\>/ contained$",
        f"syn match ovenType /\\<\\({vim_kinds_pipe}\\)\\>/ contained",
        vim_raw,
        count=1,
        flags=re.M,
    )
    VIM_SYNTAX.write_text(vim_raw, encoding="utf-8")

    # 4. Website tokenizer
    web_raw = WEB_HIGHLIGHT.read_text(encoding="utf-8")

    def format_ts_set(name: str, items: list[str], inline: bool = False) -> str:
        if inline:
            body = ", ".join(f"'{x}'" for x in items)
            return f"const {name} = new Set([{body}])"
        lines = [f"const {name} = new Set(["] + [f"  '{x}'," for x in items] + ["])"]
        return "\n".join(lines)

    web_raw = re.sub(
        r"const DECL_WORDS = new Set\(\[.*?\]\)",
        format_ts_set("DECL_WORDS", tables.unconditional_decls),
        web_raw,
        count=1,
        flags=re.S,
    )
    web_raw = re.sub(
        r"const KEYWORD_WORDS = new Set\(\[.*?\]\)",
        format_ts_set("KEYWORD_WORDS", tables.web_keyword_words),
        web_raw,
        count=1,
        flags=re.S,
    )
    web_raw = re.sub(
        r"const SCHEME_KINDS = new Set\(\[.*?\]\)",
        format_ts_set("SCHEME_KINDS", tables.scheme_kinds, inline=True),
        web_raw,
        count=1,
        flags=re.S,
    )
    WEB_HIGHLIGHT.write_text(web_raw, encoding="utf-8")


def run_check() -> int:
    tables = parse_keywords_rs()
    errors: list[str] = []
    errors.extend(check_lexer(tables))
    errors.extend(check_tm_grammar(tables))
    errors.extend(check_sublime_syntax(tables))
    errors.extend(check_vim_syntax(tables))
    errors.extend(check_web_highlight(tables))
    errors.extend(check_keyword_reference(tables))

    if errors:
        print("Keyword parity check FAILED:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(
        "✓ Keyword parity check PASSED: "
        f"{len(tables.hard)} hard, "
        f"{len(tables.declarations)} decl ({len(tables.unconditional_decls)} unconditional + "
        f"{len(tables.contextual_decls)} contextual), "
        f"{len(tables.contextual)} contextual ({len(tables.control_keywords)} control incl. hard + "
        f"{len(tables.contextual_only)} context-only), "
        f"{len(tables.operator_words)} operator words, "
        f"{len(tables.scheme_kinds)} scheme kinds across lexer, 4 highlighters, and keyword-reference.ts"
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify or sync ProofOven keyword tables across all highlighters.")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="Verify 100%% parity without modifying files (default).")
    group.add_argument("--write", action="store_true", help="Sync generated keyword sets into the 4 highlighters.")
    args = parser.parse_args()

    if args.write:
        tables = parse_keywords_rs()
        write_highlighters(tables)
        return run_check()
    return run_check()


if __name__ == "__main__":
    raise SystemExit(main())
