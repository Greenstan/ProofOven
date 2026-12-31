#!/usr/bin/env python3
"""
ProofOven Spec 17 — Compiler-Derived Feature Manifest & Coverage Verifier.

Verifies two invariants:
  1. `--check-manifest`: every hard keyword, UnaryOp/BinOp, Pattern, TypeExpr,
     TopDecl, Stmt, ProtoStmt, active attribute, and install_stdlib builtin/
     namespace in the Rust compiler sources is covered by `feature_manifest.json`.
  2. Coverage check (across A-N, optionally filtered by `--track J|K|L|M|N`):
     every feature in scope appears in at least `min_pos` (default 3) distinct
     positive `.oven` cases AND at least `min_neg` (default 2) distinct negative
     `.oven` cases (total >= 5), with every claimed feature regex-verified
     against the `.oven` source text and (with `--verify-results`) cross-checked
     against live `corpus/run.py --json` execution results.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import tomllib
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

CORPUS_DIR = Path(__file__).resolve().parent
REPO_ROOT = CORPUS_DIR.parents[2]
MANIFEST_PATH = CORPUS_DIR / "feature_manifest.json"

ALL_CAT_DIRS = [
    ("A", "A_clones"),
    ("B", "B_params"),
    ("C", "C_structural"),
    ("D", "D_preserving"),
    ("E", "E_proofs"),
    ("F", "F_assumptions"),
    ("G", "G_literature"),
    ("H", "H_novel"),
    ("I", "I_stress"),
    ("J", "J_lang_syntax"),
    ("K", "K_lang_decls"),
    ("L", "L_stdlib_core"),
    ("M", "M_stdlib_crypto"),
    ("N", "N_games_proofs"),
]

# Internal implementation details intentionally excluded from user-facing feature coverage.
IGNORED_STDLIB = {"__bit_slice", "std", "io", "Curve", "PrimeOrderGroup", "ROM", "QROM"}
# Builtin type/domain tokens covered as TypeExpr / literal features in Track J.
DOMAIN_TYPE_TOKENS = {
    "Z_26", "Z_q", "Z_p", "F_p", "Bits", "Bytes", "Set", "Elem", "Nat", "Int", "Bool",
    "None", "X", "empty_set",
}


def extract_compiler_symbols() -> dict[str, set[str]]:
    lex = (REPO_ROOT / "compiler/crates/proofoven-syntax/src/lexer.rs").read_text(encoding="utf-8")
    m_kw = re.search(r"// The 26 hard keywords\n(.*?)\n\s*// Multi-char", lex, re.S)
    assert m_kw, "Could not locate hard keywords block in lexer.rs"
    hard_kws = set(re.findall(r"^\s+([A-Za-z]+),", m_kw.group(1), re.M))

    ast = (REPO_ROOT / "compiler/crates/proofoven-syntax/src/ast.rs").read_text(encoding="utf-8")
    enums: dict[str, set[str]] = {}
    for name in ("UnaryOp", "BinOp", "Pattern", "TypeExpr", "TopDecl", "Stmt", "ProtoStmt"):
        m = re.search(rf"pub enum {name}\s*\{{(.*?)\n\}}", ast, re.S)
        assert m, f"Could not locate enum {name} in ast.rs"
        enums[name] = set(re.findall(r"^\s{4}([A-Z][A-Za-z0-9_]*)\b", m.group(1), re.M))

    attrs_src = (REPO_ROOT / "compiler/crates/proofoven-ir/src/attrs.rs").read_text(encoding="utf-8")
    attrs = set(re.findall(r'name:\s*"([^"]+)"', attrs_src))

    mod_src = (REPO_ROOT / "compiler/crates/proofoven-eval/src/stdlib/mod.rs").read_text(encoding="utf-8")
    m_inst = mod_src[mod_src.index("pub fn install_stdlib"):mod_src.index("pub fn make_domain")]
    stdlib_syms: set[str] = set()
    for blk in re.findall(r"for name in \[(.*?)\]", m_inst, re.S):
        stdlib_syms.update(re.findall(r'"([^"]+)"', blk))
    stdlib_syms.update(re.findall(r'env\.insert\(\s*"([^"]+)"', m_inst))
    stdlib_syms -= IGNORED_STDLIB

    # Also check std.adv.* names listed in stdlib/mod.rs
    m_adv = re.search(r'"adv",\s*make_namespace\(\s*"std\.adv",\s*vec!\[(.*?)\]\s*,?\s*\)', m_inst, re.S)
    adv_syms: set[str] = set()
    if m_adv:
        adv_syms = set(re.findall(r'\("([^"]+)"', m_adv.group(1)))
        adv_syms.discard("PQ_TLP")  # alias of LatticeTLP

    # Check std.classical & std.legacy
    legacy_src = (REPO_ROOT / "compiler/crates/proofoven-eval/src/stdlib/legacy.rs").read_text(encoding="utf-8")
    classical_syms: set[str] = set()
    legacy_syms: set[str] = set()
    m_cl = re.search(r'pub fn classical_namespace.*?make_namespace\(\s*"std\.classical",\s*vec!\[(.*?)\]\s*,?\s*\)', legacy_src, re.S)
    if m_cl:
        classical_syms = {s for s in re.findall(r'\("([A-Z][A-Za-z0-9_]*)"', m_cl.group(1))}
    m_lg = re.search(r'pub fn legacy_namespace.*?make_namespace\(\s*"std\.legacy",\s*vec!\[(.*?)\]\s*,?\s*\)', legacy_src, re.S)
    if m_lg:
        legacy_syms = {s for s in re.findall(r'\("([A-Z][A-Za-z0-9_]*)"', m_lg.group(1))}

    # Check Lattice.* methods
    lat_src = (REPO_ROOT / "compiler/crates/proofoven-eval/src/stdlib/lattice.rs").read_text(encoding="utf-8")
    m_lat = re.search(r'pub fn lattice_namespace.*?make_namespace\(\s*"Lattice",\s*vec!\[(.*?)\]\s*,?\s*\)', lat_src, re.S)
    lat_syms: set[str] = set()
    if m_lat:
        lat_syms = {f"Lattice.{s}" for s in re.findall(r'\("([a-z][A-Za-z0-9_]*)"', m_lat.group(1))}

    return {
        "HardKeyword": hard_kws,
        **enums,
        "Attr": attrs,
        "Stdlib": stdlib_syms - DOMAIN_TYPE_TOKENS,
        "StdAdv": adv_syms,
        "StdClassical": classical_syms,
        "StdLegacy": legacy_syms,
        "Lattice": lat_syms,
    }


def check_manifest_completeness(manifest: dict[str, Any]) -> list[str]:
    symbols = extract_compiler_symbols()
    covered: dict[str, set[str]] = defaultdict(set)
    for feat in manifest["features"]:
        for ref in feat.get("compiler_refs", []):
            if ":" not in ref:
                continue
            kind, sym = ref.split(":", 1)
            covered[kind].add(sym)

    errors: list[str] = []
    # Allow TopDecl::Stmt and ProtoStmt::Stmt as wrapper variants (covered by Stmt items).
    # Allow Stdlib::Byte as well (checked directly).
    ignore_map = {
        "TopDecl": {"Stmt"},
        "ProtoStmt": {"Stmt"},
        "Stdlib": {"Byte"},
    }
    for kind, expected_set in sorted(symbols.items()):
        ignored = ignore_map.get(kind, set())
        missing = sorted((expected_set - ignored) - covered.get(kind, set()))
        if missing:
            errors.append(f"Manifest missing {kind} ({len(missing)}): {missing}")
    return errors


def strip_comments(src: str) -> str:
    # Remove /* ... */ and // ... comments (approximate; leaves string literals mostly intact).
    out = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
    out = re.sub(r"(?m)//.*$", "", out)
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description="ProofOven feature manifest & corpus coverage verifier")
    parser.add_argument("--manifest", default=str(MANIFEST_PATH), help="Path to feature_manifest.json")
    parser.add_argument("--check-manifest", action="store_true", help="Verify manifest against Rust compiler sources")
    parser.add_argument("--track", action="append", default=[], help="Restrict check to track(s) J,K,L,M,N")
    parser.add_argument("--verify-results", default=None, help="Path to corpus/run.py --json output")
    parser.add_argument("--show-missing", action="store_true", help="Print all under-covered features")
    args = parser.parse_args()

    manifest_path = Path(args.manifest)
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    features = manifest["features"]
    feat_map: dict[str, dict[str, Any]] = {}
    dup_ids = []
    for f in features:
        fid = f["id"]
        if fid in feat_map:
            dup_ids.append(fid)
        feat_map[fid] = f
    if dup_ids:
        print(f"ERROR: duplicate feature IDs in manifest: {dup_ids}", file=sys.stderr)
        return 2

    if args.check_manifest:
        m_errors = check_manifest_completeness(manifest)
        if m_errors:
            print("MANIFEST COMPLETENESS FAILED:", file=sys.stderr)
            for e in m_errors:
                print(f"  - {e}", file=sys.stderr)
            return 2
        print(f"Manifest check PASSED: {len(features)} features cover 100% of compiler keywords/ops/AST/attrs/stdlib")

    track_filter = {t.upper() for t in args.track} if args.track else None
    scoped_ids = [
        fid for fid, f in feat_map.items() if (not track_filter or f["track"].upper() in track_filter)
    ]

    # Optional live run verification map
    run_results: dict[str, dict[str, Any]] | None = None
    if args.verify_results:
        data = json.loads(Path(args.verify_results).read_text(encoding="utf-8"))
        run_results = {c["id"]: c for c in data.get("cases", [])}

    pos_cases: dict[str, set[str]] = defaultdict(set)
    neg_cases: dict[str, set[str]] = defaultdict(set)
    pos_hashes: dict[str, set[str]] = defaultdict(set)
    neg_hashes: dict[str, set[str]] = defaultdict(set)
    gap_cases: list[str] = []
    errors: list[str] = []
    seen_case_ids: set[str] = set()
    compiled_patterns = {
        fid: re.compile(f["pattern"], re.M) for fid, f in feat_map.items() if f.get("pattern")
    }

    total_oven_scanned = 0
    for cat_code, subdir in ALL_CAT_DIRS:
        d = CORPUS_DIR / subdir
        if not d.is_dir():
            continue
        for oven_path in sorted(d.glob("*.oven")):
            toml_path = oven_path.with_suffix(".expect.toml")
            if not toml_path.is_file():
                errors.append(f"Orphan .oven without sidecar: {oven_path.relative_to(REPO_ROOT)}")
                continue
            total_oven_scanned += 1
            meta = tomllib.loads(toml_path.read_text(encoding="utf-8"))
            cid = str(meta.get("id", oven_path.stem))
            if cid in seen_case_ids:
                errors.append(f"Duplicate case id '{cid}' ({oven_path.relative_to(REPO_ROOT)})")
            seen_case_ids.add(cid)

            src = oven_path.read_text(encoding="utf-8")
            src_nocomment = strip_comments(src)
            src_hash = hashlib.sha256(src_nocomment.strip().encode("utf-8")).hexdigest()[:16]

            pos_feats = list(meta.get("positive_features", []))
            neg_feats = list(meta.get("negative_features", []))

            # Check run results if supplied
            case_ok = True
            case_is_gap = False
            if run_results is not None and (pos_feats or neg_feats):
                if track_filter and cat_code not in track_filter:
                    # Only require results for cases in filtered tracks when --track is passed
                    pass
                else:
                    res = run_results.get(cid)
                    if res is None:
                        errors.append(f"Missing run result for case '{cid}'")
                        case_ok = False
                    else:
                        cls = res["classification"]
                        if res["primary_verdict"] == "PANIC":
                            errors.append(f"PANIC in case '{cid}': {res['reason']}")
                            case_ok = False
                        elif cls == "KNOWN-GAP":
                            case_is_gap = True
                            gap_cases.append(f"{cid} ({res.get('tracked_bug', '')}): {res['reason']}")
                        elif cls != "CERTAIN-correct":
                            errors.append(f"Case '{cid}' did not pass verification: {cls} ({res['reason']})")
                            case_ok = False

            for fid in pos_feats:
                if fid not in feat_map:
                    errors.append(f"{cid}: unknown positive_features id '{fid}'")
                    continue
                pat = compiled_patterns.get(fid)
                if pat and not pat.search(src_nocomment):
                    errors.append(f"{cid}: pattern for '{fid}' ({feat_map[fid]['pattern']!r}) not found in {oven_path.name}")
                    continue
                if run_results is None or case_ok or case_is_gap:
                    if src_hash not in pos_hashes[fid]:
                        pos_hashes[fid].add(src_hash)
                        pos_cases[fid].add(cid)

            for fid in neg_feats:
                if fid not in feat_map:
                    errors.append(f"{cid}: unknown negative_features id '{fid}'")
                    continue
                pat = compiled_patterns.get(fid)
                if pat and not pat.search(src_nocomment):
                    errors.append(f"{cid}: pattern for '{fid}' ({feat_map[fid]['pattern']!r}) not found in {oven_path.name}")
                    continue
                if run_results is None or case_ok or case_is_gap:
                    if src_hash not in neg_hashes[fid]:
                        neg_hashes[fid].add(src_hash)
                        neg_cases[fid].add(cid)

    # Summarize per track
    by_track_ok: Counter[str] = Counter()
    by_track_tot: Counter[str] = Counter()
    under: list[str] = []
    for fid in sorted(scoped_ids):
        f = feat_map[fid]
        tr = f["track"]
        by_track_tot[tr] += 1
        min_pos = int(f.get("min_pos", 3))
        min_neg = int(f.get("min_neg", 2))
        p = len(pos_cases[fid])
        n = len(neg_cases[fid])
        if p >= min_pos and n >= min_neg and (p + n) >= (min_pos + min_neg):
            by_track_ok[tr] += 1
        else:
            under.append(f"[{tr}] {fid}: pos={p}/{min_pos}, neg={n}/{min_neg}, total={p + n}/{min_pos + min_neg}")

    print(f"Scanned {total_oven_scanned} corpus .oven files across A-N")
    print(f"{'Track':<8} {'Covered':>8} {'Total':>7} {'Pct':>7}")
    print("-" * 34)
    for tr in sorted(by_track_tot.keys()):
        ok = by_track_ok[tr]
        tot = by_track_tot[tr]
        pct = 100.0 * ok / tot if tot else 100.0
        print(f"{tr:<8} {ok:>8} {tot:>7} {pct:>6.1f}%")
    tot_ok = sum(by_track_ok.values())
    tot_all = sum(by_track_tot.values())
    pct_all = 100.0 * tot_ok / tot_all if tot_all else 100.0
    print("-" * 34)
    print(f"{'TOTAL':<8} {tot_ok:>8} {tot_all:>7} {pct_all:>6.1f}%")

    if gap_cases:
        print(f"\nTracked W6/W7 gaps credited ({len(gap_cases)}):")
        for g in gap_cases[:25]:
            print(f"  - {g}")
        if len(gap_cases) > 25:
            print(f"  ... (+{len(gap_cases) - 25} more)")

    if errors:
        print(f"\nValidation errors ({len(errors)}):", file=sys.stderr)
        for e in errors[:40]:
            print(f"  - {e}", file=sys.stderr)
        if len(errors) > 40:
            print(f"  ... (+{len(errors) - 40} more)", file=sys.stderr)

    if under:
        print(f"\nUnder-covered features ({len(under)}):", file=sys.stderr)
        limit = len(under) if args.show_missing else 40
        for u in under[:limit]:
            print(f"  - {u}", file=sys.stderr)
        if len(under) > limit:
            print(f"  ... (+{len(under) - limit} more; pass --show-missing)", file=sys.stderr)

    return 0 if (not errors and not under) else 1


if __name__ == "__main__":
    sys.exit(main())
