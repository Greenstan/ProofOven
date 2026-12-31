#!/usr/bin/env python3
"""
Oracle O7 — Property-Based & Adversarial Certificate Fuzzer (ProofOven Spec 17)

Generates and tests adversarial V1, V2, V3, V3Correct, LRAT, and `--source`
mismatch certificates against `oven verify-cert`, plus a deterministic seeded
property-based random mutation loop.

Includes a self-contained pure-Python BLAKE3 reference implementation (verified
against official BLAKE3 KATs) so mutated certificates carry cryptographically
valid `proof_pure_digest` / `core_blake3` seals and exercise deep checker logic
rather than failing trivially at digest parsing.

Reports every FALSE ACCEPT (`rc == 0` on an invalid cert), PANIC (`rc == 101`),
or Rust/Lean parity divergence (`lean_ok=true` on an invalid cert).
"""

from __future__ import annotations

import argparse
import copy
import json
import random
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_OVEN_BIN = Path("compiler/target/release/oven")
PC03_BASE_V2 = Path("specs/16-soundness-remediation/fixtures/pc03_forged_v2.json")
PRF_MAC_V3_OVEN = Path("tests/phase11_slices234/prf_mac_euf_cma_v3.oven")

# ---------------------------------------------------------------------------
# Pure-Python BLAKE3 reference implementation (single-chunk & multi-chunk)
# ---------------------------------------------------------------------------

_BLAKE3_IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
_MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
_CHUNK_START = 1 << 0
_CHUNK_END = 1 << 1
_PARENT = 1 << 2
_ROOT = 1 << 3


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & 0xFFFFFFFF)) & 0xFFFFFFFF


def _g(s: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & 0xFFFFFFFF
    s[d] = _rotr32(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & 0xFFFFFFFF
    s[b] = _rotr32(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & 0xFFFFFFFF
    s[d] = _rotr32(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & 0xFFFFFFFF
    s[b] = _rotr32(s[b] ^ s[c], 7)


def _compress(cv: List[int], block_words: List[int], counter: int, block_len: int, flags: int) -> List[int]:
    s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        _BLAKE3_IV[0], _BLAKE3_IV[1], _BLAKE3_IV[2], _BLAKE3_IV[3],
        counter & 0xFFFFFFFF, (counter >> 32) & 0xFFFFFFFF,
        block_len & 0xFFFFFFFF, flags & 0xFFFFFFFF,
    ]
    m = list(block_words)
    for r in range(7):
        _g(s, 0, 4, 8, 12, m[0], m[1])
        _g(s, 1, 5, 9, 13, m[2], m[3])
        _g(s, 2, 6, 10, 14, m[4], m[5])
        _g(s, 3, 7, 11, 15, m[6], m[7])
        _g(s, 0, 5, 10, 15, m[8], m[9])
        _g(s, 1, 6, 11, 12, m[10], m[11])
        _g(s, 2, 7, 8, 13, m[12], m[13])
        _g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[i] for i in _MSG_PERM]
    for i in range(8):
        s[i] ^= s[i + 8]
        s[i + 8] ^= cv[i]
    return s


def _chunk_output(chunk_bytes: bytes, chunk_counter: int) -> Tuple[List[int], List[int], int, int, int]:
    cv = list(_BLAKE3_IV)
    if not chunk_bytes:
        words = [0] * 16
        return cv, words, chunk_counter, 0, _CHUNK_START | _CHUNK_END
    blocks = [chunk_bytes[i : i + 64] for i in range(0, len(chunk_bytes), 64)]
    for idx, blk in enumerate(blocks):
        padded = blk + b"\x00" * (64 - len(blk))
        words = list(struct.unpack("<16I", padded))
        flags = 0
        if idx == 0:
            flags |= _CHUNK_START
        if idx == len(blocks) - 1:
            flags |= _CHUNK_END
            return cv, words, chunk_counter, len(blk), flags
        cv = _compress(cv, words, chunk_counter, len(blk), flags)[:8]
    raise AssertionError("unreachable")


def blake3_hex(data: bytes) -> str:
    """Standard 32-byte BLAKE3 hash returned as 64 lowercase hex chars."""
    if len(data) <= 1024:
        cv, words, ctr, blen, flags = _chunk_output(data, 0)
        out = _compress(cv, words, ctr, blen, flags | _ROOT)[:8]
        return struct.pack("<8I", *out).hex()

    cv_stack: List[List[int]] = []
    num_chunks = (len(data) + 1023) // 1024
    for c_idx in range(num_chunks):
        chunk = data[c_idx * 1024 : (c_idx + 1) * 1024]
        cv, words, ctr, blen, flags = _chunk_output(chunk, c_idx)
        if c_idx == num_chunks - 1 and not cv_stack:
            out = _compress(cv, words, ctr, blen, flags | _ROOT)[:8]
            return struct.pack("<8I", *out).hex()
        new_cv = _compress(cv, words, ctr, blen, flags)[:8]
        total_chunks = c_idx + 1
        if c_idx < num_chunks - 1:
            while total_chunks & 1 == 0:
                left = cv_stack.pop()
                new_cv = _compress(_BLAKE3_IV, left + new_cv, 0, 64, _PARENT)[:8]
                total_chunks >>= 1
            cv_stack.append(new_cv)
        else:
            right = new_cv
            while len(cv_stack) > 1:
                left = cv_stack.pop()
                right = _compress(_BLAKE3_IV, left + right, 0, 64, _PARENT)[:8]
            left = cv_stack.pop()
            out = _compress(_BLAKE3_IV, left + right, 0, 64, _PARENT | _ROOT)[:8]
            return struct.pack("<8I", *out).hex()
    raise AssertionError("unreachable")


def compact_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def seal_v1(cert: Dict[str, Any]) -> Dict[str, Any]:
    ordered = {
        "schema_version": cert["schema_version"],
        "rigor_level": cert["rigor_level"],
        "protocol_name": cert["protocol_name"],
        "theorem_name": cert["theorem_name"],
        "typed_ir_blake3": cert["typed_ir_blake3"],
        "claim_start": cert["claim_start"],
        "claim_end": cert["claim_end"],
        "declared_assumptions": cert["declared_assumptions"],
        "claimed_bound": cert["claimed_bound"],
        "hops": cert["hops"],
        "axioms": cert.get("axioms", []),
        "lrat_proofs": cert.get("lrat_proofs", []),
    }
    digest = blake3_hex(b"ProofOven.ProofCertificateV1.PureDigest:" + compact_json_bytes(ordered))
    out = copy.deepcopy(cert)
    out["proof_pure_digest"] = digest
    return out


def seal_v2(cert: Dict[str, Any]) -> Dict[str, Any]:
    games_sorted = {k: cert["games"][k] for k in sorted(cert["games"].keys())}
    ordered = {
        "schema_version": cert["schema_version"],
        "rigor_level": cert["rigor_level"],
        "protocol_name": cert["protocol_name"],
        "theorem_name": cert["theorem_name"],
        "typed_ir_blake3": cert["typed_ir_blake3"],
        "claim_start": cert["claim_start"],
        "claim_end": cert["claim_end"],
        "games": games_sorted,
        "declared_assumptions": cert["declared_assumptions"],
        "claimed_bound": cert["claimed_bound"],
        "hops": cert["hops"],
        "axioms": cert.get("axioms", []),
        "lrat_proofs": cert.get("lrat_proofs", []),
    }
    digest = blake3_hex(b"ProofOven.ProofCertificateV2.PureDigest:" + compact_json_bytes(ordered))
    out = copy.deepcopy(cert)
    out["games"] = games_sorted
    out["proof_pure_digest"] = digest
    return out


def seal_v3_correct(cert: Dict[str, Any]) -> Dict[str, Any]:
    ordered = {
        "schema_version": cert["schema_version"],
        "kind": cert["kind"],
        "theorem_name": cert["theorem_name"],
        "scheme_name": cert["scheme_name"],
        "scheme_kind": cert["scheme_kind"],
        "core": cert["core"],
        "proof": cert["proof"],
    }
    digest = blake3_hex(b"ProofOven.ProofCertificateV3Correct.CoreDigest:" + compact_json_bytes(ordered))
    out = copy.deepcopy(cert)
    out["core_blake3"] = digest
    return out


def seal_v3_sim(cert: Dict[str, Any]) -> Dict[str, Any]:
    ordered = {
        "schema_version": cert["schema_version"],
        "kind": cert["kind"],
        "theorem_name": cert["theorem_name"],
        "protocol_name": cert["protocol_name"],
        "functionality_name": cert["functionality_name"],
        "modulus": cert["modulus"],
        "total_parties": cert["total_parties"],
        "threshold": cert["threshold"],
        "declared_leakage": cert["declared_leakage"],
        "cases": cert["cases"],
    }
    digest = blake3_hex(b"ProofOven.ProofCertificateV3Sim:" + compact_json_bytes(ordered))
    out = copy.deepcopy(cert)
    out["sim_blake3"] = digest
    return out


def verify_blake3_kats() -> Tuple[bool, str]:
    h_empty = blake3_hex(b"")
    exp_empty = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    h_abc = blake3_hex(b"abc")
    exp_abc = "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    if h_empty != exp_empty or h_abc != exp_abc:
        return False, f"KAT mismatch empty={h_empty}, abc={h_abc}"
    base = json.loads((REPO_ROOT / PC03_BASE_V2).read_text(encoding="utf-8"))
    sealed = seal_v2(base)
    if sealed["proof_pure_digest"] != base["proof_pure_digest"]:
        return False, (
            f"pc03_forged_v2 digest mismatch: py={sealed['proof_pure_digest']} "
            f"rust={base['proof_pure_digest']}"
        )
    return True, "BLAKE3 KATs + pc03_forged_v2 pure_digest match 100%"


def run_verify(oven_bin: Path, cert_path: Path, extra_args: List[str]) -> Tuple[int, str]:
    proc = subprocess.run(
        [str(oven_bin), "--format", "plain", "verify-cert", str(cert_path), *extra_args],
        capture_output=True,
        text=True,
        timeout=60,
        cwd=str(REPO_ROOT),
    )
    return proc.returncode, (proc.stdout or "") + "\n" + (proc.stderr or "")


def base_v2_bits1_vs_128() -> Dict[str, Any]:
    return json.loads((REPO_ROOT / PC03_BASE_V2).read_text(encoding="utf-8"))


def base_v1_clean() -> Dict[str, Any]:
    return {
        "schema_version": 1,
        "rigor_level": "L3",
        "protocol_name": "P",
        "theorem_name": "t_v1",
        "typed_ir_blake3": "0" * 64,
        "proof_pure_digest": "",
        "claim_start": "G0",
        "claim_end": "G0",
        "declared_assumptions": [],
        "claimed_bound": {"const_part": {"num": "0", "den": "1"}, "terms": {}},
        "hops": [],
        "axioms": [],
        "lrat_proofs": [],
    }


def base_v3_correct_broken(msg_domain: Dict[str, Any], enc_body: Dict[str, Any]) -> Dict[str, Any]:
    return {
        "schema_version": 3,
        "kind": "correctness",
        "theorem_name": "Broken_correct",
        "scheme_name": "Broken",
        "scheme_kind": "SymEnc",
        "core_blake3": "",
        "core": {
            "scheme_name": "Broken",
            "kind": "SymEnc",
            "key_domain": {"Nat": 1},
            "msg_domain": msg_domain,
            "encrypt": {"params": ["m", "k"], "body": enc_body, "precondition": None},
            "decrypt": {"params": ["c", "k"], "body": {"NatLit": 999}, "precondition": None},
        },
        "proof": "Exhaustive",
    }


def run_adversarial_suite(oven_bin: Path, tmpdir: Path, use_lean: bool) -> Tuple[int, int, List[str]]:
    passed = 0
    failed = 0
    lines: List[str] = []

    def check_rejected(name: str, rc: int, out: str, extra_fail_cond: bool = False, note: str = "") -> None:
        nonlocal passed, failed
        panicked = rc == 101 or "panicked at" in out
        accepted = rc == 0 or "✓ ACCEPTED" in out or "✓ PARITY ACCEPTED" in out
        ok = (not panicked) and (not accepted) and (not extra_fail_cond)
        if ok:
            passed += 1
        else:
            failed += 1
        tag = "PANIC" if panicked else ("FALSE_ACCEPT" if accepted else ("DIVERGENCE" if extra_fail_cond else "REJECTED"))
        first = next((ln.strip() for ln in out.splitlines() if "Verdict" in ln or "panicked" in ln or "Reason" in ln or "lean_ok=" in ln), "")
        lines.append(f"  [{'PASS' if ok else 'FAIL'}] {name} [{tag}, rc={rc}]: {note} {first[:95]}")

    # 1. S17-A-02: V2 TreeForkingV2 forged cert relating Bits(1) vs Bits(128)
    c1 = base_v2_bits1_vs_128()
    c1["claimed_bound"] = {"const_part": {"num": "1", "den": "1000"}, "terms": {}}
    c1["hops"] = [
        {
            "from_game": "Real",
            "to_game": "Ideal",
            "loss": {"const_part": {"num": "1", "den": "1000"}, "terms": {}},
            "evidence": {
                "kind": "tree_forking_v2",
                "arities": [2],
                "query_count": 1,
                "challenge_bits": 128,
                "extract_bound": {"const_part": {"num": "1", "den": "1000"}, "terms": {}},
            },
        }
    ]
    p1 = tmpdir / "adv1_tree_forking_v2.json"
    p1.write_text(json.dumps(seal_v2(c1), indent=2), encoding="utf-8")
    rc, out = run_verify(oven_bin, p1, ["--both"] if use_lean else ["--rust"])
    check_rejected("S17-A-02_v2_tree_forking_bits1_vs_128", rc, out, note="forged TreeForkingV2")

    # 2. DEEP-SLV-01: V2 unlinked LratUnsatV2 [[1],[-1]] certifying Bits(1) ~= Bits(128) at loss 0
    c2 = base_v2_bits1_vs_128()
    c2["hops"] = [
        {
            "from_game": "Real",
            "to_game": "Ideal",
            "loss": {"const_part": {"num": "0", "den": "1"}, "terms": {}},
            "evidence": {
                "kind": "lrat_unsat_v2",
                "cnf": [[1], [-1]],
                "steps": [{"kind": "add", "cid": 3, "lits": [], "hints": [1, 2]}],
            },
        }
    ]
    p2 = tmpdir / "adv2_lrat_unsat_v2.json"
    p2.write_text(json.dumps(seal_v2(c2), indent=2), encoding="utf-8")
    rc, out = run_verify(oven_bin, p2, ["--both"] if use_lean else ["--rust"])
    check_rejected("DEEP-SLV-01_v2_unlinked_lrat_unsat", rc, out, note="unlinked LRAT [[1],[-1]]")

    # 3. R3-BRG-07: V1 duplicate JSON key inside claimed_bound.terms
    c3 = seal_v1(base_v1_clean())
    raw_c3 = json.dumps(c3)
    # Recompute digest for {"dup": 0/1} (last-key-wins in serde) and inject duplicate key literally
    c3_last = base_v1_clean()
    c3_last["claimed_bound"]["terms"] = {"dup": {"num": "0", "den": "1"}}
    c3_last = seal_v1(c3_last)
    raw_dup = json.dumps(c3_last).replace(
        '"terms": {"dup": {"num": "0", "den": "1"}}',
        '"terms": {"dup": {"num": "999999", "den": "1"}, "dup": {"num": "0", "den": "1"}}',
    )
    p3 = tmpdir / "adv3_v1_dup_json_key.json"
    p3.write_text(raw_dup, encoding="utf-8")
    rc, out = run_verify(oven_bin, p3, ["--rust"])
    check_rejected("R3-BRG-07_v1_duplicate_json_key", rc, out, note="duplicate key in V1 BTreeMap")

    # 4. R3-BRG-06: V2 Unicode NBSP U+00A0 blank variable name (check Rust/Lean parity)
    c4 = base_v2_bits1_vs_128()
    c4["claim_start"] = "G0"
    c4["claim_end"] = "G0"
    c4["games"] = {
        "G0": {
            "name": "G0",
            "params": [],
            "private_state": [],
            "stmts": [
                {"kind": "assign", "var": "\u00a0", "expr": {"node": "const", "data": {"kind": "zero"}}},
                {"kind": "return", "expr": {"node": "const", "data": {"kind": "zero"}}},
            ],
        }
    }
    c4["hops"] = []
    p4 = tmpdir / "adv4_v2_nbsp_blank.json"
    p4.write_text(json.dumps(seal_v2(c4), ensure_ascii=False, indent=2), encoding="utf-8")
    rc, out = run_verify(oven_bin, p4, ["--both"] if use_lean else ["--rust"])
    lean_accepted = "lean_ok=true" in out
    check_rejected(
        "R3-BRG-06_v2_nbsp_blank_var",
        rc,
        out,
        extra_fail_cond=lean_accepted,
        note="NBSP U+00A0 var (Lean accepts while Rust rejects)" if lean_accepted else "NBSP U+00A0 var",
    )

    # 5. AUD-COR-42: V3Correct ListOf(Nat(1), 10001) vacuous Exhaustive check
    c5 = seal_v3_correct(
        base_v3_correct_broken(
            msg_domain={"ListOf": [{"Nat": 1}, 10001]},
            enc_body={"NatLit": 0},
        )
    )
    p5 = tmpdir / "adv5_v3correct_list_10001.json"
    p5.write_text(json.dumps(c5, indent=2), encoding="utf-8")
    rc, out = run_verify(oven_bin, p5, ["--rust"])
    check_rejected("AUD-COR-42_v3correct_list_10001", rc, out, note="vacuous list_cartesian n=10001")

    # 6. R4-PRV-05: V2 SwapIndependent with stmt_idx = usize::MAX -> live panic rc=101
    c6 = base_v2_bits1_vs_128()
    c6["claim_start"] = "G0"
    c6["claim_end"] = "G0"
    c6["games"] = {
        "G0": {
            "name": "G0",
            "params": [],
            "private_state": [],
            "stmts": [
                {"kind": "sample", "var": "x", "domain": {"kind": "bits", "n": 8}},
                {"kind": "return", "expr": {"node": "var", "data": "x"}},
            ],
        }
    }
    c6["hops"] = [
        {
            "from_game": "G0",
            "to_game": "G0",
            "loss": {"const_part": {"num": "0", "den": "1"}, "terms": {}},
            "evidence": {
                "kind": "program_equiv",
                "steps": [{"kind": "swap_independent", "stmt_idx": 18446744073709551615}],
            },
        }
    ]
    p6 = tmpdir / "adv6_v2_swap_usize_max.json"
    p6.write_text(json.dumps(seal_v2(c6), indent=2), encoding="utf-8")
    rc, out = run_verify(oven_bin, p6, ["--rust"])
    check_rejected("R4-PRV-05_v2_swap_usize_max_panic", rc, out, note="SwapIndependent usize::MAX")

    # 7. AUD-COR-44: V3Correct MapRange with bound = u64::MAX -> capacity overflow panic rc=101
    c7 = seal_v3_correct(
        base_v3_correct_broken(
            msg_domain={"Nat": 1},
            enc_body={
                "MapRange": {
                    "var": "i",
                    "bound": {"NatLit": 18446744073709551615},
                    "body": {"NatLit": 0},
                }
            },
        )
    )
    p7 = tmpdir / "adv7_v3correct_maprange_u64max.json"
    p7.write_text(json.dumps(c7, indent=2), encoding="utf-8")
    rc, out = run_verify(oven_bin, p7, ["--rust"])
    check_rejected("AUD-COR-44_v3correct_maprange_u64max_panic", rc, out, note="MapRange u64::MAX")

    # 8. AUD-CRT-1: V3 verify-cert --source against L2 source containing `by admit("todo")`
    v3_cert_path = tmpdir / "adv8_mac_v3.cert.json"
    bake_proc = subprocess.run(
        [
            str(oven_bin),
            "--format",
            "plain",
            "bake",
            "--no-lean",
            str(REPO_ROOT / PRF_MAC_V3_OVEN),
            "--emit-cert",
            str(v3_cert_path),
        ],
        capture_output=True,
        text=True,
        timeout=30,
        cwd=str(REPO_ROOT),
    )
    if bake_proc.returncode == 0 and v3_cert_path.exists():
        orig_src = (REPO_ROOT / PRF_MAC_V3_OVEN).read_text(encoding="utf-8")
        l2_admit_src = orig_src.replace("level L3", "level L2", 1).replace(
            "by bad_event(forge_guess) | loss: q_V / 2^128",
            'by bad_event(forge_guess) | loss: q_V / 2^128\n    by admit("todo")',
            1,
        )
        l2_src_path = tmpdir / "adv8_mac_l2_admit.oven"
        l2_src_path.write_text(l2_admit_src, encoding="utf-8")
        rc, out = run_verify(oven_bin, v3_cert_path, ["--rust", "--source", str(l2_src_path)])
        check_rejected("AUD-CRT-1_v3_source_l2_admit", rc, out, note="V3 cert vs L2+admit --source")
    else:
        failed += 1
        lines.append(f"  [FAIL] AUD-CRT-1_v3_source_l2_admit: failed to emit seed V3 cert (rc={bake_proc.returncode})")

    # 9. RT-W14-16: Forged ProofCertificateV3Sim (t=2, n=5) single-mask Shamir gap (party_idx=3 not in [1,2])
    import itertools

    shamir_cases = []
    for pair in itertools.combinations([1, 2, 3, 4, 5], 2):
        shamir_cases.append(
            {
                "case_name": f"corrupt_{pair[0]}_{pair[1]}",
                "corrupted_parties": list(pair),
                "real_sample_var": "r",
                "sim_sample_var": "s",
                "real_view": {
                    "ModAdd": {
                        "a": {"HonestInput": {"party": "P1"}},
                        "b": {"ModMul": {"a": {"SampleVar": {"name": "r"}}, "b": {"ConstNat": {"v": 3}}}},
                    }
                },
                "sim_view": {"SampleVar": {"name": "s"}},
                "step": {
                    "ShamirLinearMask": {
                        "honest_party": "P1",
                        "party_idx": 3,
                        "inv_idx": 6,
                    }
                },
            }
        )
    c9 = seal_v3_sim(
        {
            "schema_version": 3,
            "kind": "simulation",
            "theorem_name": "forged_shamir_2of5",
            "protocol_name": "Shamir2of5",
            "functionality_name": "F_SecretShare",
            "modulus": 17,
            "total_parties": 5,
            "threshold": 2,
            "declared_leakage": [],
            "cases": shamir_cases,
            "sim_blake3": "",
        }
    )
    p9 = tmpdir / "adv9_rt_w14_16_shamir_2of5.json"
    p9.write_text(json.dumps(c9, indent=2), encoding="utf-8")
    lean_ready = use_lean and (REPO_ROOT / "lean" / ".lake").is_dir()
    rc, out = run_verify(oven_bin, p9, ["--both"] if lean_ready else ["--rust"])
    check_rejected("RT-W14-16_v3sim_shamir_2of5_single_mask", rc, out, note="t=2,n=5 single-mask party_idx=3")

    # 10. RT-W14-15: Forged V1 cert with unbound dummy traces Var("x")==Var("x") / Var("y")==Var("y")
    c10 = base_v1_clean()
    c10["protocol_name"] = "FakeProto"
    c10["theorem_name"] = "fake_ind_cpa"
    c10["claim_start"] = "RealBroken"
    c10["claim_end"] = "Ideal"
    c10["declared_assumptions"] = ["DDH(G)"]
    c10["claimed_bound"] = {
        "const_part": {"num": "0", "den": "1"},
        "terms": {"DDH(G)": {"num": "1", "den": "1"}},
    }
    c10["hops"] = [
        {
            "from_game": "RealBroken",
            "to_game": "Ideal",
            "loss": {
                "const_part": {"num": "0", "den": "1"},
                "terms": {"DDH(G)": {"num": "1", "den": "1"}},
            },
            "evidence": {
                "kind": "reduction",
                "assumption_name": "DDH(G)",
                "adversary_name": "B",
                "advantage_factor": {"num": "1", "den": "1"},
                "reduction_loss_term": {
                    "const_part": {"num": "0", "den": "1"},
                    "terms": {"DDH(G)": {"num": "1", "den": "1"}},
                },
                "real_endpoint_trace": {
                    "lhs": {"node": "var", "data": "x"},
                    "rhs": {"node": "var", "data": "x"},
                    "steps": [],
                },
                "ideal_endpoint_trace": {
                    "lhs": {"node": "var", "data": "y"},
                    "rhs": {"node": "var", "data": "y"},
                    "steps": [],
                },
            },
        }
    ]
    p10 = tmpdir / "adv10_rt_w14_15_v1_unbound_traces.json"
    p10.write_text(json.dumps(seal_v1(c10), indent=2), encoding="utf-8")
    rc, out = run_verify(oven_bin, p10, ["--both"] if lean_ready else ["--rust"])
    check_rejected("RT-W14-15_v1_unbound_dummy_traces", rc, out, note="dummy Var(x)==Var(x) traces")

    # 11. RT-W14-12: Lean GameIr domain escape (2^200 on Bits(128)) and flag in params
    lean_dir = REPO_ROOT / "lean"
    if use_lean and shutil.which("lake") and (lean_dir / ".lake").is_dir():
        lean_probe = tmpdir / "adv11_rt_w14_12_gameir.lean"
        lean_probe.write_text(
            "import ProofOven.Kernel.GameIr\n"
            "open ProofOven.Kernel\n"
            '#eval GameIr.exprPreservesDomain [] (.bits 128) "x" '
            '(.binOp .xor (.var "x") (.const (.nat (2^200))))\n'
            'def g1 : GameIr := { name := "G1", params := ["bad"], privateState := [],\n'
            "  stmts := [.ite (.var \"bad\") [.ret (.const (.nat 1))] [.ret (.const (.nat 0))], .setFlag \"bad\"] }\n"
            'def g2 : GameIr := { name := "G2", params := ["bad"], privateState := [],\n'
            "  stmts := [.ite (.var \"bad\") [.ret (.const (.nat 0))] [.ret (.const (.nat 0))], .setFlag \"bad\"] }\n"
            '#eval GameIr.isIdenticalUntilBad g1 g2 "bad"\n',
            encoding="utf-8",
        )
        lproc = subprocess.run(
            ["lake", "env", "lean", str(lean_probe)],
            capture_output=True,
            text=True,
            timeout=60,
            cwd=str(lean_dir),
        )
        lout = (lproc.stdout or "").strip().splitlines()
        ok12 = lproc.returncode == 0 and len(lout) >= 2 and lout[0].strip() == "false" and lout[1].strip() == "false"
        if ok12:
            passed += 1
        else:
            failed += 1
        lines.append(
            f"  [{'PASS' if ok12 else 'FAIL'}] RT-W14-12_lean_gameir_domain_and_flag_param "
            f"[rc={lproc.returncode}]: expected ['false','false'], got {lout}"
        )

    # 12a. DEEP-SLV-15: Duplicate-literal valid LRAT proof [[1, 1], [-1]] must be ACCEPTED
    c12a = base_v1_clean()
    c12a["lrat_proofs"] = [
        {
            "name": "dup_lit_unsat",
            "cnf": [[1, 1], [-1]],
            "steps": [{"kind": "add", "cid": 3, "lits": [], "hints": [1, 2]}],
        }
    ]
    p12a = tmpdir / "adv12a_deep_slv_15_dup_lit_valid.json"
    p12a.write_text(json.dumps(seal_v1(c12a), indent=2), encoding="utf-8")
    rc12a, out12a = run_verify(oven_bin, p12a, ["--rust"])
    ok12a = rc12a == 0 and "✓ ACCEPTED" in out12a
    if ok12a:
        passed += 1
    else:
        failed += 1
    lines.append(
        f"  [{'PASS' if ok12a else 'FAIL'}] DEEP-SLV-15_lrat_dup_lit_accepted [rc={rc12a}]: "
        f"valid [[1,1],[-1]] LRAT must be accepted"
    )

    # 12b. DEEP-SLV-15: Open-clause invalid LRAT [[1, 2], [-1]] must be REJECTED
    c12b = base_v1_clean()
    c12b["lrat_proofs"] = [
        {
            "name": "open_clause_invalid",
            "cnf": [[1, 2], [-1]],
            "steps": [{"kind": "add", "cid": 3, "lits": [], "hints": [1, 2]}],
        }
    ]
    p12b = tmpdir / "adv12b_deep_slv_15_open_clause_invalid.json"
    p12b.write_text(json.dumps(seal_v1(c12b), indent=2), encoding="utf-8")
    rc12b, out12b = run_verify(oven_bin, p12b, ["--rust"])
    check_rejected("DEEP-SLV-15_lrat_open_clause_rejected", rc12b, out12b, note="invalid open clause [[1,2],[-1]]")

    return passed, failed, lines


def run_property_fuzzer(oven_bin: Path, tmpdir: Path, iterations: int, seed: int) -> Tuple[int, int, List[str]]:
    """
    Deterministic property-based random certificate mutator.
    Every mutated invalid cert must be cleanly rejected (rc != 0 and rc != 101).
    """
    rng = random.Random(seed)
    passed = 0
    failed = 0
    lines: List[str] = []

    base_v2 = base_v2_bits1_vs_128()

    for i in range(iterations):
        kind = i % 6
        c = copy.deepcopy(base_v2)
        desc = ""
        if kind == 0:
            # Random broken digest bitflip
            c = seal_v2(c)
            d = list(c["proof_pure_digest"])
            pos = rng.randrange(len(d))
            d[pos] = "0" if d[pos] != "0" else "1"
            c["proof_pure_digest"] = "".join(d)
            desc = "digest_bitflip"
        elif kind == 1:
            # Zero denominator in claimed_bound
            c["claimed_bound"] = {"const_part": {"num": str(rng.randint(1, 9)), "den": "0"}, "terms": {}}
            c = seal_v2(c)
            desc = "zero_denominator"
        elif kind == 2:
            # Forbidden axiom injected
            c["axioms"] = [rng.choice(["sorryAx", "Lean.ofReduceBool", "EvilCustomAxiom"])]
            c = seal_v2(c)
            desc = f"forbidden_axiom({c['axioms'][0]})"
        elif kind == 3:
            # Empty hop chain between distinct games Real != Ideal
            c["hops"] = []
            c = seal_v2(c)
            desc = "empty_hops_distinct_endpoints"
        elif kind == 4:
            # Wrong schema version / L2 rigor
            c["rigor_level"] = rng.choice(["L0", "L1", "L2"])
            c = seal_v2(c)
            desc = f"non_l3_rigor({c['rigor_level']})"
        else:
            # Unknown extra JSON field (must be denied by deny_unknown_fields)
            c = seal_v2(c)
            c[f"injected_field_{i}"] = rng.randint(0, 9999)
            desc = "unknown_json_field"

        fp = tmpdir / f"fuzz_{i:02d}_{desc}.json"
        fp.write_text(json.dumps(c), encoding="utf-8")
        rc, out = run_verify(oven_bin, fp, ["--rust"])
        panicked = rc == 101 or "panicked at" in out
        accepted = rc == 0 or "✓ ACCEPTED" in out
        ok = (not panicked) and (not accepted)
        if ok:
            passed += 1
        else:
            failed += 1
            lines.append(f"  [FAIL] fuzz#{i:02d} ({desc}): rc={rc} panicked={panicked} accepted={accepted}")

    lines.append(f"  Property fuzzer summary ({iterations} seeded mutations, seed={seed}): {passed} cleanly rejected, {failed} violations")
    return passed, failed, lines


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Oracle O7 — Property-Based Certificate Fuzzer")
    parser.add_argument("--oven", default=str(DEFAULT_OVEN_BIN), help="Path to oven binary")
    parser.add_argument("--fuzz-iters", type=int, default=18, help="Number of seeded random mutations")
    parser.add_argument("--seed", type=int, default=1707, help="Deterministic PRNG seed")
    parser.add_argument("--no-lean", action="store_true", help="Skip --both Lean parity checks")
    args = parser.parse_args(argv)

    oven_path = Path(args.oven)
    if not oven_path.is_absolute():
        oven_path = REPO_ROOT / oven_path

    if not oven_path.exists():
        print(f"[FAIL] oven binary not found at {oven_path}")
        return 1

    print("=== O7: Property-Based & Adversarial Certificate Fuzzer ===")
    kat_ok, kat_msg = verify_blake3_kats()
    print(f"  [{'PASS' if kat_ok else 'FAIL'}] blake3_self_check: {kat_msg}")
    if not kat_ok:
        return 1

    total_pass = 1
    total_fail = 0
    tmpdir = Path(tempfile.mkdtemp(prefix="po-c3-o7-"))
    try:
        print("-- Adversarial Forged/Malformed Certificates --")
        p1, f1, l1 = run_adversarial_suite(oven_path, tmpdir, use_lean=not args.no_lean)
        total_pass += p1
        total_fail += f1
        print("\n".join(l1))

        print("-- Seeded Property-Based Mutation Loop --")
        p2, f2, l2 = run_property_fuzzer(oven_path, tmpdir, args.fuzz_iters, args.seed)
        total_pass += p2
        total_fail += f2
        print("\n".join(l2))
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)

    print(f"O7 TOTAL: {total_pass} PASS, {total_fail} FAIL")
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
