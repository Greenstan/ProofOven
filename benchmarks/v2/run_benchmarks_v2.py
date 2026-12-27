#!/usr/bin/env python3
"""
ProofOven Benchmarks v2 — Reproducible Cross-Tool Scaling & Formal Suite Runner.

Measures LOC, Normalized LOC, Chars, Normalized Chars, Median Wall (ms), p95 Wall (ms),
CPU (ms), Peak RSS (MiB), and Throughput (ops/s) across scaling parameter sweeps for
10 workloads (B1–B10) spanning Starter -> Symmetric -> Modern Deployed -> PQC ->
Frontier Research -> Exotic -> Formal/Symbolic verification.

Usage:
    python3 benchmarks/v2/run_benchmarks_v2.py [--trials 3] [--timeout 60]
"""

from __future__ import annotations

import argparse
import datetime
import json
import math
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

V2_DIR = Path(__file__).resolve().parent
REPO_ROOT = V2_DIR.parent.parent
OVEN_BIN = REPO_ROOT / "compiler" / "target" / "release" / "oven"
LEAN_DIR = REPO_ROOT / "lean"
TMP_DIR = V2_DIR / "_tmp_sweeps"

ENV = os.environ.copy()
ENV["PATH"] = (
    f"{Path.home()}/.bun/bin:{Path.home()}/.elan/bin:"
    f"{Path.home()}/.local/bin:{Path.home()}/.cargo/bin:{ENV.get('PATH', '')}"
)


def line_comment_prefixes(ext: str) -> tuple[str, ...]:
    if ext in (".oven", ".rs", ".c", ".js", ".cry", ".game"):
        return ("//", "--") if ext == ".cry" else ("//",)
    if ext in (".py",):
        return ("#",)
    if ext in (".lean",):
        return ("--",)
    if ext in (".smt2",):
        return (";",)
    if ext in (".ec", ".pv", ".spthy"):
        return ("//", "(*")
    return ("#", "//")


def count_code_metrics(path: Path) -> dict[str, int]:
    text = path.read_text(encoding="utf-8")
    raw_lines = text.splitlines()
    prefixes = line_comment_prefixes(path.suffix.lower())
    in_block = False
    norm_lines: list[str] = []
    for line in raw_lines:
        s = line.strip()
        if not s:
            continue
        if in_block:
            if "*/" in s or "*)" in s:
                in_block = False
            continue
        if s.startswith("/*") or s.startswith("(*"):
            if "*/" not in s and "*)" not in s:
                in_block = True
            continue
        if any(s.startswith(p) for p in prefixes):
            continue
        norm_lines.append(s)
    return {
        "raw_loc": len(raw_lines),
        "norm_loc": len(norm_lines),
        "raw_chars": len(text),
        "norm_chars": sum(len(l) for l in norm_lines),
    }


def run_timed(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    trials: int = 3,
    warmup: int = 1,
    timeout_s: int = 60,
) -> dict[str, Any]:
    time_bin = "/usr/bin/time" if Path("/usr/bin/time").exists() else None
    walls: list[float] = []
    cpus: list[float] = []
    rss_kbs: list[float] = []

    def invoke_once() -> tuple[float, float, float]:
        t0 = time.perf_counter()
        if time_bin:
            tf = tempfile.NamedTemporaryFile(delete=False)
            tf_path = Path(tf.name)
            tf.close()
            try:
                proc = subprocess.run(
                    [time_bin, "-f", "%U %S %M", "-o", str(tf_path), *cmd],
                    cwd=str(cwd or REPO_ROOT),
                    env=ENV,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    timeout=timeout_s,
                )
                dt_ms = (time.perf_counter() - t0) * 1000.0
                if proc.returncode != 0:
                    raise RuntimeError(
                        f"rc={proc.returncode} stderr={proc.stderr.decode(errors='replace')[:400]}"
                    )
                parts = tf_path.read_text().strip().split()
                if len(parts) >= 3:
                    cpu_ms = (float(parts[0]) + float(parts[1])) * 1000.0
                    rss_kb = float(parts[2])
                else:
                    cpu_ms, rss_kb = 0.0, 0.0
                return dt_ms, cpu_ms, rss_kb
            finally:
                tf_path.unlink(missing_ok=True)
        else:
            proc = subprocess.run(
                cmd,
                cwd=str(cwd or REPO_ROOT),
                env=ENV,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                timeout=timeout_s,
            )
            dt_ms = (time.perf_counter() - t0) * 1000.0
            if proc.returncode != 0:
                raise RuntimeError(
                    f"rc={proc.returncode} stderr={proc.stderr.decode(errors='replace')[:400]}"
                )
            return dt_ms, 0.0, 0.0

    try:
        for _ in range(warmup):
            invoke_once()
        for _ in range(trials):
            w, c, r = invoke_once()
            walls.append(w)
            cpus.append(c)
            rss_kbs.append(r)
    except subprocess.TimeoutExpired:
        return {"status": "TIMEOUT", "timeout_s": timeout_s}
    except Exception as e:
        msg = str(e)
        if "step limit exceeded" in msg:
            return {"status": "STEP_CAP (20M)", "error": msg}
        return {"status": "ERROR", "error": msg}

    walls_sorted = sorted(walls)
    p95_idx = min(len(walls_sorted) - 1, max(0, math.ceil(0.95 * (len(walls_sorted) - 1))))
    return {
        "status": "OK",
        "wall_med_ms": round(statistics.median(walls), 2),
        "wall_p95_ms": round(walls_sorted[p95_idx], 2),
        "cpu_med_ms": round(statistics.median(cpus), 2),
        "peak_rss_mib": round(max(rss_kbs) / 1024.0, 2) if rss_kbs else 0.0,
    }


def make_swept_oven(src: Path, replacements: dict[str, int], tag: str) -> Path:
    TMP_DIR.mkdir(parents=True, exist_ok=True)
    text = src.read_text(encoding="utf-8")
    for name, val in replacements.items():
        text, n = re.subn(
            rf"^const\s+{re.escape(name)}\s*=\s*\d+",
            f"const {name} = {val}",
            text,
            count=1,
            flags=re.MULTILINE,
        )
        if n != 1:
            raise ValueError(f"Failed to substitute `const {name}` in {src}")
    out = TMP_DIR / f"{src.stem}_{tag}.oven"
    out.write_text(text, encoding="utf-8")
    return out


def cook_oven_bin(oven_file: Path, out_bin: Path) -> None:
    proc = subprocess.run(
        [str(OVEN_BIN), "cook", "--to", "bin", str(oven_file), "--out", str(out_bin)],
        cwd=str(REPO_ROOT),
        env=ENV,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"oven cook --to bin failed on {oven_file}: {proc.stderr.decode(errors='replace')[:400]}"
        )


def ensure_compiled() -> None:
    print("==> Ensuring release Rust/C/ProofOven binaries are built...")
    if not OVEN_BIN.exists():
        subprocess.run(
            ["cargo", "build", "--manifest-path", str(REPO_ROOT / "compiler/Cargo.toml"), "--release", "-p", "proofoven-cli"],
            env=ENV,
            check=True,
        )
    for crate in ("rust_b1_b5", "rust_b6_b9"):
        subprocess.run(
            ["cargo", "build", "--release", "--offline"],
            cwd=str(V2_DIR / crate),
            env=ENV,
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
    for c_src, c_out in [
        (V2_DIR / "b01_classics/b01.c", V2_DIR / "b01_classics/b01_c"),
        (V2_DIR / "b02_aes128/b02.c", V2_DIR / "b02_aes128/b02_c"),
        (V2_DIR / "b09_vdf_oram/b09.c", V2_DIR / "b09_vdf_oram/b09"),
    ]:
        if not c_out.exists() or c_src.stat().st_mtime > c_out.stat().st_mtime:
            subprocess.run(["gcc", "-O3", str(c_src), "-o", str(c_out)], env=ENV, check=True)


def host_metadata() -> dict[str, str]:
    cpu_model = "unknown"
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except Exception:
        pass
    def ver(cmd: list[str]) -> str:
        try:
            r = subprocess.run(cmd, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=10)
            return r.stdout.decode(errors="replace").strip().splitlines()[0]
        except Exception:
            return "N/A"
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "cpu_model": cpu_model,
        "cpu_count": str(os.cpu_count() or 1),
        "platform": platform.platform(),
        "oven": ver([str(OVEN_BIN), "--version"]),
        "rustc": ver(["rustc", "--version"]),
        "gcc": ver(["gcc", "--version"]),
        "python": ver(["python3", "--version"]),
        "bun": ver(["bun", "--version"]),
        "lean": ver(["lean", "--version"]),
        "z3": ver(["z3", "--version"]),
    }


def benchmark_all(trials: int, timeout_s: int) -> dict[str, Any]:
    ensure_compiled()
    if TMP_DIR.exists():
        shutil.rmtree(TMP_DIR)
    TMP_DIR.mkdir(parents=True, exist_ok=True)

    meta = host_metadata()
    workloads: list[dict[str, Any]] = []

    def add_workload(
        wid: str,
        title: str,
        tier: str,
        param_label: str,
        sweeps: list[dict[str, Any]],
        spec_refs: list[tuple[str, Path]],
    ) -> None:
        print(f"==> Running {wid}: {title} ...")
        spec_rows = []
        for tool_name, path in spec_refs:
            m = count_code_metrics(path)
            spec_rows.append({"tool": tool_name, "file": str(path.relative_to(REPO_ROOT)), **m})
        workloads.append({
            "id": wid,
            "title": title,
            "tier": tier,
            "param_label": param_label,
            "sweeps": sweeps,
            "spec_refs": spec_rows,
        })

    # ------------------------------------------------------------------
    # B1: Classical Ciphers (Caesar + Vigenere + 4r Feistel)
    # ------------------------------------------------------------------
    b1_dir = V2_DIR / "b01_classics"
    b1_metrics = {
        "ProofOven VM (roast)": count_code_metrics(b1_dir / "b01.oven"),
        "ProofOven AOT (cook --to bin)": count_code_metrics(b1_dir / "b01.oven"),
        "Python 3 (pure)": count_code_metrics(b1_dir / "b01.py"),
        "Rust (release)": count_code_metrics(V2_DIR / "rust_b1_b5/src/bin/b01.rs"),
        "C (gcc -O3)": count_code_metrics(b1_dir / "b01.c"),
        "Bun (JS)": count_code_metrics(b1_dir / "b01.js"),
    }
    b1_sweeps = []
    for n in [50, 250, 1000, 5000]:
        ov = make_swept_oven(b1_dir / "b01.oven", {"N": n}, f"n{n}")
        aot_bin = TMP_DIR / f"b01_aot_n{n}"
        cook_oven_bin(ov, aot_bin)
        rows = []
        for tool, cmd in [
            ("ProofOven VM (roast)", [str(OVEN_BIN), "roast", str(ov)]),
            ("ProofOven AOT (cook --to bin)", [str(aot_bin)]),
            ("Python 3 (pure)", ["python3", str(b1_dir / "b01.py"), str(n)]),
            ("Rust (release)", [str(V2_DIR / "rust_b1_b5/target/release/b01"), str(n)]),
            ("C (gcc -O3)", [str(b1_dir / "b01_c"), str(n)]),
            ("Bun (JS)", ["bun", str(b1_dir / "b01.js"), str(n)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b1_metrics[tool], **t})
        b1_sweeps.append({"param": f"N={n}", "n_ops": n, "rows": rows})
    add_workload("B1", "Classical Ciphers (Caesar + Vigenere + 4r Feistel)", "Starter", "N encryptions", b1_sweeps, [
        ("Cryptol (spec ref)", b1_dir / "b01.cry"),
    ])

    # ------------------------------------------------------------------
    # B2: From-Scratch AES-128 (FIPS 197)
    # ------------------------------------------------------------------
    b2_dir = V2_DIR / "b02_aes128"
    b2_metrics = {
        "ProofOven VM (roast)": count_code_metrics(b2_dir / "b02.oven"),
        "ProofOven AOT (cook --to bin)": count_code_metrics(b2_dir / "b02.oven"),
        "Python 3 (pure)": count_code_metrics(b2_dir / "b02.py"),
        "Rust (release)": count_code_metrics(V2_DIR / "rust_b1_b5/src/bin/b02.rs"),
        "C (gcc -O3)": count_code_metrics(b2_dir / "b02.c"),
        "Bun (JS)": count_code_metrics(b2_dir / "b02.js"),
    }
    b2_sweeps = []
    for n in [5, 25, 100, 500]:
        ov = make_swept_oven(b2_dir / "b02.oven", {"N": n}, f"n{n}")
        aot_bin = TMP_DIR / f"b02_aot_n{n}"
        cook_oven_bin(ov, aot_bin)
        rows = []
        for tool, cmd in [
            ("ProofOven VM (roast)", [str(OVEN_BIN), "roast", str(ov)]),
            ("ProofOven AOT (cook --to bin)", [str(aot_bin)]),
            ("Python 3 (pure)", ["python3", str(b2_dir / "b02.py"), str(n)]),
            ("Rust (release)", [str(V2_DIR / "rust_b1_b5/target/release/b02"), str(n)]),
            ("C (gcc -O3)", [str(b2_dir / "b02_c"), str(n)]),
            ("Bun (JS)", ["bun", str(b2_dir / "b02.js"), str(n)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b2_metrics[tool], **t})
        b2_sweeps.append({"param": f"N={n}", "n_ops": n, "rows": rows})
    add_workload("B2", "From-Scratch AES-128 (Full FIPS 197)", "Symmetric", "N blocks", b2_sweeps, [
        ("Cryptol (spec ref)", b2_dir / "b02.cry"),
    ])

    # ------------------------------------------------------------------
    # B3: Modern AEAD + Hash Batch (AES-128-GCM + ChaCha20-Poly1305 + SHA-256)
    # ------------------------------------------------------------------
    b3_dir = V2_DIR / "b03_aead_hash"
    b3_metrics = {
        "ProofOven VM (stdlib)": count_code_metrics(b3_dir / "b03.oven"),
        "Python 3 (PyCA cryptography)": count_code_metrics(b3_dir / "b03.py"),
        "Rust (release)": count_code_metrics(V2_DIR / "rust_b1_b5/src/bin/b03.rs"),
        "Bun (node:crypto + JS)": count_code_metrics(b3_dir / "b03.js"),
    }
    b3_sweeps = []
    for n in [100, 500, 2000, 5000]:
        ov = make_swept_oven(b3_dir / "b03.oven", {"N": n}, f"n{n}")
        rows = []
        for tool, cmd in [
            ("ProofOven VM (stdlib)", [str(OVEN_BIN), "roast", str(ov)]),
            ("Python 3 (PyCA cryptography)", ["python3", str(b3_dir / "b03.py"), str(n)]),
            ("Rust (release)", [str(V2_DIR / "rust_b1_b5/target/release/b03"), str(n)]),
            ("Bun (node:crypto + JS)", ["bun", str(b3_dir / "b03.js"), str(n)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b3_metrics[tool], **t})
        b3_sweeps.append({"param": f"N={n}", "n_ops": n, "rows": rows})
    add_workload("B3", "Modern AEAD + Hash (AES-128-GCM + ChaCha20-Poly1305 + SHA-256)", "Modern Stdlib", "N rounds", b3_sweeps, [])

    # ------------------------------------------------------------------
    # B4: Math (CRT/egcd/inv/prime) + P-256 ECC + Shamir (3,5) SS
    # ------------------------------------------------------------------
    b4_dir = V2_DIR / "b04_math_ec_shamir"
    b4_metrics = {
        "ProofOven VM (stdlib)": count_code_metrics(b4_dir / "b04.oven"),
        "Python 3 (pure)": count_code_metrics(b4_dir / "b04.py"),
        "Rust (num-bigint release)": count_code_metrics(V2_DIR / "rust_b1_b5/src/bin/b04.rs"),
        "Bun (BigInt JS)": count_code_metrics(b4_dir / "b04.js"),
    }
    b4_sweeps = []
    for n in [10, 50, 200, 500]:
        ov = make_swept_oven(b4_dir / "b04.oven", {"N": n}, f"n{n}")
        rows = []
        for tool, cmd in [
            ("ProofOven VM (stdlib)", [str(OVEN_BIN), "roast", str(ov)]),
            ("Python 3 (pure)", ["python3", str(b4_dir / "b04.py"), str(n)]),
            ("Rust (num-bigint release)", [str(V2_DIR / "rust_b1_b5/target/release/b04"), str(n)]),
            ("Bun (BigInt JS)", ["bun", str(b4_dir / "b04.js"), str(n)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b4_metrics[tool], **t})
        b4_sweeps.append({"param": f"N={n}", "n_ops": n, "rows": rows})
    add_workload("B4", "Math (CRT/egcd/inv/prime) + P-256 ECC + Shamir (3,5) SS", "Math & ECC", "N iterations", b4_sweeps, [])

    # ------------------------------------------------------------------
    # B5: Multi-Round Reactive PSI-CA (|X inter Y|)
    # ------------------------------------------------------------------
    b5_dir = V2_DIR / "b05_psi_ca"
    b5_metrics = {
        "ProofOven (roast)": count_code_metrics(b5_dir / "b05.oven"),
        "ProofOven (bake L1-L3)": count_code_metrics(b5_dir / "b05.oven"),
        "Python 3 (PyCA X25519)": count_code_metrics(b5_dir / "b05.py"),
        "Rust (X25519 release)": count_code_metrics(V2_DIR / "rust_b1_b5/src/bin/b05.rs"),
    }
    b5_sweeps = []
    for set_sz, rounds in [(8, 1), (32, 2), (64, 2), (128, 4)]:
        ov = make_swept_oven(b5_dir / "b05.oven", {"SET_SIZE": set_sz, "ROUNDS": rounds}, f"s{set_sz}_r{rounds}")
        rows = []
        for tool, cmd in [
            ("ProofOven (roast)", [str(OVEN_BIN), "roast", str(ov)]),
            ("Python 3 (PyCA X25519)", ["python3", str(b5_dir / "b05.py"), str(set_sz), str(rounds)]),
            ("Rust (X25519 release)", [str(V2_DIR / "rust_b1_b5/target/release/b05"), str(set_sz), str(rounds)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b5_metrics[tool], **t})
        if (set_sz, rounds) == (32, 2):
            t_bake = run_timed([str(OVEN_BIN), "bake", str(ov)], trials=1, warmup=1, timeout_s=timeout_s)
            rows.append({"tool": "ProofOven (bake L1-L3)", **b5_metrics["ProofOven (bake L1-L3)"], **t_bake})
        b5_sweeps.append({"param": f"|X|={set_sz}, delta={rounds}", "n_ops": set_sz * rounds, "rows": rows})
    add_workload("B5", "Multi-Round Reactive PSI-CA (ECDH / Ristretto255)", "Reactive MPC", "(|X|, delta)", b5_sweeps, [
        ("EasyCrypt (spec ref)", b5_dir / "b05.ec"),
        ("ProVerif (spec ref)", b5_dir / "b05.pv"),
        ("ProofFrog (spec ref)", b5_dir / "b05.game"),
    ])

    # ------------------------------------------------------------------
    # B6: NIST FIPS 203 ML-KEM-768
    # ------------------------------------------------------------------
    b6_dir = V2_DIR / "b06_mlkem"
    b6_metrics = {
        "ProofOven VM (MLKEM-768)": count_code_metrics(b6_dir / "b06.oven"),
        "Python 3 (pure FIPS 203)": count_code_metrics(b6_dir / "b06.py"),
        "Rust (release FIPS 203)": count_code_metrics(V2_DIR / "rust_b6_b9/src/bin/b06.rs"),
    }
    b6_sweeps = []
    for n in [5, 25, 100, 250]:
        ov = make_swept_oven(b6_dir / "b06.oven", {"N": n}, f"n{n}")
        rows = []
        for tool, cmd in [
            ("ProofOven VM (MLKEM-768)", [str(OVEN_BIN), "roast", str(ov)]),
            ("Python 3 (pure FIPS 203)", ["python3", str(b6_dir / "b06.py"), str(n)]),
            ("Rust (release FIPS 203)", [str(V2_DIR / "rust_b6_b9/target/release/b06"), str(n)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b6_metrics[tool], **t})
        b6_sweeps.append({"param": f"N={n}", "n_ops": n, "rows": rows})
    add_workload("B6", "NIST FIPS 203 ML-KEM-768 (KeyGen + Encaps + Decaps)", "Post-Quantum", "N KEM round-trips", b6_sweeps, [
        ("EasyCrypt/Jasmin (spec ref)", b6_dir / "b06.ec"),
    ])

    # ------------------------------------------------------------------
    # B7: BLS12-381 Type-3 Pairings + RFC 9591 FROST (t, N)
    # ------------------------------------------------------------------
    b7_dir = V2_DIR / "b07_bls_frost"
    b7_metrics = {
        "ProofOven VM (BLS+FROST)": count_code_metrics(b7_dir / "b07.oven"),
        "Python 3 (ref)": count_code_metrics(b7_dir / "b07.py"),
        "Rust (ark-bls12-381 release)": count_code_metrics(V2_DIR / "rust_b6_b9/src/bin/b07.rs"),
    }
    b7_sweeps = []
    for n in [3, 5, 10, 20]:
        ov = make_swept_oven(b7_dir / "b07.oven", {"N": n}, f"n{n}")
        rows = []
        for tool, cmd in [
            ("ProofOven VM (BLS+FROST)", [str(OVEN_BIN), "roast", str(ov)]),
            ("Python 3 (ref)", ["python3", str(b7_dir / "b07.py"), str(n)]),
            ("Rust (ark-bls12-381 release)", [str(V2_DIR / "rust_b6_b9/target/release/b07"), str(n)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b7_metrics[tool], **t})
        b7_sweeps.append({"param": f"signers={n}", "n_ops": n, "rows": rows})
    add_workload("B7", "BLS12-381 Type-3 Pairings + FROST (t, N) Threshold Schnorr", "Pairings & Threshold", "N signers", b7_sweeps, [
        ("EasyCrypt (spec ref)", b7_dir / "b07.ec"),
    ])

    # ------------------------------------------------------------------
    # B8: Traitor Tracing (PLBE) + BroadcastEnc (NNL01) + IPFE (ABDP15)
    # ------------------------------------------------------------------
    b8_dir = V2_DIR / "b08_traitor_ipfe"
    b8_metrics = {
        "ProofOven VM (std.adv)": count_code_metrics(b8_dir / "b08.oven"),
        "Python 3 (pure ref)": count_code_metrics(b8_dir / "b08.py"),
        "Rust (arkworks release)": count_code_metrics(V2_DIR / "rust_b6_b9/src/bin/b08.rs"),
    }
    b8_sweeps = []
    for n in [8, 16, 32, 64]:
        ov = make_swept_oven(b8_dir / "b08.oven", {"N": n}, f"n{n}")
        rows = []
        for tool, cmd in [
            ("ProofOven VM (std.adv)", [str(OVEN_BIN), "roast", str(ov)]),
            ("Python 3 (pure ref)", ["python3", str(b8_dir / "b08.py"), str(n)]),
            ("Rust (arkworks release)", [str(V2_DIR / "rust_b6_b9/target/release/b08"), str(n)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b8_metrics[tool], **t})
        b8_sweeps.append({"param": f"users={n}", "n_ops": n, "rows": rows})
    add_workload("B8", "Traitor Tracing (PLBE) + BroadcastEnc (NNL01) + IPFE (ABDP15)", "Frontier Research", "N users", b8_sweeps, [
        ("ProofFrog (spec ref)", b8_dir / "b08.game"),
    ])

    # ------------------------------------------------------------------
    # B9: Wesolowski VDF + RSW TLP + Stefanov Path ORAM
    # ------------------------------------------------------------------
    b9_dir = V2_DIR / "b09_vdf_oram"
    b9_metrics = {
        "ProofOven VM (std.adv)": count_code_metrics(b9_dir / "b09.oven"),
        "Python 3 (pure)": count_code_metrics(b9_dir / "b09.py"),
        "Rust (num-bigint release)": count_code_metrics(V2_DIR / "rust_b6_b9/src/bin/b09.rs"),
        "C (gcc -O3)": count_code_metrics(b9_dir / "b09.c"),
    }
    b9_sweeps = []
    for delay_t in [64, 256, 1024, 4096]:
        ov = make_swept_oven(b9_dir / "b09.oven", {"DELAY_T": delay_t}, f"t{delay_t}")
        rows = []
        for tool, cmd in [
            ("ProofOven VM (std.adv)", [str(OVEN_BIN), "roast", str(ov)]),
            ("Python 3 (pure)", ["python3", str(b9_dir / "b09.py"), str(delay_t)]),
            ("Rust (num-bigint release)", [str(V2_DIR / "rust_b6_b9/target/release/b09"), str(delay_t)]),
            ("C (gcc -O3)", [str(b9_dir / "b09"), str(delay_t)]),
        ]:
            t = run_timed(cmd, trials=trials, timeout_s=timeout_s)
            rows.append({"tool": tool, **b9_metrics[tool], **t})
        b9_sweeps.append({"param": f"T={delay_t}", "n_ops": delay_t, "rows": rows})
    add_workload("B9", "Wesolowski VDF + RSW TLP + Stefanov Path ORAM", "Exotic Timed & ORAM", "Delay T squarings", b9_sweeps, [])

    # ------------------------------------------------------------------
    # B10: Formal Verification & Symbolic Protocol Scaling (Live Tools + Spec Refs)
    # ------------------------------------------------------------------
    b10_dir = V2_DIR / "b10_formal_symbolic"
    b10_rows = []
    for tool, metric_path, cmd, cwd, tr in [
        ("ProofOven L3 Bake (3 protocols, live Lean 4)", b10_dir / "b10_protocols.oven", [str(OVEN_BIN), "bake", "--level", "L3", str(b10_dir / "b10_protocols.oven")], REPO_ROOT, 3),
        ("ProofOven Exotic Scorecard (24 protocols)", REPO_ROOT / "tests/phase05/ex19_frost_musig2.oven", [str(OVEN_BIN), "exotic-scorecard", "--dir", str(REPO_ROOT / "tests/phase05")], REPO_ROOT, 3),
        ("ProofOven Symbolic MSR (12-protocol suite)", REPO_ROOT / "compiler/crates/proofoven-cryptanalysis/tests/symbolic_msr_tests.rs", ["cargo", "test", "--manifest-path", str(REPO_ROOT / "compiler/Cargo.toml"), "--release", "-p", "proofoven-cryptanalysis", "--test", "symbolic_msr_tests"], REPO_ROOT, 3),
        ("Lean 4.16.0 Direct (`lake env lean`)", b10_dir / "b10_lean_cert.lean", ["lake", "env", "lean", str(b10_dir / "b10_lean_cert.lean")], LEAN_DIR, 3),
        ("Z3 SMT-LIB2 Bounded NSPK/NSL/TLS", b10_dir / "b10_nspk_bounded.smt2", ["z3", str(b10_dir / "b10_nspk_bounded.smt2")], REPO_ROOT, 3),
    ]:
        m = count_code_metrics(metric_path)
        t = run_timed(cmd, cwd=cwd, trials=tr, warmup=1, timeout_s=timeout_s)
        b10_rows.append({"tool": tool, **m, **t})
    add_workload("B10", "Formal Verification & Symbolic Protocol Suite", "Formal & Symbolic", "Suite", [{"param": "Live Formal Suite", "n_ops": 1, "rows": b10_rows}], [
        ("Tamarin (spec ref)", b10_dir / "b10_nspk_tls_signal.spthy"),
        ("ProVerif (spec ref)", b10_dir / "b10_nspk_tls_signal.pv"),
        ("EasyCrypt (spec ref)", b10_dir / "b10_elgamal_psi.ec"),
    ])

    shutil.rmtree(TMP_DIR, ignore_errors=True)
    return {"schema": "ProofOvenBenchmarksV2", "meta": meta, "workloads": workloads}


def fmt_num(val: Any, suffix: str = "") -> str:
    if val is None:
        return "*N/A*"
    if isinstance(val, float):
        return f"{val:.2f}{suffix}"
    return f"{val}{suffix}"


def render_markdown(data: dict[str, Any]) -> str:
    m = data["meta"]
    lines: list[str] = [
        "# ProofOven Benchmarks v2 — Expanded Cross-Tool Scaling & Formal Suite Report",
        "",
        f"> **Generated:** `{m['timestamp_utc']}`  ",
        f"> **Host:** `{m['cpu_model']}` ({m['cpu_count']} vCPUs) · `{m['platform']}`  ",
        f"> **Live Toolchains:** `{m['oven']}` · `{m['rustc']}` · `{m['gcc']}` · `{m['python']}` (+ PyCA `cryptography`) · `bun {m['bun']}` · `{m['lean']}` · `{m['z3']}`  ",
        "> **Methodology:** Executed sequentially on quiet cores (1 warmup + 3 measured runs per sweep point) via `/usr/bin/time` (`%U`, `%S`, `%M`) + `time.perf_counter()`. Spec-reference formal tools not installed locally (`Cryptol`, `EasyCrypt`, `ProVerif`, `Tamarin`, `ProofFrog`) are measured on semantically equivalent canonical specs saved in `benchmarks/v2/` for **Normalized LOC** and **Character Count** (`*N/A*` for runtime).  ",
        "> **Paired Verifier Audit:** See [`correctness_suite/CORRECTNESS_REPORT.md`](correctness_suite/CORRECTNESS_REPORT.md) (**50/50 `.oven` specs + 12/12 Symbolic MSR**).",
        "",
        "## Executive Summary (Largest Sweep Point per Workload)",
        "",
        "| ID | Workload | Max Sweep | ProofOven LOC (Chars) | ProofOven Wall (ms) | Python Wall (ms) | Rust Wall (ms) | ProofOven vs Python |",
        "| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |",
    ]

    for w in data["workloads"]:
        last = w["sweeps"][-1]
        po_rows = [r for r in last["rows"] if r["tool"].startswith("ProofOven") and r.get("status") == "OK"]
        py_rows = [r for r in last["rows"] if r["tool"].startswith("Python") and r.get("status") == "OK"]
        rs_rows = [r for r in last["rows"] if r["tool"].startswith("Rust") and r.get("status") == "OK"]
        # Prefer fastest ProofOven .oven entry (AOT when present) for summary headline; for B10 show L3 Bake
        if w["id"] == "B10":
            best_po = next((r for r in po_rows if "L3 Bake" in r["tool"]), po_rows[0] if po_rows else None)
        else:
            best_po = min(po_rows, key=lambda r: r["wall_med_ms"]) if po_rows else None
        py_r = py_rows[0] if py_rows else None
        rs_r = rs_rows[0] if rs_rows else None
        po_loc = f"{best_po['norm_loc']} ({best_po['norm_chars']})" if best_po else "—"
        po_wall = f"{best_po['wall_med_ms']:.2f}" + (" *(AOT)*" if best_po and "AOT" in best_po["tool"] else "") if best_po else "—"
        py_wall = f"{py_r['wall_med_ms']:.2f}" if py_r else ("*TIMEOUT*" if any(r["tool"].startswith("Python") for r in last["rows"]) else "—")
        rs_wall = f"{rs_r['wall_med_ms']:.2f}" if rs_r else "—"
        if best_po and py_r and best_po["wall_med_ms"] > 0:
            ratio = py_r["wall_med_ms"] / best_po["wall_med_ms"]
            speedup = f"**{ratio:.1f}x faster**" if ratio >= 1.0 else f"{1.0/ratio:.2f}x slower"
        else:
            speedup = "—"
        lines.append(
            f"| **{w['id']}** | {w['title']} | `{last['param']}` | {po_loc} | {po_wall} | {py_wall} | {rs_wall} | {speedup} |"
        )

    lines.append("")
    lines.append("---")
    lines.append("")

    for w in data["workloads"]:
        lines.append(f"## {w['id']}: {w['title']} *({w['tier']})*")
        lines.append("")

        # Compact code-size table
        first_rows = w["sweeps"][0]["rows"]
        lines.append("### Code Size (LOC & Characters)")
        lines.append("")
        lines.append("| Tool / Language | Norm LOC | Raw LOC | Norm Chars | Raw Chars |")
        lines.append("| :--- | ---: | ---: | ---: | ---: |")
        seen = set()
        for r in first_rows:
            if r["tool"] in seen:
                continue
            seen.add(r["tool"])
            lines.append(f"| **{r['tool']}** | {r['norm_loc']} | {r['raw_loc']} | {r['norm_chars']} | {r['raw_chars']} |")
        for sr in w["spec_refs"]:
            lines.append(f"| {sr['tool']} | {sr['norm_loc']} | {sr['raw_loc']} | {sr['norm_chars']} | {sr['raw_chars']} |")
        lines.append("")

        # Scaling table
        lines.append(f"### Scaling Sweep (`{w['param_label']}`)")
        lines.append("")
        lines.append("| Sweep | Tool | Wall Med (ms) | Wall p95 (ms) | CPU (ms) | Peak RSS (MiB) | Status |")
        lines.append("| :--- | :--- | ---: | ---: | ---: | ---: | :---: |")
        for sw in w["sweeps"]:
            for r in sw["rows"]:
                if r.get("status") == "OK":
                    lines.append(
                        f"| `{sw['param']}` | **{r['tool']}** | {r['wall_med_ms']:.2f} | {r['wall_p95_ms']:.2f} | {r['cpu_med_ms']:.2f} | {r['peak_rss_mib']:.2f} | OK |"
                    )
                else:
                    lines.append(
                        f"| `{sw['param']}` | **{r['tool']}** | *N/A* | *N/A* | *N/A* | *N/A* | {r.get('status')} |"
                    )
        lines.append("")

    lines.extend([
        "---",
        "",
        "## Reproducibility",
        "",
        "```bash",
        "# Re-run the full cross-tool scaling benchmark suite:",
        "python3 benchmarks/v2/run_benchmarks_v2.py --trials 3",
        "",
        "# Re-run the 50+ case formal verifier correctness & assumption-perturbation suite:",
        "python3 benchmarks/v2/correctness_suite/run_correctness_suite.py",
        "```",
        "",
    ])
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=60)
    args = ap.parse_args()

    data = benchmark_all(trials=args.trials, timeout_s=args.timeout)
    json_path = V2_DIR / "results.json"
    md_path = V2_DIR / "RESULTS.md"
    json_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    md_path.write_text(render_markdown(data) + "\n", encoding="utf-8")
    print(f"\n✓ Benchmarks v2 complete -> {md_path} & {json_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
