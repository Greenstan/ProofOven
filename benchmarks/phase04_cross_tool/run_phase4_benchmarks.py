#!/usr/bin/env python3
"""
ProofOven Phase 4 Reproducible Cross-Tool & Full-Pipeline Benchmark Suite.

Measures real M1-M8 metrics across workloads W1-W7:
  M1: Normalized LOC (non-empty, non-comment lines)
  M2: Raw LOC & Normalized Characters
  M3: Wall-Clock Median (ms)
  M4: Wall-Clock p95 (ms)
  M5: CPU Time Median (user+sys ms via /usr/bin/time)
  M6: Peak RSS (MiB via /usr/bin/time)
  M7: Throughput (runs/sec = 1000 / wall_median_ms)
  M8: Lean 4 Cert / Axiom Audit Time (ms) & Axiom Hygiene (W7)

Outputs:
  - benchmarks/phase04_cross_tool/baselines/phase4_baseline.json
  - benchmarks/phase04_cross_tool/RESULTS.md
"""
from __future__ import annotations

import argparse
import datetime
import json
import os
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent.parent
DEFAULT_OVEN = REPO / "compiler" / "target" / "release" / "oven"
TIME_BIN = "/usr/bin/time"


def count_code_metrics(path: Path) -> dict[str, int]:
    text = path.read_text(encoding="utf-8")
    raw_lines = text.splitlines()
    norm_lines = []
    for line in raw_lines:
        s = line.strip()
        if not s or s.startswith("//"):
            continue
        norm_lines.append(s)
    norm_text = "\n".join(norm_lines)
    return {
        "norm_loc": len(norm_lines),
        "raw_loc": len(raw_lines),
        "norm_chars": len(norm_text),
        "raw_chars": len(text),
    }


def detect_cpu_model() -> str:
    try:
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or "unknown"


def run_timed(
    cmd: list[str],
    trials: int,
    cwd: Path,
    parse_json: bool = False,
    allowed_rcs: tuple[int, ...] = (0,),
) -> tuple[dict[str, Any], dict[str, Any] | None]:
    # 1 warmup run (also captures structured JSON payload if requested)
    warmup = subprocess.run(
        cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
    )
    if warmup.returncode not in allowed_rcs:
        raise RuntimeError(
            f"Warmup failed (rc={warmup.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{warmup.stdout[:1000]}\nSTDERR:\n{warmup.stderr[:1000]}"
        )

    parsed_json: dict[str, Any] | None = None
    if parse_json and warmup.stdout.strip():
        try:
            parsed_json = json.loads(warmup.stdout)
        except json.JSONDecodeError:
            parsed_json = None

    wall_ms_list: list[float] = []
    cpu_ms_list: list[float] = []
    rss_mib_list: list[float] = []
    use_gnu_time = Path(TIME_BIN).exists()

    for _ in range(trials):
        full_cmd = (
            [TIME_BIN, "-f", "TIME_METRICS %U %S %M", *cmd] if use_gnu_time else cmd
        )
        t0 = time.perf_counter()
        proc = subprocess.run(
            full_cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
        )
        t1 = time.perf_counter()
        if proc.returncode not in allowed_rcs:
            raise RuntimeError(
                f"Trial failed (rc={proc.returncode}): {' '.join(cmd)}\n"
                f"STDERR:\n{proc.stderr[:1000]}"
            )
        wall_ms = (t1 - t0) * 1000.0
        user_s = sys_s = 0.0
        rss_kb = 0
        if use_gnu_time:
            for line in proc.stderr.splitlines():
                if line.startswith("TIME_METRICS "):
                    parts = line.split()
                    if len(parts) >= 4:
                        user_s = float(parts[1])
                        sys_s = float(parts[2])
                        rss_kb = int(parts[3])
        wall_ms_list.append(wall_ms)
        cpu_ms_list.append((user_s + sys_s) * 1000.0)
        rss_mib_list.append(rss_kb / 1024.0)

    med_wall = statistics.median(wall_ms_list)
    sorted_wall = sorted(wall_ms_list)
    p95_idx = min(len(sorted_wall) - 1, max(0, int(0.95 * len(sorted_wall)) - 1))
    p95_wall = sorted_wall[p95_idx]
    med_cpu = statistics.median(cpu_ms_list)
    peak_rss = max(rss_mib_list) if rss_mib_list else 0.0
    throughput = (1000.0 / med_wall) if med_wall > 0 else 0.0

    perf = {
        "trials": trials,
        "wall_median_ms": round(med_wall, 2),
        "wall_p95_ms": round(p95_wall, 2),
        "cpu_median_ms": round(med_cpu, 2),
        "peak_rss_mib": round(peak_rss, 2),
        "throughput_runs_per_s": round(throughput, 2),
    }
    return perf, parsed_json


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Run ProofOven Phase 4 reproducible benchmarks (W1-W7, M1-M8)."
    )
    parser.add_argument(
        "--trials",
        type=int,
        default=5,
        help="Number of measured trials per benchmark entry (default: 5)",
    )
    parser.add_argument(
        "--oven",
        type=Path,
        default=DEFAULT_OVEN,
        help=f"Path to release oven binary (default: {DEFAULT_OVEN})",
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip live Lean 4 W7 certification/audit checks",
    )
    args = parser.parse_args()

    oven_bin = args.oven.resolve()
    if not oven_bin.exists():
        raise SystemExit(
            f"ERROR: oven binary not found at {oven_bin}. Build with `cd compiler && cargo build --release`."
        )

    oven_version = subprocess.check_output(
        [str(oven_bin), "--version"], text=True
    ).strip()

    p1 = REPO / "benchmarks" / "phase01_cross_tool" / "proofoven"
    p4 = REPO / "tests" / "phase04"
    psi_ca = REPO / "benchmarks" / "psi" / "psi_ca.oven"

    # (workload_id, label, file_path_or_None, cmd, parse_json, allowed_rcs)
    specs: list[tuple[str, str, Path | None, list[str], bool, tuple[int, ...]]] = [
        (
            "W1",
            "Classics (Caesar+Vigenere+Feistel) · roast",
            p1 / "w1_classics.oven",
            [str(oven_bin), "roast", str(p1 / "w1_classics.oven"), "--format", "plain"],
            False,
            (0,),
        ),
        (
            "W1",
            "Classics (Caesar+Vigenere+Feistel) · bake L1 (falsifier)",
            p1 / "w1_classics.oven",
            [str(oven_bin), "bake", str(p1 / "w1_classics.oven"), "--format", "json"],
            True,
            (0, 5),
        ),
        (
            "W2",
            "From-Scratch AES-128 (FIPS 197) · roast",
            p1 / "w2_aes128_scratch.oven",
            [str(oven_bin), "roast", str(p1 / "w2_aes128_scratch.oven"), "--format", "plain"],
            False,
            (0,),
        ),
        (
            "W2",
            "From-Scratch AES-128 · trace --into-primitives",
            p1 / "w2_aes128_scratch.oven",
            [
                str(oven_bin),
                "trace",
                str(p1 / "w2_aes128_scratch.oven"),
                "--into-primitives",
                "--format",
                "json",
            ],
            True,
            (0,),
        ),
        (
            "W3",
            "Constant-Time P-256 + Math + Shamir · roast",
            p1 / "w3_math_ec_shamir.oven",
            [str(oven_bin), "roast", str(p1 / "w3_math_ec_shamir.oven"), "--format", "plain"],
            False,
            (0,),
        ),
        (
            "W4",
            "Reactive Protocols (Schnorr + PSI-CA) · roast",
            p1 / "w4_protocols.oven",
            [str(oven_bin), "roast", str(p1 / "w4_protocols.oven"), "--format", "plain"],
            False,
            (0,),
        ),
        (
            "W4",
            "Reactive Protocols (Schnorr + PSI-CA) · bake L1",
            p1 / "w4_protocols.oven",
            [str(oven_bin), "bake", str(p1 / "w4_protocols.oven"), "--format", "plain"],
            False,
            (0,),
        ),
        (
            "W5",
            "Stdlib Batch (500x AES+SHA256+CRT) · roast",
            p1 / "w5_stdlib_batch.oven",
            [str(oven_bin), "roast", str(p1 / "w5_stdlib_batch.oven"), "--format", "plain"],
            False,
            (0,),
        ),
        (
            "W6",
            "Phase 4 Course: X.509 & OpenPGP · bake L1",
            p4 / "pki_x509_and_openpgp.oven",
            [str(oven_bin), "bake", str(p4 / "pki_x509_and_openpgp.oven"), "--format", "json"],
            True,
            (0,),
        ),
        (
            "W6",
            "Phase 4 Course: TLS 1.2 vs TLS 1.3 · bake L1",
            p4 / "tls_classic_vs_tls13.oven",
            [str(oven_bin), "bake", str(p4 / "tls_classic_vs_tls13.oven"), "--format", "json"],
            True,
            (0,),
        ),
        (
            "W6",
            "Phase 4 Course: Needham-Schroeder / Denning-Sacco · bake L1",
            p4 / "needham_schroeder_denning_sacco.oven",
            [
                str(oven_bin),
                "bake",
                str(p4 / "needham_schroeder_denning_sacco.oven"),
                "--format",
                "json",
            ],
            True,
            (0,),
        ),
    ]

    if not args.skip_lean:
        specs.extend(
            [
                (
                    "W7",
                    "L3 Live Lean 4 Bake (psi_ca.oven)",
                    psi_ca,
                    [str(oven_bin), "bake", str(psi_ca), "--level", "L3", "--format", "json"],
                    True,
                    (0,),
                ),
                (
                    "W7",
                    "Live Lean 4 Axiom Hygiene (`oven audit-axioms`)",
                    None,
                    [str(oven_bin), "audit-axioms", "--format", "json"],
                    True,
                    (0,),
                ),
            ]
        )

    entries: list[dict[str, Any]] = []
    print(f"Running ProofOven Phase 4 Benchmark Suite ({args.trials} trials each)...")
    for wid, label, file_path, cmd, parse_json, allowed_rcs in specs:
        code = count_code_metrics(file_path) if file_path is not None else None
        perf, payload = run_timed(
            cmd,
            trials=args.trials,
            cwd=REPO,
            parse_json=parse_json,
            allowed_rcs=allowed_rcs,
        )

        lean_cert_ms: float | None = None
        extra: dict[str, Any] = {}
        if payload:
            if "verdict" in payload:
                extra["verdict"] = payload["verdict"]
            if "lean_cert" in payload and isinstance(payload["lean_cert"], dict):
                lc = payload["lean_cert"]
                lean_cert_ms = float(lc.get("elapsed_ms", 0))
                extra["axiom_audit_clean"] = lc.get("axiom_audit_clean")
                extra["axioms_used"] = lc.get("axioms_used", [])
            if "matched_rewrite_rules" in payload:
                lean_cert_ms = round(float(payload.get("elapsed_ms", 0.0)), 2)
                extra["matched_rewrite_rules"] = payload["matched_rewrite_rules"]
                extra["bijection_ok"] = payload.get("report", {}).get("bijection_ok")
                extra["checked_theorems_count"] = len(
                    payload.get("report", {}).get("checked_theorems", [])
                )
            if "primitive_trace_count" in payload:
                extra["primitive_trace_count"] = payload["primitive_trace_count"]

        entry = {
            "workload": wid,
            "label": label,
            "file": str(file_path.relative_to(REPO)) if file_path else None,
            "code": code,
            "perf": perf,
            "lean_cert_ms": lean_cert_ms,
            "extra": extra,
        }
        entries.append(entry)

        loc_str = f"{code['norm_loc']:3d}" if code else " — "
        lean_str = f"{lean_cert_ms:7.1f}ms" if lean_cert_ms is not None else "    —   "
        print(
            f"  [{wid}] {label:58s} | LOC={loc_str} | "
            f"Med={perf['wall_median_ms']:7.2f}ms p95={perf['wall_p95_ms']:7.2f}ms | "
            f"RSS={perf['peak_rss_mib']:5.2f}MiB | Thr={perf['throughput_runs_per_s']:6.2f}/s | Lean={lean_str}"
        )

    baseline = {
        "schema_version": "phase4-baseline-v1",
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "host": {
            "os": platform.platform(),
            "cpu": detect_cpu_model(),
            "vcpus": os.cpu_count(),
            "python": platform.python_version(),
            "oven": oven_version,
            "trials": args.trials,
        },
        "metrics_legend": {
            "M1": "Normalized LOC (non-empty, non-comment lines)",
            "M2": "Raw LOC & Normalized Characters",
            "M3": "Wall-Clock Median (ms)",
            "M4": "Wall-Clock p95 (ms)",
            "M5": "CPU Time Median (user+sys ms)",
            "M6": "Peak RSS (MiB)",
            "M7": "Throughput (runs/sec)",
            "M8": "Lean 4 Kernel Cert / Axiom Audit Time (ms)",
        },
        "entries": entries,
    }

    baselines_dir = ROOT / "baselines"
    baselines_dir.mkdir(parents=True, exist_ok=True)
    baseline_path = baselines_dir / "phase4_baseline.json"
    baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")

    # Render concise, real-data RESULTS.md
    md: list[str] = [
        "# ProofOven Phase 4 Reproducible Benchmark Results (W1–W7)",
        "",
        f"> **Generated:** `{baseline['generated_at_utc']}`  ",
        f"> **Host:** `{baseline['host']['cpu']}` ({baseline['host']['vcpus']} vCPUs) · `{baseline['host']['os']}`  ",
        f"> **Binary:** `{oven_version}` (`compiler/target/release/oven`) · **Trials:** 1 warmup + {args.trials} measured runs via `/usr/bin/time` + `time.perf_counter()`",
        "",
        "## M1–M8 Summary Table",
        "",
        "| ID | Benchmark Workload | M1 Norm LOC | M2 Raw LOC (Chars) | M3 Wall Med (ms) | M4 Wall p95 (ms) | M5 CPU Med (ms) | M6 Peak RSS (MiB) | M7 Throughput (runs/s) | M8 Lean Cert (ms) |",
        "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]

    for e in entries:
        code = e["code"]
        perf = e["perf"]
        m1 = str(code["norm_loc"]) if code else "—"
        m2 = f"{code['raw_loc']} ({code['norm_chars']})" if code else "—"
        m8 = f"{e['lean_cert_ms']:.1f}" if e["lean_cert_ms"] is not None else "—"
        md.append(
            f"| **{e['workload']}** | {e['label']} | {m1} | {m2} | "
            f"{perf['wall_median_ms']:.2f} | {perf['wall_p95_ms']:.2f} | "
            f"{perf['cpu_median_ms']:.2f} | {perf['peak_rss_mib']:.2f} | "
            f"{perf['throughput_runs_per_s']:.2f} | {m8} |"
        )

    md.extend(
        [
            "",
            "## W7 Live Lean 4 Certification & Axiom Audit Notes",
            "",
        ]
    )
    w7_entries = [e for e in entries if e["workload"] == "W7"]
    if w7_entries:
        for e in w7_entries:
            ex = e["extra"]
            details = ", ".join(f"`{k}={v}`" for k, v in ex.items())
            md.append(f"- **{e['label']}**: {details or 'completed'} (wall median `{e['perf']['wall_median_ms']:.2f} ms`, Lean kernel `{e['lean_cert_ms']} ms`).")
    else:
        md.append("- W7 was skipped (`--skip-lean`).")

    md.extend(
        [
            "",
            "## Reproduce",
            "",
            "```bash",
            f"python3 benchmarks/phase04_cross_tool/run_phase4_benchmarks.py --trials {args.trials}",
            "```",
            "",
            f"Structured JSON baseline: [`baselines/phase4_baseline.json`](baselines/phase4_baseline.json)",
            "",
        ]
    )

    results_md_path = ROOT / "RESULTS.md"
    results_md_path.write_text("\n".join(md), encoding="utf-8")
    print(f"\nWrote {baseline_path} and {results_md_path}")


if __name__ == "__main__":
    main()
