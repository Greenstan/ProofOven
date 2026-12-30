# Toolchain Inventory & Installation Plan (`plan/toolchain.md`)

> **Spec 17 Phase B Deliverable:** `plan/toolchain.md` (§5 item 8, §14).
> **Constraints (§14):** User-level installs only (no `sudo`), total added disk `< 6 GB`, keep `≥ 15 GB` free disk at all times (currently **`57 GB` free**, `20 GB` RAM available). GPL/LGPL/CeCILL-B tools are installed strictly as dev/CI external subprocesses — never vendored or linked into MIT ProofOven.

---

## 1. Currently Installed Toolchains (Verified on Host)

| Tool | Status | Exact Version | Purpose |
|---|---|---|---|
| **Rust / Cargo** | Installed | `rustc 1.101.0 (4fe83d837 2026-12-22)` | Workspace build & tests (`compiler/`) |
| **Lean 4 / Lake** | Installed (`elan`) | `Lean 4.16.0` (pinned in `lean/lean-toolchain`) | `KERNEL` backend (`CoreV3*`, `Lrat`, `PRHL`, `CryptoExpr`) |
| **Z3** | Installed | `Z3 5.5.0` | External SMT-LIB 2.6 VC backend |
| **Python 3** | Installed | `Python 3.12.3` | O1–O12 oracles, O2 small-instance interpreter, O9 KATs, corpus runner |
| **Bun** | Installed | `bun 1.5.0` | Optional WASM/website verification (Phase F) |

*(Lean 4 upgrade note: `v4.16.0` predates upstream kernel fix `#14576`; upgrading `lean/lean-toolchain` to a patched Lean 4 release is tracked as an optional Wave W1/Phase F check once verified compatible with `lean/` without breaking `lake build`.)*

---

## 2. Missing Reference Tools to Install in Phase C / Before Wave W5

| Tool | Target Version | License | Install Method (User-Level, No `sudo`) | Expected Size | When Needed |
|---|---|---|---|---:|---|
| **Tamarin Prover** + **Maude** | `1.12.0` + Maude `<= 3.5.1` | `GPL-3.0` | Download pinned official Linux x86_64 release tarballs into `~/.local/bin/` (with SHA-256 verification) | ~0.5 GB | Phase C (status capture) & Wave W5 |
| **ProVerif** | `2.05` | `GPL-2.0+` | User-level `opam` switch (`~/.opam`) or prebuilt static binary into `~/.local/bin/` | ~0.8–1.0 GB | Phase C (status capture) & Wave W5 |
| **CryptoVerif** *(optional)* | `>= 2.10` | `CeCILL-B` | Same user-level `opam` switch (`opam install cryptoverif`) | ~0.2 GB | Optional O4 computational cross-check |
| **cvc5** *(optional)* | `1.2.x` | `BSD-3` | Prebuilt Linux x86_64 binary into `~/.local/bin/` | ~0.05 GB | Optional O4/O12 SMT differential check |

- **Total estimated added disk:** **~1.5–1.8 GB** (well under the `6 GB` cap; leaves `> 55 GB` free).
- **NOT installed locally (per §14):** **SageMath** / Sage Docker images (several GB — use precomputed versioned `lattice-estimator` provenance tables in `oracles/estimator_tables/` instead, unless user later requests Docker) and **EasyCrypt** (interactive-only; export syntax checked via CI or optional install only if requested).
- **Installer Script & Reproducibility:** Exact install commands, SHA-256 checksums, actual installed versions, and measured disk footprints will be appended to this file when installed in Phase C/W5, plus mirrored in `.github/workflows/ci.yml` for CI reproducibility.
