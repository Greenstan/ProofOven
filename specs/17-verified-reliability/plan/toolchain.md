# Toolchain Inventory & Installation Plan (`plan/toolchain.md`)

> **Spec 17 Phase B Deliverable:** `plan/toolchain.md` (§5 item 8, §14).
> **Constraints (§14):** User-level installs only (no `sudo`), total added disk `< 6 GB`, keep `≥ 15 GB` free disk at all times (currently **`57 GB` free**, `20 GB` RAM available). GPL/LGPL/CeCILL-B tools are installed strictly as dev/CI external subprocesses — never vendored or linked into MIT ProofOven.

---

## 1. Currently Installed Toolchains (Verified on Host)

| Tool | Status | Exact Version | License / Mode | Purpose |
|---|---|---|---|---|
| **Rust / Cargo** | Installed | `rustc 1.101.0 (4fe83d837 2026-12-22)` | MIT / Apache-2.0 | 16-crate workspace build & tests (`compiler/`, `v0.5.2`) |
| **Lean 4 / Lake** | Installed (`elan`) | `Lean 4.16.0` (`leanprover/lean4:v4.16.0` in `lean/lean-toolchain`) | Apache-2.0 / subprocess | `KERNEL` backend (pure `Init`, zero Mathlib, `878` audited theorems) |
| **Tamarin Prover** | Installed (`~/.local/bin`) | `tamarin-prover 1.12.0` | GPL-3.0 / subprocess | Primary `REFERENCE` symbolic Dolev–Yao verifier (`proofoven-engines`) |
| **Maude** | Installed (`~/.local/bin` wrapper + `~/.local/share/maude/`) | `Maude 3.5.1` | GPL-2.0 / subprocess | Equational rewriting backend invoked by `tamarin-prover` |
| **ProVerif** | Installed (`~/.local/bin`) | `ProVerif 2.05` (built headless via `./build -nointeract`) | GPL-2.0+ / subprocess | Secondary `REFERENCE` symbolic Dolev–Yao cross-check (`proofoven-engines`) |
| **Z3** | Installed (`~/.local/bin`) | `Z3 5.5.0` | MIT / subprocess | External SMT-LIB 2.6 VC backend (`QF_BV`, `QF_LRA`, `QF_UFLIA`) |
| **Python 3** | Installed | `Python 3.12.3` | PSF | `O1`–`O12` oracles, `O2` reference interpreter, `O9` KATs, corpus runner, `check_loc_ceiling.py` |
| **Bun** | Installed | `bun 1.5.0` | MIT | Website/studio checks (`website/` 160/160, `tsc`) |
| **wasm-pack** | Installed (`~/.cargo/bin`) | `wasm-pack 0.13.1` | MIT / Apache-2.0 | `proofoven-wasm` browser subset packaging |
| **GCC** | Installed | `gcc 13.3.0` (`Ubuntu 13.3.0-6ubuntu2~24.04.2`) | GPL-3.0 / host toolchain | Native C/C++ build dependencies (`build.rs`, `CaDiCaL`, `HiGHS`) |
| **Node.js** | Installed | `node v22.24.0` | MIT | JS/TS runtime tooling |

*(Lean 4 upgrade note: `v4.16.0` predates upstream kernel fix `#14576`; upgrading `lean/lean-toolchain` to a patched Lean 4 release is tracked as an optional post-Spec-17 check once verified compatible with `lean/` without breaking `lake build`.)*

---

## 2. Optional Uninstalled Reference Tools & Reproducible Install Notes

| Tool | Status | Target Version | License | Install Method (User-Level, No `sudo`) | Expected Size | When Needed |
|---|---|---|---|---|---:|---|
| **CryptoVerif** *(optional)* | Not installed | `>= 2.10` | `CeCILL-B` | Same user-level `opam` switch (`opam install cryptoverif`) | ~0.2 GB | Optional `O4` computational cross-check |
| **cvc5** *(optional)* | Not installed | `1.2.x` | `BSD-3` | Prebuilt Linux x86_64 binary into `~/.local/bin/` | ~0.05 GB | Optional `O4`/`O12` SMT differential check |

- **Measured added disk (Wave W5 Stage 0):** **~598 MB total** (well under the `6 GB` cap; `53 GB` free disk remaining).
- **Pinned SHA-256 checksums (Wave W5 Stage 0):**
  - `tamarin-prover-1.12.0-linux64-ubuntu.tar.gz`: `201be06f469e47cff554df6ca93db8366fc2c69d70c61fcbd1370a1074b469c6`
  - `Maude-3.5.1-linux-x86_64.zip`: `72ed1ca87e3b3d0dfc6ee1436baf154bf04c45ff97d521bec040c5e8dfc8f92c`
  - `opam-2.6.1-x86_64-linux`: `b533d393a6967150d6ef41cb3d71e147e93ecbabeb59e921aa412c0ae79ebe3d`
  - `proverif2.05.tar.gz`: `4871f53c32ab4a04669a060c4886ba5d9080496963fb980a9a62d2c429ceabc4`
- **Reproducible user-level install commands (no `sudo`):**
  1. Extract `tamarin-prover` to `~/.local/bin/tamarin-prover`; extract `Maude-3.5.1` to `~/.local/share/maude/` with `~/.local/bin/maude` wrapper setting `MAUDE_LIB="$HOME/.local/share/maude"`.
  2. Install `opam` to `~/.local/bin/opam`, run `opam init --bare --disable-sandboxing -y && opam switch create proverif-205 ocaml-base-compiler.4.14.2 -y && opam install ocamlfind -y`, extract `proverif2.05.tar.gz`, run `./build -nointeract`, and copy `proverif` and `proveriftotex` to `~/.local/bin/`.
- **NOT installed locally (per §14):** **SageMath** / Sage Docker images (several GB — use precomputed versioned `lattice-estimator` provenance tables in `oracles/estimator_tables/` instead, unless user later requests Docker) and **EasyCrypt** (interactive-only; export syntax checked via CI or optional install only if requested).
- **CI Reproducibility:** Mirror the pinned checksums and headless install steps above in `.github/workflows/ci.yml` when CI runners enable live O4/O12 jobs.
