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
| **Tamarin Prover** + **Maude** | Installed (`~/.local/bin`) | `tamarin-prover 1.12.0` + `Maude 3.5.1` (`GPL-3.0`) | ~57 MB (`50M` + `6.6M`) | Installed user-level in Wave W5 Stage 0 (with `MAUDE_LIB` wrapper in `~/.local/bin/maude`) |
| **ProVerif** | Installed (`~/.local/bin`) | `ProVerif 2.05` (`GPL-2.0+`, built headless via `./build -nointeract`) | ~542 MB (`7.5M` binary + `525M` `opam` OCaml `4.14.2` switch + `9.1M` `opam 2.6.1`) | Installed user-level in Wave W5 Stage 0 |
| **CryptoVerif** *(optional)* | `>= 2.10` | `CeCILL-B` | Same user-level `opam` switch (`opam install cryptoverif`) | ~0.2 GB | Optional O4 computational cross-check |
| **cvc5** *(optional)* | `1.2.x` | `BSD-3` | Prebuilt Linux x86_64 binary into `~/.local/bin/` | ~0.05 GB | Optional O4/O12 SMT differential check |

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
