# ProofOven Studio (Tauri 2 Desktop Workbench)

ProofOven Studio is a standalone **Tauri 2 + React + TypeScript + Vite** desktop workbench for writing, executing, tracing, estimating, and proving `.oven` cryptographic specifications against the local `oven` CLI (`--format json`).

> **Workspace isolation:** `studio/src-tauri/Cargo.toml` defines its own `[workspace]` and is intentionally **excluded** from `compiler/Cargo.toml` so headless Linux CI and `cargo test` in `compiler/` never require GTK3 or WebKit2GTK system libraries.

## Features

- **Library & Spec Browser:** Preloaded with flagship ProofOven protocols (`psi_ca.oven`), Phase 4 course specs (`tls_classic_vs_tls13.oven`, `needham_schroeder_denning_sacco.oven`, `pki_x509_and_openpgp.oven`), and primitive benchmarks (`w2_aes128_scratch.oven`).
- **Action Bar:** One-click **Roast**, **Bake (L0–L3)**, **Trace `--into-primitives`**, **Estimate** (classical & quantum), **Cook LaTeX**, and **Doctor**.
- **Proof DAG & Game-Hop Inspector:** Renders `prover.theorems[].hops[]` transitions, reduction strategies, loss expressions, and live Lean 4 kernel certificate status.
- **Bit-Security Panel:** Visualizes direct vs. provable classical/quantum bit-security and tightness loss against the target threshold.
- **Tauri 2 IPC Bridge + Browser Preview Fallback:** Invokes `oven_run` (or typed commands `oven_roast`, `oven_bake`, `oven_trace_primitives`, `oven_estimate`, `oven_cook_latex`, `oven_doctor`) in Tauri 2, and falls back to realistic mock payloads when previewed in a standard browser via `npm run dev`.

## Quick Start

### 1. Build the local `oven` binary

```bash
cd ../compiler
cargo build --release
```

### 2. Browser UI preview (no GTK/WebKit required)

```bash
cd studio
npm install
npm run dev
```

### 3. Full Tauri 2 Desktop App

Ensure system WebView dependencies are installed (on Ubuntu/Debian: `libwebkit2gtk-4.1-dev`, `libgtk-3-dev`, `libayatana-appindicator3-dev`, `librsvg2-dev`), then run:

```bash
cd studio
npm install
OVEN_BIN=../compiler/target/release/oven npm run tauri dev
```

## License

MIT — see the repository root [`LICENSE`](../LICENSE).
