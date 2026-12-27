# Editors, Syntax Highlighting & LSP (`oven lsp`)

ProofOven ships first-class editor and diff tooling in [`editors/`](https://github.com/Greenstan/ProofOven/blob/main/editors/README.md) alongside a built-in Language Server (`oven lsp`) powered by `tower-lsp` and `salsa` incremental compilation.

---

## 1. Visual Studio Code (`editors/vscode/`)

Provides TextMate syntax highlighting for `.oven`, `.scenario.oven`, `.pohint`, and `.kitchen` (`ProofOven.kitchen`), bracket/indent/comment rules, and custom file icons reusing `assets/icon.svg`.

### Local Installation

```bash
ln -s "$(pwd)/editors/vscode" ~/.vscode/extensions/greenstan.proofoven-0.1.0
```

Reload VS Code, then optionally select **File Icon Theme -> ProofOven File Icons**.

---

## 2. Neovim (`editors/neovim/`)

Provides filetype detection (`*.oven`, `*.scenario.oven`, `*.pohint`, `*.kitchen`), Vim/Neovim syntax highlighting, buffer-local indent/comment settings, `nvim-web-devicons` icon registration, `oven lsp --stdio` auto-start (with math prettification inlay hints), and `:OvenBake` / `:OvenRoast` commands.

### Installation with `lazy.nvim`

```lua
{
  dir = "/path/to/ProofOven/editors/neovim",
  ft = { "oven", "toml" },
  config = function()
    require("proofoven").setup({ bin = "oven", inlay_hints = true })
  end,
}
```

---

## 3. Git, GitHub & Terminal Diff Viewers (`editors/git/`)

- **GitHub Linguist (`.gitattributes`):** Configures syntax display for `.oven`, `.scenario.oven`, `.pohint`, and `.kitchen`, and marks generated trace and lock files (`*.oventrace.jsonl`, `proofoven.lock`) as `linguist-generated=true` for clean PR diffs.
- **`bat` and `git-delta`:** Uses the included Sublime Syntax v2 grammar (`editors/git/ProofOven.sublime-syntax`) for rich terminal syntax highlighting.

```bash
mkdir -p "$(bat --config-dir)/syntaxes"
cp editors/git/ProofOven.sublime-syntax "$(bat --config-dir)/syntaxes/"
bat cache --build
```

Use `--map-syntax "*.kitchen:TOML"` in your `bat` / `git-delta` config to highlight `ProofOven.kitchen` manifests cleanly.

---

## 4. ProofOven Language Server (`oven lsp`)

Start the LSP server over standard I/O:

```bash
oven lsp --stdio
```

### Features Provided by `oven lsp`

| Feature | Description |
| :--- | :--- |
| **Incremental Diagnostics (`< 50 ms`)** | Powered by `salsa` — surfaces syntax, type, `E_SYN_AMBIGUOUS_XOR`, Adequacy Gates 1–5, `E_INFOFLOW_SECRET_LEAK`, `W_BROKEN_PRIMITIVE`, and `W_LEGACY_PRIMITIVE` diagnostics live as you type |
| **Opt-In Visual Math Prettification** | Renders canonical ASCII operators (`xor`, `<-$`, `->`, `\|>`, `inter`, `union`, `lambda`, `delta`) as textbook math symbols on screen without mutating the ASCII bytes on disk |
| **Hover Documentation & Types** | Shows inferred bit-widths, algebraic structures (`GF(2^8, 0x11B)`, `Z(n)`), primitive Security Profile summaries, and doc comments (`///`) |
| **CodeLens Actions** | One-click `Roast Scenario`, `Run Test`, `Attack`, and `Bake Theorem` actions inline above `test`, `scenario`, `protocol`, and `theorem` blocks |
| **Quick-Fixes** | Automatic fixes for `^` -> `xor` (`E_SYN_AMBIGUOUS_XOR`), missing domain separation tags, and deprecated/broken primitive migrations |
| **DAP Time-Travel Debugging** | Pair with `oven trace <file.oven> --dap-stdio` for IDE breakpoint and reverse-stepping debugging |

---

## 5. ProofOven Studio (`studio/`, Tauri 2 Desktop Workbench)

ProofOven Studio ([`studio/`](https://github.com/Greenstan/ProofOven/blob/main/studio/README.md)) is a standalone **Tauri 2 + React + TypeScript + Vite** desktop workbench wired to the local `oven` CLI (`--format json`), with an automatic browser preview fallback when run via Vite dev server.

```bash
oven studio --check              # Verify Studio workspace, oven binary, bun/npm, and Lean 4 readiness
oven studio protocol.oven        # Launch Studio with a spec open
```

### Key Studio Capabilities

- **2-Way CST-Synced `ProtocolNodeComposer`:** Interactive visual protocol builder ([`ProtocolNodeComposer.tsx`](https://github.com/Greenstan/ProofOven/blob/main/studio/src/components/ProtocolNodeComposer.tsx)) for adding, editing, and reordering protocol `parties`, `round`/`phase` blocks, and directed message arrows with lossless bidirectional synchronization directly to the `.oven` source buffer (preserving indentation, comments, and trailing theorems) plus click-to-jump line navigation.
- **Interactive Visual Protocol Flow Diagram:** Live diagram canvas supporting both **Sequence Diagram** (message-exchange swimlanes across parties) and **Component Flow / Dataflow** (primitives and processing units) modes, with **click-to-jump** directly to the corresponding `.oven` source line and one-click **Export SVG**.
- **Clickable AES 4×4 `ActiveSBoxHeatmap`:** Interactive symmetric-cryptanalysis visualizer ([`ActiveSBoxHeatmap.tsx`](https://github.com/Greenstan/ProofOven/blob/main/studio/src/components/ActiveSBoxHeatmap.tsx)) rendering per-round 4×4 AES state matrices (with built-in **Wide Trail 6r**, **Diagonal 6r**, and **Integral 4r** presets alongside live spec inspection). Clicking any state byte cell displays its FIPS 197 `SubBytes` output, input/output differentials, DDT count, differential weight bits, LAT maximum bias, and cumulative 4-round wide-trail active S-box lower bounds.
- **41-Primitive Searchable Stdlib Picker:** Filterable palette covering stdlib primitives with one-click full snippet or import-only insertion and automatic duplicate-import detection.
- **One-Click Workbench Actions:** Run **Roast**, **Bake (L0–L3)**, **Trace `--into-primitives`**, **Estimate** (classical & quantum), **Cook LaTeX**, and **Doctor**, with integrated Proof DAG / Game-Hop Inspector and Bit-Security panels.

See also [CLI Commands Reference](commands.md) and [Diagnostics Reference](../reference/diagnostics.md).

## Further Reading

- [Language Server Protocol (LSP) Specification](https://microsoft.github.io/language-server-protocol/)
- [Debug Adapter Protocol (DAP) Specification](https://microsoft.github.io/debug-adapter-protocol/)
- [`tower-lsp` — Async Rust LSP Framework](https://github.com/ebkalderon/tower-lsp) · [`salsa` — Incremental Recomputation in Rust](https://github.com/salsa-rs/salsa)
