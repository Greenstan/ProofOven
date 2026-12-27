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

See also [CLI Commands Reference](commands.md) and [Diagnostics Reference](../reference/diagnostics.md).

## Further Reading

- [Language Server Protocol (LSP) Specification](https://microsoft.github.io/language-server-protocol/)
- [Debug Adapter Protocol (DAP) Specification](https://microsoft.github.io/debug-adapter-protocol/)
- [`tower-lsp` — Async Rust LSP Framework](https://github.com/ebkalderon/tower-lsp) · [`salsa` — Incremental Recomputation in Rust](https://github.com/salsa-rs/salsa)
