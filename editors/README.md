# ProofOven Editor Support (VS Code & Neovim)

## VS Code (`editors/vscode/`)
Provides syntax highlighting for `.oven`, `.scenario.oven`, `.pohint`, and `.kitchen` (`ProofOven.kitchen`), comment/bracket/indent rules, and file icons reusing `assets/icon.svg`.

**Local install (dev symlink):**
```bash
ln -s "$(pwd)/editors/vscode" ~/.vscode/extensions/greenstan.proofoven-0.1.0
```
Reload VS Code, then optionally select **File Icon Theme → ProofOven File Icons**.

## Neovim (`editors/neovim/`)
Provides filetype detection (`*.oven`, `*.scenario.oven`, `*.pohint`, `*.kitchen`), Vim/Neovim syntax highlighting, buffer-local indent/comment settings, `nvim-web-devicons` icon registration, `oven lsp --stdio` auto-start (with math prettification inlay hints), and `:OvenBake` / `:OvenRoast` commands.

**Install with `lazy.nvim`:**
```lua
{
  dir = "/path/to/ProofOven/editors/neovim",
  ft = { "oven", "toml" },
  config = function()
    require("proofoven").setup({ bin = "oven", inlay_hints = true })
  end,
}
```
