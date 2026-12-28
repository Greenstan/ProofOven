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

## Git & Terminal Diff Viewers (`editors/git/`)
Provides GitHub Linguist mappings via `.gitattributes` (`.oven`, `.scenario.oven`, `.pohint`, `.kitchen`, and `linguist-generated=true` for trace/lock files) and a Sublime Syntax v2 grammar (`editors/git/ProofOven.sublime-syntax`) for native terminal highlighting in `bat` and `git-delta`.

See [`editors/git/README.md`](git/README.md) for `bat cache --build` installation and `--map-syntax "*.kitchen:TOML"` setup.

## Syntax Highlighting Model

Four highlighters must stay in sync; `editors/vscode/syntaxes/oven.tmLanguage.json` is the reference:

| Highlighter | File |
| :--- | :--- |
| VS Code (TextMate) | `editors/vscode/syntaxes/oven.tmLanguage.json` |
| Website playground & docs | `website/src/lib/oven-highlight.ts` (+ `.po-tok-*` colours in `website/src/styles/app.css`) |
| Vim / Neovim | `editors/neovim/syntax/oven.vim` |
| `bat` / `git-delta` (syntect) | `editors/git/ProofOven.sublime-syntax` |

Proof-DSL words such as `reduce`, `target`, `bits`, or `PPT` are ordinary identifiers to the parser, so they are highlighted **only in their context** (a variable named `target` stays plain):

| Context | Example | Scope |
| :--- | :--- | :--- |
| Proof strategy after `by` | `by reduce`, `by stat_tvd` | `support.function.strategy` |
| Assumptions (`assuming`, `requires Cap`, `Adv(...)`, `by reduce X`, `std.assump.*`, estimator keys) | `DDH(G)`, `ZKP.HVZK` | `support.class.assumption` |
| Reduction / simulator / lemma after `using` | `using Red_EG` | `entity.name.function.reduction` |
| Games (`claim:` sides, after `~>`, `game X`, `Real(...)`/`Ideal(...)`, lone hop-chain start) | `Real_EG ~= Ideal_EG` | `entity.name.type.game` |
| `threat` line: class / mode / model / prose | `chosen-plaintext adversary (PPT)` | `constant.language.adversary-class` / `storage.modifier.threat` / `support.type.model` / `string.unquoted.threat` |
| `refine` block: field / target / unit / metric / binding / estimator | `target: classical 128 bits` | `keyword.other.refine-field` / `storage.modifier.security-target` / `keyword.other.unit` / `constant.language.metric` / `variable.parameter` / `support.constant.estimator` |
| Namespaces & members | `Curve.P192`, `TLP.lock(...)` | `entity.name.namespace` + `constant.other.member` |
| Declared names | `theorem foo`, `protocol P`, `secparam lambda` | `entity.name.function.theorem` / `entity.name.type` / `variable.parameter` |

Colours come from your theme (only standard scope names are used).

### Testing

`editors/test/highlight.test.oven` holds the shared scope assertions (`//   ^^^ scope`, `// <-- scope`, negated with `- scope`):

```bash
(cd editors/vscode && npm run test:grammar)   # VS Code grammar (vscode-tmgrammar-test)
(cd website && bun run test)                  # website tokenizer, scopes mapped to .po-tok-* kinds
node editors/test/check-vim.mjs               # Vim syntax via headless nvim
```
