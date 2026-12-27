# ProofOven Git & Terminal Diff Highlighting

Syntax highlighting for ProofOven files in GitHub's Web UI and terminal Git viewers (`bat` and `git-delta`).

## GitHub Web UI

GitHub highlights ProofOven files automatically using the repository's [`.gitattributes`](../../.gitattributes):

- `*.kitchen` → `TOML`
- `*.scenario.oven`, `*.oven`, `*.pohint` → `Python` (closest built-in Linguist fallback until a dedicated Linguist grammar is registered)
- `*.oventrace.*`, `proofoven.lock`, `lean/lake-manifest.json` → marked `linguist-generated=true` so generated artifacts collapse in diffs and do not skew repository language stats.

## Terminal Git Diffs (`bat` + `git-delta`)

`ProofOven.sublime-syntax` is a Sublime Syntax v2 grammar matching `editors/vscode/syntaxes/oven.tmLanguage.json` for `.oven`, `.scenario.oven`, and `.pohint`. Because both `bat` and `git-delta` use `syntect`, installing the syntax into `bat` enables native ProofOven highlighting in file previews and `git diff` / `git show`.

### Install into `bat`

```bash
mkdir -p "$(bat --config-dir)/syntaxes"
cp ProofOven.sublime-syntax "$(bat --config-dir)/syntaxes/"
bat cache --build
```

Verify the syntax is registered:

```bash
bat --list-languages | grep -i proofoven
```

Once cached by `bat`, `git-delta` automatically picks up `ProofOven.sublime-syntax` when viewing `.oven`, `.scenario.oven`, and `.pohint` diffs.

### Mapping `.kitchen` to TOML in `bat`

To highlight `ProofOven.kitchen` (and other `*.kitchen` manifests) as TOML in `bat` and `git-delta`, pass `--map-syntax` on the CLI:

```bash
bat --map-syntax "*.kitchen:TOML" ProofOven.kitchen
```

Or add the mapping persistently to `$(bat --config-dir)/config`:

```text
--map-syntax "*.kitchen:TOML"
```
