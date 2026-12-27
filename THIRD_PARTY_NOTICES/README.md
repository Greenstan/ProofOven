# Third-Party Notices

This directory tracks third-party software licenses and copyright attributions for the **ProofOven** workspace.

## License Hygiene Policy

1. **Core License:** The ProofOven Rust workspace (`compiler/`) is dual-licensed under `MIT OR Apache-2.0`.
2. **Strictly Permissive Dependency Boundary:** Every crate statically or dynamically linked into the ProofOven workspace must carry a strictly permissive SPDX license (`MIT`, `Apache-2.0`, `Apache-2.0 WITH LLVM-exception`, `BSD-2-Clause`, `BSD-3-Clause`, `ISC`, `Zlib`, `Unicode-3.0`, `Unicode-DFS-2016`, `CC0-1.0`, or `BSL-1.0`).
3. **Zero Copyleft Linking:** No `GPL`, `LGPL`, `AGPL`, or `MPL` crates are linked into ProofOven. This policy is enforced automatically by [`compiler/deny.toml`](../compiler/deny.toml).
4. **Strict IPC Isolation for External Solvers:** Optional Tier 2 external tools with copyleft licenses (such as `msolve`, licensed under `GPL-2.0-or-later`) are invoked exclusively as user-installed out-of-process binaries over structured IPC, never linked into ProofOven. See [`ACKNOWLEDGMENTS.md`](../ACKNOWLEDGMENTS.md) for the full four-tier attribution matrix.

## Contents

- [`LICENSES.md`](LICENSES.md) — Exact inventory of all direct and transitive crates resolved in `compiler/Cargo.lock`, generated from `cargo metadata --format-version 1 --manifest-path compiler/Cargo.toml`, including resolved versions, SPDX license expressions, and upstream repository URLs.

## Auditing & Regenerating

To re-verify the workspace dependency graph against the allowlist:

```bash
# Verify zero copyleft crates in cargo metadata
cargo metadata --format-version 1 --manifest-path compiler/Cargo.toml \
  | python3 -c 'import json,sys; m=json.load(sys.stdin); ws=set(m["workspace_members"]); bad=[(p["name"],p["version"],p.get("license")) for p in m["packages"] if p["id"] not in ws and any(k in (p.get("license") or "").upper() for k in ("GPL","LGPL","AGPL","MPL"))]; print("Violations:", bad); sys.exit(1 if bad else 0)'

# Run cargo-deny (when installed)
cargo deny --manifest-path compiler/Cargo.toml check
```
