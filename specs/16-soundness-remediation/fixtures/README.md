# Spec 16 fixtures

Each fixture is a minimal `.oven` program (or, for `pc0*.json`, a proof certificate)
that reproduces a soundness bug listed in `../plan.md`. `../manifest.tsv` maps each
to the `oven` invocation and the output pattern that shows the bug;
`../tools/run_fixtures.py` runs them all.

## Layout by finding

| Prefix | Findings |
|---|---|
| `pc*` | A — proof checking / certificate trust base |
| `vd*` | B — bake verdict fails open |
| `es*` | C — bit-security estimator |
| `at*` | D — attack engine |
| `sc*` | E — static checks and stdlib metadata |
| `ev*` | F — evaluator semantics |

## Controls (expected to be detected correctly today)

These are kept for contrast in the audit and are not in `manifest.tsv`:

- `sc01_md5_direct.oven` — `std.legacy.MD5("msg")` is warned/burnt; the index form `std.legacy["MD5"]` is not (SC-01).
- `sc04_det_baseline.oven` — deterministic SymEnc without the cosmetic `nonce` param gets `W_SCHEME_DETERMINISTIC_ENCRYPT`.
- `at02_zkp_base.oven` — missing ZK verification is detected with the variable named `pi_L`.
- `at03_frozen_heart_base.oven` — Frozen Heart is detected with the challenge named `c`.
- `at04_nonce_reuse_base.oven` — nonce reuse in `r = 7` is detected (with the fabricated `sk=37` trace).
- `at05_vigenere_plain.oven` — real Vigenère is detected with BRK-20.
- `es09_caesar_bigkey.oven` — Caesar with a 128-bit key reduced mod 26 is still caught (only because it still looks like Z_26).
- `es09_theorem_128bit_key.oven` — baseline for the 16-bit-key theorem (same 128 b result; key size is not read).

## Forged certificates

`pc02_forged_v1_empty.json`, `pc03_forged_v2.json`, `pc03_forged_v2_empty.json`,
`pc04_forged_v1_opaque_reduction.json` and `pc04_forged_v1_trivial_hop.json` were
produced by `../tools/forge/` from a genuine `ProofCertificateV1` for
`examples/12_ind_cpa_game_elgamal.oven` (emit one with the CLI's certificate
export) by rewriting endpoints/hops/evidence and resealing the pure digest. The
generator takes the real certificate and the mode:

```
cargo run --manifest-path specs/16-soundness-remediation/tools/forge/Cargo.toml -- \
    v1_empty path/to/real_v1.json specs/16-soundness-remediation/fixtures
```

Modes: `v1` (opaque reduction evidence), `v1_empty`, `v1_trivial`, `v2`
(statistical rule on unrelated games), `v2_empty`. They depend on the internal
`proofoven-certcheck` types, so adjust the path dependency if the crate moves.
