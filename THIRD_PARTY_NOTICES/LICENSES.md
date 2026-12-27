# Third-Party Crate Licenses

Machine-extracted inventory of third-party Rust crates resolved in `compiler/Cargo.lock` via `cargo metadata --format-version 1 --manifest-path compiler/Cargo.toml`.

## Audit Summary

| Metric | Value |
| :--- | :--- |
| **Workspace Crates** | 9 (`proofoven-cli`, `proofoven-cryptanalysis`, `proofoven-eval`, `proofoven-ir`, `proofoven-latex`, `proofoven-lean-bridge`, `proofoven-prover`, `proofoven-rewrite`, `proofoven-syntax`) |
| **Workspace License** | `MIT OR Apache-2.0` |
| **Direct External Crates** | 19 |
| **Total Resolved External Crate Instances** | 159 |
| **GPL / LGPL / AGPL / MPL Crates Linked** | **0** |
| **Crates Missing SPDX License Expression** | **0** |
| **Policy Enforcement** | [`compiler/deny.toml`](../compiler/deny.toml) (`cargo-deny` v2) |

## License Expression Distribution

| SPDX License Expression | Crate Instances |
| :--- | ---: |
| `MIT OR Apache-2.0` | 104 |
| `MIT` | 26 |
| `MIT/Apache-2.0` | 6 |
| `Apache-2.0 OR MIT` | 5 |
| `Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT` | 5 |
| `Apache-2.0/MIT` | 2 |
| `BSD-2-Clause OR Apache-2.0 OR MIT` | 2 |
| `Unlicense OR MIT` | 2 |
| `(MIT OR Apache-2.0) AND Unicode-3.0` | 1 |
| `Apache-2.0 OR BSL-1.0` | 1 |
| `BSD-3-Clause` | 1 |
| `CC0-1.0 OR Apache-2.0 OR Apache-2.0 WITH LLVM-exception` | 1 |
| `CC0-1.0 OR MIT-0 OR Apache-2.0` | 1 |
| `MIT / Apache-2.0` | 1 |
| `Zlib` | 1 |

## Direct Workspace Dependencies

| Crate | Resolved Version | SPDX License | Repository / Homepage |
| :--- | :--- | :--- | :--- |
| `aes` | `0.8.4` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/block-ciphers> |
| `blake3` | `1.8.9` | `CC0-1.0 OR Apache-2.0 OR Apache-2.0 WITH LLVM-exception` | <https://github.com/BLAKE3-team/BLAKE3> |
| `clap` | `4.6.10` | `MIT OR Apache-2.0` | <https://github.com/clap-rs/clap> |
| `clap_complete` | `4.6.12` | `MIT OR Apache-2.0` | <https://github.com/clap-rs/clap> |
| `comfy-table` | `7.2.2` | `MIT` | <https://github.com/nukesor/comfy-table> |
| `crossterm` | `0.29.0` | `MIT` | <https://github.com/crossterm-rs/crossterm> |
| `egg` | `0.9.5` | `MIT` | <https://github.com/egraphs-good/egg> |
| `num-bigint` | `0.4.8` | `MIT OR Apache-2.0` | <https://github.com/rust-num/num-bigint> |
| `num-integer` | `0.1.47` | `MIT OR Apache-2.0` | <https://github.com/rust-num/num-integer> |
| `num-traits` | `0.2.19` | `MIT OR Apache-2.0` | <https://github.com/rust-num/num-traits> |
| `owo-colors` | `4.4.2` | `MIT` | <https://github.com/owo-colors/owo-colors> |
| `rand` | `0.8.8` | `MIT OR Apache-2.0` | <https://github.com/rust-random/rand> |
| `rand_chacha` | `0.3.1` | `MIT OR Apache-2.0` | <https://github.com/rust-random/rand> |
| `ratatui` | `0.29.0` | `MIT` | <https://github.com/ratatui/ratatui> |
| `rayon` | `1.12.0` | `MIT OR Apache-2.0` | <https://github.com/rayon-rs/rayon> |
| `serde` | `1.0.230` | `MIT OR Apache-2.0` | <https://github.com/serde-rs/serde> |
| `serde_json` | `1.0.157` | `MIT OR Apache-2.0` | <https://github.com/serde-rs/json> |
| `sha2` | `0.10.9` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/hashes> |
| `toml` | `0.8.23` | `MIT OR Apache-2.0` | <https://github.com/toml-rs/toml> |

## Complete Resolved External Dependency Inventory (Direct & Transitive)

| Crate | Version | SPDX License | Repository / Homepage |
| :--- | :--- | :--- | :--- |
| `aes` | `0.8.4` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/block-ciphers> |
| `ahash` | `0.7.9` | `MIT OR Apache-2.0` | <https://github.com/tkaitchuck/ahash> |
| `allocator-api2` | `0.2.22` | `MIT OR Apache-2.0` | <https://github.com/zakarumych/allocator-api2> |
| `anstream` | `1.0.1` | `MIT OR Apache-2.0` | <https://github.com/rust-cli/anstyle.git> |
| `anstyle` | `1.0.15` | `MIT OR Apache-2.0` | <https://github.com/rust-cli/anstyle.git> |
| `anstyle-parse` | `1.0.1` | `MIT OR Apache-2.0` | <https://github.com/rust-cli/anstyle.git> |
| `anstyle-query` | `1.1.6` | `MIT OR Apache-2.0` | <https://github.com/rust-cli/anstyle.git> |
| `anstyle-wincon` | `3.0.12` | `MIT OR Apache-2.0` | <https://github.com/rust-cli/anstyle.git> |
| `arrayvec` | `0.7.9` | `MIT OR Apache-2.0` | <https://github.com/bluss/arrayvec> |
| `autocfg` | `1.5.2` | `Apache-2.0 OR MIT` | <https://github.com/cuviper/autocfg> |
| `bitflags` | `2.13.2` | `MIT OR Apache-2.0` | <https://github.com/bitflags/bitflags> |
| `blake3` | `1.8.9` | `CC0-1.0 OR Apache-2.0 OR Apache-2.0 WITH LLVM-exception` | <https://github.com/BLAKE3-team/BLAKE3> |
| `block-buffer` | `0.10.4` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/utils> |
| `byteorder` | `1.5.1` | `Unlicense OR MIT` | <https://github.com/BurntSushi/byteorder> |
| `cassowary` | `0.3.0` | `MIT / Apache-2.0` | <https://github.com/dylanede/cassowary-rs> |
| `castaway` | `0.2.4` | `MIT` | <https://github.com/sagebind/castaway> |
| `cc` | `1.16.0` | `MIT OR Apache-2.0` | <https://github.com/rust-lang/cc-rs> |
| `cfg-if` | `1.0.5` | `MIT OR Apache-2.0` | <https://github.com/rust-lang/cfg-if> |
| `cipher` | `0.4.4` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/traits> |
| `clap` | `4.6.10` | `MIT OR Apache-2.0` | <https://github.com/clap-rs/clap> |
| `clap_builder` | `4.6.10` | `MIT OR Apache-2.0` | <https://github.com/clap-rs/clap> |
| `clap_complete` | `4.6.12` | `MIT OR Apache-2.0` | <https://github.com/clap-rs/clap> |
| `clap_derive` | `4.6.9` | `MIT OR Apache-2.0` | <https://github.com/clap-rs/clap> |
| `clap_lex` | `1.1.2` | `MIT OR Apache-2.0` | <https://github.com/clap-rs/clap> |
| `colorchoice` | `1.0.6` | `MIT OR Apache-2.0` | <https://github.com/rust-cli/anstyle.git> |
| `comfy-table` | `7.2.2` | `MIT` | <https://github.com/nukesor/comfy-table> |
| `compact_str` | `0.8.2` | `MIT` | <https://github.com/ParkMyCar/compact_str> |
| `constant_time_eq` | `0.6.2` | `CC0-1.0 OR MIT-0 OR Apache-2.0` | <https://codeberg.org/cesarb/constant_time_eq> |
| `convert_case` | `0.10.0` | `MIT` | <https://github.com/rutrum/convert-case> |
| `cpufeatures` | `0.2.17` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/utils> |
| `cpufeatures` | `0.3.2` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/utils> |
| `crossbeam-deque` | `0.8.8` | `MIT OR Apache-2.0` | <https://github.com/crossbeam-rs/crossbeam> |
| `crossbeam-epoch` | `0.9.21` | `MIT OR Apache-2.0` | <https://github.com/crossbeam-rs/crossbeam> |
| `crossbeam-utils` | `0.8.23` | `MIT OR Apache-2.0` | <https://github.com/crossbeam-rs/crossbeam> |
| `crossterm` | `0.28.1` | `MIT` | <https://github.com/crossterm-rs/crossterm> |
| `crossterm` | `0.29.0` | `MIT` | <https://github.com/crossterm-rs/crossterm> |
| `crossterm_winapi` | `0.9.1` | `MIT` | <https://github.com/crossterm-rs/crossterm-winapi> |
| `crypto-common` | `0.1.7` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/traits> |
| `darling` | `0.24.1` | `MIT` | <https://github.com/TedDriggs/darling> |
| `darling_core` | `0.24.1` | `MIT` | <https://github.com/TedDriggs/darling> |
| `darling_macro` | `0.24.1` | `MIT` | <https://github.com/TedDriggs/darling> |
| `derive_more` | `2.1.1` | `MIT` | <https://github.com/JelteF/derive_more> |
| `derive_more-impl` | `2.1.1` | `MIT` | <https://github.com/JelteF/derive_more> |
| `digest` | `0.10.7` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/traits> |
| `document-features` | `0.2.12` | `MIT OR Apache-2.0` | <https://github.com/slint-ui/document-features> |
| `egg` | `0.9.5` | `MIT` | <https://github.com/egraphs-good/egg> |
| `either` | `1.19.0` | `MIT OR Apache-2.0` | <https://github.com/rayon-rs/either> |
| `env_logger` | `0.9.3` | `MIT OR Apache-2.0` | <https://github.com/env-logger-rs/env_logger/> |
| `equivalent` | `1.0.3` | `Apache-2.0 OR MIT` | <https://github.com/indexmap-rs/equivalent> |
| `errno` | `0.3.15` | `MIT OR Apache-2.0` | <https://github.com/lambda-fairy/rust-errno> |
| `find-msvc-tools` | `0.1.18` | `MIT OR Apache-2.0` | <https://github.com/rust-lang/cc-rs> |
| `foldhash` | `0.1.5` | `Zlib` | <https://github.com/orlp/foldhash> |
| `fxhash` | `0.2.1` | `Apache-2.0/MIT` | <https://github.com/cbreeden/fxhash> |
| `generic-array` | `0.14.7` | `MIT` | <https://github.com/fizyk20/generic-array.git> |
| `getrandom` | `0.2.17` | `MIT OR Apache-2.0` | <https://github.com/rust-random/getrandom> |
| `hashbrown` | `0.12.3` | `MIT OR Apache-2.0` | <https://github.com/rust-lang/hashbrown> |
| `hashbrown` | `0.15.5` | `MIT OR Apache-2.0` | <https://github.com/rust-lang/hashbrown> |
| `hashbrown` | `0.17.2` | `MIT OR Apache-2.0` | <https://github.com/rust-lang/hashbrown> |
| `heck` | `0.5.0` | `MIT OR Apache-2.0` | <https://github.com/withoutboats/heck> |
| `ident_case` | `1.0.1` | `MIT/Apache-2.0` | <https://github.com/TedDriggs/ident_case> |
| `indexmap` | `1.9.3` | `Apache-2.0 OR MIT` | <https://github.com/bluss/indexmap> |
| `indexmap` | `2.15.0` | `Apache-2.0 OR MIT` | <https://github.com/indexmap-rs/indexmap> |
| `indoc` | `2.0.9` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/indoc> |
| `inout` | `0.1.4` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/utils> |
| `instability` | `0.3.14` | `MIT` | <https://github.com/ratatui/instability> |
| `instant` | `0.1.13` | `BSD-3-Clause` | <https://github.com/sebcrozet/instant> |
| `is_terminal_polyfill` | `1.70.2` | `MIT OR Apache-2.0` | <https://github.com/polyfill-rs/is_terminal_polyfill> |
| `itertools` | `0.13.0` | `MIT OR Apache-2.0` | <https://github.com/rust-itertools/itertools> |
| `itoa` | `1.0.19` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/itoa> |
| `libc` | `0.2.192` | `MIT OR Apache-2.0` | <https://github.com/rust-lang/libc> |
| `linux-raw-sys` | `0.12.1` | `Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT` | <https://github.com/sunfishcode/linux-raw-sys> |
| `linux-raw-sys` | `0.4.15` | `Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT` | <https://github.com/sunfishcode/linux-raw-sys> |
| `litrs` | `1.1.0` | `MIT OR Apache-2.0` | <https://github.com/LukasKalbertodt/litrs> |
| `lock_api` | `0.4.14` | `MIT OR Apache-2.0` | <https://github.com/Amanieu/parking_lot> |
| `log` | `0.4.35` | `MIT OR Apache-2.0` | <https://github.com/rust-lang/log> |
| `lru` | `0.12.5` | `MIT` | <https://github.com/jeromefroe/lru-rs.git> |
| `memchr` | `2.8.4` | `Unlicense OR MIT` | <https://github.com/BurntSushi/memchr> |
| `mio` | `1.2.6` | `MIT` | <https://github.com/tokio-rs/mio> |
| `num-bigint` | `0.4.8` | `MIT OR Apache-2.0` | <https://github.com/rust-num/num-bigint> |
| `num-integer` | `0.1.47` | `MIT OR Apache-2.0` | <https://github.com/rust-num/num-integer> |
| `num-traits` | `0.2.19` | `MIT OR Apache-2.0` | <https://github.com/rust-num/num-traits> |
| `once_cell` | `1.21.4` | `MIT OR Apache-2.0` | <https://github.com/matklad/once_cell> |
| `once_cell_polyfill` | `1.70.2` | `MIT OR Apache-2.0` | <https://github.com/polyfill-rs/once_cell_polyfill> |
| `owo-colors` | `4.4.2` | `MIT` | <https://github.com/owo-colors/owo-colors> |
| `parking_lot` | `0.12.5` | `MIT OR Apache-2.0` | <https://github.com/Amanieu/parking_lot> |
| `parking_lot_core` | `0.9.12` | `MIT OR Apache-2.0` | <https://github.com/Amanieu/parking_lot> |
| `paste` | `1.0.15` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/paste> |
| `ppv-lite86` | `0.2.21` | `MIT OR Apache-2.0` | <https://github.com/cryptocorrosion/cryptocorrosion> |
| `proc-macro2` | `1.0.112` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/proc-macro2> |
| `quote` | `1.0.47` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/quote> |
| `rand` | `0.8.8` | `MIT OR Apache-2.0` | <https://github.com/rust-random/rand> |
| `rand_chacha` | `0.3.1` | `MIT OR Apache-2.0` | <https://github.com/rust-random/rand> |
| `rand_core` | `0.6.4` | `MIT OR Apache-2.0` | <https://github.com/rust-random/rand> |
| `ratatui` | `0.29.0` | `MIT` | <https://github.com/ratatui/ratatui> |
| `rayon` | `1.12.0` | `MIT OR Apache-2.0` | <https://github.com/rayon-rs/rayon> |
| `rayon-core` | `1.13.0` | `MIT OR Apache-2.0` | <https://github.com/rayon-rs/rayon> |
| `redox_syscall` | `0.5.18` | `MIT` | <https://gitlab.redox-os.org/redox-os/syscall> |
| `rustc_version` | `0.4.1` | `MIT OR Apache-2.0` | <https://github.com/djc/rustc-version-rs> |
| `rustix` | `0.38.44` | `Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT` | <https://github.com/bytecodealliance/rustix> |
| `rustix` | `1.1.7` | `Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT` | <https://github.com/bytecodealliance/rustix> |
| `rustversion` | `1.0.23` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/rustversion> |
| `ryu` | `1.0.23` | `Apache-2.0 OR BSL-1.0` | <https://github.com/dtolnay/ryu> |
| `scopeguard` | `1.2.0` | `MIT OR Apache-2.0` | <https://github.com/bluss/scopeguard> |
| `semver` | `1.0.28` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/semver> |
| `serde` | `1.0.230` | `MIT OR Apache-2.0` | <https://github.com/serde-rs/serde> |
| `serde_core` | `1.0.230` | `MIT OR Apache-2.0` | <https://github.com/serde-rs/serde> |
| `serde_derive` | `1.0.230` | `MIT OR Apache-2.0` | <https://github.com/serde-rs/serde> |
| `serde_json` | `1.0.157` | `MIT OR Apache-2.0` | <https://github.com/serde-rs/json> |
| `serde_spanned` | `0.6.9` | `MIT OR Apache-2.0` | <https://github.com/toml-rs/toml> |
| `sha2` | `0.10.9` | `MIT OR Apache-2.0` | <https://github.com/RustCrypto/hashes> |
| `shlex` | `2.0.1` | `MIT OR Apache-2.0` | <https://github.com/comex/rust-shlex> |
| `signal-hook` | `0.3.18` | `Apache-2.0/MIT` | <https://github.com/vorner/signal-hook> |
| `signal-hook-mio` | `0.2.5` | `MIT OR Apache-2.0` | <https://github.com/vorner/signal-hook> |
| `signal-hook-registry` | `1.4.9` | `MIT OR Apache-2.0` | <https://github.com/vorner/signal-hook> |
| `smallvec` | `1.16.7` | `MIT OR Apache-2.0` | <https://github.com/smallvec/smallvec> |
| `static_assertions` | `1.1.0` | `MIT OR Apache-2.0` | <https://github.com/nvzqz/static-assertions-rs> |
| `strsim` | `0.11.1` | `MIT` | <https://github.com/rapidfuzz/strsim-rs> |
| `strum` | `0.26.3` | `MIT` | <https://github.com/Peternator7/strum> |
| `strum_macros` | `0.26.4` | `MIT` | <https://github.com/Peternator7/strum> |
| `symbol_table` | `0.2.0` | `MIT` | <https://github.com/mwillsey/string_interner> |
| `symbolic_expressions` | `5.0.3` | `MIT/Apache-2.0` | <https://github.com/productize/symbolic-expressions> |
| `syn` | `2.0.119` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/syn> |
| `syn` | `3.0.10` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/syn> |
| `thiserror` | `1.0.69` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/thiserror> |
| `thiserror-impl` | `1.0.69` | `MIT OR Apache-2.0` | <https://github.com/dtolnay/thiserror> |
| `toml` | `0.8.23` | `MIT OR Apache-2.0` | <https://github.com/toml-rs/toml> |
| `toml_datetime` | `0.6.11` | `MIT OR Apache-2.0` | <https://github.com/toml-rs/toml> |
| `toml_edit` | `0.22.27` | `MIT OR Apache-2.0` | <https://github.com/toml-rs/toml> |
| `toml_write` | `0.1.2` | `MIT OR Apache-2.0` | <https://github.com/toml-rs/toml> |
| `typenum` | `1.20.1` | `MIT OR Apache-2.0` | <https://github.com/paholg/typenum> |
| `unicode-ident` | `1.0.27` | `(MIT OR Apache-2.0) AND Unicode-3.0` | <https://github.com/dtolnay/unicode-ident> |
| `unicode-segmentation` | `1.14.0` | `MIT OR Apache-2.0` | <https://github.com/unicode-rs/unicode-segmentation> |
| `unicode-truncate` | `1.1.0` | `MIT OR Apache-2.0` | <https://github.com/Aetf/unicode-truncate> |
| `unicode-width` | `0.1.14` | `MIT OR Apache-2.0` | <https://github.com/unicode-rs/unicode-width> |
| `unicode-width` | `0.2.0` | `MIT OR Apache-2.0` | <https://github.com/unicode-rs/unicode-width> |
| `utf8parse` | `0.2.2` | `Apache-2.0 OR MIT` | <https://github.com/alacritty/vte> |
| `version_check` | `0.9.5` | `MIT/Apache-2.0` | <https://github.com/SergioBenitez/version_check> |
| `wasi` | `0.11.1+wasi-snapshot-preview1` | `Apache-2.0 WITH LLVM-exception OR Apache-2.0 OR MIT` | <https://github.com/bytecodealliance/wasi> |
| `winapi` | `0.3.9` | `MIT/Apache-2.0` | <https://github.com/retep998/winapi-rs> |
| `winapi-i686-pc-windows-gnu` | `0.4.0` | `MIT/Apache-2.0` | <https://github.com/retep998/winapi-rs> |
| `winapi-x86_64-pc-windows-gnu` | `0.4.0` | `MIT/Apache-2.0` | <https://github.com/retep998/winapi-rs> |
| `windows-link` | `0.101.0` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows-link` | `0.2.1` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows-sys` | `0.101.0` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows-sys` | `0.59.0` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows-sys` | `0.61.2` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows-targets` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows_aarch64_gnullvm` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows_aarch64_msvc` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows_i686_gnu` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows_i686_gnullvm` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows_i686_msvc` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows_x86_64_gnu` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows_x86_64_gnullvm` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `windows_x86_64_msvc` | `0.52.6` | `MIT OR Apache-2.0` | <https://github.com/microsoft/windows-rs> |
| `winnow` | `0.7.15` | `MIT` | <https://github.com/winnow-rs/winnow> |
| `zerocopy` | `0.8.66` | `BSD-2-Clause OR Apache-2.0 OR MIT` | <https://github.com/google/zerocopy> |
| `zerocopy-derive` | `0.8.66` | `BSD-2-Clause OR Apache-2.0 OR MIT` | <https://github.com/google/zerocopy> |
| `zmij` | `1.0.23` | `MIT` | <https://github.com/dtolnay/zmij> |
