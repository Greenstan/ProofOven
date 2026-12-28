//! Unified primitive security metadata (Spec 14 STD-29).
//!
//! All primitive metadata is sourced directly from the single canonical registry in
//! `proofoven_ir::primitives` so `proofoven-eval` and `proofoven-ir` never diverge.

pub use proofoven_ir::primitives::{
    all_primitive_meta, lookup_primitive_meta, PrimitiveMeta, SecurityStatus,
};

#[cfg(test)]
mod tests {
    use super::*;
    use proofoven_ir::primitives::{
        all_primitives, lookup_primitive, lookup_primitive_or_alias, PrimitiveStatus,
    };
    use std::collections::BTreeSet;

    #[test]
    fn std29_meta_and_ir_primitive_registries_stay_in_parity() {
        let metas = all_primitive_meta();
        let ir_prims = all_primitives();

        let mut seen_meta_ids = BTreeSet::new();
        for meta in metas {
            assert!(
                seen_meta_ids.insert(meta.id),
                "duplicate PrimitiveMeta id: {}",
                meta.id
            );

            // Theoretical benchmark-only helpers (`OTP`, `iO`) live outside the synthesis pool.
            if matches!(meta.id, "OTP" | "iO") {
                assert_eq!(meta.status, SecurityStatus::Theoretical);
                continue;
            }

            let info = lookup_primitive(meta.id).unwrap_or_else(|| {
                panic!(
                    "PrimitiveMeta `{}` missing from proofoven_ir::primitives",
                    meta.id
                )
            });
            assert_eq!(
                info.name, meta.id,
                "PrimitiveMeta id `{}` diverged from canonical IR name `{}`",
                meta.id, info.name
            );
            assert!(
                info.runtime_backed,
                "PrimitiveMeta `{}` must be runtime_backed in proofoven_ir::primitives",
                meta.id
            );

            // Verify compatible security classification between IR lint status and display status.
            match meta.status {
                SecurityStatus::Secure
                | SecurityStatus::StandardizedPqc
                | SecurityStatus::Theoretical => {
                    assert_eq!(
                        info.status,
                        PrimitiveStatus::Recommended,
                        "status mismatch for `{}`: meta={:?}, ir={:?}",
                        meta.id,
                        meta.status,
                        info.status
                    );
                }
                SecurityStatus::Legacy => {
                    assert!(
                        matches!(
                            info.status,
                            PrimitiveStatus::Legacy | PrimitiveStatus::Recommended
                        ),
                        "unexpected IR status for Legacy `{}`: {:?}",
                        meta.id,
                        info.status
                    );
                }
                SecurityStatus::Broken | SecurityStatus::Toy => {
                    assert!(
                        matches!(
                            info.status,
                            PrimitiveStatus::Broken | PrimitiveStatus::Legacy
                        ),
                        "Broken/Toy `{}` must not be Recommended in IR (got {:?})",
                        meta.id,
                        info.status
                    );
                }
            }
        }

        // Every runtime-backed IR primitive must have a PrimitiveMeta entry.
        for info in ir_prims.iter().filter(|p| p.runtime_backed) {
            assert!(
                seen_meta_ids.contains(info.name),
                "runtime_backed IR primitive `{}` is missing from all_primitive_meta()",
                info.name
            );
        }

        // ChaCha20Poly1305 resolves cleanly via alias to ChaCha20_Poly1305 in both lookups.
        let alias_info = lookup_primitive_or_alias("ChaCha20Poly1305")
            .expect("ChaCha20Poly1305 alias must resolve");
        assert_eq!(alias_info.name, "ChaCha20_Poly1305");
        assert!(alias_info.runtime_backed);
        let alias_meta = lookup_primitive_meta("ChaCha20Poly1305")
            .expect("ChaCha20Poly1305 alias must resolve in lookup_primitive_meta");
        assert_eq!(alias_meta.id, "ChaCha20_Poly1305");
    }
}
