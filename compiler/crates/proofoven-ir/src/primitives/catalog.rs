use std::sync::OnceLock;

use super::catalog_advanced::ADVANCED;
use super::catalog_hash_pk::HASH_PK;
use super::catalog_legacy_broken::LEGACY_BROKEN;
use super::catalog_protocols_pk::PROTOCOLS_PK;
use super::catalog_symmetric::SYMMETRIC;
use super::meta_frontier_legacy::META_FRONTIER_LEGACY;
use super::meta_modern::META_MODERN;
use super::types::{PrimitiveInfo, PrimitiveMeta};

/// Return the complete static registry of stdlib cryptographic primitives.
pub fn all_primitives() -> &'static [PrimitiveInfo] {
    static ALL_PRIMITIVES: OnceLock<Vec<PrimitiveInfo>> = OnceLock::new();
    ALL_PRIMITIVES
        .get_or_init(|| {
            let mut out = Vec::with_capacity(
                SYMMETRIC.len()
                    + HASH_PK.len()
                    + PROTOCOLS_PK.len()
                    + ADVANCED.len()
                    + LEGACY_BROKEN.len(),
            );
            out.extend_from_slice(SYMMETRIC);
            out.extend_from_slice(HASH_PK);
            out.extend_from_slice(PROTOCOLS_PK);
            out.extend_from_slice(ADVANCED);
            out.extend_from_slice(LEGACY_BROKEN);
            out
        })
        .as_slice()
}

/// Returns the unified static registry of ProofOven primitive display metadata.
pub fn all_primitive_meta() -> &'static [PrimitiveMeta] {
    static ALL_PRIMITIVE_META: OnceLock<Vec<PrimitiveMeta>> = OnceLock::new();
    ALL_PRIMITIVE_META
        .get_or_init(|| {
            let mut out = Vec::with_capacity(META_MODERN.len() + META_FRONTIER_LEGACY.len());
            out.extend(META_MODERN.iter().cloned());
            out.extend(META_FRONTIER_LEGACY.iter().cloned());
            out
        })
        .as_slice()
}
