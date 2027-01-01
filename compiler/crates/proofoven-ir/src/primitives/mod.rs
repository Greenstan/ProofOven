mod catalog;
mod catalog_advanced;
mod catalog_hash_pk;
mod catalog_legacy_broken;
mod catalog_protocols_pk;
mod catalog_symmetric;
mod legacy_attr;
mod legacy_scan;
mod legacy_scan_body;
mod lookup;
mod meta_frontier_legacy;
mod meta_modern;
mod types;

pub use catalog::{all_primitive_meta, all_primitives};
pub use legacy_attr::{file_allows_legacy_primitive, has_allow_legacy_attr};
pub use legacy_scan::scan_legacy_primitives;
pub use lookup::{
    lookup_primitive, lookup_primitive_meta, lookup_primitive_or_alias,
    lookup_weak_or_broken_primitive, resolve_primitive_alias,
};
pub use types::{
    CapTag, LegacyPrimitiveFinding, PrimitiveInfo, PrimitiveKind, PrimitiveMeta, PrimitiveStatus,
    SecurityStatus, SignatureSpec, ViewTrait,
};
