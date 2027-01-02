//! Unified module/scheme namespace-map builder (Spec 14 J.7-2, DCL-08).
//!
//! Constructs runtime `BTreeMap<String, Value>` representations for `module` and
//! `scheme` namespaces with authoritative `"__type"` and `"__name"` metadata and
//! typed registration helpers for every ProofOven member kind.

use crate::value::Value;
use proofoven_ir::names::NamespaceMemberKind;
use std::collections::BTreeMap;
use std::fmt;

/// Reserved metadata key storing `"Module"` or `"Scheme"`.
pub const NAMESPACE_TYPE_KEY: &str = "__type";

/// Reserved metadata key storing the namespace's declared name.
pub const NAMESPACE_NAME_KEY: &str = "__name";

/// Runtime namespace kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NamespaceKind {
    Module,
    Scheme,
}

impl NamespaceKind {
    /// Canonical `"__type"` string tag used in runtime namespace maps.
    pub const fn type_tag(self) -> &'static str {
        match self {
            Self::Module => "Module",
            Self::Scheme => "Scheme",
        }
    }

    /// Parse a runtime `"__type"` tag back into a [`NamespaceKind`].
    pub fn from_type_tag(tag: &str) -> Option<Self> {
        match tag {
            "Module" => Some(Self::Module),
            "Scheme" => Some(Self::Scheme),
            _ => None,
        }
    }
}

impl fmt::Display for NamespaceKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.type_tag())
    }
}

/// Unified builder for runtime `Module` and `Scheme` namespace maps.
///
/// Exported member bindings are stored under their local member names while
/// pointing to mangled internal keys (for functions, protocols, structs, sboxes,
/// etc.), preventing bare names from leaking into the global scope.
#[derive(Debug, Clone)]
pub struct NamespaceBuilder {
    kind: NamespaceKind,
    name: String,
    members: BTreeMap<String, Value>,
    kinds: BTreeMap<String, NamespaceMemberKind>,
}

impl NamespaceBuilder {
    /// Create a new namespace builder with the given [`NamespaceKind`] and name.
    pub fn new(kind: NamespaceKind, name: impl Into<String>) -> Self {
        Self {
            kind,
            name: name.into(),
            members: BTreeMap::new(),
            kinds: BTreeMap::new(),
        }
    }

    /// Shorthand for `NamespaceBuilder::new(NamespaceKind::Module, name)`.
    pub fn module(name: impl Into<String>) -> Self {
        Self::new(NamespaceKind::Module, name)
    }

    /// Shorthand for `NamespaceBuilder::new(NamespaceKind::Scheme, name)`.
    pub fn scheme(name: impl Into<String>) -> Self {
        Self::new(NamespaceKind::Scheme, name)
    }

    /// Returns the namespace kind (`Module` or `Scheme`).
    pub fn kind(&self) -> NamespaceKind {
        self.kind
    }

    /// Returns the namespace name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Register a function member referencing its mangled internal function key.
    ///
    /// Automatically prepends `"fn:"` unless `mangled_fn_key` already begins with `"fn:"`.
    pub fn insert_fn(
        &mut self,
        name: impl Into<String>,
        mangled_fn_key: impl Into<String>,
    ) -> &mut Self {
        let key = mangled_fn_key.into();
        let fn_ref = if key.starts_with("fn:") {
            key
        } else {
            format!("fn:{key}")
        };
        self.insert_member(name.into(), Value::BuiltinFn(fn_ref), NamespaceMemberKind::Fn)
    }

    /// Register a protocol member referencing its protocol key.
    pub fn insert_protocol(
        &mut self,
        name: impl Into<String>,
        proto_ref: impl Into<String>,
    ) -> &mut Self {
        self.insert_member(
            name.into(),
            Value::ProtocolRef(proto_ref.into()),
            NamespaceMemberKind::Protocol,
        )
    }

    /// Register a constant member value.
    pub fn insert_const(&mut self, name: impl Into<String>, val: Value) -> &mut Self {
        self.insert_member(name.into(), val, NamespaceMemberKind::Const)
    }

    /// Register a type-alias member value (e.g. a domain or canonical type descriptor).
    pub fn insert_type_alias(&mut self, name: impl Into<String>, type_val: Value) -> &mut Self {
        self.insert_member(name.into(), type_val, NamespaceMemberKind::TypeAlias)
    }

    /// Register a struct constructor/descriptor value.
    pub fn insert_struct(&mut self, name: impl Into<String>, struct_val: Value) -> &mut Self {
        self.insert_member(name.into(), struct_val, NamespaceMemberKind::Struct)
    }

    /// Register an enum namespace value.
    pub fn insert_enum(&mut self, name: impl Into<String>, enum_val: Value) -> &mut Self {
        self.insert_member(name.into(), enum_val, NamespaceMemberKind::Enum)
    }

    /// Register an S-box callable/descriptor value.
    pub fn insert_sbox(&mut self, name: impl Into<String>, sbox_val: Value) -> &mut Self {
        self.insert_member(name.into(), sbox_val, NamespaceMemberKind::SBox)
    }

    /// Register a stub/oracle callable value.
    pub fn insert_stub(&mut self, name: impl Into<String>, stub_val: Value) -> &mut Self {
        self.insert_member(name.into(), stub_val, NamespaceMemberKind::Stub)
    }

    /// Register a nested module or scheme namespace map.
    pub fn insert_nested_namespace(
        &mut self,
        name: impl Into<String>,
        nested_map: BTreeMap<String, Value>,
    ) -> &mut Self {
        let nested_kind = match nested_map.get(NAMESPACE_TYPE_KEY) {
            Some(Value::Str(tag)) if tag == NamespaceKind::Scheme.type_tag() => {
                NamespaceMemberKind::Scheme
            }
            _ => NamespaceMemberKind::Module,
        };
        self.insert_member(name.into(), Value::Map(nested_map), nested_kind)
    }

    /// Register a member alias (e.g. `decrypt = encrypt^-1` or `enc = encrypt`).
    pub fn insert_alias(&mut self, name: impl Into<String>, target_val: Value) -> &mut Self {
        self.insert_member(name.into(), target_val, NamespaceMemberKind::Alias)
    }

    /// Bulk-import non-metadata export bindings from an existing export map.
    pub fn insert_exports(&mut self, exports: BTreeMap<String, Value>) -> &mut Self {
        for (name, val) in exports {
            if name.starts_with("__") {
                continue;
            }
            let inferred = infer_member_kind(&val);
            self.insert_member(name, val, inferred);
        }
        self
    }

    /// Return the sorted names of all exported members (excluding `"__type"` and `"__name"`).
    pub fn export_names(&self) -> Vec<&str> {
        self.members.keys().map(String::as_str).collect()
    }

    /// Look up the recorded [`NamespaceMemberKind`] for an exported member name.
    pub fn member_kind(&self, name: &str) -> Option<NamespaceMemberKind> {
        self.kinds.get(name).copied()
    }

    /// Borrow the full map of exported member kinds.
    pub fn member_kinds(&self) -> &BTreeMap<String, NamespaceMemberKind> {
        &self.kinds
    }

    /// Returns `true` if `name` is currently registered as an exported member.
    pub fn contains(&self, name: &str) -> bool {
        self.members.contains_key(name)
    }

    /// Number of exported members (excluding reserved `"__type"` / `"__name"` metadata).
    pub fn len(&self) -> usize {
        self.members.len()
    }

    /// Returns `true` if no members have been registered yet.
    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    /// Non-consuming clone of the finalized runtime namespace map.
    pub fn snapshot(&self) -> BTreeMap<String, Value> {
        let mut map = self.members.clone();
        map.insert(
            NAMESPACE_TYPE_KEY.to_string(),
            Value::Str(self.kind.type_tag().to_string()),
        );
        map.insert(
            NAMESPACE_NAME_KEY.to_string(),
            Value::Str(self.name.clone()),
        );
        map
    }

    /// Finalize and return the runtime `BTreeMap<String, Value>` with `"__type"` and `"__name"`.
    pub fn build(self) -> BTreeMap<String, Value> {
        let mut map = self.members;
        map.insert(
            NAMESPACE_TYPE_KEY.to_string(),
            Value::Str(self.kind.type_tag().to_string()),
        );
        map.insert(NAMESPACE_NAME_KEY.to_string(), Value::Str(self.name));
        map
    }

    /// Finalize directly into a `Value::Map(...)`.
    pub fn build_value(self) -> Value {
        Value::Map(self.build())
    }

    fn insert_member(
        &mut self,
        name: String,
        val: Value,
        kind: NamespaceMemberKind,
    ) -> &mut Self {
        if name == NAMESPACE_TYPE_KEY || name == NAMESPACE_NAME_KEY {
            return self;
        }
        self.members.insert(name.clone(), val);
        self.kinds.insert(name, kind);
        self
    }
}

fn infer_member_kind(val: &Value) -> NamespaceMemberKind {
    match val {
        Value::ProtocolRef(_) => NamespaceMemberKind::Protocol,
        Value::BuiltinFn(tag) => {
            if tag.starts_with("fn:") {
                NamespaceMemberKind::Fn
            } else if tag.starts_with("sbox:") {
                NamespaceMemberKind::SBox
            } else if tag.starts_with("struct:") {
                NamespaceMemberKind::Struct
            } else if tag.starts_with("RO:") {
                NamespaceMemberKind::Stub
            } else {
                NamespaceMemberKind::Fn
            }
        }
        Value::Closure { .. } => NamespaceMemberKind::Fn,
        Value::Struct { .. } => NamespaceMemberKind::Struct,
        Value::Map(m) => match m.get(NAMESPACE_TYPE_KEY) {
            Some(Value::Str(t)) if t == "Scheme" => NamespaceMemberKind::Scheme,
            Some(Value::Str(t)) if t == "Module" => NamespaceMemberKind::Module,
            Some(Value::Str(t)) if t == "Enum" => NamespaceMemberKind::Enum,
            Some(Value::Str(t)) if t == "Struct" => NamespaceMemberKind::Struct,
            _ => NamespaceMemberKind::Const,
        },
        _ => NamespaceMemberKind::Const,
    }
}
