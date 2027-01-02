use super::rewrite_types::rewrite_type_expr;
use super::session::EvalSession;
use super::types::{ImportedDefs, SchemeInverseRedirect};
use crate::value::Value;
use proofoven_ir::names::{
    ImportMangle, QualifiedName, display_from_any_internal, is_import_mangled,
};
use std::collections::BTreeMap;

pub(super) fn prefix_module_defs(
    child: &EvalSession,
    import_mangle: &ImportMangle,
    raw_exports: &mut BTreeMap<String, Value>,
) -> ImportedDefs {
    let mut fn_map = BTreeMap::new();
    let mut sbox_map = BTreeMap::new();
    let mut proto_map = BTreeMap::new();
    let mut zktx_map = BTreeMap::new();
    let mut struct_map = BTreeMap::new();
    let mut stub_map = BTreeMap::new();
    let mut type_alias_map = BTreeMap::new();

    for k in child.fns.keys() {
        if !is_import_mangled(k) {
            fn_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.sboxes.keys() {
        if !is_import_mangled(k) {
            sbox_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.protocols.keys() {
        if !is_import_mangled(k) {
            proto_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.zk_txs.keys() {
        if !is_import_mangled(k) {
            zktx_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.structs.keys() {
        if !is_import_mangled(k) {
            struct_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.stubs.keys() {
        if !is_import_mangled(k) {
            stub_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.type_aliases.keys() {
        if !is_import_mangled(k) {
            type_alias_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }

    // Snapshot module-level bindings (including qualified `__q__...` namespace internals)
    // so imported functions/schemes/modules can resolve their sibling consts/fns/params/imports.
    let mut child_env = raw_exports.clone();
    for (k, v) in &child.scopes[0] {
        if QualifiedName::parse_internal(k).is_some() {
            child_env.insert(k.clone(), v.clone());
        }
    }
    for v in child_env.values_mut() {
        rewrite_def_refs(
            v,
            &fn_map,
            &sbox_map,
            &proto_map,
            &zktx_map,
            &struct_map,
            &stub_map,
        );
    }
    for v in raw_exports.values_mut() {
        rewrite_def_refs(
            v,
            &fn_map,
            &sbox_map,
            &proto_map,
            &zktx_map,
            &struct_map,
            &stub_map,
        );
    }

    let mut defs = ImportedDefs::default();
    for (k, v) in &child.inverse_pairs {
        let nk = fn_map.get(k).cloned().unwrap_or_else(|| k.clone());
        let nv = fn_map.get(v).cloned().unwrap_or_else(|| v.clone());
        defs.inverse_pairs.insert(nk, nv);
    }
    for (k, v) in &child.scheme_inverse_redirects {
        let nk = fn_map.get(k).cloned().unwrap_or_else(|| k.clone());
        let nv = SchemeInverseRedirect {
            target_key: fn_map
                .get(&v.target_key)
                .cloned()
                .unwrap_or_else(|| v.target_key.clone()),
            remap: v.remap.clone(),
            display: v.display.clone(),
        };
        defs.scheme_inverse_redirects.insert(nk, nv);
    }
    for (k, v) in &child.scheme_inverse_blocked {
        let nk = fn_map.get(k).cloned().unwrap_or_else(|| k.clone());
        defs.scheme_inverse_blocked.insert(nk, v.clone());
    }
    for (k, v) in &child.fns {
        if let Some(new_k) = fn_map.get(k) {
            let mut d = v.clone();
            if !type_alias_map.is_empty() {
                for p in &mut d.params {
                    if let Some(t) = p.ty.as_mut() {
                        rewrite_type_expr(t, &type_alias_map);
                    }
                }
                if let Some(r) = d.ret.as_mut() {
                    rewrite_type_expr(r, &type_alias_map);
                }
            }
            d.env = Some(child_env.clone());
            defs.fns.insert(new_k.clone(), d);
        } else {
            defs.fns.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.sboxes {
        if let Some(new_k) = sbox_map.get(k) {
            let mut d = v.clone();
            if !type_alias_map.is_empty() {
                if let Some(t) = d.param.ty.as_mut() {
                    rewrite_type_expr(t, &type_alias_map);
                }
                if let Some(r) = d.ret.as_mut() {
                    rewrite_type_expr(r, &type_alias_map);
                }
            }
            d.env = Some(child_env.clone());
            defs.sboxes.insert(new_k.clone(), d);
        } else {
            defs.sboxes.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.protocols {
        if let Some(new_k) = proto_map.get(k) {
            let mut d = v.clone();
            d.name = new_k.clone();
            d.env = Some(child_env.clone());
            defs.protocols.insert(new_k.clone(), d);
        } else {
            defs.protocols.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.zk_txs {
        if let Some(new_k) = zktx_map.get(k) {
            let mut d = v.clone();
            d.name = new_k.clone();
            d.env = Some(child_env.clone());
            defs.zk_txs.insert(new_k.clone(), d);
        } else {
            defs.zk_txs.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.enums {
        defs.enums.insert(k.clone(), v.clone());
    }
    for v in &child.enum_nullary_variants {
        defs.enum_nullary_variants.insert(v.clone());
    }
    for (k, v) in &child.structs {
        if let Some(new_k) = struct_map.get(k) {
            defs.structs.insert(new_k.clone(), v.clone());
        } else {
            defs.structs.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.struct_field_types {
        let rw_fields: BTreeMap<String, proofoven_syntax::TypeExpr> = v
            .iter()
            .map(|(fk, fty)| {
                let mut rw_ty = fty.clone();
                if !type_alias_map.is_empty() {
                    rewrite_type_expr(&mut rw_ty, &type_alias_map);
                }
                (fk.clone(), rw_ty)
            })
            .collect();
        if let Some(new_k) = struct_map.get(k) {
            defs.struct_field_types.insert(new_k.clone(), rw_fields);
        } else {
            defs.struct_field_types.insert(k.clone(), rw_fields);
        }
    }
    for (k, v) in &child.type_aliases {
        let mut rw_ty = v.clone();
        if !type_alias_map.is_empty() {
            rewrite_type_expr(&mut rw_ty, &type_alias_map);
        }
        if let Some(new_k) = type_alias_map.get(k) {
            defs.type_aliases.insert(new_k.clone(), rw_ty);
        } else {
            defs.type_aliases.insert(k.clone(), rw_ty);
        }
    }
    for (k, v) in &child.stubs {
        if let Some(new_k) = stub_map.get(k) {
            defs.stubs.insert(new_k.clone(), v.clone());
        } else {
            defs.stubs.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.stub_output_bytes {
        if let Some(new_k) = stub_map.get(k) {
            defs.stub_output_bytes.insert(new_k.clone(), *v);
        } else {
            defs.stub_output_bytes.insert(k.clone(), *v);
        }
    }
    for k in &child.stub_returns_byte {
        if let Some(new_k) = stub_map.get(k) {
            defs.stub_returns_byte.insert(new_k.clone());
        } else {
            defs.stub_returns_byte.insert(k.clone());
        }
    }
    defs
}

fn rewrite_def_refs(
    val: &mut Value,
    fn_map: &BTreeMap<String, String>,
    sbox_map: &BTreeMap<String, String>,
    proto_map: &BTreeMap<String, String>,
    zktx_map: &BTreeMap<String, String>,
    struct_map: &BTreeMap<String, String>,
    stub_map: &BTreeMap<String, String>,
) {
    match val {
        Value::BuiltinFn(tag) => {
            if let Some(inner) = tag.strip_prefix("inv:") {
                let mut tmp = Value::BuiltinFn(inner.to_string());
                rewrite_def_refs(
                    &mut tmp, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
                );
                if let Value::BuiltinFn(new_inner) = tmp {
                    *tag = format!("inv:{new_inner}");
                }
            } else if let Some(n) = tag.strip_prefix("fn:") {
                if let Some(new_n) = fn_map.get(n) {
                    *tag = format!("fn:{new_n}");
                }
            } else if let Some(n) = tag.strip_prefix("sbox:") {
                if let Some(new_n) = sbox_map.get(n) {
                    *tag = format!("sbox:{new_n}");
                }
            } else if let Some(n) = tag.strip_prefix("zktx:") {
                if let Some(new_n) = zktx_map.get(n) {
                    *tag = format!("zktx:{new_n}");
                }
            } else if let Some(n) = tag.strip_prefix("struct:") {
                if let Some(new_n) = struct_map.get(n) {
                    *tag = format!("struct:{new_n}");
                }
            } else if let Some(n) = tag.strip_prefix("RO:") {
                if let Some(new_n) = stub_map.get(n) {
                    *tag = format!("RO:{new_n}");
                }
            }
        }
        Value::Inverse { target, display, .. } => {
            rewrite_def_refs(
                target, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
            );
            if let Value::BuiltinFn(tag) = target.as_ref() {
                let raw = tag
                    .strip_prefix("fn:")
                    .or_else(|| tag.strip_prefix("sbox:"))
                    .unwrap_or(tag.as_str());
                *display = format!("{}^-1", display_from_any_internal(raw));
            }
        }
        Value::ProtocolRef(name) => {
            if let Some(new_n) = proto_map.get(name.as_str()) {
                *name = new_n.clone();
            }
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            for x in xs {
                rewrite_def_refs(
                    x, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
                );
            }
        }
        Value::Map(m) => {
            for v in m.values_mut() {
                rewrite_def_refs(
                    v, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
                );
            }
        }
        Value::Closure { captured, .. } => {
            for v in captured.values_mut() {
                rewrite_def_refs(
                    v, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
                );
            }
        }
        _ => {}
    }
}
