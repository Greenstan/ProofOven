//! Extraction of declared security claims from theorems, protocols, and `zk_tx`.

use crate::claim_types::{
    collect_notion_claims_in_ast, parse_concrete_numeric_bound, ClaimSet, ExtractedClaim,
};
use crate::claim_validate::AstScopeIndex;
use proofoven_ir::TypedIr;
use proofoven_prover::lookup_std_notion;
use proofoven_syntax::SourceFile;
use std::collections::BTreeSet;

/// Extract all stated security claims from an `.oven` file (`theorem`/`lemma`
/// claims, `protocol` declarations with explicit security headers, and `zk_tx`
/// soundness contracts). `scheme S is <Kind>` alone does not imply a security claim.
pub fn extract_security_claims(ast: &SourceFile, ir: &TypedIr) -> ClaimSet {
    let scope_idx = AstScopeIndex::build(&ast.items);
    let mut notion_locs = Vec::new();
    collect_notion_claims_in_ast(&ast.items, &mut notion_locs);
    let mut used_thm_entries = vec![false; scope_idx.theorem_entries.len()];
    let mut set = ClaimSet::default();

    for (thm_idx, thm) in ir.theorem_items.iter().enumerate() {
        let matched_ord = scope_idx
            .theorem_entries
            .get(thm_idx)
            .filter(|e| !used_thm_entries[thm_idx] && e.name == thm.name)
            .map(|_| thm_idx)
            .or_else(|| {
                scope_idx
                    .theorem_entries
                    .iter()
                    .enumerate()
                    .position(|(i, e)| !used_thm_entries[i] && e.name == thm.name)
            });
        if let Some(ord) = matched_ord {
            used_thm_entries[ord] = true;
        }
        let scope_entry = matched_ord.and_then(|ord| scope_idx.theorem_entries.get(ord));
        let claim_text = thm.claim.clone().unwrap_or_else(|| thm.name.clone());
        let threat_text = thm.threat.clone().unwrap_or_default();
        let numeric_bound = thm.bound.as_deref().and_then(parse_concrete_numeric_bound);
        let notion_loc = matched_ord.and_then(|ord| notion_locs.iter().find(|loc| loc.theorem_ordinal == ord));
        let notion = notion_loc.map(|loc| {
            lookup_std_notion(&loc.notion_raw)
                .map(|spec| spec.name.to_string())
                .unwrap_or_else(|| loc.notion_raw.clone())
        });

        let scoped_targets = if let Some(loc) = notion_loc {
            if loc.scheme_name.contains('.') {
                let mut seeds = scope_idx
                    .scheme_refs
                    .get(&loc.scheme_name)
                    .cloned()
                    .unwrap_or_default();
                seeds.insert(loc.scheme_name.clone());
                Some(scope_idx.transitive_closure(&seeds))
            } else {
                let thm_mod = scope_entry
                    .and_then(|e| {
                        scope_idx
                            .theorem_modules
                            .get(&e.qualified_name)
                            .or(e.module_path.as_ref())
                    })
                    .or(loc.module_path.as_ref());
                let resolved_qual = thm_mod
                    .map(|m| format!("{m}.{}", loc.scheme_name))
                    .filter(|q| scope_idx.scheme_refs.contains_key(q));
                let target_key = resolved_qual
                    .as_deref()
                    .unwrap_or(loc.scheme_name.as_str());
                scope_idx.scheme_refs.get(target_key).and_then(|refs| {
                    if refs.is_empty() {
                        None
                    } else {
                        let mut seeds = refs.clone();
                        seeds.insert(target_key.to_string());
                        if resolved_qual.is_none()
                            || scope_idx
                                .scheme_qualified_by_leaf
                                .get(&loc.scheme_name)
                                .is_some_and(|v| v.len() == 1)
                        {
                            seeds.insert(loc.scheme_name.clone());
                        }
                        Some(scope_idx.transitive_closure(&seeds))
                    }
                })
            }
        } else {
            scope_entry.map(|e| &e.claim_games).and_then(|eps| {
                let mut seeds = BTreeSet::new();
                let mut resolved_any = false;
                for ep in eps {
                    if let Some(grefs) = scope_idx.game_refs.get(ep) {
                        resolved_any = true;
                        seeds.insert(ep.clone());
                        seeds.extend(grefs.iter().cloned());
                    }
                    if let Some(prefs) = scope_idx.proto_refs.get(ep) {
                        resolved_any = true;
                        seeds.insert(ep.clone());
                        seeds.extend(prefs.iter().cloned());
                    }
                }
                resolved_any.then(|| scope_idx.transitive_closure(&seeds))
            })
        };

        set.has_non_scheme_claims = true;
        set.claims.push(ExtractedClaim {
            kind: "theorem",
            name: thm.name.clone(),
            claim_text,
            threat_text,
            numeric_bound,
            notion,
            scoped_targets,
        });
    }

    for proto in &ir.proto_items {
        let has_security_header = proto.threat.is_some()
            || proto.realizes.is_some()
            || !proto.assuming.is_empty()
            || !proto.requires.is_empty();
        if !has_security_header {
            continue;
        }
        let mut claim_parts = Vec::new();
        if let Some(r) = &proto.realizes {
            claim_parts.push(format!("realizes {r}"));
        }
        if !proto.assuming.is_empty() {
            claim_parts.push(proto.assuming.join(" "));
        }
        if !proto.requires.is_empty() {
            claim_parts.push(proto.requires.join(" "));
        }
        let claim_text = if claim_parts.is_empty() {
            format!("protocol {}", proto.name)
        } else {
            claim_parts.join(" ")
        };
        let threat_text = proto.threat.clone().unwrap_or_default();
        let scoped_targets = scope_idx.proto_refs.get(&proto.name).map(|refs| {
            let mut seeds = refs.clone();
            seeds.insert(proto.name.clone());
            scope_idx.transitive_closure(&seeds)
        });

        set.has_non_scheme_claims = true;
        set.claims.push(ExtractedClaim {
            kind: "protocol",
            name: proto.name.clone(),
            claim_text,
            threat_text,
            numeric_bound: None,
            notion: None,
            scoped_targets,
        });
    }

    for z in &ir.zktx_items {
        let scoped_targets = scope_idx.zktx_refs.get(&z.name).map(|refs| {
            let mut seeds = refs.clone();
            seeds.insert(z.name.clone());
            scope_idx.transitive_closure(&seeds)
        });
        set.has_non_scheme_claims = true;
        set.claims.push(ExtractedClaim {
            kind: "zk_tx",
            name: z.name.clone(),
            claim_text: format!("zk_tx {} soundness", z.name),
            threat_text: "malicious prover (PPT)".to_string(),
            numeric_bound: None,
            notion: None,
            scoped_targets,
        });
    }

    set
}
