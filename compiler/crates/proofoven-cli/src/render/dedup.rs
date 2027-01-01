use proofoven_cryptanalysis::AttackWitness;
use std::collections::BTreeMap;

/// A deduplicated presentation entry for an `AttackWitness`, optionally absorbing
/// trivial zero-key inverse helper witnesses into `also_affected`.
#[derive(Debug, Clone)]
pub struct DeduplicatedWitness<'a> {
    pub primary: &'a AttackWitness,
    pub also_affected: Vec<String>,
    pub has_grouped_repair: bool,
}

/// Presentation-layer deduplicated view over a slice of `AttackWitness` findings.
#[derive(Debug, Clone)]
pub struct DeduplicatedAttackView<'a> {
    pub items: Vec<DeduplicatedWitness<'a>>,
    pub folded_count: usize,
    /// Shared repair recipes appearing across 2+ primary witnesses:
    /// `(attack_ids_or_targets, repair_tips)`.
    pub grouped_repairs: Vec<(Vec<String>, Vec<String>)>,
}

fn is_trivial_zero_secret(secret: Option<&str>) -> bool {
    let Some(raw) = secret else {
        return false;
    };
    let norm = raw.trim().to_ascii_lowercase();
    matches!(norm.as_str(), "k=0" | "shift=0" | "key=0" | "0")
}

fn has_nontrivial_secret(w: &AttackWitness) -> bool {
    w.recovered_secret
        .as_deref()
        .is_some_and(|s| !is_trivial_zero_secret(Some(s)))
}

fn is_inverse_helper_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    low.ends_with("_dec")
        || low.ends_with("_decrypt")
        || low.starts_with("decrypt")
        || low.starts_with("inv_")
        || low.ends_with("_inv")
        || low.ends_with("_sub")
}

fn inverse_helper_stem(name: &str) -> Option<String> {
    let low = name.to_ascii_lowercase();
    for suffix in ["_decrypt", "_dec", "_inv", "_sub"] {
        if let Some(stem) = low.strip_suffix(suffix)
            && !stem.is_empty()
        {
            return Some(stem.to_string());
        }
    }
    for prefix in ["decrypt_", "inv_"] {
        if let Some(stem) = low.strip_prefix(prefix)
            && !stem.is_empty()
        {
            return Some(stem.to_string());
        }
    }
    None
}

/// Deduplicate presentation witnesses:
/// 1. Within the same `attack_id`, if at least one witness recovered a non-trivial secret,
///    fold trivial zero-key (`k=0` / `shift=0`) inverse helpers (`*_dec`, `decrypt*`, `inv_*`, `*_sub`)
///    into `also_affected` on the matching primary witness.
/// 2. Deduplicate identical `repair_recipe` blocks shared by 2+ primary witnesses into
///    `grouped_repairs` so shared repair tips are rendered once.
pub fn deduplicate_witnesses(witnesses: &[AttackWitness]) -> DeduplicatedAttackView<'_> {
    let mut group_has_nontrivial: BTreeMap<&str, bool> = BTreeMap::new();
    for w in witnesses {
        let entry = group_has_nontrivial
            .entry(w.attack_id.as_str())
            .or_insert(false);
        if has_nontrivial_secret(w) {
            *entry = true;
        }
    }

    let mut items: Vec<DeduplicatedWitness<'_>> = Vec::new();
    let mut deferred_folds: Vec<&AttackWitness> = Vec::new();

    for w in witnesses {
        let group_nontrivial = group_has_nontrivial
            .get(w.attack_id.as_str())
            .copied()
            .unwrap_or(false);
        if group_nontrivial
            && is_inverse_helper_name(&w.target_name)
            && is_trivial_zero_secret(w.recovered_secret.as_deref())
        {
            deferred_folds.push(w);
        } else {
            items.push(DeduplicatedWitness {
                primary: w,
                also_affected: Vec::new(),
                has_grouped_repair: false,
            });
        }
    }

    let mut folded_count = 0usize;
    for folded in deferred_folds {
        let stem = inverse_helper_stem(&folded.target_name);
        let target_idx = stem
            .as_deref()
            .and_then(|st| {
                items.iter().position(|it| {
                    it.primary.attack_id == folded.attack_id
                        && has_nontrivial_secret(it.primary)
                        && it.primary.target_name.to_ascii_lowercase().starts_with(st)
                })
            })
            .or_else(|| {
                items.iter().position(|it| {
                    it.primary.attack_id == folded.attack_id && has_nontrivial_secret(it.primary)
                })
            })
            .or_else(|| {
                items
                    .iter()
                    .position(|it| it.primary.attack_id == folded.attack_id)
            });

        if let Some(idx) = target_idx {
            if !items[idx].also_affected.contains(&folded.target_name) {
                items[idx].also_affected.push(folded.target_name.clone());
            }
            folded_count += 1;
        } else {
            items.push(DeduplicatedWitness {
                primary: folded,
                also_affected: Vec::new(),
                has_grouped_repair: false,
            });
        }
    }

    // Group identical non-empty repair recipes shared by 2+ primary witnesses.
    let mut recipe_buckets: Vec<(Vec<String>, Vec<usize>)> = Vec::new();
    for (idx, item) in items.iter().enumerate() {
        if item.primary.repair_recipe.is_empty() {
            continue;
        }
        if let Some((_, bucket)) = recipe_buckets
            .iter_mut()
            .find(|(tips, _)| *tips == item.primary.repair_recipe)
        {
            bucket.push(idx);
        } else {
            recipe_buckets.push((item.primary.repair_recipe.clone(), vec![idx]));
        }
    }

    let mut grouped_repairs = Vec::new();
    for (tips, idxs) in recipe_buckets {
        if idxs.len() >= 2 {
            let mut labels = Vec::with_capacity(idxs.len());
            for idx in idxs {
                items[idx].has_grouped_repair = true;
                let w = items[idx].primary;
                labels.push(format!("{} (`{}`)", w.attack_id, w.target_name));
            }
            grouped_repairs.push((labels, tips));
        }
    }

    DeduplicatedAttackView {
        items,
        folded_count,
        grouped_repairs,
    }
}
