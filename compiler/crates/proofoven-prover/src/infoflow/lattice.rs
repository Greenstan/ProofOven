use proofoven_syntax::{Expr, Span};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use super::expr_predicates::primary_secret_var;
use super::state::{OwnedPc, PcState, ScopeEnv};

/// Owl-style information-flow security label.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Label {
    Public,
    Secret,
    Declassified,
}

/// Diagnostic finding emitted when a `Secret` value flows to a public sink
/// without cryptographic hiding or explicit `declassify(...)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InfoFlowFinding {
    pub code: String,
    pub protocol: String,
    pub variable: String,
    pub sink: String,
    pub message: String,
    pub repair_hint: String,
    #[serde(default)]
    pub span: Span,
}

/// Summary report returned by the fast information-flow pre-pass.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InfoFlowReport {
    pub ok: bool,
    pub secret_vars: Vec<String>,
    pub declassified_vars: Vec<String>,
    pub findings: Vec<InfoFlowFinding>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum FlowKind {
    Scalar(Label, Option<String>),
    Tuple(Vec<FlowVal>),
    Record(BTreeMap<String, FlowVal>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FlowVal {
    pub(super) kind: FlowKind,
    /// Resolved user-defined function paths carried by this value.
    pub(super) fn_refs: BTreeSet<String>,
    /// Closure definition IDs carried by this value.
    pub(super) closures: BTreeSet<usize>,
    /// Active fresh-mask identifier when this value directly represents an OTP mask.
    pub(super) mask_id: Option<String>,
    /// Statically known zero value (disqualifies vacuous keys and OTP operands).
    pub(super) is_known_zero: bool,
    /// Statically known constant literal or `const` binding (disqualifies weak keys).
    pub(super) is_known_constant: bool,
    /// Verified group generator provenance (e.g. `h = G.g`, generator-typed param).
    pub(super) is_verified_generator: bool,
    /// Value was narrowed, bit-masked, shifted, modulo-reduced, compared, or branched.
    pub(super) is_narrowed: bool,
}

impl FlowVal {
    fn scalar(lbl: Label, origin: Option<String>) -> Self {
        Self {
            kind: FlowKind::Scalar(lbl, origin),
            fn_refs: BTreeSet::new(),
            closures: BTreeSet::new(),
            mask_id: None,
            is_known_zero: false,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: false,
        }
    }

    pub(super) fn public() -> Self {
        Self::scalar(Label::Public, None)
    }

    pub(super) fn public_const(is_zero: bool) -> Self {
        Self {
            is_known_zero: is_zero,
            is_known_constant: true,
            ..Self::public()
        }
    }

    pub(super) fn secret(origin: Option<String>) -> Self {
        Self::scalar(Label::Secret, origin)
    }

    pub(super) fn declassified(origin: Option<String>) -> Self {
        Self::scalar(Label::Declassified, origin)
    }

    pub(super) fn tuple(elems: Vec<FlowVal>) -> Self {
        Self {
            kind: FlowKind::Tuple(elems),
            fn_refs: BTreeSet::new(),
            closures: BTreeSet::new(),
            mask_id: None,
            is_known_zero: false,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: false,
        }
    }

    pub(super) fn record(fields: BTreeMap<String, FlowVal>) -> Self {
        Self {
            kind: FlowKind::Record(fields),
            fn_refs: BTreeSet::new(),
            closures: BTreeSet::new(),
            mask_id: None,
            is_known_zero: false,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: false,
        }
    }

    pub(super) fn with_fn_ref(fn_key: String) -> Self {
        let mut v = Self::public();
        v.fn_refs.insert(fn_key);
        v
    }

    pub(super) fn label(&self) -> Label {
        match &self.kind {
            FlowKind::Scalar(lbl, _) => *lbl,
            FlowKind::Tuple(elems) => elems
                .iter()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
            FlowKind::Record(fields) => fields
                .values()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
        }
    }

    pub(super) fn secret_origin(&self) -> Option<&str> {
        match &self.kind {
            FlowKind::Scalar(Label::Secret, origin) => origin.as_deref(),
            FlowKind::Scalar(_, _) => None,
            FlowKind::Tuple(elems) => elems.iter().find_map(Self::secret_origin),
            FlowKind::Record(fields) => fields.values().find_map(Self::secret_origin),
        }
    }

    pub(super) fn any_origin(&self) -> Option<&str> {
        self.secret_origin().or_else(|| match &self.kind {
            FlowKind::Scalar(_, origin) => origin.as_deref(),
            FlowKind::Tuple(elems) => elems.iter().find_map(Self::any_origin),
            FlowKind::Record(fields) => fields.values().find_map(Self::any_origin),
        })
    }

    fn join_scalar_kind(a: &Self, b: &Self) -> FlowKind {
        let lbl = join_label(a.label(), b.label());
        let origin = match lbl {
            Label::Secret => a
                .secret_origin()
                .or_else(|| b.secret_origin())
                .map(str::to_string),
            Label::Declassified => a
                .any_origin()
                .or_else(|| b.any_origin())
                .map(str::to_string),
            Label::Public => None,
        };
        FlowKind::Scalar(lbl, origin)
    }

    pub(super) fn join(a: &Self, b: &Self) -> Self {
        let kind = match (&a.kind, &b.kind) {
            (FlowKind::Tuple(xs), FlowKind::Tuple(ys)) if xs.len() == ys.len() => FlowKind::Tuple(
                xs.iter()
                    .zip(ys.iter())
                    .map(|(x, y)| Self::join(x, y))
                    .collect(),
            ),
            (FlowKind::Record(xs), FlowKind::Record(ys)) => {
                let mut merged = BTreeMap::new();
                for (k, xv) in xs {
                    if let Some(yv) = ys.get(k) {
                        merged.insert(k.clone(), Self::join(xv, yv));
                    } else {
                        merged.insert(k.clone(), xv.clone());
                    }
                }
                for (k, yv) in ys {
                    if !merged.contains_key(k) {
                        merged.insert(k.clone(), yv.clone());
                    }
                }
                FlowKind::Record(merged)
            }
            _ => Self::join_scalar_kind(a, b),
        };
        let mut fn_refs = a.fn_refs.clone();
        fn_refs.extend(b.fn_refs.iter().cloned());
        let mut closures = a.closures.clone();
        closures.extend(b.closures.iter().copied());
        let mask_id = if a.mask_id.is_some() && a.mask_id == b.mask_id {
            a.mask_id.clone()
        } else {
            None
        };
        let joined_lbl = match &kind {
            FlowKind::Scalar(l, _) => *l,
            FlowKind::Tuple(xs) => xs
                .iter()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
            FlowKind::Record(fs) => fs
                .values()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
        };
        let is_narrowed = if joined_lbl == Label::Secret {
            a.is_narrowed || b.is_narrowed
        } else {
            false
        };
        Self {
            kind,
            fn_refs,
            closures,
            mask_id,
            is_known_zero: a.is_known_zero && b.is_known_zero,
            is_known_constant: a.is_known_constant && b.is_known_constant,
            is_verified_generator: a.is_verified_generator && b.is_verified_generator,
            is_narrowed,
        }
    }

    pub(super) fn apply_pc(&self, pc: Label, pc_origin: Option<&str>) -> Self {
        if pc != Label::Secret {
            return self.clone();
        }
        let kind = match &self.kind {
            FlowKind::Scalar(Label::Secret, Some(orig)) => {
                FlowKind::Scalar(Label::Secret, Some(orig.clone()))
            }
            FlowKind::Scalar(_, _) => {
                FlowKind::Scalar(Label::Secret, pc_origin.map(str::to_string))
            }
            FlowKind::Tuple(elems) => FlowKind::Tuple(
                elems
                    .iter()
                    .map(|el| el.apply_pc(pc, pc_origin))
                    .collect(),
            ),
            FlowKind::Record(fields) => FlowKind::Record(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.apply_pc(pc, pc_origin)))
                    .collect(),
            ),
        };
        Self {
            kind,
            fn_refs: self.fn_refs.clone(),
            closures: self.closures.clone(),
            mask_id: None,
            is_known_zero: self.is_known_zero,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: true,
        }
    }

    pub(super) fn as_scalar(&self) -> Self {
        let lbl = self.label();
        let origin = match lbl {
            Label::Secret => self.secret_origin().map(str::to_string),
            Label::Declassified => self.any_origin().map(str::to_string),
            Label::Public => None,
        };
        let (fn_refs, closures, is_narrowed) = self.collect_collapsed_meta();
        Self {
            kind: FlowKind::Scalar(lbl, origin),
            fn_refs,
            closures,
            mask_id: match &self.kind {
                FlowKind::Scalar(..) => self.mask_id.clone(),
                _ => None,
            },
            is_known_zero: self.is_known_zero,
            is_known_constant: self.is_known_constant,
            is_verified_generator: self.is_verified_generator,
            is_narrowed: lbl == Label::Secret && (self.is_narrowed || is_narrowed),
        }
    }

    pub(super) fn collect_collapsed_meta(&self) -> (BTreeSet<String>, BTreeSet<usize>, bool) {
        let mut fns = self.fn_refs.clone();
        let mut cls = self.closures.clone();
        let mut nar = self.is_narrowed;
        match &self.kind {
            FlowKind::Scalar(..) => {}
            FlowKind::Tuple(elems) => {
                for el in elems {
                    let (ef, ec, en) = el.collect_collapsed_meta();
                    fns.extend(ef);
                    cls.extend(ec);
                    nar |= en;
                }
            }
            FlowKind::Record(fields) => {
                for fv in fields.values() {
                    let (ef, ec, en) = fv.collect_collapsed_meta();
                    fns.extend(ef);
                    cls.extend(ec);
                    nar |= en;
                }
            }
        }
        (fns, cls, nar)
    }

    pub(super) fn has_callable(&self) -> bool {
        !self.fn_refs.is_empty() || !self.closures.is_empty()
    }

    pub(super) fn any_mask_id_in_tree(&self, out: &mut BTreeSet<String>) {
        if let Some(m) = &self.mask_id {
            out.insert(m.clone());
        }
        match &self.kind {
            FlowKind::Scalar(..) => {}
            FlowKind::Tuple(elems) => {
                for el in elems {
                    el.any_mask_id_in_tree(out);
                }
            }
            FlowKind::Record(fields) => {
                for fv in fields.values() {
                    fv.any_mask_id_in_tree(out);
                }
            }
        }
    }

    pub(super) fn cache_key(&self) -> LabelKey {
        match &self.kind {
            FlowKind::Scalar(lbl, _) => LabelKey::Scalar(
                *lbl,
                self.is_known_zero,
                self.is_known_constant,
                self.is_narrowed,
                self.is_verified_generator,
            ),
            FlowKind::Tuple(elems) => {
                LabelKey::Tuple(elems.iter().map(Self::cache_key).collect())
            }
            FlowKind::Record(fields) => LabelKey::Record(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.cache_key()))
                    .collect(),
            ),
        }
    }

    pub(super) fn with_label_only(&self, lbl: Label, origin: Option<String>) -> Self {
        Self {
            kind: FlowKind::Scalar(lbl, origin),
            fn_refs: self.fn_refs.clone(),
            closures: self.closures.clone(),
            mask_id: None,
            is_known_zero: false,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: lbl == Label::Secret && self.is_narrowed,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum LabelKey {
    Scalar(Label, bool, bool, bool, bool),
    Tuple(Vec<LabelKey>),
    Record(Vec<(String, LabelKey)>),
}

fn join_label(a: Label, b: Label) -> Label {
    match (a, b) {
        (Label::Secret, _) | (_, Label::Secret) => Label::Secret,
        (Label::Declassified, _) | (_, Label::Declassified) => Label::Declassified,
        (Label::Public, Label::Public) => Label::Public,
    }
}

pub(super) fn join_pc(pc: PcState<'_>, cond_val: &FlowVal, cond_expr: &Expr, env: &ScopeEnv) -> OwnedPc {
    if pc.is_secret() {
        return OwnedPc {
            label: Label::Secret,
            origin: pc.origin.map(str::to_string),
        };
    }
    if cond_val.label() == Label::Secret {
        let origin = cond_val
            .secret_origin()
            .map(str::to_string)
            .or_else(|| primary_secret_var(cond_expr, env));
        return OwnedPc {
            label: Label::Secret,
            origin,
        };
    }
    OwnedPc {
        label: Label::Public,
        origin: None,
    }
}

pub(super) fn join_owned_pc(a: &OwnedPc, b: &OwnedPc) -> OwnedPc {
    if a.label == Label::Secret {
        OwnedPc {
            label: Label::Secret,
            origin: a.origin.clone().or_else(|| b.origin.clone()),
        }
    } else if b.label == Label::Secret {
        OwnedPc {
            label: Label::Secret,
            origin: b.origin.clone(),
        }
    } else {
        OwnedPc {
            label: Label::Public,
            origin: None,
        }
    }
}

pub(super) fn join_opt_pc(existing: Option<&OwnedPc>, next: &OwnedPc) -> OwnedPc {
    match existing {
        Some(prev) => join_owned_pc(prev, next),
        None => next.clone(),
    }
}

pub(super) fn merge_env(target: &mut ScopeEnv, branch: &ScopeEnv) {
    for (k, v) in &branch.labels {
        let merged = match target.labels.get(k) {
            Some(existing) => FlowVal::join(existing, v),
            None => v.clone(),
        };
        target.labels.insert(k.clone(), merged);
    }
    target
        .spent_masks
        .extend(branch.spent_masks.iter().cloned());
    target
        .known_zero
        .retain(|z| branch.known_zero.contains(z));
    target
        .locally_bound
        .extend(branch.locally_bound.iter().cloned());
    target
        .group_owners
        .retain(|g| branch.group_owners.contains(g));
    target
        .group_generators
        .retain(|g| branch.group_generators.contains(g));
    target
        .trusted_crypto_owners
        .retain(|t| branch.trusted_crypto_owners.contains(t));
    target
        .pk_crypto_owners
        .retain(|t| branch.pk_crypto_owners.contains(t));
    target
        .closures
        .retain(|k, v| branch.closures.get(k) == Some(v));
}

pub(super) fn retarget_secret_origin(val: &FlowVal, origin: Option<&str>) -> FlowVal {
    let kind = match &val.kind {
        FlowKind::Scalar(Label::Secret, orig) => {
            FlowKind::Scalar(Label::Secret, origin.map(str::to_string).or_else(|| orig.clone()))
        }
        FlowKind::Tuple(elems) => FlowKind::Tuple(
            elems
                .iter()
                .map(|el| retarget_secret_origin(el, origin))
                .collect(),
        ),
        FlowKind::Record(fields) => FlowKind::Record(
            fields
                .iter()
                .map(|(k, v)| (k.clone(), retarget_secret_origin(v, origin)))
                .collect(),
        ),
        other => other.clone(),
    };
    FlowVal {
        kind,
        ..val.clone()
    }
}

pub(super) fn pick_span(primary: Span, fallback: Span) -> Span {
    if primary != Span::default() {
        primary
    } else {
        fallback
    }
}
