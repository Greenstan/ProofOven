//! Central attribute registry and static validator (Spec 14 J.7-4, DCL-02, DCL-03, G11).
//!
//! Single source of truth for all ProofOven attributes (`@name(...)` and normalized
//! `[name(...)]`), their allowed declaration targets, typed argument schemas, and
//! activation status (Active / Reserved for Phase 11 / Deprecated).

use std::collections::BTreeSet;
use std::ops::BitOr;

use proofoven_syntax::lexer::{tokenize, TokenKind};
use proofoven_syntax::{Attr, BinOp, CallArg, Expr, Span, Spanned, TopDecl, UnaryOp};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::types::TypedIr;

// ---------------------------------------------------------------------------
// Attribute target bitflags
// ---------------------------------------------------------------------------

/// Bitflags representing declaration/syntax positions where an attribute may appear.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AttrTarget(u32);

impl AttrTarget {
    pub const EMPTY: Self = Self(0);
    pub const FILE: Self = Self(1 << 0);
    pub const FN: Self = Self(1 << 1);
    pub const SCHEME: Self = Self(1 << 2);
    pub const PROTOCOL: Self = Self(1 << 3);
    pub const FUNCTIONALITY: Self = Self(1 << 4);
    pub const MODULE: Self = Self(1 << 5);
    pub const THEOREM: Self = Self(1 << 6);
    pub const LEMMA: Self = Self(1 << 7);
    pub const SBOX: Self = Self(1 << 8);
    pub const ZK_TX: Self = Self(1 << 9);
    pub const STRUCT: Self = Self(1 << 10);
    pub const ENUM: Self = Self(1 << 11);
    pub const ALGEBRA: Self = Self(1 << 12);
    pub const CONST: Self = Self(1 << 13);
    pub const STMT: Self = Self(1 << 14);
    pub const GAME: Self = Self(1 << 15);
    pub const ORACLE: Self = Self(1 << 16);
    pub const STUB: Self = Self(1 << 17);
    pub const ASSUMPTION: Self = Self(1 << 18);
    pub const REDUCTION: Self = Self(1 << 19);
    pub const SIMULATOR: Self = Self(1 << 20);
    pub const SCENARIO: Self = Self(1 << 21);
    pub const IMPL: Self = Self(1 << 22);
    pub const DETECTOR: Self = Self(1 << 23);
    pub const ATTACK_MODEL: Self = Self(1 << 24);
    pub const TEST: Self = Self(1 << 25);
    pub const PROPERTY: Self = Self(1 << 26);
    pub const BENCH: Self = Self(1 << 27);
    pub const SKETCH: Self = Self(1 << 28);
    pub const ANY: Self = Self(u32::MAX);

    pub const fn or(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    pub const fn bits(self) -> u32 {
        self.0
    }

    pub fn describe(self) -> String {
        if self.0 == Self::ANY.0 {
            return "any declaration".to_string();
        }
        const NAMES: &[(AttrTarget, &str)] = &[
            (AttrTarget::FILE, "file"),
            (AttrTarget::FN, "fn"),
            (AttrTarget::SCHEME, "scheme"),
            (AttrTarget::PROTOCOL, "protocol"),
            (AttrTarget::FUNCTIONALITY, "functionality"),
            (AttrTarget::MODULE, "module"),
            (AttrTarget::THEOREM, "theorem"),
            (AttrTarget::LEMMA, "lemma"),
            (AttrTarget::SBOX, "sbox"),
            (AttrTarget::ZK_TX, "zk_tx"),
            (AttrTarget::STRUCT, "struct"),
            (AttrTarget::ENUM, "enum"),
            (AttrTarget::ALGEBRA, "algebra"),
            (AttrTarget::CONST, "const"),
            (AttrTarget::STMT, "stmt"),
            (AttrTarget::GAME, "game"),
            (AttrTarget::ORACLE, "oracle"),
            (AttrTarget::STUB, "stub"),
            (AttrTarget::ASSUMPTION, "assumption"),
            (AttrTarget::REDUCTION, "reduction"),
            (AttrTarget::SIMULATOR, "simulator"),
            (AttrTarget::SCENARIO, "scenario"),
            (AttrTarget::IMPL, "impl"),
            (AttrTarget::DETECTOR, "detector"),
            (AttrTarget::ATTACK_MODEL, "attack_model"),
            (AttrTarget::TEST, "test"),
            (AttrTarget::PROPERTY, "property"),
            (AttrTarget::BENCH, "bench"),
            (AttrTarget::SKETCH, "sketch"),
        ];
        let parts: Vec<&str> = NAMES
            .iter()
            .filter(|(bit, _)| self.contains(*bit))
            .map(|(_, name)| *name)
            .collect();
        if parts.is_empty() {
            "none".to_string()
        } else {
            parts.join(", ")
        }
    }
}

impl BitOr for AttrTarget {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        Self(self.0 | rhs.0)
    }
}

// ---------------------------------------------------------------------------
// Attribute lifecycle status & argument schemas
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AttrStatus {
    Active,
    Reserved { step: &'static str },
    Deprecated,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AttrArgSchema {
    /// Must have zero arguments (`@constant_time`, `@one_way`, `@no_auto_test`, ...).
    NoArgs,
    /// One or more positional tags from `ALLOWED_ALLOW_TAGS` (`@allow(legacy_primitive)`).
    AllowTags,
    /// Single positional backend target in `cpu | gpu | auto | simd` (`@device(gpu)`).
    DeviceTarget,
    /// Named LaTeX rendering options (`fig`, `style`, `caption`, `label`, `title`, `scale`).
    LatexOptions,
    /// Optional single positive integer (`@max_concurrency(256)` or `@max_concurrency`).
    OptionalPositiveInt,
    /// Single non-negative 64-bit integer (`[seed = 0xC0FFEE]`).
    NonNegativeInt,
    /// Single expression argument (`expected_iters(n)`).
    SingleExpr,
    /// Phase 11 `@roles(msg = "pt", ct = ["c1", "c2"], ...)`: named args with Str or List[Str].
    Roles,
    /// Phase 11 `@correctness(delta = <exact positive rational>)`.
    CorrectnessDelta,
    /// Phase 11 `@auto_test(trials = <Int > 0>)`.
    AutoTestTrials,
    /// Phase 11 `@inverse(<fn ident>)`: single positional identifier argument.
    SingleIdent,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AttrSpec {
    pub name: &'static str,
    pub targets: AttrTarget,
    pub status: AttrStatus,
    pub arg_schema: AttrArgSchema,
    pub summary: &'static str,
}

/// Closed set of valid `@allow(...)` suppression tags (DCL-02, Spec 13 §3.3).
pub const ALLOWED_ALLOW_TAGS: &[&str] = &[
    "broken_primitive",
    "broken_primitives",
    "legacy_primitive",
    "legacy_primitives",
    "abadi_needham",
    "W_AN_ENC_WITHOUT_MAC",
    "W_AN_MISSING_IDENTITY",
    "W_AN_MISSING_FRESHNESS",
    "cbcmac_varlen",
    "W_CBCMAC_VARLEN",
    "unused_assumption",
    "admit",
    "two_time_pad",
    // Reserved Phase 11 Step 2 suppression tag:
    "scheme_missing_inverse",
];

/// Valid `@device(...)` backend identifiers.
pub const ALLOWED_DEVICE_TARGETS: &[&str] = &["cpu", "gpu", "auto", "simd"];

/// Valid `@latex(...)` named option keys.
pub const ALLOWED_LATEX_KEYS: &[&str] = &["fig", "style", "caption", "label", "title", "scale"];

/// Valid `@roles(...)` role names (Spec 13 §3.3 / §6.2).
pub const ALLOWED_ROLE_KEYS: &[&str] = &[
    "msg", "key", "ct", "pk", "sk", "sig", "tag", "nonce", "aad", "iv", "ss", "pad",
];

/// Central registry of all recognized ProofOven attributes.
pub const ATTR_REGISTRY: &[AttrSpec] = &[
    // -- Constant-time & secret annotations --
    AttrSpec {
        name: "constant_time",
        targets: AttrTarget::FN.or(AttrTarget::SBOX),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Enforce constant-time static analysis (no secret-dependent branches, indexing, or variable-time ops).",
    },
    AttrSpec {
        name: "ct",
        targets: AttrTarget::FN.or(AttrTarget::SBOX),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Shorthand alias for @constant_time.",
    },
    AttrSpec {
        name: "secret",
        targets: AttrTarget::FN
            .or(AttrTarget::SBOX)
            .or(AttrTarget::CONST)
            .or(AttrTarget::STRUCT),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Mark a function's return value or declaration as secret-tainted for constant-time analysis.",
    },
    // -- Diagnostic suppression --
    AttrSpec {
        name: "allow",
        targets: AttrTarget::ANY,
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::AllowTags,
        summary: "Suppress a specific diagnostic family using a tag from the closed allow-tag set.",
    },
    // -- Execution placement --
    AttrSpec {
        name: "device",
        targets: AttrTarget::FN
            .or(AttrTarget::SCHEME)
            .or(AttrTarget::ALGEBRA)
            .or(AttrTarget::PROTOCOL)
            .or(AttrTarget::MODULE)
            .or(AttrTarget::BENCH),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::DeviceTarget,
        summary: "Execution device placement hint (cpu, gpu, auto, simd); stripped from proof-pure IR.",
    },
    // -- LaTeX paper export --
    AttrSpec {
        name: "latex",
        targets: AttrTarget::PROTOCOL
            .or(AttrTarget::FUNCTIONALITY)
            .or(AttrTarget::SCHEME)
            .or(AttrTarget::MODULE)
            .or(AttrTarget::THEOREM)
            .or(AttrTarget::LEMMA)
            .or(AttrTarget::FN)
            .or(AttrTarget::GAME)
            .or(AttrTarget::ALGEBRA)
            .or(AttrTarget::ZK_TX)
            .or(AttrTarget::SBOX),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::LatexOptions,
        summary: "Configure LaTeX figure label and rendering style (e.g. fig = \"...\", style = \"cryptocode\").",
    },
    // -- ZK circuit detectors --
    AttrSpec {
        name: "circuit",
        targets: AttrTarget::FN
            .or(AttrTarget::PROTOCOL)
            .or(AttrTarget::ZK_TX)
            .or(AttrTarget::SCHEME),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Mark a function or protocol as an arithmetic ZK constraint circuit for under-constraint analysis.",
    },
    AttrSpec {
        name: "zk",
        targets: AttrTarget::FN.or(AttrTarget::PROTOCOL).or(AttrTarget::ZK_TX),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Alias for @circuit (ZK constraint system marker).",
    },
    AttrSpec {
        name: "zk_circuit",
        targets: AttrTarget::FN.or(AttrTarget::PROTOCOL).or(AttrTarget::ZK_TX),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Alias for @circuit (ZK constraint system marker).",
    },
    AttrSpec {
        name: "r1cs",
        targets: AttrTarget::FN.or(AttrTarget::PROTOCOL).or(AttrTarget::ZK_TX),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Mark a circuit as an R1CS constraint system.",
    },
    AttrSpec {
        name: "plonk",
        targets: AttrTarget::FN.or(AttrTarget::PROTOCOL).or(AttrTarget::ZK_TX),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Mark a circuit as a PLONK constraint system.",
    },
    // -- Concurrent ROS protocol detectors --
    AttrSpec {
        name: "max_concurrency",
        targets: AttrTarget::PROTOCOL.or(AttrTarget::FUNCTIONALITY),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::OptionalPositiveInt,
        summary: "Declare the maximum number of concurrent sessions for ROS attack detection.",
    },
    AttrSpec {
        name: "concurrency",
        targets: AttrTarget::PROTOCOL.or(AttrTarget::FUNCTIONALITY),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::OptionalPositiveInt,
        summary: "Alias for @max_concurrency.",
    },
    AttrSpec {
        name: "parallel_sessions",
        targets: AttrTarget::PROTOCOL.or(AttrTarget::FUNCTIONALITY),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::OptionalPositiveInt,
        summary: "Alias for @max_concurrency.",
    },
    AttrSpec {
        name: "concurrent",
        targets: AttrTarget::PROTOCOL.or(AttrTarget::FUNCTIONALITY),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Mark a protocol as permitting unbounded concurrent sessions (for ROS detection).",
    },
    AttrSpec {
        name: "ros_exposed",
        targets: AttrTarget::PROTOCOL.or(AttrTarget::FUNCTIONALITY),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Alias for @concurrent (explicitly marks protocol as ROS-exposed).",
    },
    AttrSpec {
        name: "sequential",
        targets: AttrTarget::PROTOCOL.or(AttrTarget::FUNCTIONALITY),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Mark a protocol as strictly sequential (single session at a time).",
    },
    AttrSpec {
        name: "single_session",
        targets: AttrTarget::PROTOCOL.or(AttrTarget::FUNCTIONALITY),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Alias for @sequential.",
    },
    // -- Loop cost bound annotation (used inline on `while` statements) --
    AttrSpec {
        name: "expected_iters",
        targets: AttrTarget::STMT,
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::SingleExpr,
        summary: "Declare the expected iteration bound on a while-loop (`while cond @ expected_iters(n):`).",
    },
    // -- Symmetric S-box analysis tags --
    AttrSpec {
        name: "ddt",
        targets: AttrTarget::SBOX.or(AttrTarget::FN),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Request Differential Distribution Table (DDT) analysis on an S-box.",
    },
    AttrSpec {
        name: "lat",
        targets: AttrTarget::SBOX.or(AttrTarget::FN),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Request Linear Approximation Table (LAT) analysis on an S-box.",
    },
    // -- Scenario deterministic seed bracket option --
    AttrSpec {
        name: "seed",
        targets: AttrTarget::SCENARIO,
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NonNegativeInt,
        summary: "Deterministic RNG seed for a scenario (`[seed = 0xC0FFEE]`).",
    },
    // -- Phase 11 Scheme Attributes (Active in Wave 4 Steps 2-3; @inverse reserved until Step 5) --
    AttrSpec {
        name: "one_way",
        targets: AttrTarget::SCHEME.or(AttrTarget::FN),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Mark a scheme or function as intentionally one-way (suppresses missing-inverse warnings and forbids ^-1).",
    },
    AttrSpec {
        name: "roles",
        targets: AttrTarget::FN,
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::Roles,
        summary: "Explicitly bind parameter/output roles for scheme correctness testing (e.g. @roles(msg = \"pt\", ct = [\"c1\", \"c2\"])).",
    },
    AttrSpec {
        name: "correctness",
        targets: AttrTarget::SCHEME,
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::CorrectnessDelta,
        summary: "Declare a probabilistic decryption failure bound delta as an exact rational in (0, 1) (e.g. @correctness(delta = 2^-128)).",
    },
    AttrSpec {
        name: "auto_test",
        targets: AttrTarget::SCHEME,
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::AutoTestTrials,
        summary: "Override the trial count for auto-generated scheme correctness properties (e.g. @auto_test(trials = 1000)).",
    },
    AttrSpec {
        name: "no_auto_test",
        targets: AttrTarget::SCHEME,
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Disable auto-generated scheme correctness properties for this scheme.",
    },
    AttrSpec {
        name: "inverse",
        targets: AttrTarget::FN,
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::SingleIdent,
        summary: "Register this free function as the explicit inverse of another function (e.g. @inverse(enc)).",
    },
];

// ---------------------------------------------------------------------------
// Shared lookup & normalized attribute helpers (DCL-03)
// ---------------------------------------------------------------------------

pub fn all_attrs() -> &'static [AttrSpec] {
    ATTR_REGISTRY
}

pub fn lookup_attr(name: &str) -> Option<&'static AttrSpec> {
    ATTR_REGISTRY.iter().find(|spec| spec.name == name)
}

pub fn is_valid_allow_tag(tag: &str) -> bool {
    ALLOWED_ALLOW_TAGS.contains(&tag)
}

/// Shared attribute lookup by normalized name (`@name` or `[name]`).
pub fn has_attr(attrs: &[Attr], name: &str) -> bool {
    attrs.iter().any(|a| a.name == name)
}

/// Shared constant-time attribute check (DCL-03): ONLY normalized `@constant_time`,
/// `@ct`, `[constant_time]`, `[ct]` match — NEVER arbitrary `@foo(constant_time)`.
pub fn has_ct_attr(attrs: &[Attr]) -> bool {
    has_attr(attrs, "constant_time") || has_attr(attrs, "ct")
}

/// Shared secret-return attribute check: ONLY normalized `@secret` / `[secret]`.
pub fn has_secret_attr(attrs: &[Attr]) -> bool {
    has_attr(attrs, "secret")
}

// ---------------------------------------------------------------------------
// Public static validator entry point
// ---------------------------------------------------------------------------

/// Validate all attributes across declarations and file-level `@allow(...)` headers.
pub fn check_attributes(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut seen_spans: BTreeSet<(usize, usize)> = BTreeSet::new();

    for decl in decls {
        let Some((attrs, target, target_label)) = decl_attrs_and_target(&decl.node) else {
            continue;
        };
        for attr in attrs {
            seen_spans.insert((attr.span.start, attr.span.end));
            validate_attr(attr, target, target_label, diags);
        }
    }

    // Validate leading `@allow(...)` / `[allow(...)]` attributes that precede AST nodes
    // without an `attrs` field (`level`, `import`, `const`, `field`, `secparam`, `type`).
    validate_unattached_allow_attrs(&ir.ast.source, &seen_spans, diags);
}

fn decl_attrs_and_target(decl: &TopDecl) -> Option<(&[Attr], AttrTarget, &'static str)> {
    match decl {
        TopDecl::Level(_)
        | TopDecl::Import(_)
        | TopDecl::SecParam { .. }
        | TopDecl::Const { .. }
        | TopDecl::TypeAlias { .. }
        | TopDecl::Refine { .. }
        | TopDecl::Stmt(_) => None,
        TopDecl::Module { attrs, .. } => Some((attrs, AttrTarget::MODULE, "module")),
        TopDecl::Struct { attrs, .. } => Some((attrs, AttrTarget::STRUCT, "struct")),
        TopDecl::Enum { attrs, .. } => Some((attrs, AttrTarget::ENUM, "enum")),
        TopDecl::Algebra { attrs, .. } => Some((attrs, AttrTarget::ALGEBRA, "algebra")),
        TopDecl::SBox { attrs, .. } => Some((attrs, AttrTarget::SBOX, "sbox")),
        TopDecl::Scheme { attrs, .. } => Some((attrs, AttrTarget::SCHEME, "scheme")),
        TopDecl::SchemeAlias { attrs, .. } => Some((attrs, AttrTarget::FN, "scheme member")),
        TopDecl::Impl { attrs, .. } => Some((attrs, AttrTarget::IMPL, "impl")),
        TopDecl::Stub { attrs, .. } => Some((attrs, AttrTarget::STUB, "stub")),
        TopDecl::Oracle { attrs, .. } => Some((attrs, AttrTarget::ORACLE, "oracle")),
        TopDecl::Assumption { attrs, .. } => Some((attrs, AttrTarget::ASSUMPTION, "assumption")),
        TopDecl::Reduction { attrs, .. } => Some((attrs, AttrTarget::REDUCTION, "reduction")),
        TopDecl::Functionality { attrs, .. } => {
            Some((attrs, AttrTarget::FUNCTIONALITY, "functionality"))
        }
        TopDecl::Protocol { attrs, .. } => Some((attrs, AttrTarget::PROTOCOL, "protocol")),
        TopDecl::ZkTx { attrs, .. } => Some((attrs, AttrTarget::ZK_TX, "zk_tx")),
        TopDecl::Game { attrs, .. } => Some((attrs, AttrTarget::GAME, "game")),
        TopDecl::Simulator { attrs, .. } => Some((attrs, AttrTarget::SIMULATOR, "simulator")),
        TopDecl::Scenario { attrs, .. } => Some((attrs, AttrTarget::SCENARIO, "scenario")),
        TopDecl::Detector { attrs, .. } => Some((attrs, AttrTarget::DETECTOR, "detector")),
        TopDecl::AttackModel { attrs, .. } => {
            Some((attrs, AttrTarget::ATTACK_MODEL, "attack_model"))
        }
        TopDecl::Test { attrs, .. } => Some((attrs, AttrTarget::TEST, "test")),
        TopDecl::Property { attrs, .. } => Some((attrs, AttrTarget::PROPERTY, "property")),
        TopDecl::Bench { attrs, .. } => Some((attrs, AttrTarget::BENCH, "bench")),
        TopDecl::Fn { attrs, .. } => Some((attrs, AttrTarget::FN, "fn")),
        TopDecl::Sketch { attrs, .. } => Some((attrs, AttrTarget::SKETCH, "sketch")),
        TopDecl::Lemma { attrs, .. } => Some((attrs, AttrTarget::LEMMA, "lemma")),
        TopDecl::Theorem { attrs, .. } => Some((attrs, AttrTarget::THEOREM, "theorem")),
    }
}

fn validate_attr(
    attr: &Attr,
    target: AttrTarget,
    target_label: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(spec) = lookup_attr(&attr.name) else {
        let mut diag = DiagnosticEnvelope::error(
            "E_UNKNOWN_ATTR",
            OvenVerdict::Raw,
            attr.span,
            format!("unknown attribute '@{}'", attr.name),
        )
        .with_cause(BurnCause::SyntaxOrTypeError);

        if let Some(suggestion) = suggest_closest(&attr.name, ATTR_REGISTRY.iter().map(|s| s.name))
        {
            diag = diag.with_repair(format!("Did you mean '@{suggestion}'?"));
        } else {
            let names: Vec<&str> = ATTR_REGISTRY.iter().map(|s| s.name).collect();
            diag = diag.with_repair(format!(
                "Remove '@{}' or use a registered attribute ({}).",
                attr.name,
                names.join(", ")
            ));
        }
        diags.push(diag);
        return;
    };

    if !spec.targets.contains(target) {
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_TARGET",
                OvenVerdict::Raw,
                attr.span,
                format!(
                    "attribute '@{}' is not valid on a `{}` declaration (allowed targets: {})",
                    spec.name,
                    target_label,
                    spec.targets.describe()
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Move '@{}' onto one of: {}.",
                spec.name,
                spec.targets.describe()
            )),
        );
        return;
    }

    // Validate argument schema BEFORE checking Reserved status so malformed reserved
    // attributes (e.g. `@auto_test(trials = 0)`, `@correctness(delta = 0.01)`) report
    // `E_ATTR_INVALID_ARG` rather than `E_UNIMPLEMENTED_ATTR`.
    if !validate_attr_args(spec, attr, diags) {
        return;
    }

    match spec.status {
        AttrStatus::Active => {}
        AttrStatus::Reserved { step } => {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_UNIMPLEMENTED_ATTR",
                    OvenVerdict::Underbaked,
                    attr.span,
                    format!(
                        "attribute '@{}' is recognized and reserved for {}, and is not yet active",
                        spec.name, step
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Remove '@{}' until {} lands.",
                    spec.name, step
                )),
            );
        }
        AttrStatus::Deprecated => {
            // No attributes currently carry `AttrStatus::Deprecated`; when one is
            // deprecated, register its warning code in `diag_registry.rs` first.
        }
    }
}

fn validate_attr_args(
    spec: &AttrSpec,
    attr: &Attr,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> bool {
    match spec.arg_schema {
        AttrArgSchema::NoArgs => {
            if !attr.args.is_empty() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' takes no arguments, found {}",
                            spec.name,
                            attr.args.len()
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Write '@{}' without arguments.", spec.name)),
                );
                return false;
            }
            true
        }
        AttrArgSchema::AllowTags => validate_allow_args(&attr.args, attr.span, diags),
        AttrArgSchema::DeviceTarget => {
            if attr.args.len() != 1 || attr.args[0].name.is_some() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@device' expects exactly 1 positional target argument ({})",
                            ALLOWED_DEVICE_TARGETS.join(" | ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use one of: @device(cpu), @device(gpu), @device(auto), @device(simd)."),
                );
                return false;
            }
            let arg = &attr.args[0];
            let target_str = match &arg.value.node {
                Expr::Ident(s) | Expr::Str(s) => Some(s.as_str()),
                _ => None,
            };
            match target_str {
                Some(s)
                    if ALLOWED_DEVICE_TARGETS
                        .iter()
                        .any(|allowed| allowed.eq_ignore_ascii_case(s)) =>
                {
                    true
                }
                Some(bad) => {
                    let mut diag = DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        arg.value.span,
                        format!(
                            "invalid @device target '{bad}'; expected one of: {}",
                            ALLOWED_DEVICE_TARGETS.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError);
                    if let Some(sugg) =
                        suggest_closest(&bad.to_ascii_lowercase(), ALLOWED_DEVICE_TARGETS.iter().copied())
                    {
                        diag = diag.with_repair(format!("Did you mean '@device({sugg})'?"));
                    } else {
                        diag = diag.with_repair(format!(
                            "Use one of: {}.",
                            ALLOWED_DEVICE_TARGETS.join(", ")
                        ));
                    }
                    diags.push(diag);
                    false
                }
                None => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!(
                                "invalid @device argument; expected identifier or string in ({})",
                                ALLOWED_DEVICE_TARGETS.join(" | ")
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Use one of: @device(cpu), @device(gpu), @device(auto), @device(simd)."),
                    );
                    false
                }
            }
        }
        AttrArgSchema::LatexOptions => {
            let mut ok = true;
            let mut seen_keys = BTreeSet::new();
            for arg in &attr.args {
                let Some(key) = arg.name.as_deref() else {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!(
                                "@latex expects named arguments ({}), found positional argument",
                                ALLOWED_LATEX_KEYS.join(", ")
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Example: @latex(fig = \"fig:my-proto\", style = \"cryptocode\")."),
                    );
                    ok = false;
                    continue;
                };
                if !ALLOWED_LATEX_KEYS.contains(&key) {
                    let mut diag = DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        arg.value.span,
                        format!(
                            "unknown @latex option '{key}'; allowed options: {}",
                            ALLOWED_LATEX_KEYS.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError);
                    if let Some(sugg) = suggest_closest(key, ALLOWED_LATEX_KEYS.iter().copied()) {
                        diag = diag.with_repair(format!("Did you mean '{sugg} = ...'?"));
                    }
                    diags.push(diag);
                    ok = false;
                    continue;
                }
                if !seen_keys.insert(key.to_string()) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!("duplicate @latex option '{key}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                    ok = false;
                    continue;
                }
                let val_ok = matches!(&arg.value.node, Expr::Str(_) | Expr::Ident(_));
                if !val_ok {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!("@latex option '{key}' expects a string value"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!("Pass a string literal, e.g. @latex({key} = \"...\").")),
                    );
                    ok = false;
                }
            }
            ok
        }
        AttrArgSchema::OptionalPositiveInt => {
            if attr.args.is_empty() {
                return true;
            }
            if attr.args.len() != 1 || attr.args[0].name.is_some() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' expects 0 or 1 positive integer argument",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Example: @{}(256).", spec.name)),
                );
                return false;
            }
            match attr.args[0].value.node {
                Expr::Int(v) if v > 0 => true,
                _ => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            attr.args[0].value.span,
                            format!(
                                "attribute '@{}' argument must be a positive integer (> 0)",
                                spec.name
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!("Pass an integer > 0, e.g. @{}(1) or @{}(256).", spec.name, spec.name)),
                    );
                    false
                }
            }
        }
        AttrArgSchema::NonNegativeInt => {
            if attr.args.len() != 1 || attr.args[0].name.is_some() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' expects a single non-negative 64-bit integer argument",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Example: [{} = 0xC0FFEE].", spec.name)),
                );
                return false;
            }
            let valid = match &attr.args[0].value.node {
                Expr::Int(v) => *v >= 0 && u64::try_from(*v).is_ok(),
                Expr::BigInt(s) => {
                    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                        u64::from_str_radix(hex, 16).is_ok()
                    } else {
                        s.parse::<u64>().is_ok()
                    }
                }
                _ => false,
            };
            if !valid {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.args[0].value.span,
                        format!(
                            "attribute '@{}' argument must be a non-negative 64-bit integer",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Example: [{} = 0xC0FFEE].", spec.name)),
                );
                return false;
            }
            true
        }
        AttrArgSchema::SingleExpr => {
            if attr.args.len() != 1 || attr.args[0].name.is_some() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' expects exactly 1 positional expression argument",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
                return false;
            }
            true
        }
        AttrArgSchema::Roles => {
            if attr.args.is_empty() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        "@roles requires at least one named role binding (e.g. msg = \"pt\", ct = [\"c1\", \"c2\"])",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Specify one or more of: {}.",
                        ALLOWED_ROLE_KEYS.join(", ")
                    )),
                );
                return false;
            }
            let mut ok = true;
            let mut seen_keys = BTreeSet::new();
            for arg in &attr.args {
                let Some(key) = arg.name.as_deref() else {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            "@roles arguments must be named (e.g. msg = \"pt\", key = \"k\", ct = [\"c1\", \"c2\"])",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                    ok = false;
                    continue;
                };
                if !ALLOWED_ROLE_KEYS.contains(&key) {
                    let mut diag = DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        arg.value.span,
                        format!(
                            "unknown @roles key '{key}'; allowed roles: {}",
                            ALLOWED_ROLE_KEYS.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError);
                    if let Some(sugg) = suggest_closest(key, ALLOWED_ROLE_KEYS.iter().copied()) {
                        diag = diag.with_repair(format!("Did you mean '{sugg} = ...'?"));
                    }
                    diags.push(diag);
                    ok = false;
                    continue;
                }
                if !seen_keys.insert(key.to_string()) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!("duplicate @roles binding '{key}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                    ok = false;
                    continue;
                }
                let value_valid = match &arg.value.node {
                    Expr::Str(s) => !s.is_empty(),
                    Expr::List(elems) => {
                        !elems.is_empty()
                            && elems
                                .iter()
                                .all(|e| matches!(&e.node, Expr::Str(s) if !s.is_empty()))
                    }
                    _ => false,
                };
                if !value_valid {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            arg.value.span,
                            format!(
                                "@roles binding '{key}' must be a non-empty string or non-empty list of strings"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Example: @roles({key} = \"param\") or @roles({key} = [\"p1\", \"p2\"])."
                        )),
                    );
                    ok = false;
                }
            }
            ok
        }
        AttrArgSchema::CorrectnessDelta => {
            if attr.args.len() != 1 || attr.args[0].name.as_deref() != Some("delta") {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        "@correctness expects a single named argument `delta = <exact positive rational>`",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Example: @correctness(delta = 2^-128) or @correctness(delta = 1 / 1024)."),
                );
                return false;
            }
            let val = &attr.args[0].value;
            match eval_positive_rational(&val.node) {
                Ok(rat) if rat.is_strictly_less_than_one() => true,
                Ok(_) => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            val.span,
                            "invalid @correctness(delta = ...) value: failure probability delta must be strictly less than 1 (0 < delta < 1)",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Provide an exact probability strictly in (0, 1) such as `2^-128` or `1 / 1024`.",
                        ),
                    );
                    false
                }
                Err(reason) => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            val.span,
                            format!("invalid @correctness(delta = ...) value: {reason}"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Provide an exact rational in (0, 1) such as `2^-128` or `1 / 1024` (never a float).",
                        ),
                    );
                    false
                }
            }
        }
        AttrArgSchema::AutoTestTrials => {
            if attr.args.len() != 1 || attr.args[0].name.as_deref() != Some("trials") {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        "@auto_test expects a single named argument `trials = <Int > 0>`",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Example: @auto_test(trials = 1000)."),
                );
                return false;
            }
            let val = &attr.args[0].value;
            match val.node {
                Expr::Int(n) if n > 0 => true,
                _ => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ATTR_INVALID_ARG",
                            OvenVerdict::Raw,
                            val.span,
                            "@auto_test(trials = ...) requires an integer strictly greater than 0",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Pass a positive integer, e.g. @auto_test(trials = 1000)."),
                    );
                    false
                }
            }
        }
        AttrArgSchema::SingleIdent => {
            if attr.args.len() != 1
                || attr.args[0].name.is_some()
                || !matches!(&attr.args[0].value.node, Expr::Ident(_))
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        attr.span,
                        format!(
                            "attribute '@{}' expects exactly 1 positional function identifier argument",
                            spec.name
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Example: @{}(enc).", spec.name)),
                );
                return false;
            }
            true
        }
    }
}

fn validate_allow_args(
    args: &[CallArg],
    attr_span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> bool {
    if args.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_ARG",
                OvenVerdict::Raw,
                attr_span,
                "@allow(...) requires at least one allow tag",
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Use one of: {}.",
                ALLOWED_ALLOW_TAGS.join(", ")
            )),
        );
        return false;
    }
    let mut ok = true;
    for arg in args {
        if arg.name.is_some() {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_ATTR_INVALID_ARG",
                    OvenVerdict::Raw,
                    arg.value.span,
                    "@allow(...) takes positional tag names, not named arguments",
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair("Example: @allow(legacy_primitive)."),
            );
            ok = false;
            continue;
        }
        match &arg.value.node {
            Expr::Ident(tag) | Expr::Str(tag) => {
                if !is_valid_allow_tag(tag) {
                    emit_unknown_allow_tag(tag, arg.value.span, diags);
                    ok = false;
                }
            }
            _ => {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ATTR_INVALID_ARG",
                        OvenVerdict::Raw,
                        arg.value.span,
                        "@allow(...) expects an identifier tag from the closed allow-tag set",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Valid tags: {}.",
                        ALLOWED_ALLOW_TAGS.join(", ")
                    )),
                );
                ok = false;
            }
        }
    }
    ok
}

fn emit_unknown_allow_tag(tag: &str, span: Span, diags: &mut Vec<DiagnosticEnvelope>) {
    let mut diag = DiagnosticEnvelope::error(
        "E_ATTR_INVALID_ARG",
        OvenVerdict::Raw,
        span,
        format!("unknown @allow tag '{tag}'"),
    )
    .with_cause(BurnCause::SyntaxOrTypeError);
    if let Some(sugg) = suggest_closest(tag, ALLOWED_ALLOW_TAGS.iter().copied()) {
        diag = diag.with_repair(format!("Did you mean '@allow({sugg})'?"));
    } else {
        diag = diag.with_repair(format!(
            "Valid @allow tags: {}.",
            ALLOWED_ALLOW_TAGS.join(", ")
        ));
    }
    diags.push(diag);
}

// ---------------------------------------------------------------------------
// File/const-level unattached `@allow(...)` / `[allow(...)]` validation
// ---------------------------------------------------------------------------

/// `TopDecl::Level`, `TopDecl::Import`, `TopDecl::Const`, `TopDecl::SecParam`, and
/// `TopDecl::TypeAlias` accept leading `@allow(...)` / `[allow(...)]` in the parser
/// without storing `attrs` on those AST variants. Validate any unattached `@allow(...)`
/// or `[allow(...)]` directly from the token stream so `@allow(does_not_exist)` is
/// never silently accepted before `level`, `import`, or `const`.
fn validate_unattached_allow_attrs(
    source: &str,
    seen_spans: &BTreeSet<(usize, usize)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if source.is_empty() {
        return;
    }
    let Ok(tokens) = tokenize(source) else {
        return;
    };

    let mut i = 0usize;
    while i < tokens.len() {
        let is_decl_boundary = i == 0
            || matches!(
                tokens[i - 1].kind,
                TokenKind::Newline
                    | TokenKind::Indent
                    | TokenKind::Dedent
                    | TokenKind::Semicolon
                    | TokenKind::RParen
                    | TokenKind::RBracket
            );

        // Form 1: `@allow(...)` or bare `@allow`
        if matches!(tokens[i].kind, TokenKind::At)
            && matches!(&tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow")
        {
            let start_span = tokens[i].span;
            if matches!(tokens.get(i + 2).map(|t| &t.kind), Some(TokenKind::LParen)) {
                if let Some(close_idx) = find_matching_delim(&tokens, i + 2, TokenKind::LParen, TokenKind::RParen) {
                    let full_span = start_span.merge(tokens[close_idx].span);
                    if !span_overlaps_seen(full_span, seen_spans) {
                        validate_allow_token_slice(&tokens[i + 3..close_idx], full_span, diags);
                    }
                    i = close_idx + 1;
                    continue;
                }
            } else {
                let full_span = start_span.merge(tokens[i + 1].span);
                if !span_overlaps_seen(full_span, seen_spans) {
                    validate_allow_token_slice(&[], full_span, diags);
                }
                i += 2;
                continue;
            }
        }

        // Form 2: `[allow(...)]` at declaration boundary
        if is_decl_boundary
            && matches!(tokens[i].kind, TokenKind::LBracket)
            && matches!(&tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow")
            && matches!(tokens.get(i + 2).map(|t| &t.kind), Some(TokenKind::LParen))
        {
            if let Some(close_paren) =
                find_matching_delim(&tokens, i + 2, TokenKind::LParen, TokenKind::RParen)
            {
                if matches!(
                    tokens.get(close_paren + 1).map(|t| &t.kind),
                    Some(TokenKind::RBracket)
                ) {
                    let bracket_span = tokens[i].span.merge(tokens[close_paren + 1].span);
                    let inner_span = tokens[i + 1].span.merge(tokens[close_paren].span);
                    if !span_overlaps_seen(bracket_span, seen_spans)
                        && !span_overlaps_seen(inner_span, seen_spans)
                        && followed_by_unattached_decl(&tokens, close_paren + 2)
                    {
                        validate_allow_token_slice(
                            &tokens[i + 3..close_paren],
                            inner_span,
                            diags,
                        );
                    }
                    i = close_paren + 2;
                    continue;
                }
            }
        }

        i += 1;
    }
}

fn followed_by_unattached_decl(tokens: &[proofoven_syntax::lexer::Token], mut idx: usize) -> bool {
    while idx < tokens.len() {
        match &tokens[idx].kind {
            TokenKind::Newline | TokenKind::Semicolon => idx += 1,
            TokenKind::Import | TokenKind::At | TokenKind::LBracket => return true,
            TokenKind::Ident(kw) => {
                return matches!(
                    kw.as_str(),
                    "level" | "const" | "field" | "secparam" | "type"
                );
            }
            _ => return false,
        }
    }
    false
}

fn find_matching_delim(
    tokens: &[proofoven_syntax::lexer::Token],
    open_idx: usize,
    open: TokenKind,
    close: TokenKind,
) -> Option<usize> {
    let open_disc = std::mem::discriminant(&open);
    let close_disc = std::mem::discriminant(&close);
    let mut depth = 0usize;
    for (offset, tok) in tokens[open_idx..].iter().enumerate() {
        let d = std::mem::discriminant(&tok.kind);
        if d == open_disc {
            depth += 1;
        } else if d == close_disc {
            depth -= 1;
            if depth == 0 {
                return Some(open_idx + offset);
            }
        }
    }
    None
}

fn span_overlaps_seen(span: Span, seen: &BTreeSet<(usize, usize)>) -> bool {
    seen.iter()
        .any(|&(s, e)| s <= span.end && span.start <= e && (s != e || span.start != span.end))
}

fn validate_allow_token_slice(
    inner: &[proofoven_syntax::lexer::Token],
    attr_span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if inner.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_ARG",
                OvenVerdict::Raw,
                attr_span,
                "@allow(...) requires at least one allow tag",
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!("Valid @allow tags: {}.", ALLOWED_ALLOW_TAGS.join(", "))),
        );
        return;
    }

    // Split by top-level commas.
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut chunks = Vec::new();
    for (idx, tok) in inner.iter().enumerate() {
        match tok.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::Comma if depth == 0 => {
                chunks.push(&inner[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < inner.len() {
        chunks.push(&inner[start..]);
    }

    for chunk in chunks {
        if chunk.len() == 1 {
            match &chunk[0].kind {
                TokenKind::Ident(tag) | TokenKind::Str(tag) => {
                    if !is_valid_allow_tag(tag) {
                        emit_unknown_allow_tag(tag, chunk[0].span, diags);
                    }
                    continue;
                }
                _ => {}
            }
        }
        let sp = chunk
            .first()
            .zip(chunk.last())
            .map(|(a, b)| a.span.merge(b.span))
            .unwrap_or(attr_span);
        diags.push(
            DiagnosticEnvelope::error(
                "E_ATTR_INVALID_ARG",
                OvenVerdict::Raw,
                sp,
                "@allow(...) expects an identifier tag from the closed allow-tag set",
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!("Valid @allow tags: {}.", ALLOWED_ALLOW_TAGS.join(", "))),
        );
    }
}

// ---------------------------------------------------------------------------
// Exact arbitrary-precision positive rational evaluator (no f64!)
// ---------------------------------------------------------------------------

const MAX_RATIONAL_EXP: u32 = 16_384;

/// Exact unsigned big integer in base 10^9 (pure safe Rust, wasm32-clean).
#[derive(Debug, Clone, PartialEq, Eq)]
struct BigNat {
    /// Little-endian base-1_000_000_000 limbs, trimmed so the top limb is non-zero.
    limbs: Vec<u32>,
}

const LIMB_BASE: u64 = 1_000_000_000;

impl BigNat {
    fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    fn one() -> Self {
        Self { limbs: vec![1] }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn from_u128(mut v: u128) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % LIMB_BASE as u128) as u32);
            v /= LIMB_BASE as u128;
        }
        Self { limbs }
    }

    fn parse_str(raw: &str) -> Option<Self> {
        let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
        if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
            return Self::parse_radix(hex, 16);
        }
        if let Some(bin) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
            return Self::parse_radix(bin, 2);
        }
        if let Some(oct) = cleaned.strip_prefix("0o").or_else(|| cleaned.strip_prefix("0O")) {
            return Self::parse_radix(oct, 8);
        }
        Self::parse_radix(&cleaned, 10)
    }

    fn parse_radix(digits: &str, radix: u32) -> Option<Self> {
        if digits.is_empty() {
            return None;
        }
        let mut acc = Self::zero();
        for ch in digits.chars() {
            let d = ch.to_digit(radix)?;
            acc = acc.mul_u32(radix).add_u32(d);
        }
        Some(acc)
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn add_u32(&self, v: u32) -> Self {
        let mut out = self.limbs.clone();
        let mut carry = v as u64;
        for limb in &mut out {
            let sum = *limb as u64 + carry;
            *limb = (sum % LIMB_BASE) as u32;
            carry = sum / LIMB_BASE;
            if carry == 0 {
                break;
            }
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn mul_u32(&self, k: u32) -> Self {
        if self.is_zero() || k == 0 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry = 0u64;
        for &limb in &self.limbs {
            let prod = limb as u64 * k as u64 + carry;
            out.push((prod % LIMB_BASE) as u32);
            carry = prod / LIMB_BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn add(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *other.limbs.get(i).unwrap_or(&0) as u64;
            let sum = a + b + carry;
            out.push((sum % LIMB_BASE) as u32);
            carry = sum / LIMB_BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn cmp_mag(&self, other: &Self) -> std::cmp::Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            std::cmp::Ordering::Equal => {
                for (a, b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
                    match a.cmp(b) {
                        std::cmp::Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                std::cmp::Ordering::Equal
            }
            ord => ord,
        }
    }

    /// Precondition: `self >= other`.
    fn sub_ge(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *other.limbs.get(i).unwrap_or(&0) as i64;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += LIMB_BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.limbs.iter().enumerate() {
                let cur = out[i + j] + (a as u64) * (b as u64) + carry;
                out[i + j] = cur % LIMB_BASE;
                carry = cur / LIMB_BASE;
            }
            let mut k = i + other.limbs.len();
            while carry > 0 {
                let cur = out[k] + carry;
                out[k] = cur % LIMB_BASE;
                carry = cur / LIMB_BASE;
                k += 1;
            }
        }
        let mut res = Self {
            limbs: out.into_iter().map(|v| v as u32).collect(),
        };
        res.trim();
        res
    }

    fn pow(&self, mut exp: u32) -> Self {
        let mut result = Self::one();
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                result = result.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        result
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ExactRational {
    neg: bool,
    num: BigNat,
    den: BigNat,
}

impl ExactRational {
    fn from_i128(v: i128) -> Self {
        if v == 0 {
            Self {
                neg: false,
                num: BigNat::zero(),
                den: BigNat::one(),
            }
        } else {
            Self {
                neg: v < 0,
                num: BigNat::from_u128(v.unsigned_abs()),
                den: BigNat::one(),
            }
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn is_positive(&self) -> bool {
        !self.neg && !self.num.is_zero()
    }

    fn is_strictly_less_than_one(&self) -> bool {
        self.neg || self.num.is_zero() || self.num.cmp_mag(&self.den) == std::cmp::Ordering::Less
    }

    fn negate(self) -> Self {
        if self.is_zero() {
            self
        } else {
            Self {
                neg: !self.neg,
                num: self.num,
                den: self.den,
            }
        }
    }

    fn add(&self, other: &Self) -> Self {
        let lhs_num = self.num.mul(&other.den);
        let rhs_num = other.num.mul(&self.den);
        let den = self.den.mul(&other.den);
        if self.neg == other.neg {
            let num = lhs_num.add(&rhs_num);
            Self {
                neg: self.neg && !num.is_zero(),
                num,
                den,
            }
        } else {
            match lhs_num.cmp_mag(&rhs_num) {
                std::cmp::Ordering::Equal => Self {
                    neg: false,
                    num: BigNat::zero(),
                    den: BigNat::one(),
                },
                std::cmp::Ordering::Greater => Self {
                    neg: self.neg,
                    num: lhs_num.sub_ge(&rhs_num),
                    den,
                },
                std::cmp::Ordering::Less => Self {
                    neg: other.neg,
                    num: rhs_num.sub_ge(&lhs_num),
                    den,
                },
            }
        }
    }

    fn mul(&self, other: &Self) -> Self {
        let num = self.num.mul(&other.num);
        if num.is_zero() {
            Self {
                neg: false,
                num,
                den: BigNat::one(),
            }
        } else {
            Self {
                neg: self.neg ^ other.neg,
                num,
                den: self.den.mul(&other.den),
            }
        }
    }

    fn div(&self, other: &Self) -> Result<Self, String> {
        if other.is_zero() {
            return Err("division by zero".to_string());
        }
        let inv = Self {
            neg: other.neg,
            num: other.den.clone(),
            den: other.num.clone(),
        };
        Ok(self.mul(&inv))
    }

    fn pow_i32(&self, exp: i32) -> Result<Self, String> {
        let abs_exp = exp.unsigned_abs();
        if abs_exp > MAX_RATIONAL_EXP {
            return Err(format!(
                "exponent {exp} exceeds maximum magnitude {MAX_RATIONAL_EXP}"
            ));
        }
        if exp == 0 {
            return Ok(Self::from_i128(1));
        }
        if exp < 0 && self.is_zero() {
            return Err("zero raised to a negative power".to_string());
        }
        let (base_num, base_den) = if exp > 0 {
            (&self.num, &self.den)
        } else {
            (&self.den, &self.num)
        };
        let num = base_num.pow(abs_exp);
        let den = base_den.pow(abs_exp);
        let neg = self.neg && (abs_exp & 1 == 1) && !num.is_zero();
        Ok(Self { neg, num, den })
    }
}

/// Validated exact positive rational constant (no floating-point approximation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PositiveRational {
    _inner: ExactRational,
}

impl PositiveRational {
    /// Returns `true` iff this positive rational is strictly less than `1` (`0 < x < 1`).
    pub fn is_strictly_less_than_one(&self) -> bool {
        self._inner.is_strictly_less_than_one()
    }
}

/// Evaluate a constant expression as an exact positive rational (for `@correctness(delta = ...)`).
pub fn eval_positive_rational(expr: &Expr) -> Result<PositiveRational, String> {
    let val = eval_exact_rational(expr)?;
    if !val.is_positive() {
        return Err("expected a strictly positive rational (> 0)".to_string());
    }
    Ok(PositiveRational { _inner: val })
}

fn eval_exact_rational(expr: &Expr) -> Result<ExactRational, String> {
    match expr {
        Expr::Int(n) => Ok(ExactRational::from_i128(*n)),
        Expr::BigInt(raw) => {
            let num = BigNat::parse_str(raw)
                .ok_or_else(|| format!("invalid integer literal '{raw}'"))?;
            Ok(ExactRational {
                neg: false,
                num,
                den: BigNat::one(),
            })
        }
        Expr::Float(f) => Err(format!(
            "floating-point literal `{f}` is not allowed; use an exact rational such as `2^-128` or `1 / 1024`"
        )),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Ok(eval_exact_rational(&expr.node)?.negate()),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => Ok(eval_exact_rational(&lhs.node)?.add(&eval_exact_rational(&rhs.node)?)),
            BinOp::Sub => Ok(eval_exact_rational(&lhs.node)?
                .add(&eval_exact_rational(&rhs.node)?.negate())),
            BinOp::Mul => Ok(eval_exact_rational(&lhs.node)?.mul(&eval_exact_rational(&rhs.node)?)),
            BinOp::Div => eval_exact_rational(&lhs.node)?.div(&eval_exact_rational(&rhs.node)?),
            BinOp::Pow => {
                let base = eval_exact_rational(&lhs.node)?;
                let exp = eval_exact_i32(&rhs.node)?;
                base.pow_i32(exp)
            }
            _ => Err("unsupported operator in exact rational expression".to_string()),
        },
        _ => Err("expected an exact rational constant expression (e.g. `2^-128` or `1 / 1024`)".to_string()),
    }
}

fn eval_exact_i32(expr: &Expr) -> Result<i32, String> {
    match expr {
        Expr::Int(n) => i32::try_from(*n)
            .map_err(|_| format!("exponent `{n}` out of supported integer range")),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => {
            let inner = eval_exact_i32(&expr.node)?;
            inner
                .checked_neg()
                .ok_or_else(|| "exponent overflow".to_string())
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_add(eval_exact_i32(&rhs.node)?)
            .ok_or_else(|| "exponent overflow".to_string()),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_sub(eval_exact_i32(&rhs.node)?)
            .ok_or_else(|| "exponent overflow".to_string()),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_mul(eval_exact_i32(&rhs.node)?)
            .ok_or_else(|| "exponent overflow".to_string()),
        _ => Err("exponent in exact rational must be a constant integer".to_string()),
    }
}

// ---------------------------------------------------------------------------
// Did-you-mean suggestion helper (Levenshtein edit distance)
// ---------------------------------------------------------------------------

fn suggest_closest<'a>(
    needle: &str,
    candidates: impl IntoIterator<Item = &'a str>,
) -> Option<&'a str> {
    let n_low = needle.to_ascii_lowercase();
    let max_dist = match n_low.len() {
        0..=2 => 1,
        3..=5 => 2,
        _ => 3,
    };
    let mut best: Option<(&'a str, usize)> = None;
    for cand in candidates {
        let dist = levenshtein(&n_low, &cand.to_ascii_lowercase());
        if dist <= max_dist && best.is_none_or(|(_, b_dist)| dist < b_dist) {
            best = Some((cand, dist));
        }
    }
    best.map(|(s, _)| s)
}

fn levenshtein(a: &str, b: &str) -> usize {
    let a_chars: Vec<char> = a.chars().collect();
    let b_chars: Vec<char> = b.chars().collect();
    let m = a_chars.len();
    let n = b_chars.len();
    if m == 0 {
        return n;
    }
    if n == 0 {
        return m;
    }
    let mut prev: Vec<usize> = (0..=n).collect();
    let mut curr = vec![0usize; n + 1];
    for i in 1..=m {
        curr[0] = i;
        for j in 1..=n {
            let cost = usize::from(a_chars[i - 1] != b_chars[j - 1]);
            curr[j] = (prev[j] + 1).min(curr[j - 1] + 1).min(prev[j - 1] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[n]
}
