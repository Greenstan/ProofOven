use std::ops::BitOr;

use proofoven_syntax::Attr;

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
    pub const PARAM: Self = Self(1 << 29);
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
            (AttrTarget::PARAM, "param"),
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
        targets: AttrTarget::FN.or(AttrTarget::SBOX).or(AttrTarget::PARAM),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Enforce constant-time static analysis (no secret-dependent branches, indexing, or variable-time ops).",
    },
    AttrSpec {
        name: "ct",
        targets: AttrTarget::FN.or(AttrTarget::SBOX).or(AttrTarget::PARAM),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Shorthand alias for @constant_time.",
    },
    AttrSpec {
        name: "secret",
        targets: AttrTarget::FN
            .or(AttrTarget::SBOX)
            .or(AttrTarget::STRUCT)
            .or(AttrTarget::PARAM),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Mark a function's return value, parameter, or declaration as secret-tainted for constant-time analysis.",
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
        targets: AttrTarget::SBOX.or(AttrTarget::FN).or(AttrTarget::PARAM),
        status: AttrStatus::Active,
        arg_schema: AttrArgSchema::NoArgs,
        summary: "Request Differential Distribution Table (DDT) analysis on an S-box.",
    },
    AttrSpec {
        name: "lat",
        targets: AttrTarget::SBOX.or(AttrTarget::FN).or(AttrTarget::PARAM),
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
