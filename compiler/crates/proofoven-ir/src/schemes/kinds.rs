use serde::{Deserialize, Serialize};
use std::fmt;

// ===========================================================================
// 1. Scheme Kinds & Data-Driven Kind Contracts (Spec 13 §4.1, Spec 15 §3.3)
// ===========================================================================

/// Built-in cryptographic scheme contract kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SchemeKind {
    SymEnc,
    PKE,
    KEM,
    Sig,
    MAC,
    Hash,
    Codec,
    BlockCipher,
    Commitment,
}

/// Method role requirement with accepted name synonyms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MethodRoleSpec {
    pub role: &'static str,
    pub synonyms: &'static [&'static str],
}

/// Data table entry describing a built-in scheme kind's interface contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KindContract {
    pub kind: SchemeKind,
    pub required: &'static [MethodRoleSpec],
    pub optional: &'static [MethodRoleSpec],
    pub has_shared_params: bool,
    pub keygen_returns_pair: bool,
    pub verify_returns_bool: bool,
    pub deterministic_required: bool,
    pub applicable_notions: &'static [&'static str],
}

const ROLE_ENCRYPT: MethodRoleSpec = MethodRoleSpec {
    role: "encrypt",
    synonyms: &["encrypt", "enc"],
};
const ROLE_DECRYPT: MethodRoleSpec = MethodRoleSpec {
    role: "decrypt",
    synonyms: &["decrypt", "dec"],
};
const ROLE_KEYGEN: MethodRoleSpec = MethodRoleSpec {
    role: "keygen",
    synonyms: &["keygen", "gen"],
};
const ROLE_ENCAPSULATE: MethodRoleSpec = MethodRoleSpec {
    role: "encapsulate",
    synonyms: &["encapsulate", "encaps"],
};
const ROLE_DECAPSULATE: MethodRoleSpec = MethodRoleSpec {
    role: "decapsulate",
    synonyms: &["decapsulate", "decaps"],
};
const ROLE_SIGN: MethodRoleSpec = MethodRoleSpec {
    role: "sign",
    synonyms: &["sign"],
};
const ROLE_VERIFY: MethodRoleSpec = MethodRoleSpec {
    role: "verify",
    synonyms: &["verify"],
};
const ROLE_TAG: MethodRoleSpec = MethodRoleSpec {
    role: "tag",
    synonyms: &["tag", "mac"],
};
const ROLE_HASH: MethodRoleSpec = MethodRoleSpec {
    role: "hash",
    synonyms: &["hash"],
};
const ROLE_ENCODE: MethodRoleSpec = MethodRoleSpec {
    role: "encode",
    synonyms: &["encode"],
};
const ROLE_DECODE: MethodRoleSpec = MethodRoleSpec {
    role: "decode",
    synonyms: &["decode"],
};
const ROLE_SETUP: MethodRoleSpec = MethodRoleSpec {
    role: "setup",
    synonyms: &["setup", "keygen", "gen"],
};
const ROLE_COMMIT: MethodRoleSpec = MethodRoleSpec {
    role: "commit",
    synonyms: &["commit"],
};
const ROLE_OPEN: MethodRoleSpec = MethodRoleSpec {
    role: "open",
    synonyms: &["open", "verify", "decommit"],
};

const SYM_ENC_REQ: &[MethodRoleSpec] = &[ROLE_ENCRYPT, ROLE_DECRYPT];
const SYM_ENC_OPT: &[MethodRoleSpec] = &[ROLE_KEYGEN];
const PKE_REQ: &[MethodRoleSpec] = &[ROLE_KEYGEN, ROLE_ENCRYPT, ROLE_DECRYPT];
const KEM_REQ: &[MethodRoleSpec] = &[ROLE_KEYGEN, ROLE_ENCAPSULATE, ROLE_DECAPSULATE];
const SIG_REQ: &[MethodRoleSpec] = &[ROLE_KEYGEN, ROLE_SIGN, ROLE_VERIFY];
const MAC_REQ: &[MethodRoleSpec] = &[ROLE_TAG, ROLE_VERIFY];
const MAC_OPT: &[MethodRoleSpec] = &[ROLE_KEYGEN];
const HASH_REQ: &[MethodRoleSpec] = &[ROLE_HASH];
const CODEC_REQ: &[MethodRoleSpec] = &[ROLE_ENCODE, ROLE_DECODE];
const COMMITMENT_REQ: &[MethodRoleSpec] = &[ROLE_COMMIT, ROLE_OPEN];
const COMMITMENT_OPT: &[MethodRoleSpec] = &[ROLE_SETUP];
const NO_OPT: &[MethodRoleSpec] = &[];

const NOTIONS_SYM_ENC: &[&str] = &["IND_CPA", "IND_CCA2", "INT_CTXT"];
const NOTIONS_PKE: &[&str] = &["IND_CPA", "IND_CCA2", "OW_CPA"];
const NOTIONS_KEM: &[&str] = &["KEM_IND_CPA", "KEM_IND_CCA"];
const NOTIONS_SIG: &[&str] = &["EUF_CMA", "sUF_CMA"];
const NOTIONS_MAC: &[&str] = &["EUF_CMA", "sUF_CMA"];
const NOTIONS_HASH: &[&str] = &["CR"];
const NOTIONS_BLOCK_CIPHER: &[&str] = &["PRP", "SPRP"];
const NOTIONS_CODEC: &[&str] = &[];
const NOTIONS_COMMITMENT: &[&str] = &["Hiding", "Binding"];

impl SchemeKind {
    /// Parse a scheme kind name (`Aead`/`AEAD` maps to `SymEnc`; `Commit` aliases `Commitment`).
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "SymEnc" | "Aead" | "AEAD" => Some(Self::SymEnc),
            "PKE" => Some(Self::PKE),
            "KEM" => Some(Self::KEM),
            "Sig" => Some(Self::Sig),
            "MAC" => Some(Self::MAC),
            "Hash" => Some(Self::Hash),
            "Codec" => Some(Self::Codec),
            "BlockCipher" => Some(Self::BlockCipher),
            "Commitment" | "Commit" => Some(Self::Commitment),
            _ => None,
        }
    }

    /// Parse a scheme kind name, also returning whether it requests AEAD semantics.
    pub fn parse_with_aead(name: &str) -> Option<(Self, bool)> {
        let is_aead = matches!(name, "Aead" | "AEAD");
        Self::parse(name).map(|k| (k, is_aead))
    }

    /// Canonical display name of this kind.
    pub const fn name(self) -> &'static str {
        match self {
            Self::SymEnc => "SymEnc",
            Self::PKE => "PKE",
            Self::KEM => "KEM",
            Self::Sig => "Sig",
            Self::MAC => "MAC",
            Self::Hash => "Hash",
            Self::Codec => "Codec",
            Self::BlockCipher => "BlockCipher",
            Self::Commitment => "Commitment",
        }
    }

    /// Applicable security notions from Spec 15 §3.3.
    pub const fn applicable_notions(self) -> &'static [&'static str] {
        match self {
            Self::SymEnc => NOTIONS_SYM_ENC,
            Self::PKE => NOTIONS_PKE,
            Self::KEM => NOTIONS_KEM,
            Self::Sig => NOTIONS_SIG,
            Self::MAC => NOTIONS_MAC,
            Self::Hash => NOTIONS_HASH,
            Self::BlockCipher => NOTIONS_BLOCK_CIPHER,
            Self::Codec => NOTIONS_CODEC,
            Self::Commitment => NOTIONS_COMMITMENT,
        }
    }

    /// Whether `notion` (including standard aliases) is applicable to this scheme kind.
    pub fn accepts_notion(self, notion: &str) -> bool {
        let canonical = match notion {
            "IND_CCA" => "IND_CCA2",
            "SUF_CMA" => "sUF_CMA",
            "CRHF" => "CR",
            other => other,
        };
        self.applicable_notions().contains(&canonical)
    }

    /// Return the static interface contract specification for this kind.
    pub const fn contract(self) -> KindContract {
        match self {
            Self::SymEnc => KindContract {
                kind: self,
                required: SYM_ENC_REQ,
                optional: SYM_ENC_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_SYM_ENC,
            },
            Self::BlockCipher => KindContract {
                kind: self,
                required: SYM_ENC_REQ,
                optional: SYM_ENC_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_BLOCK_CIPHER,
            },
            Self::PKE => KindContract {
                kind: self,
                required: PKE_REQ,
                optional: NO_OPT,
                has_shared_params: true,
                keygen_returns_pair: true,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_PKE,
            },
            Self::KEM => KindContract {
                kind: self,
                required: KEM_REQ,
                optional: NO_OPT,
                has_shared_params: false,
                keygen_returns_pair: true,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_KEM,
            },
            Self::Sig => KindContract {
                kind: self,
                required: SIG_REQ,
                optional: NO_OPT,
                has_shared_params: true,
                keygen_returns_pair: true,
                verify_returns_bool: true,
                deterministic_required: false,
                applicable_notions: NOTIONS_SIG,
            },
            Self::MAC => KindContract {
                kind: self,
                required: MAC_REQ,
                optional: MAC_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: true,
                deterministic_required: false,
                applicable_notions: NOTIONS_MAC,
            },
            Self::Hash => KindContract {
                kind: self,
                required: HASH_REQ,
                optional: NO_OPT,
                has_shared_params: false,
                keygen_returns_pair: false,
                verify_returns_bool: false,
                deterministic_required: true,
                applicable_notions: NOTIONS_HASH,
            },
            Self::Codec => KindContract {
                kind: self,
                required: CODEC_REQ,
                optional: NO_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_CODEC,
            },
            Self::Commitment => KindContract {
                kind: self,
                required: COMMITMENT_REQ,
                optional: COMMITMENT_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: true,
                deterministic_required: false,
                applicable_notions: NOTIONS_COMMITMENT,
            },
        }
    }
}

impl fmt::Display for SchemeKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Normalize a scheme method name to its canonical contract role, if recognized.
pub fn canonical_method_role(name: &str) -> Option<&'static str> {
    match name {
        "encrypt" | "enc" => Some("encrypt"),
        "decrypt" | "dec" => Some("decrypt"),
        "keygen" | "gen" => Some("keygen"),
        "encapsulate" | "encaps" => Some("encapsulate"),
        "decapsulate" | "decaps" => Some("decapsulate"),
        "sign" => Some("sign"),
        "verify" => Some("verify"),
        "tag" | "mac" => Some("tag"),
        "hash" => Some("hash"),
        "encode" => Some("encode"),
        "decode" => Some("decode"),
        "setup" => Some("setup"),
        "commit" => Some("commit"),
        "open" | "decommit" => Some("open"),
        _ => None,
    }
}
