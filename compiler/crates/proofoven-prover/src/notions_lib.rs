//! Embedded v1 `.oven` library registry for `std.notions` and `std.assump`
//! (Spec 15 Sec. 3.3 & Sec. 8 Wave 4).
//!
//! Every entry is backed by a real `.oven` source file in `stdlib/notions/` or
//! `stdlib/assump/` that is 100% keyboard ASCII and parses with zero errors
//! under `proofoven_syntax::parse`.

use proofoven_syntax::{parse, SourceFile};

/// Descriptor for a standard cryptographic security notion in `std.notions` (v1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StdNotionSpec {
    pub name: &'static str,
    pub applicable_kinds: &'static [&'static str],
    pub advantage_formula: &'static str,
    pub source: &'static str,
}

/// Descriptor for a standard cryptographic hardness assumption in `std.assump` (v1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StdAssumptionSpec {
    pub name: &'static str,
    pub family: &'static str,
    pub quantum_safe: bool,
    pub source: &'static str,
}

const STD_NOTION_INT_CTXT_SRC: &str = "\
// Standard Ciphertext Integrity (INT-CTXT) security notion for AEAD / SymEnc.
// Advantage: Pr[INT_CTXT(S, A)]
game INT_CTXT(S: SymEnc, A: adversary):
  k <- S.keygen()
  Q = {}
  m_q <- A.query()
  c_q <- S.encrypt(k, m_q)
  Q = Q union {c_q}
  c_star <- A.forge(c_q)
  m_star <- S.decrypt(k, c_star)
  return m_star != bot and not (c_star in Q)
";

const STD_NOTION_IND_EAV_SRC: &str = "\
// Standard Eavesdropper Indistinguishability (IND-EAV) security notion for SymEnc.
// Advantage: |Pr[IND_EAV(S, A)] - 1/2|
game IND_EAV(S: SymEnc, A: adversary):
  k <- S.keygen()
  (m0, m1) <- A.choose()
  b <-$ Bool
  c <- S.encrypt(k, if b then m1 else m0)
  b2 <- A.guess(c)
  return b2 == b
";

const STD_NOTION_OT_IND_SRC: &str = "\
// Standard One-Time Indistinguishability (OT-IND) security notion for DEM / SymEnc.
// Advantage: |Pr[OT_IND(S, A)] - 1/2|
game OT_IND(S: SymEnc, A: adversary):
  k <- S.keygen()
  (m0, m1) <- A.choose()
  b <-$ Bool
  c <- S.encrypt(k, if b then m1 else m0)
  b2 <- A.guess(c)
  return b2 == b
";

/// Complete v1 catalog of standard security notions (`std.notions`, Spec 15 Sec. 3.3).
pub const STD_NOTIONS_V1: &[StdNotionSpec] = &[
    StdNotionSpec {
        name: "IND_CPA",
        applicable_kinds: &["PKE"],
        advantage_formula: "|Pr[IND_CPA(S, A)] - 1/2|",
        source: include_str!("../stdlib/notions/ind_cpa.oven"),
    },
    StdNotionSpec {
        name: "Sym_IND_CPA",
        applicable_kinds: &["SymEnc"],
        advantage_formula: "|Pr[Sym_IND_CPA(S, A)] - 1/2|",
        source: include_str!("../stdlib/notions/sym_ind_cpa.oven"),
    },
    StdNotionSpec {
        name: "IND_CCA2",
        applicable_kinds: &["PKE"],
        advantage_formula: "|Pr[IND_CCA2(S, A)] - 1/2|",
        source: include_str!("../stdlib/notions/ind_cca2.oven"),
    },
    StdNotionSpec {
        name: "OW_CPA",
        applicable_kinds: &["PKE"],
        advantage_formula: "Pr[OW_CPA(S, A)]",
        source: include_str!("../stdlib/notions/ow_cpa.oven"),
    },
    StdNotionSpec {
        name: "EUF_CMA",
        applicable_kinds: &["MAC", "Sig"],
        advantage_formula: "Pr[EUF_CMA(S, A)]",
        source: include_str!("../stdlib/notions/euf_cma.oven"),
    },
    StdNotionSpec {
        name: "sUF_CMA",
        applicable_kinds: &["Sig", "MAC"],
        advantage_formula: "Pr[sUF_CMA(S, A)]",
        source: include_str!("../stdlib/notions/suf_cma.oven"),
    },
    StdNotionSpec {
        name: "PRF",
        applicable_kinds: &["SymEnc"],
        advantage_formula: "|Pr[PRF_Real(F, A)] - Pr[PRF_Ideal(A)]|",
        source: include_str!("../stdlib/notions/prf.oven"),
    },
    StdNotionSpec {
        name: "PRP",
        applicable_kinds: &["BlockCipher"],
        advantage_formula: "|Pr[PRP_Real(E, A)] - Pr[PRP_Ideal(A)]|",
        source: include_str!("../stdlib/notions/prp.oven"),
    },
    StdNotionSpec {
        name: "SPRP",
        applicable_kinds: &["BlockCipher"],
        advantage_formula: "|Pr[SPRP_Real(E, A)] - Pr[SPRP_Ideal(A)]|",
        source: include_str!("../stdlib/notions/sprp.oven"),
    },
    StdNotionSpec {
        name: "CR",
        applicable_kinds: &["Hash"],
        advantage_formula: "Pr[CR(H, A)]",
        source: include_str!("../stdlib/notions/cr.oven"),
    },
    StdNotionSpec {
        name: "KEM_IND_CPA",
        applicable_kinds: &["KEM"],
        advantage_formula: "|Pr[KEM_IND_CPA(K, A)] - 1/2|",
        source: include_str!("../stdlib/notions/kem_ind_cpa.oven"),
    },
    StdNotionSpec {
        name: "KEM_IND_CCA",
        applicable_kinds: &["KEM"],
        advantage_formula: "|Pr[KEM_IND_CCA(K, A)] - 1/2|",
        source: include_str!("../stdlib/notions/kem_ind_cca.oven"),
    },
    StdNotionSpec {
        name: "Hiding",
        applicable_kinds: &["Commit"],
        advantage_formula: "|Pr[Hiding(C, A)] - 1/2|",
        source: include_str!("../stdlib/notions/commit_hiding.oven"),
    },
    StdNotionSpec {
        name: "Binding",
        applicable_kinds: &["Commit"],
        advantage_formula: "Pr[Binding(C, A)]",
        source: include_str!("../stdlib/notions/commit_binding.oven"),
    },
    StdNotionSpec {
        name: "INT_CTXT",
        applicable_kinds: &["SymEnc"],
        advantage_formula: "Pr[INT_CTXT(S, A)]",
        source: STD_NOTION_INT_CTXT_SRC,
    },
    StdNotionSpec {
        name: "IND_EAV",
        applicable_kinds: &["SymEnc"],
        advantage_formula: "|Pr[IND_EAV(S, A)] - 1/2|",
        source: STD_NOTION_IND_EAV_SRC,
    },
    StdNotionSpec {
        name: "OT_IND",
        applicable_kinds: &["SymEnc"],
        advantage_formula: "|Pr[OT_IND(S, A)] - 1/2|",
        source: STD_NOTION_OT_IND_SRC,
    },
];

/// Complete v1 catalog of standard hardness assumptions (`std.assump`, Spec 15 Sec. 3.3).
pub const STD_ASSUMPTIONS_V1: &[StdAssumptionSpec] = &[
    StdAssumptionSpec {
        name: "DDH",
        family: "group",
        quantum_safe: false,
        source: include_str!("../stdlib/assump/ddh.oven"),
    },
    StdAssumptionSpec {
        name: "CDH",
        family: "group",
        quantum_safe: false,
        source: include_str!("../stdlib/assump/cdh.oven"),
    },
    StdAssumptionSpec {
        name: "DLOG",
        family: "group",
        quantum_safe: false,
        source: include_str!("../stdlib/assump/dlog.oven"),
    },
    StdAssumptionSpec {
        name: "LWE",
        family: "lattice",
        quantum_safe: true,
        source: include_str!("../stdlib/assump/lwe.oven"),
    },
    StdAssumptionSpec {
        name: "MLWE",
        family: "lattice",
        quantum_safe: true,
        source: include_str!("../stdlib/assump/mlwe.oven"),
    },
    StdAssumptionSpec {
        name: "RSA",
        family: "rsa",
        quantum_safe: false,
        source: include_str!("../stdlib/assump/rsa.oven"),
    },
    StdAssumptionSpec {
        name: "PRF",
        family: "symmetric",
        quantum_safe: true,
        source: include_str!("../stdlib/assump/prf.oven"),
    },
    StdAssumptionSpec {
        name: "PRP",
        family: "symmetric",
        quantum_safe: true,
        source: include_str!("../stdlib/assump/prp.oven"),
    },
];

fn normalize_lookup_key(raw: &str, prefix: &str) -> String {
    let trimmed = raw.trim();
    let stripped = trimmed
        .strip_prefix(prefix)
        .unwrap_or(trimmed)
        .split('(')
        .next()
        .unwrap_or(trimmed)
        .trim();
    stripped.replace('-', "_").to_ascii_lowercase()
}

/// Look up a v1 `std.notions` entry by name (accepts exact names, hyphenated forms
/// such as `IND-CPA`, case variations, or `std.notions.<Name>`).
pub fn lookup_std_notion(name: &str) -> Option<&'static StdNotionSpec> {
    let trimmed = name.trim();
    if let Some(exact) = STD_NOTIONS_V1.iter().find(|n| n.name == trimmed) {
        return Some(exact);
    }
    let key = normalize_lookup_key(trimmed, "std.notions.");
    STD_NOTIONS_V1
        .iter()
        .find(|n| n.name.to_ascii_lowercase() == key)
}

/// Look up a v1 `std.assump` entry by name (accepts exact names, parameterized forms
/// such as `DDH(G)`, case variations, or `std.assump.<Name>`).
pub fn lookup_std_assumption(name: &str) -> Option<&'static StdAssumptionSpec> {
    let trimmed = name.trim();
    if let Some(exact) = STD_ASSUMPTIONS_V1.iter().find(|a| a.name == trimmed) {
        return Some(exact);
    }
    let key = normalize_lookup_key(trimmed, "std.assump.");
    STD_ASSUMPTIONS_V1
        .iter()
        .find(|a| a.name.to_ascii_lowercase() == key)
}

/// Return all v1 standard notions applicable to a given scheme kind (e.g., `"PKE"`,
/// `"SymEnc"`, `"AEAD"`, `"KEM"`, `"MAC"`, `"Sig"`, `"Hash"`, `"BlockCipher"`, `"Commit"`,
/// `"Commitment"`).
pub fn notions_for_scheme_kind(kind: &str) -> Vec<&'static StdNotionSpec> {
    let trimmed = kind.trim();
    let target = if trimmed.eq_ignore_ascii_case("aead") {
        "SymEnc"
    } else if trimmed.eq_ignore_ascii_case("commitment") {
        "Commit"
    } else {
        trimmed
    };
    STD_NOTIONS_V1
        .iter()
        .filter(|spec| {
            spec.applicable_kinds
                .iter()
                .any(|k| k.eq_ignore_ascii_case(target))
        })
        .collect()
}

/// Parse a v1 `std.notions` entry into a `proofoven_syntax::SourceFile`.
pub fn parse_std_notion(name: &str) -> Result<SourceFile, String> {
    let spec = lookup_std_notion(name)
        .ok_or_else(|| format!("unknown std.notions v1 entry: `{name}`"))?;
    parse(spec.source).map_err(|errs| {
        let joined = errs
            .iter()
            .map(|e| format!("{}:{}: {} ({})", e.span.line, e.span.col, e.message, e.code))
            .collect::<Vec<_>>()
            .join("; ");
        format!("failed to parse std.notions.{}: {}", spec.name, joined)
    })
}

/// Parse a v1 `std.assump` entry into a `proofoven_syntax::SourceFile`.
pub fn parse_std_assumption(name: &str) -> Result<SourceFile, String> {
    let spec = lookup_std_assumption(name)
        .ok_or_else(|| format!("unknown std.assump v1 entry: `{name}`"))?;
    parse(spec.source).map_err(|errs| {
        let joined = errs
            .iter()
            .map(|e| format!("{}:{}: {} ({})", e.span.line, e.span.col, e.message, e.code))
            .collect::<Vec<_>>()
            .join("; ");
        format!("failed to parse std.assump.{}: {}", spec.name, joined)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_std_notions_are_known_and_parse() {
        for spec in STD_NOTIONS_V1 {
            assert!(
                proofoven_ir::assumptions::is_known_std_notion(spec.name),
                "STD_NOTIONS_V1 entry `{}` missing from is_known_std_notion",
                spec.name
            );
            parse(spec.source).unwrap_or_else(|errs| {
                panic!("failed to parse STD_NOTIONS_V1 entry `{}`: {errs:?}", spec.name)
            });
        }
    }
}
