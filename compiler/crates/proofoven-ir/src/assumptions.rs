//! Shared assumption-name and argument-resolution helpers used by static
//! header validation and the prover's assumption resolver (Spec 14 PRO-03,
//! PRF-06, Wave 5).

use crate::primitives::{all_primitives, lookup_primitive_or_alias};

/// High-level cryptographic family for a catalogued assumption.
///
/// Family decisions are exact catalog lookups by canonical identifier; no
/// substring or ad-hoc name matching belongs in the estimator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssumptionClass {
    GroupDlog,
    FactoringRsa,
    LatticeLwe,
    LatticeSis,
    QuantumPhysical,
    Symmetric,
}

/// Metadata for a catalogued hardness assumption.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AssumptionMeta {
    /// Canonical assumption-family identifier (e.g. `ddh`, `mlwe`).
    pub id: &'static str,
    pub class: AssumptionClass,
    /// True when Shor's algorithm breaks the assumption in polynomial time.
    pub shor_broken: bool,
    /// True for decisional games (used by the MW-workfactor metric rule).
    pub decision: bool,
    /// True when security is capped by a symmetric/scheme key-space bound.
    pub keyspace_cappable: bool,
    /// True for cryptanalytically broken assumptions (e.g. `GGH`).
    pub broken: bool,
    /// True for assumptions that require a bilinear pairing.
    pub requires_pairing: bool,
}

/// Normalize an identifier for exact alias matching (strip separators, lowercase).
pub fn normalize_ident_key(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

/// Split an assumption identifier into lowercase alphanumeric tokens, respecting
/// both punctuation boundaries and CamelCase transitions. Used only for exact
/// alias/diagnostic matching, never for family decisions in the estimator.
pub fn assumption_tokens(name: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    for segment in name.split(|c: char| !c.is_ascii_alphanumeric()) {
        if segment.is_empty() {
            continue;
        }
        let chars: Vec<char> = segment.chars().collect();
        let mut start = 0usize;
        for i in 1..chars.len() {
            let prev = chars[i - 1];
            let curr = chars[i];
            let next_is_lower = chars.get(i + 1).is_some_and(|c| c.is_ascii_lowercase());
            let boundary = ((prev.is_ascii_lowercase() || prev.is_ascii_digit())
                && curr.is_ascii_uppercase())
                || (prev.is_ascii_uppercase() && curr.is_ascii_uppercase() && next_is_lower);
            if boundary {
                tokens.push(chars[start..i].iter().collect::<String>().to_ascii_lowercase());
                start = i;
            }
        }
        if start < chars.len() {
            tokens.push(chars[start..].iter().collect::<String>().to_ascii_lowercase());
        }
    }
    tokens
}

/// Exact catalog lookup for a standard cryptographic assumption.
///
/// Accepts parameterized and optionally `std.assump.`-qualified spellings, but
/// never accepts an arbitrary prefix or a property name (e.g. `Correctness`).
pub fn lookup_assumption_meta(raw: &str) -> Option<AssumptionMeta> {
    let base = split_assumption_base(raw);
    let mut trimmed = base.trim();
    if let Some(rest) = trimmed.strip_prefix("std.assump.") {
        trimmed = rest;
    } else if let Some(rest) = trimmed.strip_prefix("std.notions.") {
        trimmed = rest;
    }
    let key = normalize_ident_key(trimmed);
    if key.is_empty() {
        return None;
    }

    let group_meta = |id: &'static str, decision: bool| AssumptionMeta {
        id,
        class: AssumptionClass::GroupDlog,
        shor_broken: true,
        decision,
        keyspace_cappable: false,
        broken: false,
        requires_pairing: false,
    };
    let pairing_meta = |id: &'static str, decision: bool| AssumptionMeta {
        id,
        class: AssumptionClass::GroupDlog,
        shor_broken: true,
        decision,
        keyspace_cappable: false,
        broken: false,
        requires_pairing: true,
    };
    let rsa_meta = |id: &'static str| AssumptionMeta {
        id,
        class: AssumptionClass::FactoringRsa,
        shor_broken: true,
        decision: false,
        keyspace_cappable: false,
        broken: false,
        requires_pairing: false,
    };
    let lwe_meta = |id: &'static str, decision: bool| AssumptionMeta {
        id,
        class: AssumptionClass::LatticeLwe,
        shor_broken: false,
        decision,
        keyspace_cappable: false,
        broken: false,
        requires_pairing: false,
    };
    let sis_meta = |id: &'static str| AssumptionMeta {
        id,
        class: AssumptionClass::LatticeSis,
        shor_broken: false,
        decision: false,
        keyspace_cappable: false,
        broken: false,
        requires_pairing: false,
    };
    let quantum_meta = |id: &'static str| AssumptionMeta {
        id,
        class: AssumptionClass::QuantumPhysical,
        shor_broken: false,
        decision: false,
        keyspace_cappable: false,
        broken: false,
        requires_pairing: false,
    };
    let sym_meta = |id: &'static str, decision: bool| AssumptionMeta {
        id,
        class: AssumptionClass::Symmetric,
        shor_broken: false,
        decision,
        keyspace_cappable: true,
        broken: false,
        requires_pairing: false,
    };

    let meta = match key.as_str() {
        // ── Discrete-log / group / pairing (Shor-broken) ──
        "ddh" | "ddhg1" | "ddhg2" => group_meta("ddh", true),
        "cdh" => group_meta("cdh", false),
        "dlog" | "dl" | "discretelog" | "ecdlp" => group_meta("dlog", false),
        "ecdh" | "ecdsa" => group_meta("dlog", false),
        "schnorr" => group_meta("schnorr", false),
        "qsdh" | "q_sdh" => group_meta("q_sdh", false),
        "sdh" => group_meta("sdh", false),
        "bdh" => pairing_meta("bdh", false),
        "dbdh" => pairing_meta("dbdh", true),
        "sxdh" => pairing_meta("sxdh", true),
        "xdh" => pairing_meta("xdh", false),
        "gapdh" | "gapcdh" => group_meta("gapdh", false),
        "omdl" | "onemoredl" => group_meta("omdl", false),
        "lrsq" => group_meta("lrsq", false),
        "elgamal" => group_meta("elgamal", false),
        "pairing" | "bilinear" | "bilinearmap" => pairing_meta("pairing", true),
        "bls" | "bls12381" | "bn254" => pairing_meta("pairing", false),
        "secp256k1" | "p192" | "secp192" | "secp192r1" | "p256" | "secp256"
        | "secp256r1" | "p384" | "secp384" | "secp384r1" | "p521" | "secp521"
        | "secp521r1" | "curve25519" | "25519" | "x25519" | "ed25519"
        | "ristretto255" | "ristretto" | "448" | "curve448" => group_meta("group", false),

        // ── Factoring / RSA / hidden-order / timed (Shor-broken) ──
        "rsa" | "strongrsa" => rsa_meta("rsa"),
        "factoring" | "factor" | "fact" => rsa_meta("factoring"),
        "rsw" | "rswtlp" => rsa_meta("rsw"),
        "adaptiveroot" | "adaptiveroottlp" => rsa_meta("adaptiveroot"),
        "tlp" | "timelockpuzzle" | "timelock" => rsa_meta("tlp"),
        "vdf" | "wesolowski" | "wesolowskivdf" => rsa_meta("vdf"),
        "rabin" => rsa_meta("rabin"),
        "paillier" => rsa_meta("paillier"),
        "qr" | "quadraticresiduosity" => rsa_meta("qr"),
        "dcr" | "compositeresiduosity" => rsa_meta("dcr"),
        "classgroup" | "classgrouporder" => rsa_meta("classgroup"),
        "grouporder" => rsa_meta("grouporder"),
        "hiddenorder" => rsa_meta("hiddenorder"),
        "loworder" => AssumptionMeta {
            id: "loworder",
            class: AssumptionClass::FactoringRsa,
            shor_broken: true,
            decision: false,
            keyspace_cappable: false,
            broken: false,
            requires_pairing: false,
        },
        "subgrouphiding" => rsa_meta("subgrouphiding"),
        "ggh" => AssumptionMeta {
            id: "ggh",
            class: AssumptionClass::FactoringRsa,
            shor_broken: true,
            decision: false,
            keyspace_cappable: false,
            broken: true,
            requires_pairing: false,
        },

        // ── Lattice / LWE / NTCF (post-quantum) ──
        "mlwe" => lwe_meta("mlwe", true),
        "rlwe" => lwe_meta("rlwe", true),
        "lwe" => lwe_meta("lwe", true),
        "lwe128" | "lwe192" | "lwe256" => lwe_meta("lwe", true),
        "ntcf" | "ntcfhardcorebit" | "tcf" => lwe_meta("ntcf", true),
        "circsmallsecretlwe" | "smallsecretlwe" => lwe_meta("lwe", true),
        "latticetlp" | "pqtlp" | "lweltp" | "mlweltp" => lwe_meta("latticetlp", false),
        "mlkem" | "kyber" | "mlkem512" | "mlkem768" | "mlkem1024" => {
            lwe_meta("mlwe", true)
        }
        "ntru" => lwe_meta("ntru", false),

        // ── SIS / lattice signatures ──
        "sis" | "msis" | "ringsis" | "ringsismodule" => sis_meta("sis"),
        "mldsa" | "mldsa44" | "mldsa65" | "mldsa87" => sis_meta("sis"),
        "fndsa" => sis_meta("sis"),
        "dilithium" | "dilithium2" | "dilithium3" | "dilithium5" => sis_meta("sis"),
        "falcon" => sis_meta("sis"),

        // ── Quantum-physical (catalogued models only; no substring inference) ──
        "nocloning" => quantum_meta("nocloning"),
        "tsirelsonchsh" | "chsh" => quantum_meta("tsirelsonchsh"),
        "hiddensubspace" => quantum_meta("hiddensubspace"),
        "cosetmonogamy" | "monogamy" => quantum_meta("cosetmonogamy"),
        "unclonable" => quantum_meta("unclonable"),
        "copyprotection" => quantum_meta("copyprotection"),

        // ── Symmetric, hashes, and standard security notions ──
        "prf" | "weakprf" => sym_meta("prf", true),
        "prp" | "sprp" => sym_meta("prp", true),
        "pprf" | "puncture" | "puncturedprf" | "puncturedprfsec" => {
            sym_meta("puncturedprf", false)
        }
        "prg" | "prgsec" => sym_meta("prg", false),
        "owf" | "owp" | "tdp" => sym_meta("owf", false),
        "crhf" | "cr" | "collisionresistance" => sym_meta("crhf", false),
        "preimageresistance" | "secondpreimageresistance" => sym_meta("preimage", false),
        "indifferentiability" | "idealcipher" | "icm" => sym_meta("idealcipher", false),
        "indcpa" | "symindcpa" | "indcca" | "indcca1" | "indcca2" => {
            sym_meta("ind_cpa", true)
        }
        "otind" | "demotind" | "demindcpa" | "kemindcpa" | "kemindcca" | "owcpa" => {
            sym_meta("ind_cpa", true)
        }
        "intctxt" | "intptxt" | "ae" | "aead" => sym_meta("aead", true),
        "eufcma" | "sufcma" | "ufcma" => sym_meta("euf_cma", false),
        "knowledgesoundness" | "specialsoundness" | "hvzk" | "zeroknowledge" | "zk" => {
            sym_meta("zk", false)
        }
        "rom" | "qrom" | "agm" | "ggm" | "idealro" | "randomoracle" | "ro" | "xof" => {
            sym_meta("rom", false)
        }
        "otp" | "shamir" | "ituniform" | "perfect" | "uniform" => {
            sym_meta("perfect", false)
        }
        "io" | "ioind" | "iosecurity" => sym_meta("io", false),
        "slhdsa" | "sphincs" => sym_meta("slh_dsa", false),
        "aes" | "aes128" | "aes192" | "aes256" | "aes128gcm" | "aes192gcm"
        | "aes256gcm" | "chacha20" | "chacha20poly1305" | "salsa20" | "tdes"
        | "3des" | "tripledes" | "sha256" | "sha512"
        | "sha3256" | "sha3512" | "blake3" | "keccak" | "poseidon"
        | "ascon" | "speck" => sym_meta("primitive", true),
        "des" | "doubledes" | "rc4" | "sha1" | "md5" => AssumptionMeta {
            id: "primitive",
            class: AssumptionClass::Symmetric,
            shor_broken: false,
            decision: true,
            keyspace_cappable: true,
            broken: true,
            requires_pairing: false,
        },
        "hmac" | "mac" | "cbc" => sym_meta("mac", false),
        _ => return None,
    };
    Some(meta)
}

/// Canonical registry of standard cryptographic assumptions (Spec 14 PRF-06).
pub fn is_known_std_assumption(base: &str) -> bool {
    lookup_assumption_meta(base).is_some()
}

/// Exact catalog match for full multiplicative groups modulo a composite or
/// prime (excluding explicit prime-order subgroup names like `ZpStarSubgroup`).
pub fn is_multiplicative_zp_star_name(raw: &str) -> bool {
    let base = split_assumption_base(raw).trim();
    let trimmed = base.strip_prefix("std.assump.").unwrap_or(base);
    let key = normalize_ident_key(trimmed);
    matches!(
        key.as_str(),
        "zpstar" | "multiplicativegroup" | "modmultgroup" | "fpstar" | "zstar"
    )
}

/// Exact catalog match for symmetric (Type-1) bilinear pairing names.
pub fn is_symmetric_pairing_name(raw: &str) -> bool {
    let base = split_assumption_base(raw).trim();
    let trimmed = base.strip_prefix("std.assump.").unwrap_or(base);
    let key = normalize_ident_key(trimmed);
    matches!(
        key.as_str(),
        "symmetricpairing" | "type1pairing" | "sympairing"
    )
}

/// Canonical PQ-safe assumption-family allowlist used by `prover`, `certcheck`,
/// and the Lean 4 kernel (`HopProofV2.isPqFamilyBase`).
///
/// Lowercases before stripping `std.assump.` so `STD.ASSUMP.MLWE` matches
/// identically across Rust and Lean.
pub fn is_pq_safe_disjunct_base(raw: &str) -> bool {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return false;
    }
    let lowered = trimmed.to_ascii_lowercase();
    let no_prefix = lowered.strip_prefix("std.assump.").unwrap_or(&lowered);
    let base = no_prefix
        .split_once('(')
        .map(|(b, _)| b.trim())
        .unwrap_or(no_prefix);
    let key = normalize_ident_key(base);
    matches!(
        key.as_str(),
        "mlwe"
            | "rlwe"
            | "lwe"
            | "msis"
            | "sis"
            | "ringsis"
            | "mlkem"
            | "mlkem512"
            | "mlkem768"
            | "mlkem1024"
            | "kyber"
            | "kyber512"
            | "kyber768"
            | "kyber1024"
            | "mldsa"
            | "mldsa44"
            | "mldsa65"
            | "mldsa87"
            | "dilithium"
            | "dilithium2"
            | "dilithium3"
            | "dilithium5"
            | "slhdsa"
            | "slhdsa128"
            | "slhdsa192"
            | "slhdsa256"
            | "sphincs"
            | "ntru"
            | "ntcf"
            | "latticetlp"
            | "pqtlp"
            | "lweltp"
            | "mlweltp"
            | "fndsa"
            | "falcon"
    )
}

/// Standard notions in `std.notions` v1 (Spec 15 Sec. 3.3 Wave 4).
pub fn is_known_std_notion(base: &str) -> bool {
    let key = base
        .trim()
        .strip_prefix("std.notions.")
        .unwrap_or(base.trim())
        .split('(')
        .next()
        .unwrap_or("")
        .replace(['-', ' '], "_")
        .to_ascii_lowercase();
    matches!(
        key.as_str(),
        "ind_cpa"
            | "sym_ind_cpa"
            | "ind_cca2"
            | "ow_cpa"
            | "euf_cma"
            | "suf_cma"
            | "prf"
            | "prp"
            | "sprp"
            | "cr"
            | "kem_ind_cpa"
            | "kem_ind_cca"
            | "hiding"
            | "binding"
            | "int_ctxt"
            | "ind_eav"
            | "ot_ind"
    )
}

pub fn canonical_assumption_name(raw: &str) -> String {
    raw.chars().filter(|c| !c.is_whitespace()).collect()
}

pub fn parse_assumption_parts(raw: &str) -> (String, Vec<String>) {
    let trimmed = raw.trim();
    let Some(open) = trimmed.find('(') else {
        return (trimmed.to_string(), Vec::new());
    };
    let Some(close) = trimmed.rfind(')') else {
        return (trimmed.to_string(), Vec::new());
    };
    if close <= open {
        return (trimmed.to_string(), Vec::new());
    }
    let base = trimmed[..open].trim().to_string();
    let inner = &trimmed[open + 1..close];
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    for ch in inner.chars() {
        match ch {
            '(' | '[' | '{' => {
                depth += 1;
                cur.push(ch);
            }
            ')' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                cur.push(ch);
            }
            ',' if depth == 0 => {
                let a = cur.trim();
                if !a.is_empty() {
                    args.push(a.to_string());
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    let last = cur.trim();
    if !last.is_empty() {
        args.push(last.to_string());
    }
    (base, args)
}

pub fn split_assumption_base(raw: &str) -> &str {
    raw.trim()
        .split_once('(')
        .map(|(base, _)| base.trim())
        .unwrap_or_else(|| raw.trim())
}

/// Exact stdlib primitive lookup mirroring the prover resolver.
pub fn lookup_stdlib_primitive_name(name: &str) -> Option<&'static str> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(p) = lookup_primitive_or_alias(trimmed) {
        return Some(p.name);
    }
    if let Some((_, short)) = trimmed.rsplit_once('.')
        && let Some(p) = lookup_primitive_or_alias(short)
    {
        return Some(p.name);
    }
    let key = normalize_ident_key(trimmed);
    let alias = match key.as_str() {
        "aes" | "aes128gcm" => "aes128",
        "aes256gcm" => "aes256",
        "aes192gcm" => "aes192",
        "3des" | "tdes" | "des3" | "tripledes" => "tripledes",
        "2des" | "des2" | "doubledes" => "doubledes",
        "salsa20" => "chacha20",
        _ => key.as_str(),
    };
    if let Some(p) = all_primitives()
        .iter()
        .find(|p| normalize_ident_key(p.name) == alias)
    {
        return Some(p.name);
    }
    if let Some(short) = trimmed.rsplit_once('.').map(|(_, s)| s) {
        let short_key = normalize_ident_key(short);
        return all_primitives()
            .iter()
            .find(|p| normalize_ident_key(p.name) == short_key)
            .map(|p| p.name);
    }
    None
}

pub fn lookup_curve_name(name: &str) -> Option<&'static str> {
    let key = normalize_ident_key(name);
    if key.is_empty() {
        return None;
    }
    let stripped = key.strip_prefix("curve").unwrap_or(&key);
    match stripped {
        "p192" | "secp192" | "secp192r1" => Some("Curve.P192"),
        "ristretto255" | "ristretto" => Some("Ristretto255"),
        "curve25519" | "25519" => Some("Curve25519"),
        "ed25519" => Some("Ed25519"),
        "x25519" => Some("X25519"),
        "p256" | "secp256" | "secp256r1" | "secp256k1" => Some("Curve.P256"),
        "p384" | "secp384" | "secp384r1" => Some("Curve.P384"),
        "p521" | "secp521" | "secp521r1" => Some("Curve.P521"),
        "448" | "curve448" => Some("Curve448"),
        "bls12381" => Some("BLS12-381"),
        "bn254" => Some("BN254"),
        _ => None,
    }
}

pub fn parse_rsa_modulus_bits(raw: &str) -> Option<f64> {
    let trimmed = raw.trim();
    let candidate = trimmed
        .split_once('=')
        .map(|(_, v)| v.trim())
        .unwrap_or(trimmed);
    let compact: String = candidate
        .chars()
        .filter(|c| !c.is_whitespace())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    for prefix in ["rsa", "rsw", "tlp", "factor", "paillier", "gnfs", "rabin", "vdf"] {
        if let Some(rest) = compact.strip_prefix(prefix) {
            let digits = rest.trim_matches(|c| c == '(' || c == ')' || c == '-' || c == '_');
            if !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
                if let Ok(v) = digits.parse::<f64>() && v.is_finite() && v >= 1.0 {
                    return Some(v);
                }
            }
        }
    }
    None
}

pub fn is_generic_metavariable_name(arg: &str) -> bool {
    let t = arg.trim();
    if t.is_empty() {
        return false;
    }
    if matches!(
        t,
        "n" | "q" | "k" | "N" | "T" | "G" | "F" | "E" | "K" | "D" | "P" | "S" | "Q"
            | "delay_T" | "rank" | "lambda" | "eta" | "sigma" | "Enc" | "Dec" | "PKE" | "KEM"
            | "SymEnc" | "MAC" | "Sig" | "Hash" | "BlockCipher" | "Aead" | "AEAD"
            | "QReg" | "BellPair" | "GGM" | "ROM" | "QROM" | "AGM" | "ICM" | "RO" | "XOF"
            | "RandomOracle" | "CRS" | "PAIR" | "Pair"
    ) {
        return true;
    }
    if t.len() <= 2 && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return true;
    }
    if let Some(rest) = t.strip_prefix("G")
        && ((!rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()))
            || (rest.starts_with('_')
                && rest.len() <= 7
                && rest[1..].chars().all(|c| c.is_ascii_alphanumeric() || c == '_')))
    {
        return true;
    }
    false
}

pub fn is_numeric_assumption_arg(s: &str) -> bool {
    let t = s.trim();
    if t.is_empty() {
        return true;
    }
    let is_finite_num = |x: &str| x.parse::<f64>().is_ok_and(|v| v.is_finite());
    if is_finite_num(t) {
        return true;
    }
    if let Some((b, e)) = t.split_once('^') {
        if is_finite_num(b.trim()) && is_finite_num(e.trim()) {
            return true;
        }
    }
    if let Some((n, d)) = t.split_once('/') {
        if is_finite_num(n.trim()) && is_finite_num(d.trim()) {
            return true;
        }
    }
    t.chars().all(|c| c.is_ascii_digit() || matches!(c, ' ' | '_' | '.' | '/' | '^' | '+'))
}

/// Resolve an assumption/capability base name in the given scope.
pub fn is_resolved_assumption_base(
    raw_base: &str,
    declared_assumptions: &std::collections::BTreeSet<String>,
    imported_assumptions: &std::collections::BTreeSet<String>,
    imported_notions: &std::collections::BTreeSet<String>,
    scope_prefixes: &std::collections::BTreeSet<String>,
) -> bool {
    let base = split_assumption_base(raw_base);
    if base.is_empty() {
        return false;
    }
    let low = base.to_ascii_lowercase();
    if declared_assumptions.contains(&low)
        || imported_assumptions.contains(&low)
        || imported_notions.contains(&low)
        || is_known_std_assumption(base)
        || is_known_std_notion(base)
    {
        return true;
    }
    if let Some((prefix, suffix)) = base.rsplit_once('.') {
        let prefix_in_scope = scope_prefixes.contains(prefix)
            || lookup_stdlib_primitive_name(prefix).is_some()
            || prefix.eq_ignore_ascii_case("ZKP")
            || prefix.eq_ignore_ascii_case("std.notions")
            || (prefix.eq_ignore_ascii_case("std.assump")
                && is_known_std_assumption(suffix));
        if prefix_in_scope {
            let suf_low = suffix.to_ascii_lowercase();
            if declared_assumptions.contains(&suf_low)
                || imported_assumptions.contains(&suf_low)
                || imported_notions.contains(&suf_low)
                || is_known_std_assumption(suffix)
                || is_known_std_notion(suffix)
            {
                return true;
            }
        }
    }
    false
}

/// Canonical check for known cryptographic capability / security-property names
/// accepted after a `<Scheme|Primitive|ZKP>.` prefix in `requires` clauses.
pub fn is_known_capability_name(name: &str) -> bool {
    let low = name.trim().to_ascii_lowercase();
    is_known_std_assumption(name)
        || is_known_std_notion(name)
        || matches!(
            low.as_str(),
            "hvzk"
                | "zeroknowledge"
                | "zk"
                | "soundness"
                | "knowledgesoundness"
                | "special_soundness"
                | "completeness"
                | "extractability"
                | "ind_cpa"
                | "ind_cca"
                | "ind_cca2"
                | "euf_cma"
                | "suf_cma"
                | "prf"
                | "prp"
                | "sprp"
                | "cr"
                | "hiding"
                | "binding"
        )
}

/// Returns true when a `requires` expression is an arithmetic/boolean precondition
/// (e.g. `delta >= 1`) rather than a cryptographic assumption or capability reference.
pub fn is_precondition_expr(expr: &proofoven_syntax::Expr) -> bool {
    use proofoven_syntax::{BinOp, Expr, UnaryOp};
    match expr {
        Expr::Binary { op, .. } => matches!(
            op,
            BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies
                | BinOp::Iff
                | BinOp::In
        ),
        Expr::Bool(_) | Expr::Int(_) | Expr::Float(_) | Expr::Str(_) | Expr::Bits { .. } => true,
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => true,
        _ => false,
    }
}
