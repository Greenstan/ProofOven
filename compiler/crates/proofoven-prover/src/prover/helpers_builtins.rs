use proofoven_ir::OvenVerdict;
use proofoven_syntax::{BinOp, Expr, ProofItem, Spanned};

use crate::bound_algebra::format_expr_compact;

pub(super) fn is_known_proof_builtin(name: &str) -> bool {
    matches!(
        name,
        // Proof & game DSL combinators / cryptographic oracles
        "Real"
            | "Ideal"
            | "Sim"
            | "Extract"
            | "Prove"
            | "ZKP"
            | "Adv"
            | "Pr"
            | "LazyRO"
            | "H"
            | "RO"
            | "ROM"
            | "RandomOracle"
            | "Enc"
            | "Dec"
            | "Sign"
            | "Verify"
            | "KeyGen"
            | "Mac"
            | "MAC"
            | "Hash"
            | "KDF"
            | "PRF"
            | "PRP"
            | "PRG"
            | "Commit"
            | "Open"
            | "Gen"
            | "Eval"
            | "Setup"
            | "Sample"
            | "Uniform"
            | "uniform"
            // Standard primitives & algebraic constructors
            | "SHA256"
            | "SHA3_256"
            | "BLAKE3"
            | "HMAC_SHA256"
            | "Poseidon2"
            | "Ascon"
            | "SPECK"
            | "AES128"
            | "AES_GCM"
            | "AES_CTR"
            | "AES_CFB"
            | "AES_OFB"
            | "AES_CMAC"
            | "ChaCha20"
            | "ChaCha20_Poly1305"
            | "ElGamal"
            | "Paillier"
            | "Rabin"
            | "GoldwasserMicali"
            | "RSA_OAEP"
            | "RSA_PSS"
            | "MLKEM"
            | "Shamir"
            | "SigmaBullets"
            | "FROST"
            | "IPFE"
            | "ABE"
            | "PuncturedPRF"
            | "BroadcastEnc"
            | "TraitorTracing"
            | "PathORAM"
            | "AdaptorSig"
            | "VDF"
            | "TLP"
            | "PQ_TLP"
            | "LatticeTLP"
            | "iO"
            | "PrimeOrderGroup"
            | "Curve"
            | "Ristretto255"
            | "P256"
            | "P384"
            | "BLS12_381"
            | "Z_p"
            | "Z_q"
            | "Z_26"
            | "F_p"
            | "GF"
            | "Matrix"
            | "Lattice"
            | "Domain"
            | "Elem"
            | "Set"
            | "Byte"
            | "Bits"
            | "Hex"
            | "Utf8"
            | "Int"
            | "Nat"
            | "Bool"
            // Core stdlib functions & constructors
            | "len"
            | "abs"
            | "min"
            | "max"
            | "xor_bytes"
            | "bytes"
            | "int"
            | "float"
            | "str"
            | "bool"
            | "pow"
            | "mod_pow"
            | "mod_inv"
            | "gcd"
            | "egcd"
            | "crt"
            | "assert"
            | "abort"
            | "print"
            | "log"
            | "push"
            | "append"
            | "range"
            | "set"
            | "list"
            | "map"
            | "keys"
            | "values"
            | "contains"
            | "filter"
            | "fold"
            | "zip"
            | "enumerate"
            | "chunks"
            | "flatten"
            | "count"
            | "sum"
            | "prod"
            | "floor"
            | "ceil"
            | "sqrt"
            | "log2"
            | "exp"
            | "choose"
            | "entropy"
            | "hist"
            | "bernoulli"
            | "cbd"
            | "discrete_gauss"
            | "from_bits"
            | "to_bits"
            | "from_bytes_be"
            | "from_bytes_le"
            | "to_bytes_be"
            | "to_bytes_le"
            | "gf_mul"
            | "det"
            | "find_generator"
            | "goldreich_levin_bit"
            | "batch_ec_mul"
            | "empty_set"
            | "diff"
            | "union"
            | "inter"
            | "Some"
            | "None"
            | "Ok"
            | "Err"
    )
}

/// Canonical registry of standard cryptographic assumptions (`Spec 14 PRF-06`),
/// shared with `proofoven-ir` static protocol header validation (PRO-03).
pub(super) fn is_known_std_assumption(base: &str) -> bool {
    proofoven_ir::assumptions::is_known_std_assumption(base)
}

pub(super) fn split_assump_base_and_params(raw: &str) -> (&str, Option<Vec<String>>) {
    let trimmed = raw.trim();
    if let Some(open) = trimmed.find('(') {
        let base = trimmed[..open].trim();
        let rest = trimmed[open + 1..].trim();
        let inner = rest.strip_suffix(')').unwrap_or(rest).trim();
        let mut params = Vec::new();
        if !inner.is_empty() {
            let mut depth = 0usize;
            let mut cur = String::new();
            for ch in inner.chars() {
                match ch {
                    '(' => {
                        depth += 1;
                        cur.push(ch);
                    }
                    ')' => {
                        depth = depth.saturating_sub(1);
                        cur.push(ch);
                    }
                    ',' if depth == 0 => {
                        let norm: String = cur
                            .chars()
                            .filter(|c| !c.is_whitespace())
                            .collect::<String>()
                            .to_ascii_lowercase();
                        if !norm.is_empty() {
                            params.push(norm);
                        }
                        cur.clear();
                    }
                    _ => cur.push(ch),
                }
            }
            let norm: String = cur
                .chars()
                .filter(|c| !c.is_whitespace())
                .collect::<String>()
                .to_ascii_lowercase();
            if !norm.is_empty() {
                params.push(norm);
            }
        }
        (base, Some(params))
    } else {
        (trimmed, None)
    }
}

pub(super) fn assump_matches(a: &str, b: &str) -> bool {
    if a.eq_ignore_ascii_case(b) {
        return true;
    }
    let (a_base, a_params) = split_assump_base_and_params(a);
    let (b_base, b_params) = split_assump_base_and_params(b);
    if !a_base.eq_ignore_ascii_case(b_base) {
        return false;
    }
    // AUD-PRV-2: When both sides carry parameters, they MUST match (`DDH(H)` != `DDH(G)`).
    // One-side parameterless compatibility (`DDH` vs `DDH(G)`) is preserved for `PRF-06`,
    // while `by reduce` ALSO verifies `assump_in_cone(&red_assump, assumption_cone)` directly
    // so bare `by reduce DDH` can NEVER bridge `for DDH(H)` to `assuming DDH(G)`!
    match (a_params, b_params) {
        (Some(ap), Some(bp)) => ap == bp,
        _ => true,
    }
}

pub(super) fn extract_claim_game_endpoints(expr: &Expr) -> Option<(String, String)> {
    match expr {
        Expr::Binary {
            op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
            lhs,
            rhs,
        } => {
            // DS:EXT-GW5-153: Preserve full call arguments and module qualification.
            let l = format_expr_compact(&lhs.node).trim().to_string();
            let r = format_expr_compact(&rhs.node).trim().to_string();
            if l.is_empty() || r.is_empty() {
                None
            } else {
                Some((l, r))
            }
        }
        _ => None,
    }
}

pub(super) fn assump_in_cone(target: &str, cone: &[String]) -> bool {
    cone.iter().any(|c| assump_matches(c, target))
}

pub(super) fn expr_string_or_compact(expr: &Expr) -> String {
    match expr {
        Expr::Str(s) => s.clone(),
        other => format_expr_compact(other),
    }
}

pub(super) fn proof_has_reduce_hop(items: &[Spanned<ProofItem>]) -> bool {
    for item in items {
        match &item.node {
            ProofItem::ByStrategy(s) if s.kind == "reduce" => return true,
            ProofItem::HopChain { hops, .. } => {
                if hops.iter().any(|h| h.strategy.kind == "reduce") {
                    return true;
                }
            }
            ProofItem::Case { body, .. } => {
                if proof_has_reduce_hop(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn is_it_assumption_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    low.starts_with("it_")
        || low.contains("info_theoretic")
        || low.contains("infotheoretic")
        || low == "uniform"
        || low == "perfect"
}

/// Verdict precedence: Raw > Burnt > Underbaked > BurntWeak > ParBaked > NoClaims > Proofed > Baked.
pub(super) fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    pub(super) fn rank(v: OvenVerdict) -> u8 {
        match v {
            OvenVerdict::Baked => 0,
            OvenVerdict::Proofed => 1,
            OvenVerdict::NoClaims => 2,
            OvenVerdict::ParBaked => 3,
            OvenVerdict::BurntWeak => 4,
            OvenVerdict::Underbaked => 5,
            OvenVerdict::Burnt => 6,
            OvenVerdict::Raw => 7,
        }
    }
    if rank(b) > rank(a) {
        b
    } else {
        a
    }
}

