//! Lean 4 module emitter for `ProofCertificateV3Correct`.

use super::types::{
    CCMethod, CDomain, CExpr, CorrectProof, DerivedRule, ProofCertificateV3Correct,
};

// ============================================================================
// 5. Lean 4 Module Emitter
// ============================================================================

fn lean_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn sanitize_lean_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_').to_string();
    let mut s = if trimmed.is_empty() {
        "scheme".to_string()
    } else {
        trimmed
    };
    if s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        s.insert(0, 'm');
    }
    match s.as_str() {
        "def" | "theorem" | "lemma" | "example" | "inductive" | "structure" | "where" | "match"
        | "with" | "fun" | "let" | "if" | "then" | "else" | "import" | "namespace" | "end"
        | "section" | "in" | "do" | "by" | "class" | "instance" | "open" | "export" | "private"
        | "protected" | "noncomputable" | "abbrev" | "axiom" | "constant" | "variable"
        | "universe" | "have" | "show" | "calc" | "forall" | "exists" | "true" | "false"
        | "Type" | "Prop" | "Sort" | "return" | "for" | "while" | "mut" | "try" | "catch"
        | "finally" | "throw" | "sorry" | "admit" | "partial" | "unsafe" | "mutual"
        | "deriving" | "extends" => format!("po_{s}"),
        _ => s,
    }
}

fn emit_lean_domain(d: &CDomain) -> String {
    match d {
        CDomain::Nat(b) => format!("(.nat {b})"),
        CDomain::Bool => ".bool".to_string(),
        CDomain::Pair(a, b) => format!("(.pair {} {})", emit_lean_domain(a), emit_lean_domain(b)),
        CDomain::ListOf(elem, Some(n)) => {
            format!("(.listOf {} (some {n}))", emit_lean_domain(elem))
        }
        CDomain::ListOf(elem, None) => format!("(.listOf {} none)", emit_lean_domain(elem)),
        CDomain::AnyNat => ".anyNat".to_string(),
    }
}

fn emit_lean_expr(e: &CExpr) -> String {
    match e {
        CExpr::Var(s) => format!("(.var {})", lean_quote(s)),
        CExpr::NatLit(n) => format!("(.natLit {n})"),
        CExpr::BoolLit(b) => format!("(.boolLit {b})"),
        CExpr::Pair(a, b) => format!("(.pair {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Fst(a) => format!("(.fst {})", emit_lean_expr(a)),
        CExpr::Snd(a) => format!("(.snd {})", emit_lean_expr(a)),
        CExpr::ListNil => ".listNil".to_string(),
        CExpr::ListCons(a, b) => {
            format!("(.listCons {} {})", emit_lean_expr(a), emit_lean_expr(b))
        }
        CExpr::MapList { var, list, body } => format!(
            "(.mapList {} {} {})",
            lean_quote(var),
            emit_lean_expr(list),
            emit_lean_expr(body)
        ),
        CExpr::MapRange { var, bound, body } => format!(
            "(.mapRange {} {} {})",
            lean_quote(var),
            emit_lean_expr(bound),
            emit_lean_expr(body)
        ),
        CExpr::ZipMap {
            var_a,
            var_b,
            list_a,
            list_b,
            body,
        } => format!(
            "(.zipMap {} {} {} {} {})",
            lean_quote(var_a),
            lean_quote(var_b),
            emit_lean_expr(list_a),
            emit_lean_expr(list_b),
            emit_lean_expr(body)
        ),
        CExpr::Len(a) => format!("(.len {})", emit_lean_expr(a)),
        CExpr::Index(a, b) => format!("(.index {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Add(a, b) => format!("(.add {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Sub(a, b) => format!("(.sub {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Mul(a, b) => format!("(.mul {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Mod(a, b) => format!("(.mod {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Xor(a, b) => format!("(.xor {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::BitAnd(a, b) => format!("(.bitAnd {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::BitOr(a, b) => format!("(.bitOr {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Shl(a, b) => format!("(.shl {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Shr(a, b) => format!("(.shr {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Eq(a, b) => format!("(.eq {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Lt(a, b) => format!("(.lt {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Le(a, b) => format!("(.le {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::BNot(a) => format!("(.bnot {})", emit_lean_expr(a)),
        CExpr::BAnd(a, b) => format!("(.band {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::BOr(a, b) => format!("(.bor {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Ite(c, t, f) => format!(
            "(.ite {} {} {})",
            emit_lean_expr(c),
            emit_lean_expr(t),
            emit_lean_expr(f)
        ),
        CExpr::LetIn { name, value, body } => format!(
            "(.letIn {} {} {})",
            lean_quote(name),
            emit_lean_expr(value),
            emit_lean_expr(body)
        ),
        CExpr::ModAdd(a, b, q) => {
            format!("(.modAdd {} {} {q})", emit_lean_expr(a), emit_lean_expr(b))
        }
        CExpr::ModSub(a, b, q) => {
            format!("(.modSub {} {} {q})", emit_lean_expr(a), emit_lean_expr(b))
        }
        CExpr::RotList { left, list, amount } => format!(
            "(.rotList {} {} {})",
            if *left { "true" } else { "false" },
            emit_lean_expr(list),
            emit_lean_expr(amount)
        ),
        CExpr::ReverseList(a) => format!("(.reverseList {})", emit_lean_expr(a)),
        CExpr::NatList(xs) => format!(
            "(.natList [{}])",
            xs.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", ")
        ),
        CExpr::Err => ".err".to_string(),
    }
}

fn emit_lean_method(m: &CCMethod) -> String {
    let params: Vec<String> = m.params.iter().map(|p| lean_quote(p)).collect();
    let pre = match &m.precondition {
        None => "none".to_string(),
        Some(e) => format!("(some {})", emit_lean_expr(e)),
    };
    format!(
        "{{ params := [{}], body := {}, precondition := {} }}",
        params.join(", "),
        emit_lean_expr(&m.body),
        pre
    )
}

fn emit_lean_proof(p: &CorrectProof) -> String {
    match p {
        CorrectProof::Exhaustive => ".exhaustive".to_string(),
        CorrectProof::XorScalar => ".xorScalar".to_string(),
        CorrectProof::XorListScalarKey => ".xorListScalarKey".to_string(),
        CorrectProof::XorZipKey => ".xorZipKey".to_string(),
        CorrectProof::AddModScalar(q) => format!("(.addModScalar {q})"),
        CorrectProof::AddModListScalarKey(q) => format!("(.addModListScalarKey {q})"),
        CorrectProof::AddModZipKey(q) => format!("(.addModZipKey {q})"),
        CorrectProof::Derived { rules } => {
            let parts: Vec<String> = rules.iter().map(emit_lean_derived_rule).collect();
            format!("(.derived [{}])", parts.join(", "))
        }
    }
}

fn emit_lean_rule_list(items: &[u64]) -> String {
    format!(
        "[{}]",
        items.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", ")
    )
}

fn emit_lean_derived_rule(r: &DerivedRule) -> String {
    match r {
        DerivedRule::XorScalar { other } => format!("(.xorScalar {})", emit_lean_expr(other)),
        DerivedRule::XorList { other } => format!("(.xorList {})", emit_lean_expr(other)),
        DerivedRule::AddMod { q, other, lhs_data } => format!(
            "(.addMod {q} {} {})",
            emit_lean_expr(other),
            if *lhs_data { "true" } else { "false" }
        ),
        DerivedRule::SubMod { q, other, lhs_data } => format!(
            "(.subMod {q} {} {})",
            emit_lean_expr(other),
            if *lhs_data { "true" } else { "false" }
        ),
        DerivedRule::MapList { inner } => {
            format!("(.mapList {})", emit_lean_derived_rule(inner))
        }
        DerivedRule::RotList { left, amount } => format!(
            "(.rotList {} {})",
            if *left { "true" } else { "false" },
            emit_lean_expr(amount)
        ),
        DerivedRule::ReverseList => "(.reverseList)".to_string(),
        DerivedRule::Permute { perm, inv } => format!(
            "(.permute {} {})",
            emit_lean_rule_list(perm),
            emit_lean_rule_list(inv)
        ),
        DerivedRule::Sbox { table, inv_table } => format!(
            "(.sbox {} {})",
            emit_lean_rule_list(table),
            emit_lean_rule_list(inv_table)
        ),
        DerivedRule::Feistel { f } => format!("(.feistel {})", emit_lean_expr(f)),
        DerivedRule::SwapPair => "(.swapPair)".to_string(),
        DerivedRule::Loop { values, var, body } => format!(
            "(.loop {} {} [{}])",
            emit_lean_rule_list(values),
            lean_quote(var),
            body.iter().map(emit_lean_derived_rule).collect::<Vec<_>>().join(", ")
        ),
        DerivedRule::Unsupported => "(.unsupported)".to_string(),
    }
}

pub fn emit_lean_v3_correct_module(cert: &ProofCertificateV3Correct) -> String {
    let thm_id = sanitize_lean_ident(&cert.theorem_name);
    let core_id = format!("{thm_id}_core");
    let proof_id = format!("{thm_id}_proof");
    let mut out = String::new();
    let theorem_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.theorem_name);
    let scheme_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.scheme_name);
    let core_blake3 = crate::core_v3::sanitize_lean_block_comment_field(&cert.core_blake3);
    out.push_str("/-\n");
    out.push_str("  Generated by proofoven-certcheck::core_v3_correct::emit_lean_v3_correct_module\n");
    out.push_str(&format!("  Obligation: {} (scheme `{}`)\n", theorem_name, scheme_name));
    out.push_str(&format!("  Core BLAKE3: {}\n", core_blake3));
    out.push_str(&format!("  Proof method: {}\n", cert.proof.kind_label()));
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel.CoreV3Correct\n\n");
    out.push_str("open ProofOven.Kernel.CoreV3Correct\n\n");
    out.push_str("set_option maxRecDepth 100000\n\n");
    out.push_str(&format!("def {core_id} : CCScheme := {{\n"));
    out.push_str(&format!("  schemeName := {},\n", lean_quote(&cert.core.scheme_name)));
    out.push_str(&format!("  kind := {},\n", cert.core.kind.as_lean()));
    out.push_str(&format!("  keyDomain := {},\n", emit_lean_domain(&cert.core.key_domain)));
    out.push_str(&format!("  msgDomain := {},\n", emit_lean_domain(&cert.core.msg_domain)));
    out.push_str(&format!("  encrypt := {},\n", emit_lean_method(&cert.core.encrypt)));
    out.push_str(&format!("  decrypt := {}\n", emit_lean_method(&cert.core.decrypt)));
    out.push_str("}\n\n");
    let cert_id = format!("{thm_id}_cert");
    out.push_str(&format!("def {proof_id} : CorrectProof := {}\n\n", emit_lean_proof(&cert.proof)));
    out.push_str(&format!("def {cert_id} : CorrectCertV3 := {{\n"));
    out.push_str(&format!("  schemaVersion := {},\n", cert.schema_version));
    out.push_str(&format!("  kind := {},\n", lean_quote(&cert.kind)));
    out.push_str(&format!("  theoremName := {},\n", lean_quote(&cert.theorem_name)));
    out.push_str(&format!("  schemeName := {},\n", lean_quote(&cert.scheme_name)));
    out.push_str(&format!("  schemeKind := {},\n", lean_quote(&cert.scheme_kind)));
    out.push_str(&format!("  core := {core_id},\n"));
    out.push_str(&format!("  proof := {proof_id},\n"));
    out.push_str(&format!("  coreDigest := {}\n", lean_quote(&cert.core_blake3)));
    out.push_str("}\n\n");
    out.push_str(&format!(
        "theorem {cert_id}_valid : checkCorrectCertV3 {cert_id} = true := by decide\n\n"
    ));
    out.push_str(&format!(
        "theorem {thm_id} : CorrectObligation {core_id} := by\n  apply checkProof_sound {core_id} {proof_id}\n  have h := {cert_id}_valid\n  simp only [checkCorrectCertV3, Bool.and_eq_true] at h\n  exact h.2\n\n"
    ));
    out.push_str(&format!("#print axioms {thm_id}\n"));
    out
}
