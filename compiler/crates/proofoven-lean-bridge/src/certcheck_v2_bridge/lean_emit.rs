//! `emit_lean_from_cert_v2`: canonical `ProofCertificateV2` -> Lean 4 module.

use super::lean_prhl::lean_hop_evidence_v2;
use super::lean_terms::{
    lean_cnf_formula, lean_game_ir, lean_lrat_steps, lean_rat_bound, lean_rigor_level,
    lean_string_list,
};
use crate::emit::{lean_string, sanitize_module_name};
use proofoven_certcheck::{CheckLimits, ProofCertificateV2};

pub(super) fn serialize_cert_v2_struct(
    cert: &ProofCertificateV2,
    extra_checks: &mut Vec<String>,
    live_witnesses: &mut Vec<(String, String)>,
) -> String {
    // R3-BRG-06: Enforce Unicode blank-string parity (including NBSP `\u{00A0}`) in Lean checks.
    let limits = CheckLimits::default();
    if cert.protocol_name.trim().is_empty()
        || cert.theorem_name.trim().is_empty()
        || cert.claim_start.trim().is_empty()
        || cert.claim_end.trim().is_empty()
    {
        extra_checks.push("false".to_string());
    }
    for game in cert.games.values() {
        if proofoven_certcheck::game_ir::validate_game_limits(game, &limits).is_err() {
            extra_checks.push("false".to_string());
        }
    }
    let games_lits: Vec<String> = cert
        .games
        .iter()
        .map(|(k, g)| format!("({}, {})", lean_string(k), lean_game_ir(g)))
        .collect();
    let games_block = if games_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n    {}\n  ]", games_lits.join(",\n    "))
    };

    let hop_lits: Vec<String> = cert
        .hops
        .iter()
        .map(|hop| {
            let g_from = cert.games.get(&hop.from_game);
            let g_to = cert.games.get(&hop.to_game);
            let ev_lit = lean_hop_evidence_v2(
                &hop.evidence,
                g_from,
                g_to,
                &hop.loss,
                extra_checks,
                live_witnesses,
            );
            format!(
                "{{ fromGame := {}, toGame := {}, loss := {}, evidence := {ev_lit} }}",
                lean_string(&hop.from_game),
                lean_string(&hop.to_game),
                lean_rat_bound(&hop.loss)
            )
        })
        .collect();
    let hops_block = if hop_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n    {}\n  ]", hop_lits.join(",\n    "))
    };

    let lrat_lits: Vec<String> = cert
        .lrat_proofs
        .iter()
        .map(|p| format!("({}, {})", lean_cnf_formula(&p.cnf), lean_lrat_steps(&p.steps)))
        .collect();
    let lrat_block = if lrat_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[{}]", lrat_lits.join(", "))
    };

    format!(
        "{{\n\
           schemaVersion       := {}\n\
           rigorLevel          := {}\n\
           protocolName        := {}\n\
           theoremName         := {}\n\
           claimStart          := {}\n\
           claimEnd            := {}\n\
           games               := {games_block}\n\
           declaredAssumptions := {}\n\
           claimedBound        := {}\n\
           hops                := {hops_block}\n\
           lratProofs          := {lrat_block}\n\
         }}",
        cert.schema_version,
        lean_rigor_level(cert.rigor_level),
        lean_string(&cert.protocol_name),
        lean_string(&cert.theorem_name),
        lean_string(&cert.claim_start),
        lean_string(&cert.claim_end),
        lean_string_list(&cert.declared_assumptions),
        lean_rat_bound(&cert.claimed_bound),
    )
}

pub(super) const LEAN_V2_HELPERS: &str = r#"private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isValidBlake3Hex (s : String) : Bool :=
  s.data.length == 64 && s.data.all isLowerHexChar

private def isAllowedAxiom (ax : String) : Bool :=
  ax == "propext" || ax == "Classical.choice" || ax == "Quot.sound"

private def listNth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listNth? xs n

private def getSubExpr : CryptoExpr.ExprPath → CryptoExpr → Option CryptoExpr
  | [], e => some e
  | 0 :: rest, .unOp _ e => getSubExpr rest e
  | 0 :: rest, .binOp _ l _ => getSubExpr rest l
  | 1 :: rest, .binOp _ _ r => getSubExpr rest r
  | 0 :: rest, .letBind _ r _ => getSubExpr rest r
  | 1 :: rest, .letBind _ _ b => getSubExpr rest b
  | 0 :: rest, .sample _ _ b => getSubExpr rest b
  | idx :: rest, .app _ args =>
      match listNth? args idx with
      | some a => getSubExpr rest a
      | none => none
  | _, _ => none

private def notFreeInSubst (σ : CryptoExpr.Subst) (binder metavar : String) : Bool :=
  match CryptoExpr.lookupSubst σ metavar with
  | none => true
  | some e => !CryptoExpr.hasFreeVar binder e

private def binderVarLiteral (σ : CryptoExpr.Subst) (binder : String) : Bool :=
  match CryptoExpr.lookupSubst σ binder with
  | none => true
  | some e => e == .var binder

private def checkBinderFresh (ruleId : String) (σ : CryptoExpr.Subst) : Bool :=
  match ruleId with
  | "rw_otp_mask_elim" | "rw_add_mask_elim" | "rw_xor_mask_left_elim"
  | "rw_add_mask_left_elim" | "rw_mul_mask_left_elim" =>
      binderVarLiteral σ "k" && notFreeInSubst σ "k" "m"
  | "rw_gexp_blind" =>
      binderVarLiteral σ "r" && notFreeInSubst σ "r" "g" && notFreeInSubst σ "r" "x"
  | "rw_dead_sample_elim" | "rw_dead_sample_elim_zq" =>
      notFreeInSubst σ "k" "body"
  | "rw_sample_unused_elim" =>
      notFreeInSubst σ "x" "body"
  | "rw_kem_implicit_reject_uniform" =>
      binderVarLiteral σ "s" && notFreeInSubst σ "s" "ct"
  | "rw_hcoeff_cbc_iv_xor" =>
      binderVarLiteral σ "iv" && notFreeInSubst σ "iv" "k" && notFreeInSubst σ "iv" "m"
  | "rw_game_dead_assign_elim" =>
      notFreeInSubst σ "x" "b"
  | "rw_game_alpha_rename" =>
      notFreeInSubst σ "x" "b" && notFreeInSubst σ "y" "b"
  | _ => true

private def checkStepBinderFresh (s : CryptoExpr.CryptoExprStep) : Bool :=
  match CryptoExpr.lookupRule s.ruleId, getSubExpr s.path s.before with
  | some rule, some sub =>
      let pat := match s.dir with
        | .forward => rule.lhs
        | .backward => rule.rhs
      match CryptoExpr.matchPat pat sub [] with
      | some σ => checkBinderFresh s.ruleId σ
      | none => false
  | _, _ => false

"#;

fn lean_ident_from_dotted_if_safe(dotted: &str) -> Option<String> {
    let trimmed = dotted.trim();
    if trimmed.is_empty() {
        return None;
    }
    let segs: Vec<&str> = trimmed.split('.').collect();
    for seg in &segs {
        if seg.is_empty() {
            return None;
        }
        let mut chars = seg.chars();
        let first = chars.next()?;
        if !(first.is_ascii_alphabetic() || first == '_') {
            return None;
        }
        if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'') {
            return None;
        }
    }
    Some(format!("_root_.{}", segs.join(".")))
}

fn lean_name_expr_from_dotted(dotted: &str) -> String {
    let segs: Vec<&str> = dotted.split('.').filter(|s| !s.is_empty()).collect();
    if segs.is_empty() {
        return "Lean.Name.anonymous".to_string();
    }
    let mut acc = "Lean.Name.anonymous".to_string();
    for seg in segs {
        acc = format!("Lean.Name.str ({acc}) {}", lean_string(seg));
    }
    acc
}

/// Emit a complete, compiling Lean 4 `ProofCertificateV2` verification module directly
/// from a canonical `ProofCertificateV2`, proving:
/// 1. `cert_v2_sound : ProofCertificateV2.check certV2 = true ∧ certV2MetaValid = true := by decide`
///    (pure kernel reduction, ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`!)
/// 2. `cert_v2_chain_sound` derived directly from `ProofOven.Metatheory.GameIrSoundness.checkHopChainV2_sound`
/// 3. Compile-time `#eval` axiom hygiene audit verifying ONLY `[propext, Classical.choice, Quot.sound]`
///    (plus live existence & axiom audit for any `LeanWitnessV2 { live_verified: true }` theorem!).
pub fn emit_lean_from_cert_v2(cert: &ProofCertificateV2) -> String {
    let mod_seg = sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name));
    let module_ns = format!("ProofOven.Cert.V2.{mod_seg}");
    let expected_pure = cert.compute_pure_digest();

    let mut extra_checks = Vec::new();
    let mut live_witnesses = Vec::new();
    let cert_struct = serialize_cert_v2_struct(cert, &mut extra_checks, &mut live_witnesses);

    let extra_expr = if extra_checks.is_empty() {
        "true".to_string()
    } else {
        extra_checks.join(" && ")
    };

    let mut witness_type_checks = String::new();
    for (wthm, expected) in &live_witnesses {
        if let Some(ident) = lean_ident_from_dotted_if_safe(wthm) {
            witness_type_checks.push_str(&format!("example : {expected} := {ident}\n\n"));
        }
    }
    let witness_check_block = if live_witnesses.is_empty() {
        String::new()
    } else {
        let names_lit = live_witnesses
            .iter()
            .map(|(w, _)| lean_name_expr_from_dotted(w))
            .collect::<Vec<_>>()
            .join(", ");
        let mut blk = String::new();
        blk.push_str(&format!("  let witnessThms : List Name := [{names_lit}]\n"));
        blk.push_str("  for wthm in witnessThms do\n");
        blk.push_str("    if !env.contains wthm then\n");
        blk.push_str("      throwError \"E_LEAN_WITNESS_MISSING: unverified LeanWitnessV2 theorem {wthm}\"\n");
        blk.push_str("    let wAxioms := ((CollectAxioms.collect wthm).run env).run {} |>.2.axioms\n");
        blk.push_str("    for ax in wAxioms do\n");
        blk.push_str("      if !allowed.contains ax then\n");
        blk.push_str("        throwError \"E_LEAN_AXIOM_AUDIT_FAIL: forbidden axiom {ax} used by LeanWitnessV2 {wthm}\"\n");
        blk
    };

    let mut out = String::new();
    out.push_str("/-\n");
    out.push_str(&format!(
        "  Generated by proofoven-lean-bridge::emit_lean_from_cert_v2 ({module_ns})\n"
    ));
    out.push_str("  Phase 10 1-to-1 Live Lean 4 <-> proofoven-certcheck V2 Differential Oracle\n");
    out.push_str("-/\n\n");
    out.push_str("import Lean\n");
    out.push_str("import ProofOven.Kernel.HopProofV2\n");
    out.push_str("import ProofOven.Metatheory.GameIrSoundness\n\n");
    out.push_str("open ProofOven.Kernel\n");
    out.push_str("open ProofOven.Metatheory.GameIrSoundness\n\n");
    out.push_str(&format!("namespace {module_ns}\n\n"));
    out.push_str(LEAN_V2_HELPERS);

    out.push_str(&format!(
        "def certTypedIrBlake3 : String := {}\n\
         def certClaimedPureDigest : String := {}\n\
         def certExpectedPureDigest : String := {}\n\
         def certAxioms : List String := {}\n\n\
         def certV2 : ProofCertificateV2 := {cert_struct}\n\n\
         def certV2MetaValid : Bool :=\n\
           isValidBlake3Hex certTypedIrBlake3 &&\n\
           isValidBlake3Hex certClaimedPureDigest &&\n\
           (certClaimedPureDigest == certExpectedPureDigest) &&\n\
           certAxioms.all isAllowedAxiom &&\n\
           ({extra_expr})\n\n",
        lean_string(&cert.typed_ir_blake3),
        lean_string(&cert.proof_pure_digest),
        lean_string(&expected_pure),
        lean_string_list(&cert.axioms),
    ));

    out.push_str(
        "theorem cert_v2_sound :\n\
           ProofCertificateV2.check certV2 = true ∧\n\
           certV2MetaValid = true := by decide\n\n\
         theorem cert_v2_chain_sound\n\
             (E : CryptoExpr.CryptoCongruence) (hE : CryptoExpr.CanonicalTableValid E) :\n\
             sumHopLossesV2 certV2.hops ≤ certV2.claimedBound ∧\n\
             (lookupGame certV2.games certV2.claimStart).isSome = true ∧\n\
             (lookupGame certV2.games certV2.claimEnd).isSome = true ∧\n\
             checkGameContinuityV2 certV2.hops = true := by\n\
           have h := cert_v2_sound.1\n\
           unfold ProofCertificateV2.check at h\n\
           simp only [Bool.and_eq_true] at h\n\
           have hcs := checkHopChainV2_sound E hE certV2.games certV2.declaredAssumptions certV2.claimStart certV2.claimEnd certV2.hops certV2.claimedBound h.1.2\n\
           exact ⟨hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1⟩\n\n\
         #print axioms cert_v2_sound\n\
         #print axioms cert_v2_chain_sound\n\n",
    );

    out.push_str(&witness_type_checks);
    out.push_str("open Lean Elab Command in\n");
    out.push_str("#eval show CommandElabM Unit from do\n");
    out.push_str("  let env ← getEnv\n");
    out.push_str("  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n");
    out.push_str(&format!(
        "  let thms : List Name := [`{module_ns}.cert_v2_sound, `{module_ns}.cert_v2_chain_sound]\n"
    ));
    out.push_str("  for thm in thms do\n");
    out.push_str("    if !env.contains thm then\n");
    out.push_str("      throwError \"E_LEAN_AXIOM_AUDIT_FAIL: missing theorem {thm}\"\n");
    out.push_str("    let axioms := ((CollectAxioms.collect thm).run env).run {} |>.2.axioms\n");
    out.push_str("    for ax in axioms do\n");
    out.push_str("      if !allowed.contains ax then\n");
    out.push_str(
        "        throwError \"E_LEAN_AXIOM_AUDIT_FAIL: forbidden axiom {ax} used by {thm}\"\n",
    );
    out.push_str(&witness_check_block);
    out.push_str(&format!("\nend {module_ns}\n"));

    out
}
