//! `emit_lean_from_cert_v1`: canonical `ProofCertificateV1` -> Lean 4 module.

use super::lean_helpers::LEAN_V1_HELPERS;
use super::lean_terms::{
    lean_cnf_formula, lean_crypto_expr, lean_crypto_expr_steps, lean_lrat_steps, lean_non_neg_rat,
    lean_o2h_variant, lean_opt_reduction_endpoint_trace, lean_rat_bound, lean_rigor_level,
    lean_stat_method, lean_string_list,
};
use crate::emit::{lean_string, sanitize_module_name};
use proofoven_certcheck::{HopEvidence, HopProof, ProofCertificateV1, RatBound, StatMethod};

/// Emit Lean `HopEvidence` expression AND an accompanying Lean `Bool` expression checking
/// all fine-grained L3 certificate invariants (`proofoven-certcheck` parity checks).
fn lean_hop_evidence_and_extra(
    evidence: &HopEvidence,
    hop_loss: &RatBound,
    declared_assumptions_ident: &str,
) -> (String, String) {
    match evidence {
        HopEvidence::CryptoExprEquiv {
            lhs,
            rhs,
            steps,
            reversed,
        } => {
            let (start_expr, end_expr) = if *reversed { (rhs, lhs) } else { (lhs, rhs) };
            let (steps_lit, fresh_check) = lean_crypto_expr_steps(start_expr, end_expr, steps);
            let ev_lean = if *reversed {
                format!(
                    ".cryptoExprEquiv {} {} {steps_lit} true",
                    lean_crypto_expr(lhs),
                    lean_crypto_expr(rhs)
                )
            } else {
                format!(
                    ".cryptoExprEquiv {} {} {steps_lit}",
                    lean_crypto_expr(lhs),
                    lean_crypto_expr(rhs)
                )
            };
            let extra = format!(
                "(isZeroRatBound ({}) && {fresh_check})",
                lean_rat_bound(hop_loss)
            );
            (ev_lean, extra)
        }
        HopEvidence::LegacyRewriteEquiv { lhs, rhs, steps } => {
            let st_lits = steps
                .iter()
                .map(|s| {
                    format!(
                        "{{ ruleId := {}, direction := {}, beforeExp := {}, afterExp := {} }}",
                        lean_string(&s.rule_id),
                        lean_string(&s.direction),
                        lean_string(&s.before_exp),
                        lean_string(&s.after_exp)
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            let ev_lean = format!(
                ".rewriteEquiv {} {} [{st_lits}]",
                lean_string(lhs),
                lean_string(rhs)
            );
            // Already rejected by `checkCryptoExprHopChain`'s `isZeroTcb`, reinforced here.
            (ev_lean, "false".to_string())
        }
        HopEvidence::BadEvent(ev) => {
            let ev_lean = format!(
                ".badEvent {{ badFlag := {}, identicalOutside := {}, prBadBound := {} }}",
                lean_string(&ev.bad_flag),
                ev.identical_outside,
                lean_rat_bound(&ev.pr_bad_bound)
            );
            let extra = format!("(!isBlank {})", lean_string(&ev.bad_flag));
            (ev_lean, extra)
        }
        HopEvidence::Statistical(ev) => {
            let ev_lean = format!(
                ".statistical {{ method := {}, distanceMax := {}, detail := {} }}",
                lean_stat_method(&ev.method),
                lean_rat_bound(&ev.distance_max),
                lean_string(&ev.detail)
            );
            let method_extra = match &ev.method {
                StatMethod::Custom(name) => format!("(!isBlank {})", lean_string(name)),
                _ => "true".to_string(),
            };
            let extra = format!("({method_extra} && !isBlank {})", lean_string(&ev.detail));
            (ev_lean, extra)
        }
        HopEvidence::Reduction(ev) => {
            let (real_tr_lean, real_fresh) =
                lean_opt_reduction_endpoint_trace(ev.real_endpoint_trace.as_ref());
            let (ideal_tr_lean, ideal_fresh) =
                lean_opt_reduction_endpoint_trace(ev.ideal_endpoint_trace.as_ref());
            let ev_lean = format!(
                ".assumptionReduction {{ assumptionName := {}, adversaryName := {}, advantageFactor := {}, reductionLossTerm := {}, realEndpointTrace := {real_tr_lean}, idealEndpointTrace := {ideal_tr_lean} }}",
                lean_string(&ev.assumption_name),
                lean_string(&ev.adversary_name),
                lean_non_neg_rat(&ev.advantage_factor),
                lean_rat_bound(&ev.reduction_loss_term)
            );
            let extra = format!(
                "(!isBlank {} && !isBlank {} && ({declared_assumptions_ident}).contains {} && {real_fresh} && {ideal_fresh})",
                lean_string(&ev.assumption_name),
                lean_string(&ev.adversary_name),
                lean_string(&ev.assumption_name)
            );
            (ev_lean, extra)
        }
        HopEvidence::QromO2h(ev) => {
            let ev_lean = format!(
                ".qromO2h {{ variant := {}, queryCount := {}, extractBound := {}, detail := {} }}",
                lean_o2h_variant(ev.variant),
                ev.query_count,
                lean_rat_bound(&ev.extract_bound),
                lean_string(&ev.detail)
            );
            let extra = format!("(!isBlank {})", lean_string(&ev.detail));
            (ev_lean, extra)
        }
        HopEvidence::HCoeff(ev) => {
            let bad_lean = lean_rat_bound(&ev.bad_prob_bound);
            let ratio_lean = lean_rat_bound(&ev.ratio_deficit_bound);
            let total_expr = format!("(RatBound.add ({bad_lean}) ({ratio_lean}))");
            let ev_lean = format!(
                ".hCoeff {{ badTranscriptBound := {bad_lean}, goodRatioDeficit := {ratio_lean}, totalBound := {total_expr}, transcriptModel := {} }}",
                lean_string(&ev.bad_flag)
            );
            // Enforce non-blank bad_flag AND non-vacuous total.constPart < 1 (`!(1 ≤ constPart)`).
            let extra = format!(
                "(!isBlank {} && !(NonNegRat.one.leBool ({total_expr}).constPart))",
                lean_string(&ev.bad_flag)
            );
            (ev_lean, extra)
        }
        HopEvidence::Indiff(ev) => {
            let ev_lean = format!(
                ".indiff {{ simulatorName := {}, queryBudget := 1, capacityBits := 256, indiffBound := {} }}",
                lean_string(&ev.simulator),
                lean_rat_bound(&ev.dist_bound)
            );
            let extra = format!(
                "(!isBlank {} && !isBlank {} && !isBlank {} && {} && !isUnchoppedMerkleDamgard {})",
                lean_string(&ev.construction),
                lean_string(&ev.ideal_primitive),
                lean_string(&ev.simulator),
                ev.sim_isolated,
                lean_string(&ev.construction)
            );
            (ev_lean, extra)
        }
        HopEvidence::Agm(ev) => {
            let ev_lean = format!(
                ".agm {{ groupOrderBits := {}, polyDegree := {}, numGroupInputs := 1, extractionBound := {}, schemeTag := {} }}",
                ev.field_bits,
                ev.poly_degree,
                lean_rat_bound(&ev.extract_bound),
                lean_string(&ev.group_name)
            );
            let extra = format!(
                "(!isBlank {} && !isBlank {} && decide ({} ≥ 128) && !({} && !isPqHybridAssumption {} {declared_assumptions_ident}))",
                lean_string(&ev.group_name),
                lean_string(&ev.assumption_name),
                ev.field_bits,
                ev.quantum_threat,
                lean_string(&ev.assumption_name)
            );
            (ev_lean, extra)
        }
        HopEvidence::LeanWitness(ev) => {
            let ev_lean = format!(".leanWitness {}", lean_string(&ev.theorem_name));
            let extra = format!(
                "(!isBlank {} && ({}).all isAllowedAxiom)",
                lean_string(&ev.theorem_name),
                lean_string_list(&ev.axioms)
            );
            (ev_lean, extra)
        }
        HopEvidence::LratUnsat { cnf, steps } => {
            let cnf_lit = lean_cnf_formula(cnf);
            let steps_lit = lean_lrat_steps(steps);
            let ev_lean = format!(".cryptanalyticLrat {cnf_lit} {steps_lit}");
            // DEEP-SLV-01: unlinked V1 LratUnsat hop fails closed in both Rust and Lean.
            (ev_lean, "false".to_string())
        }
        HopEvidence::HybridLift { count_expr, inner } => {
            let (inner_lean, inner_extra) =
                lean_hop_evidence_and_extra(inner, hop_loss, declared_assumptions_ident);
            let ev_lean = format!(".hybridLift {} ({inner_lean})", lean_string(count_expr));
            let extra = format!("(!isBlank {} && {inner_extra})", lean_string(count_expr));
            (ev_lean, extra)
        }
        HopEvidence::CaseSplit { branches } => {
            if branches.is_empty() {
                (
                    ".admitHop \"empty CaseSplit\"".to_string(),
                    "false".to_string(),
                )
            } else {
                let mut branch_leans = Vec::with_capacity(branches.len());
                let mut branch_extras = Vec::with_capacity(branches.len());
                let loss_lit = lean_rat_bound(hop_loss);
                for br in branches {
                    let (b_lean, b_extra) =
                        lean_hop_evidence_and_extra(br, hop_loss, declared_assumptions_ident);
                    branch_leans.push(b_lean.clone());
                    branch_extras.push(format!(
                        "(({b_lean} : HopEvidence).isValidFor ({loss_lit}) && ({b_lean} : HopEvidence).isZeroTcb && ({b_lean} : HopEvidence).assumptionsDeclared {declared_assumptions_ident} && {b_extra})"
                    ));
                }
                let primary = branch_leans[0].clone();
                let extra = format!("({})", branch_extras.join(" && "));
                (primary, extra)
            }
        }
        HopEvidence::Admit { reason } => (
            format!(".admitHop {}", lean_string(reason)),
            "false".to_string(),
        ),
    }
}

fn hop_cert_summary(hop: &HopProof) -> String {
    let from = lean_string(&hop.from_game);
    let to = lean_string(&hop.to_game);
    match &hop.evidence {
        HopEvidence::Admit { reason } => {
            format!(".admitHop {from} {to} {} .zero", lean_string(reason))
        }
        HopEvidence::HybridLift { count_expr, inner } => {
            let dummy = HopProof {
                from_game: hop.from_game.clone(),
                to_game: hop.to_game.clone(),
                loss: hop.loss.clone(),
                evidence: (**inner).clone(),
            };
            format!(
                ".hybridLift {from} {to} (.var {}) ({})",
                lean_string(count_expr),
                hop_cert_summary(&dummy)
            )
        }
        HopEvidence::BadEvent(ev) => {
            format!(".badEvent {from} {to} {} .zero", lean_string(&ev.bad_flag))
        }
        HopEvidence::Statistical(ev) => {
            format!(".statistical {from} {to} {} .zero", lean_string(&ev.detail))
        }
        HopEvidence::Reduction(ev) => {
            format!(
                ".assumptionReduction {from} {to} {} (.const 1)",
                lean_string(&ev.assumption_name)
            )
        }
        HopEvidence::QromO2h(ev) => {
            format!(".qromO2h {from} {to} {} .zero", lean_string(&ev.detail))
        }
        HopEvidence::LeanWitness(ev) => {
            format!(
                ".leanEscape {from} {to} {}",
                lean_string(&ev.theorem_name)
            )
        }
        _ => format!(".eggEquiv {from} {to} []"),
    }
}

/// Emit a complete, compiling Lean 4 `HopProof.lean` / `CryptoExpr.lean` verification module
/// directly from a canonical `ProofCertificateV1`.
///
/// The emitted module mirrors `proofoven_certcheck::check_certificate` 1-to-1 so that the
/// exact same `ProofCertificateV1` can be verified simultaneously by pure-Rust
/// `proofoven-certcheck` AND live `lake env lean`.
pub fn emit_lean_from_cert_v1(cert: &ProofCertificateV1) -> String {
    let mod_seg = sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name));
    let module_ns = format!("ProofOven.Cert.V1.{mod_seg}");
    let expected_pure = cert.compute_pure_digest();

    let mut hop_proof_lits = Vec::with_capacity(cert.hops.len());
    let mut hop_extra_checks = Vec::with_capacity(cert.hops.len());
    let mut hop_cert_lits = Vec::with_capacity(cert.hops.len());

    for hop in &cert.hops {
        let (ev_lean, extra) =
            lean_hop_evidence_and_extra(&hop.evidence, &hop.loss, "certDeclaredAssumptions");
        hop_proof_lits.push(format!(
            "{{ fromGame := {}, toGame := {}, loss := {}, evidence := {} }}",
            lean_string(&hop.from_game),
            lean_string(&hop.to_game),
            lean_rat_bound(&hop.loss),
            ev_lean
        ));
        hop_extra_checks.push(extra);
        hop_cert_lits.push(hop_cert_summary(hop));
    }

    let hops_block = if hop_proof_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n    {}\n  ]", hop_proof_lits.join(",\n    "))
    };
    let hop_certs_block = if hop_cert_lits.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n    {}\n  ]", hop_cert_lits.join(",\n    "))
    };
    let extra_hops_expr = if hop_extra_checks.is_empty() {
        "true".to_string()
    } else {
        hop_extra_checks.join(" &&\n  ")
    };

    let attached_lrat_expr = if cert.lrat_proofs.is_empty() {
        "true".to_string()
    } else {
        cert.lrat_proofs
            .iter()
            .map(|p| {
                let cnf_lit = lean_cnf_formula(&p.cnf);
                let steps_lit = lean_lrat_steps(&p.steps);
                format!(
                    "(({cnf_lit}).all (fun c => c.all (fun l => l != (0 : Int))) && ProofOven.Kernel.Lrat.checkLrat {cnf_lit} {steps_lit})"
                )
            })
            .collect::<Vec<_>>()
            .join(" &&\n  ")
    };

    let mut out = String::new();
    out.push_str("/-\n");
    out.push_str(&format!("  Generated by proofoven-lean-bridge::emit_lean_from_cert_v1 ({module_ns})\n"));
    out.push_str("  1-to-1 Live Lean 4 <-> proofoven-certcheck Differential Oracle Module\n");
    out.push_str("-/\n\n");
    out.push_str("import Lean\n");
    out.push_str("import ProofOven.Kernel\n\n");
    out.push_str("open ProofOven.Kernel\n\n");
    out.push_str(&format!("namespace {module_ns}\n\n"));

    // Pure-Init Lean 4 helper predicates matching `proofoven-certcheck` 1-to-1.
    out.push_str(LEAN_V1_HELPERS);


    out.push_str(&format!(
        "def certMeta : ProofCertificateV1 String := {{\n\
           schemaVersion       := {}\n\
           protocolBlake3      := {}\n\
           scenarioId          := {}\n\
           rigorLevel          := {}\n\
           targetClaim         := .gameIndist\n\
           declaredAssumptions := {}\n\
           hops                := {hop_certs_block}\n\
           finalBoundAst       := .zero\n\
           axiomPolicy         := .strictClassical\n\
         }}\n\n\
         def certProtocolName : String := {}\n\
         def certTheoremName : String := {}\n\
         def certClaimStart : String := {}\n\
         def certClaimEnd : String := {}\n\
         def certTypedIrBlake3 : String := {}\n\
         def certClaimedPureDigest : String := {}\n\
         def certExpectedPureDigest : String := {}\n\
         def certAxioms : List String := {}\n\
         def certDeclaredAssumptions : List String := {}\n\
         def certClaimed : RatBound := {}\n\
         def certHops : List HopProof := {hops_block}\n\n",
        cert.schema_version,
        lean_string(&cert.typed_ir_blake3),
        lean_string(&cert.theorem_name),
        lean_rigor_level(cert.rigor_level),
        lean_string_list(&cert.declared_assumptions),
        lean_string(&cert.protocol_name),
        lean_string(&cert.theorem_name),
        lean_string(&cert.claim_start),
        lean_string(&cert.claim_end),
        lean_string(&cert.typed_ir_blake3),
        lean_string(&cert.proof_pure_digest),
        lean_string(&expected_pure),
        lean_string_list(&cert.axioms),
        lean_string_list(&cert.declared_assumptions),
        lean_rat_bound(&cert.claimed_bound),
    ));

    out.push_str(&format!(
        "def certExtraChecks : Bool :=\n\
           (!isBlank certProtocolName) &&\n\
           (!isBlank certTheoremName) &&\n\
           (!isBlank certClaimStart) &&\n\
           (!isBlank certClaimEnd) &&\n\
           isValidBlake3Hex certTypedIrBlake3 &&\n\
           isValidBlake3Hex certClaimedPureDigest &&\n\
           (certClaimedPureDigest == certExpectedPureDigest) &&\n\
           certAxioms.all isAllowedAxiom &&\n\
           checkEndpoints certClaimStart certClaimEnd certHops &&\n\
           certHops.all (fun h => h.evidence.assumptionsDeclared certDeclaredAssumptions) &&\n\
           ({extra_hops_expr}) &&\n\
           ({attached_lrat_expr})\n\n"
    ));

    out.push_str(
        "theorem cert_v1_valid :\n\
           certMeta.isStrictL3Valid = true ∧\n\
           checkCryptoExprHopChain certHops certClaimed = true ∧\n\
           certExtraChecks = true := by decide\n\n\
         theorem cert_v1_bound_sound : sumHopLosses certHops ≤ certClaimed := by\n\
           have h := cert_v1_valid.2.1\n\
           unfold checkCryptoExprHopChain at h\n\
           simp only [Bool.and_eq_true] at h\n\
           exact hop_chain_bound_sound certHops certClaimed h.1\n\n\
         #print axioms cert_v1_valid\n\
         #print axioms cert_v1_bound_sound\n\n",
    );

    out.push_str(&format!(
        "open Lean Elab Command in\n\
         #eval show CommandElabM Unit from do\n\
           let env ← getEnv\n\
           let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n\
           let thms : List Name := [`{module_ns}.cert_v1_valid, `{module_ns}.cert_v1_bound_sound]\n\
           for thm in thms do\n\
             if !env.contains thm then\n\
               throwError \"E_LEAN_AXIOM_AUDIT_FAIL: missing theorem {{thm}}\"\n\
             let axioms := ((CollectAxioms.collect thm).run env).run {{}} |>.2.axioms\n\
             for ax in axioms do\n\
               if !allowed.contains ax then\n\
                 throwError \"E_LEAN_AXIOM_AUDIT_FAIL: forbidden axiom {{ax}} used by {{thm}}\"\n\n\
         end {module_ns}\n"
    ));

    out
}
