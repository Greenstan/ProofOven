use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::schemes::SchemeKind;
use proofoven_ir::CorruptionMode;
use proofoven_syntax::{Expr, ProtoStmt, Spanned, TopDecl};

use super::horn::HornClause;
use super::lower::LoweredProtocolModel;
use super::lower_helpers::stmts_sample_fresh;
use super::lower_party::lower_party_block;
use super::lower_secrets::collect_structural_secret_info_proto;
use super::msr_types::{MsrFact, MsrInitialState, MsrRule, TraceProperty};
use super::term::Term;

pub(super) fn collect_protocol_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut Vec<&'a Spanned<TopDecl>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Protocol { .. } => out.push(item),
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_protocol_decls(body, out),
            _ => {}
        }
    }
}

#[derive(Debug, Default)]
pub(super) struct StructuralSecretInfo {
    pub(super) explicit_secret_vars: BTreeSet<String>,
    pub(super) key_slot_vars: BTreeSet<String>,
    pub(super) nonce_slot_vars: BTreeSet<String>,
    pub(super) leaked_vars: BTreeSet<String>,
    pub(super) declassified_vars: BTreeSet<String>,
    pub(super) pke_parties: BTreeSet<String>,
    pub(super) schemes: BTreeMap<String, SchemeKind>,
    pub(super) lowering_errors: Vec<String>,
}

#[derive(Debug, Clone)]
pub(super) struct PendingMsg {
    pub(super) from: String,
    pub(super) field_names: Vec<String>,
    pub(super) field_is_group: Vec<bool>,
    pub(super) pke_plaintext: Option<Term>,
    pub(super) pke_elem_origins: Vec<Option<(String, String)>>,
    pub(super) expected_shape: Term,
}

#[derive(Debug, Default)]
pub(super) struct LowerProtoState {
    pub(super) parties: BTreeSet<String>,
    pub(super) party_list: Vec<String>,
    pub(super) party_env: BTreeMap<String, BTreeMap<String, Term>>,
    pub(super) party_group_vars: BTreeMap<String, BTreeSet<String>>,
    pub(super) party_step: BTreeMap<String, usize>,
    pub(super) party_state_vars: BTreeMap<String, Vec<String>>,
    pub(super) party_peer_vars: BTreeMap<String, BTreeMap<String, (String, String)>>,
    pub(super) party_var_origin: BTreeMap<String, BTreeMap<String, (String, String)>>,
    /// Maps recipient -> pending incoming messages.
    pub(super) pending_in: BTreeMap<String, Vec<PendingMsg>>,
    pub(super) secret_info: StructuralSecretInfo,
    pub(super) schemes: BTreeMap<String, SchemeKind>,
    pub(super) rules: Vec<MsrRule>,
    pub(super) horn_clauses: Vec<HornClause>,
    pub(super) secrets_emitted: Vec<Term>,
    pub(super) has_verify: bool,
    pub(super) has_on_heal: bool,
    pub(super) on_heal_refreshes: bool,
    pub(super) on_heal_args: Vec<String>,
    pub(super) threat_is_malicious: bool,
    pub(super) uses_party_pke: bool,
    pub(super) uses_claim_secret: bool,
    pub(super) lowering_incomplete: bool,
    pub(super) lowering_incomplete_reasons: Vec<String>,
    pub(super) rule_seq: usize,
}

const DISHONEST_PEER_ID: &str = "DishonestI";

pub(super) fn record_lowering_incomplete(st: &mut LowerProtoState, reason: impl Into<String>) {
    let msg = reason.into();
    st.lowering_incomplete = true;
    if !st.lowering_incomplete_reasons.contains(&msg) {
        st.lowering_incomplete_reasons.push(msg);
    }
}

pub(super) fn match_key_owner(ident: &str, prefix: &str, parties: &[String]) -> Option<String> {
    let suffix = ident.strip_prefix(prefix)?;
    if suffix.is_empty() {
        return None;
    }
    for p in parties {
        if p == suffix {
            return Some(p.clone());
        }
    }
    let ci_matches: Vec<&String> = parties
        .iter()
        .filter(|p| p.eq_ignore_ascii_case(suffix))
        .collect();
    if ci_matches.len() == 1 {
        return Some(ci_matches[0].clone());
    }
    if ci_matches.len() > 1 {
        return None;
    }
    if suffix.len() == 1 && suffix.as_bytes()[0].is_ascii_alphabetic() {
        let suf_lower = suffix.to_ascii_lowercase();
        let matches: Vec<&String> = parties
            .iter()
            .filter(|p| p.to_ascii_lowercase().starts_with(&suf_lower))
            .collect();
        if matches.len() == 1 {
            return Some(matches[0].clone());
        }
    }
    None
}

pub(super) fn lower_single_protocol(
    name: &str,
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
    pir: Option<&proofoven_ir::ProtocolIr>,
    schemes: &BTreeMap<String, SchemeKind>,
) -> LoweredProtocolModel {
    let mut st = LowerProtoState::default();
    st.schemes = schemes.clone();
    st.secret_info.schemes = schemes.clone();
    if let Some(p) = pir {
        for party in &p.parties {
            st.parties.insert(party.clone());
        }
    }

    // First pass: gather all party names and structural secret/key/declassification info
    gather_parties(body, &mut st.parties);
    if st.parties.is_empty() {
        st.parties.insert("Alice".to_string());
        st.parties.insert("Bob".to_string());
    }
    st.party_list = st.parties.iter().cloned().collect();
    collect_structural_secret_info_proto(body, &st.party_list, &mut st.secret_info);
    let lowering_errs = std::mem::take(&mut st.secret_info.lowering_errors);
    for err in lowering_errs {
        record_lowering_incomplete(&mut st, err);
    }

    st.threat_is_malicious = pir
        .and_then(|p| p.corruption_mode.as_ref())
        .is_some_and(|m| {
            matches!(
                m,
                CorruptionMode::Malicious | CorruptionMode::Mobile { .. } | CorruptionMode::Adaptive
            )
        })
        || threat.is_some_and(|t| {
            let tl = t.to_lowercase();
            tl.contains("malicious")
                || tl.contains("active")
                || tl.contains("dolev")
                || tl.contains("byzantine")
                || tl.contains("mobile")
                || tl.contains("adaptive")
        });
    st.uses_party_pke = !st.secret_info.pke_parties.is_empty();

    let mut initial = MsrInitialState::default();
    for p in &st.parties {
        initial.initial_knowledge.push(Term::pub_const(p));
        initial.linear_facts.push(MsrFact::linear(
            format!("Step_{p}"),
            vec![Term::pub_const("0")],
        ));
        st.party_step.insert(p.clone(), 0);
        st.party_env.insert(p.clone(), BTreeMap::new());
        st.party_group_vars.insert(p.clone(), BTreeSet::new());
        st.party_var_origin.insert(p.clone(), BTreeMap::new());
    }

    // Second pass: lower rounds, party blocks, send arrows, and on_heal handlers
    lower_proto_stmts(body, &mut st, 0);

    // Populate Ltk/Pk facts if any lowered rule references long-term keys or party PKE keys.
    let uses_ltk = st.uses_party_pke
        || st.rules.iter().any(|r| {
            r.premises
                .iter()
                .any(|p| matches!(p, MsrFact::Persist(n, _) if n == "Ltk" || n == "Pk"))
        });
    if uses_ltk {
        for p in &st.parties {
            let sk = Term::fresh(format!("ltk_{p}"), 0);
            initial
                .persist_facts
                .push(MsrFact::persist("Ltk", vec![Term::pub_const(p), sk.clone()]));
            initial
                .persist_facts
                .push(MsrFact::persist("Pk", vec![Term::pub_const(p), Term::pk(sk.clone())]));
            initial.initial_knowledge.push(Term::pk(sk));
            if st.threat_is_malicious && st.uses_party_pke {
                initial
                    .persist_facts
                    .push(MsrFact::persist("Honest", vec![Term::pub_const(p)]));
            }
        }
        // Under malicious threat models with party-owned PKE keys, model a legitimate
        // dishonest insider whose secret key is known to the adversary (Lowe's MitM).
        if st.threat_is_malicious && st.uses_party_pke {
            let dish_id = Term::pub_const(DISHONEST_PEER_ID);
            let dish_sk = Term::fresh(format!("ltk_{DISHONEST_PEER_ID}"), 0);
            let dish_pk = Term::pk(dish_sk.clone());
            initial
                .persist_facts
                .push(MsrFact::persist("Ltk", vec![dish_id.clone(), dish_sk.clone()]));
            initial
                .persist_facts
                .push(MsrFact::persist("Pk", vec![dish_id.clone(), dish_pk.clone()]));
            initial.initial_knowledge.push(dish_id);
            initial.initial_knowledge.push(dish_pk);
            initial.initial_knowledge.push(dish_sk);
        }
    }

    if st.uses_claim_secret {
        st.rules.push(MsrRule::new(
            format!("{name}_CheckHonestSecret"),
            vec![
                MsrFact::linear(
                    "ClaimSecret",
                    vec![Term::var("claim_peer"), Term::var("claim_val")],
                ),
                MsrFact::persist("Honest", vec![Term::var("claim_peer")]),
            ],
            vec![MsrFact::action("Secret", vec![Term::var("claim_val")])],
            vec![],
        ));
    }

    // If protocol has a Mobile/Adaptive threat or `on_heal` hook, emit Compromise + Heal rules
    let is_mobile_or_adaptive = pir
        .and_then(|p| p.corruption_mode.as_ref())
        .is_some_and(|m| matches!(m, CorruptionMode::Mobile { .. } | CorruptionMode::Adaptive))
        || threat.is_some_and(|t| {
            let tl = t.to_lowercase();
            tl.contains("mobile") || tl.contains("adaptive")
        });

    let mut properties = Vec::new();
    let has_secrets = !st.secrets_emitted.is_empty();

    if st.has_on_heal {
        let member = st
            .on_heal_args
            .first()
            .cloned()
            .or_else(|| st.parties.iter().next().cloned())
            .unwrap_or_else(|| "Member".to_string());
        let epoch0_key = Term::fresh("epoch0_key", 0);
        initial.linear_facts.push(MsrFact::linear(
            "EpochState",
            vec![Term::pub_const(&member), epoch0_key.clone()],
        ));

        // Compromise rule: leaks epoch0_key and marks state compromised
        st.rules.push(MsrRule::new(
            format!("{name}_Compromise"),
            vec![MsrFact::linear(
                "EpochState",
                vec![Term::var("m"), Term::var("ek0")],
            )],
            vec![MsrFact::action("Compromise", vec![Term::var("m")])],
            vec![
                MsrFact::linear("CompromisedState", vec![Term::var("m"), Term::var("ek0")]),
                MsrFact::out(Term::var("ek0")),
            ],
        ));

        // OnHeal rule: refreshes with fresh entropy iff `on_heal` body samples randomness
        if st.on_heal_refreshes {
            let healed_key = Term::kdf(vec![Term::var("delta_share"), Term::var("m")]);
            st.rules.push(MsrRule::new(
                format!("{name}_OnHeal"),
                vec![
                    MsrFact::linear("CompromisedState", vec![Term::var("m"), Term::var("ek0")]),
                    MsrFact::fr(Term::var("delta_share")),
                ],
                vec![
                    MsrFact::action("Heal", vec![Term::var("m")]),
                    MsrFact::action("Secret", vec![healed_key.clone()]),
                ],
                vec![MsrFact::linear(
                    "HealedState",
                    vec![Term::var("m"), healed_key],
                )],
            ));
        } else {
            let unhealed_key = Term::kdf(vec![Term::var("ek0"), Term::var("m")]);
            st.rules.push(MsrRule::new(
                format!("{name}_OnHeal_NoRefresh"),
                vec![MsrFact::linear(
                    "CompromisedState",
                    vec![Term::var("m"), Term::var("ek0")],
                )],
                vec![
                    MsrFact::action("Heal", vec![Term::var("m")]),
                    MsrFact::action("Secret", vec![unhealed_key.clone()]),
                ],
                vec![MsrFact::linear(
                    "HealedState",
                    vec![Term::var("m"), unhealed_key],
                )],
            ));
        }

        properties.push(TraceProperty::PostCompromiseSecurity {
            secret_event: "Secret".to_string(),
            compromise_event: "Compromise".to_string(),
            heal_event: "Heal".to_string(),
        });
    } else if is_mobile_or_adaptive && has_secrets {
        // Mobile/adaptive threat without an `on_heal` handler: model compromise
        properties.push(TraceProperty::Secrecy {
            label: "Secret".to_string(),
            allow_compromise_before_heal: false,
        });
    }

    if has_secrets {
        let already_has_secrecy = properties
            .iter()
            .any(|p| matches!(p, TraceProperty::Secrecy { label, .. } if label == "Secret"));
        if !already_has_secrecy {
            properties.push(TraceProperty::Secrecy {
                label: "Secret".to_string(),
                allow_compromise_before_heal: st.has_on_heal,
            });
        }
    }

    if properties.is_empty() {
        record_lowering_incomplete(
            &mut st,
            "vacuous protocol model: no security obligation (e.g. Secret action) was emitted",
        );
    }

    LoweredProtocolModel {
        protocol_name: name.to_string(),
        parties: st.parties.into_iter().collect(),
        threat_model: threat.map(ToString::to_string),
        has_on_heal: st.has_on_heal,
        has_verify: st.has_verify,
        initial_state: initial,
        rules: st.rules,
        properties,
        horn_clauses: st.horn_clauses,
        lowering_incomplete: st.lowering_incomplete,
        lowering_incomplete_reasons: st.lowering_incomplete_reasons,
    }
}

fn gather_parties(stmts: &[Spanned<ProtoStmt>], parties: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::PartyBlock { party, .. } => {
                parties.insert(party.clone());
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                parties.insert(from.clone());
                parties.insert(to.clone());
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => gather_parties(body, parties),
            ProtoStmt::State(_) | ProtoStmt::OnHandler { .. } | ProtoStmt::Stmt(_) => {}
        }
    }
}

fn lower_proto_stmts(stmts: &[Spanned<ProtoStmt>], st: &mut LowerProtoState, round_hint: u64) {
    let mut i = 0;
    while i < stmts.len() {
        match &stmts[i].node {
            ProtoStmt::ManualRound { round_num, body } => {
                lower_proto_stmts(body, st, *round_num);
            }
            ProtoStmt::LoopRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                lower_proto_stmts(body, st, round_hint + 1);
            }
            ProtoStmt::PartyBlock { party, body } => {
                // Look ahead for immediately following SendArrow(s) originating from `party`
                let mut outgoing_arrows = Vec::new();
                while i + 1 < stmts.len() {
                    if let ProtoStmt::SendArrow { from, to, msg } = &stmts[i + 1].node {
                        if from == party {
                            outgoing_arrows.push((to.clone(), msg.clone()));
                            i += 1;
                            continue;
                        }
                    }
                    break;
                }
                lower_party_block(party, body, &outgoing_arrows, round_hint, st);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                lower_party_block(from, &[], &[(to.clone(), msg.clone())], round_hint, st);
            }
            ProtoStmt::OnHandler {
                trigger,
                args,
                body,
                ..
            } => {
                if trigger == "on_heal" || trigger == "heal" {
                    st.has_on_heal = true;
                    for a in args {
                        if let Expr::Ident(id) = &a.node {
                            st.on_heal_args.push(id.clone());
                        }
                    }
                    if stmts_sample_fresh(body) {
                        st.on_heal_refreshes = true;
                    }
                }
            }
            ProtoStmt::State(_) | ProtoStmt::Stmt(_) => {}
        }
        i += 1;
    }
}
