use proofoven_ir::OvenVerdict;

/// Specification for a mandatory soundness mutation operator from Module 08 §1.2.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutantSpec {
    pub id: &'static str,
    pub target: &'static str,
    pub description: &'static str,
    pub expected_codes: &'static [&'static str],
    pub expected_verdict: OvenVerdict,
    pub mutated_source: &'static str,
}

/// Return all 14 mandatory soundness mutation operators enforced by `oven mutate --suite soundness`.
pub fn soundness_mutant_suite() -> Vec<MutantSpec> {
    vec![
        MutantSpec {
            id: "MUT-ZKP-DROP",
            target: "I-PSI-CA-E",
            description: "Delete zkpVfy check on server message handler allowing forged proofs.",
            expected_codes: &["E_PROOF_SIM_FAIL", "W_MISSING_ZKP_VFY"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
protocol I_PSI_CA_ZkpDrop:
  state: acc = 0
  round 1:
    L -> S: (C_1, pi_L)
    S: acc = acc + C_1
    S -> L: acc
"#,
        },
        MutantSpec {
            id: "MUT-ASSUMP-DROP",
            target: "ElGamal",
            description: "Drop a required DDH assumption from theorem header while still reducing to DDH(G).",
            expected_codes: &["E_PROVER_UNSAT_OBLIGATION", "E_LEAN_UNKNOWN_ASSUMP", "E_LEAN_BOUND_MISMATCH"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
theorem elgamal_drop_assump
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) using Red_ElGamal | loss: Adv(DDH(G))
"#,
        },
        MutantSpec {
            id: "MUT-WEAKEN-PRIM",
            target: "I-PSI-CA-E",
            description: "Downgrade KnowledgeSoundness to plain Soundness while invoking ZKP.extract.",
            expected_codes: &["E_ADEQ_WEAK_PRIMITIVE", "E_ADEQ_QUANTUM_RO_MISMATCH"],
            expected_verdict: OvenVerdict::Underbaked,
            mutated_source: r#"level L3
theorem ipsica_weak_zkp
  requires ZKP.Soundness
  claim: Real ~= Ideal
  bound: 0
proof:
  case corrupt(L) using Sim_L:
    x_hat = ZKP.extract(pi_L)
    Real ~> Ideal by egg (zkp_complete)
"#,
        },
        MutantSpec {
            id: "MUT-IPSICA-QUARTER",
            target: "I-PSI-CA-E",
            description: "Inject the Appendix A 1/4 guessing loss while claiming zero advantage bound.",
            expected_codes: &["E_REDUCTION_FALSIFIED", "E_LEAN_BOUND_MISMATCH"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
theorem ipsica_quarter_bug
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by stat_tvd (birthday_bound) | loss: 1/4
"#,
        },
        MutantSpec {
            id: "MUT-ROUND-COLLAPSE",
            target: "I-PSI-CA-E",
            description: "Collapse a stateful multi-round protocol into a single-round stateless IND claim.",
            expected_codes: &["E_ADEQ_STATEFUL_COLLAPSE"],
            expected_verdict: OvenVerdict::Underbaked,
            mutated_source: r#"level L2
protocol StatefulProto:
  state: counter = 0
  round 1:
    L -> S: x
    S: counter = counter + x
    S -> L: counter
  round 2:
    L -> S: y
    S -> L: counter + y

theorem collapsed_game
  claim: StatefulProto ~= Ideal_OneShot
  bound: 0
proof:
  by egg (stat_equiv)
"#,
        },
        MutantSpec {
            id: "MUT-TOY-DRIFT",
            target: "I-PSI-CA-E",
            description: "Substitute a simplified toy protocol Pi_toy inside the security experiment.",
            expected_codes: &["E_ADEQ_PROTOCOL_IDENTITY_MISMATCH"],
            expected_verdict: OvenVerdict::Underbaked,
            mutated_source: r#"level L2
functionality F_Target:
  parties: S, L
  on input(L, x):
    deliver(L, x)

protocol Pi_Real realizes F_Target:
  round 1:
    L -> S: x
    S -> L: x

theorem toy_drift_thm
  claim: Pi_Toy realizes F_Target
  bound: 0
proof:
  by egg (toy_complete)
"#,
        },
        MutantSpec {
            id: "MUT-FS-OMIT",
            target: "Schnorr-FS",
            description: "Omit public statement and commitment from Fiat-Shamir challenge hash (Frozen Heart).",
            expected_codes: &["E_FS_WEAK_TRANSCRIPT"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
fn schnorr_fs_weak(m: Bits(256), r: Z_q, sk: Z_q):
  R = g^r
  c = H(m)
  z = r + c * sk
  return (R, z)
"#,
        },
        MutantSpec {
            id: "MUT-NONCE-REUSE",
            target: "ECDSA",
            description: "Reuse a fixed nonce across two distinct signing calls enabling private-key recovery.",
            expected_codes: &["E_NONCE_REUSE", "W_KEY_OR_AUTH_BROKEN"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
fn ecdsa_nonce_reuse(sk: Z_q, m1: Z_q, m2: Z_q):
  k = 42
  s1 = (m1 + sk) / k
  s2 = (m2 + sk) / k
  return (s1, s2)
"#,
        },
        MutantSpec {
            id: "MUT-QUBIT-CLONE",
            target: "QROM",
            description: "Inspect classical RO query list under a quantum adversary threat model.",
            expected_codes: &["E_TYPE_LINEAR_USE_AFTER_MOVE", "E_ADEQ_QUANTUM_RO_MISMATCH"],
            expected_verdict: OvenVerdict::Underbaked,
            mutated_source: r#"level L3
theorem qrom_classical_inspect
  threat malicious static (1-of-2, QPT) in ROM(H)
  claim: Real ~= Ideal
  bound: 0
proof:
  t = RO.query_list(H)
  Real ~> Ideal by egg (rw_ro_lazy_eager)
"#,
        },
        MutantSpec {
            id: "MUT-SIM-LEAK",
            target: "I-PSI-CA-E",
            description: "Simulator directly reads honest party private input or secret key.",
            expected_codes: &["E_ADEQ_SIM_ISOLATION_VIOLATION", "E_PROVER_SECRET_ESCAPE"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
theorem sim_secret_leak
  claim: Real ~= Ideal
  bound: 0
proof:
  case corrupt(L) using Sim_Bad:
    stolen = honest_input
    Real ~> Ideal by egg (stat_equiv)
"#,
        },
        MutantSpec {
            id: "MUT-DOMSEP-COLLIDE",
            target: "ML-KEM-FO",
            description: "Assign identical domain-separation prefix to two independent random oracles H1 and H2.",
            expected_codes: &["E_ADEQ_DOMAIN_SEP_COLLISION"],
            expected_verdict: OvenVerdict::Underbaked,
            mutated_source: r#"level L2
protocol DomSepCollide
  oracles H1: ROM("shared/tag"), H2: ROM("shared/tag")
:
  round 1:
    L -> S: H1(x)
    S -> L: H2(x)
"#,
        },
        MutantSpec {
            id: "MUT-COST-UNDERCOUNT",
            target: "ElGamal-Hybrid",
            description: "Claim tight loss 1 * Adv(DDH(G)) for a delta-round hybrid that incurs delta * Adv(DDH(G)).",
            expected_codes: &["E_LEAN_COST_MISMATCH"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
lemma step_ddh
  assuming DDH(G)
  claim: H0 ~= H1
  bound: Adv(DDH(G))
proof:
  H0 ~> H1 by reduce DDH(G) using Red_Step | loss: Adv(DDH(G))

theorem hybrid_undercount
  assuming DDH(G)
  claim: Real ~= Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by hybrid r in 1..=delta using step_ddh | loss: Adv(DDH(G))
"#,
        },
        MutantSpec {
            id: "MUT-LRAT-CORRUPT",
            target: "AES-4r",
            description: "Corrupted LRAT certificate clause ID rejected by proofoven-lean-bridge LRAT verifier.",
            expected_codes: &["E_LEAN_LRAT_INVALID"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L3
theorem lrat_corrupt_cert
  claim: MinActiveSBoxes >= 25
  bound: 0
proof:
  by admit("corrupt_lrat_clause")
"#,
        },
        MutantSpec {
            id: "MUT-REPLAY-GUARD",
            target: "I-PSI-CA-E",
            description: "Strip round counter replay guard in stateful server handler.",
            expected_codes: &["E_PROTO_REPLAY_FOUND"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
protocol IPSICA_NoReplayGuard:
  state: acc = 0
  round r in 1..=4:
    L -> S: (r, C_r)
    S: acc = acc + C_r
    S -> L: (r, acc)
"#,
        },
    ]
}
