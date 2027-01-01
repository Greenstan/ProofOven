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

/// Return all 22 mandatory soundness mutation operators enforced by `oven mutate --suite soundness`
/// (14 baseline Phase 1-5 operators + 6 Phase 6 zero-TCB & paradigm operators + 2 reduction-endpoint operators).
pub fn soundness_mutant_suite() -> Vec<MutantSpec> {
    vec![
        MutantSpec {
            id: "MUT-ZKP-DROP",
            target: "PSI-CA",
            description: "Delete zkpVfy check on server message handler allowing forged proofs.",
            expected_codes: &["E_ZK_WITNESS_MISSING", "W_MISSING_ZKP_VFY"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
protocol PSI_CA_ZkpDrop:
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
            target: "PSI-CA",
            description: "Downgrade KnowledgeSoundness to plain Soundness while invoking ZKP.extract.",
            expected_codes: &["E_ADEQ_WEAK_PRIMITIVE", "E_ADEQ_QUANTUM_RO_MISMATCH"],
            expected_verdict: OvenVerdict::Underbaked,
            mutated_source: r#"level L3
theorem psi_ca_weak_zkp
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
            id: "MUT-PSI-QUARTER",
            target: "PSI-CA",
            description: "Inject the 1/4 unconditioned guessing loss while claiming zero advantage bound.",
            expected_codes: &["E_REDUCTION_FALSIFIED", "E_LEAN_BOUND_MISMATCH"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L2
theorem psi_ca_quarter_bug
  claim: Real ~= Ideal
  bound: 0
proof:
  Real ~> Ideal by stat_tvd (birthday_bound) | loss: 1/4
"#,
        },
        MutantSpec {
            id: "MUT-ROUND-COLLAPSE",
            target: "PSI-CA",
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
            target: "PSI-CA",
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
            expected_codes: &["W_HEURISTIC_FINDING"],
            expected_verdict: OvenVerdict::Baked,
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
            expected_codes: &["W_HEURISTIC_FINDING", "E_NONCE_REUSE"],
            expected_verdict: OvenVerdict::Baked,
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
            target: "PSI-CA",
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
            target: "PSI-CA",
            description: "Strip round counter replay guard in stateful server handler.",
            expected_codes: &["W_HEURISTIC_FINDING"],
            expected_verdict: OvenVerdict::Baked,
            mutated_source: r#"level L2
protocol PSI_CA_NoReplayGuard:
  state: acc = 0
  round r in 1..=4:
    L -> S: (r, C_r)
    S: acc = acc + C_r
    S -> L: (r, acc)
"#,
        },
        MutantSpec {
            id: "MUT-REWRITE-TAMPER",
            target: "CryptoExpr",
            description: "Forged rewrite rule step claiming (xor (xor a b) b) == b fails closed (Opus:RT-3-4: unproved saturation is Underbaked).",
            expected_codes: &["E_PROVER_REWRITE_FAIL", "E_PROVER_REWRITE_REPLAY", "E_PROVER_UNCHECKED_TACTIC"],
            expected_verdict: OvenVerdict::Underbaked,
            mutated_source: r#"level L3
theorem rewrite_tamper_step
  claim: Real_Tamper ~= Ideal_Tamper
  bound: 0
proof:
  Real_Tamper ~> Ideal_Tamper by egg ("(xor (xor a b) b)", "b")
"#,
        },
        MutantSpec {
            id: "MUT-BADEVENT-DIFF-OUTSIDE",
            target: "BadEvent",
            description: "BadEventEvidence.identicalOutside violated (games diverge outside the bad event).",
            expected_codes: &["E_PROVER_BADEVENT_DIFF_OUTSIDE"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L3
theorem badevent_diff_outside
  claim: Real_Bad ~= Ideal_Bad
  bound: 1/4
proof:
  Real_Bad ~> Ideal_Bad by bad_event (bad_coll, identical_outside = false) | loss: 1/4
"#,
        },
        MutantSpec {
            id: "MUT-HCOEFF-OMIT-BAD",
            target: "Even-Mansour",
            description: "H-Coefficient hop omitting bad-transcript probability.",
            expected_codes: &["E_HCOEFF_MISSING_BAD_BOUND", "E_HCOEFF_INVALID_BOUND"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L3
theorem hcoeff_omit_bad
  claim: Real_EM ~= Ideal_EM
  bound: 0
proof:
  Real_EM ~> Ideal_EM by h_coeff (ratio: 0) | loss: 0
"#,
        },
        MutantSpec {
            id: "MUT-INDIFF-UNCOOKED-MD",
            target: "Merkle-Damgard",
            description: "Plain un-chopped Merkle-Damgard length-extension indifferentiability violation.",
            expected_codes: &["E_INDIFF_LENGTH_EXTENSION"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L3
theorem md_uncooked_indiff
  claim: MerkleDamgard(f) indiff IdealRO using Sim_MD
  bound: q^2 / 2^n
proof:
  MerkleDamgard(f) ~> IdealRO by indiff (Sim_MD) | loss: q^2 / 2^n
"#,
        },
        MutantSpec {
            id: "MUT-AGM-QUANTUM-BYPASS",
            target: "KZG-AGM",
            description: "Algebraic Group Model in AGM(G) under quantum/QPT threat without PQ hybrid.",
            expected_codes: &["E_ADEQ_QUANTUM_BROKEN_ASSUMP"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L3
theorem agm_quantum_bypass
  assuming DLOG(G)
  threat malicious (QPT) in AGM(G)
  claim: Real_KZG ~= Ideal_KZG
  bound: d / p + Adv(DLOG(G))
proof:
  Real_KZG ~> Ideal_KZG by agm (DLOG(G)) | loss: d / p + Adv(DLOG(G))
"#,
        },
        MutantSpec {
            id: "MUT-REJECT-NONTERM",
            target: "RejectionSampler",
            description: "Non-terminating rejection loop without termination proof (@ expected_iters / decreases) at L3.",
            expected_codes: &["E_PROVER_REJECT_NONTERM"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L3
fn reject_nonterm_sample(bound_n: Z_q):
  while true:
    x <-$ Z_q
    if x < bound_n:
      return x
"#,
        },
        MutantSpec {
            id: "MUT-RED-REAL-TAMPER",
            target: "ElGamal-DDH",
            description: "Broken reduction real-endpoint wiring where Real_EG does not match Red_EG(DDH.Real).",
            expected_codes: &["E_PROVER_REDUCTION_ENDPOINT_MISMATCH"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^(a + b)
  return (pk, c1, c2)

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^c
  return (pk, c1, c2)

reduction Red_EG(ch) for DDH(G):
  (pk, c1, z) = ch
  c2 = m * z
  return (pk, c1, c2)

theorem elgamal_red_real_tamper
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#,
        },
        MutantSpec {
            id: "MUT-RED-IDEAL-TAMPER",
            target: "ElGamal-DDH",
            description: "Broken reduction ideal-endpoint wiring where Ideal_EG does not match Red_EG(DDH.Ideal).",
            expected_codes: &["E_PROVER_REDUCTION_ENDPOINT_MISMATCH"],
            expected_verdict: OvenVerdict::Burnt,
            mutated_source: r#"level L3
game Real_EG:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^(a * b)
  return (pk, c1, c2)

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^a
  return (pk, c1, c2)

reduction Red_EG(ch) for DDH(G):
  (pk, c1, z) = ch
  c2 = m * z
  return (pk, c1, c2)

theorem elgamal_red_ideal_tamper
  assuming DDH(G)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#,
        },
    ]
}
