/-
  ProofOven.Metatheory.AxiomAudit
  Compile-time Lean 4 axiom hygiene audit verifying every theorem in
  `ProofOven.Metatheory.RewriteSoundness` uses only Lean's standard classical axioms
  (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms.
-/

import Lean
import ProofOven.Metatheory.RewriteSoundness

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let thms : List Name := [
    -- Stratum 1 (20)
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_zero_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_zero_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_self_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_xor_cancel_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_zero_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_sub_self_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mul_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mul_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_mul_one_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gmul_comm_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gmul_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gmul_id_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gmul_inv_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gexp_add_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gexp_mul_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gexp_zero_sound,
    -- Stratum 2 (6)
    `ProofOven.Metatheory.RewriteSoundness.rw_otp_mask_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_add_mask_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_gexp_blind_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_dead_sample_elim_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_dead_sample_elim_zq_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_sample_commute_sound,
    -- Stratum 3 (3)
    `ProofOven.Metatheory.RewriteSoundness.rw_ro_lazy_eager_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ro_presample_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ro_domain_split_sound,
    -- Stratum 4 (4)
    `ProofOven.Metatheory.RewriteSoundness.rw_ssp_comp_assoc_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ssp_comp_id_left_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ssp_comp_id_right_sound,
    `ProofOven.Metatheory.RewriteSoundness.rw_ssp_par_comm_sound
  ]
  for thm in thms do
    if !env.contains thm then
      throwError "missing theorem in environment: {thm}"
    let axioms := ((CollectAxioms.collect thm).run env).run {} |>.2.axioms
    for ax in axioms do
      if !allowed.contains ax then
        throwError "forbidden axiom {ax} used by {thm}"
