//! Generated Lean 4 `#eval show IO Unit` script builder for pure-data `.olean`
//! auditing, persistent extension checks, kernel replay, and pinned-manifest verification.

use super::lean_script_helpers::LEAN_AUDIT_HELPERS;
use super::lean_script_safety::LEAN_AUDIT_SAFETY_DEFS;
use super::types::{
    escape_lean_str, lean_name_expr, PINNED_KERNEL_CHECKERS, PINNED_KERNEL_SOUNDNESS_THEOREMS,
    PINNED_STANDALONE_SOUNDNESS_THEOREMS,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

const LEAN_AUDIT_REPLAY_BODY: &str = r#"  let mut checkedCount : Nat := 0
  let mut forbiddenFound : List String := []
  let mut collectState : CollectAxioms.State := {}
  let modData := env.header.moduleData
  let modNames := env.header.moduleNames
  let csimpState := Lean.Compiler.CSimp.ext.getState env
  let csimpMap := csimpState.map
  let csimpThms := csimpState.thmNames
  for reqMod in requestedMods do
    if !modNames.contains reqMod then
      forbiddenFound := s!"UnbuiltOrUnimportedModule:{reqMod}" :: forbiddenFound
  -- G11b: Classify EVERY loaded module by real disk provenance (`findOLean` vs `findSysroot`).
  let mut isProjectArr : Array Bool := Array.mkEmpty modNames.size
  let mut projectModSet : NameSet := {}
  let mut modIdxMap : Std.HashMap Name Nat := {}
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    modIdxMap := modIdxMap.insert modName idx
    let isSysroot ← do
      try
        let oleanPath ← findOLean modName
        isUnderSysroot oleanPath
      catch _ => pure false
    let isProj := !isSysroot
    isProjectArr := isProjectArr.push isProj
    if isProj then
      projectModSet := projectModSet.insert modName
      if isCoreNamespace modName then
        forbiddenFound := s!"core_namespace_shadow:{modName}" :: forbiddenFound
  -- G11c: Kernel module import-graph stratification (forbid direct or transitive `Lean`/`Lake`
  -- imports inside `ProofOven.Kernel.*`).
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if isProjectArr[idx]! && isKernelMod modName then
      let mut visited : NameSet := {}
      let mut stack : List Name := (modData[idx]!.imports.map (·.module)).toList
      while !stack.isEmpty do
        match stack with
        | [] => break
        | imp :: rest =>
          stack := rest
          if !visited.contains imp then
            visited := visited.insert imp
            if isForbiddenKernelImport imp then
              forbiddenFound := s!"forbidden_kernel_import:{modName}->{imp}" :: forbiddenFound
            else if projectModSet.contains imp then
              if let some impIdx := modIdxMap.get? imp then
                for subImp in modData[impIdx]!.imports do
                  if !visited.contains subImp.module then
                    stack := subImp.module :: stack
  let mut baseImportSet : NameSet := {}
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut projectReprTargets : Std.HashMap Name (List Name) := {}
  for idx in [:modNames.size] do
    if isProjectArr[idx]! then
      projectReprTargets := collectReprInstTargets modData[idx]!.constNames modData[idx]!.constants projectReprTargets
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if isProjectArr[idx]! then
      for imp in modData[idx]!.imports do
        if !projectModSet.contains imp.module then
          baseImportSet := baseImportSet.insert imp.module
      -- G11c: Global module-level persistent extension audit for `@[csimp]`, `@[implemented_by]`,
      -- and `@[extern]` across EVERY non-sysroot module (even when targeting sysroot decls!).
      for entry in Lean.Compiler.CSimp.ext.ext.getModuleEntries env idx do
        let ce := match entry with
          | .global e => e
          | .scoped _ e => e
        forbiddenFound := s!"csimp_decl:{ce.fromDeclName}->{ce.toDeclName}({ce.thmName})" :: forbiddenFound
      for (declName, implName) in Lean.Compiler.implementedByAttr.ext.getModuleEntries env idx do
        forbiddenFound := s!"implemented_by:{declName}->{implName}" :: forbiddenFound
      for (declName, _) in Lean.externAttr.ext.getModuleEntries env idx do
        forbiddenFound := s!"extern_decl:{declName}" :: forbiddenFound
      let constNames := modData[idx]!.constNames
      let constants := modData[idx]!.constants
      if constNames.size != constants.size then
        forbiddenFound := s!"corrupt_module_data:{modName}" :: forbiddenFound
      for j in [:constNames.size] do
        let name := constNames[j]!
        if j < constants.size then
          newConstants := newConstants.insert name constants[j]!
        if let some cinfo := env.find? name then
          if let some impl := Lean.Compiler.getImplementedBy? env name then
            forbiddenFound := s!"implemented_by:{name}->{impl}" :: forbiddenFound
          if Lean.isExtern env name then
            forbiddenFound := s!"extern_decl:{name}" :: forbiddenFound
          if csimpMap.contains name || csimpThms.contains name then
            forbiddenFound := s!"csimp_decl:{name}" :: forbiddenFound
          if let .str parent "_unsafe_rec" := name then
            let isSafeDef := match env.find? parent with
              | some (.defnInfo v) => v.safety == .safe
              | _ => false
            if !isSafeDef && !isDerivedReprPartialWith env.find? projectReprTargets parent then
              forbiddenFound := s!"partial_def:{parent}" :: forbiddenFound
          else if cinfo.isPartial then
            forbiddenFound := s!"partial_def:{name}" :: forbiddenFound
          if cinfo.isUnsafe then
            if !hasSafeParent env name cinfo then
              match cinfo with
              | .axiomInfo _ =>
                  forbiddenFound := s!"custom_axiom:{name}" :: forbiddenFound
              | _ =>
                  forbiddenFound := s!"unsafe_decl:{name}" :: forbiddenFound
          else
            match cinfo with
            | .axiomInfo _ =>
                forbiddenFound := s!"custom_axiom:{name}" :: forbiddenFound
            | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
                checkedCount := checkedCount + 1
                let (_, st') := ((CollectAxioms.collect name).run env).run collectState
                collectState := st'
            | _ => pure ()
  for ax in collectState.axioms do
    if !allowed.contains ax then
      forbiddenFound := s!"{ax}" :: forbiddenFound
  -- RT2-4-1: Audit any out-of-`LEAN_PATH` or shadowed `.olean` files discovered anywhere under
  -- `lean_root` directly via `Lean.readModuleData` (BEFORE restricting `searchPathRef` so we can
  -- also identify any sysroot imports needed for kernel replay).
  let csimpExtName := Lean.Compiler.CSimp.ext.ext.name
  let implByExtName := Lean.Compiler.implementedByAttr.ext.name
  let externExtName := Lean.externAttr.ext.name
  let mut extraSysImports : NameSet := {}
  let mut allExtraConsts : Std.HashMap Name ConstantInfo := {}
  for extraPath in extraOleanPaths do
    try
      let (md, _region) ← readModuleData extraPath
      if md.constNames.size != md.constants.size then
        forbiddenFound := s!"corrupt_module_data:{extraPath}" :: forbiddenFound
      for (extName, entries) in md.entries do
        if !entries.isEmpty then
          if extName == csimpExtName then
            forbiddenFound := s!"csimp_decl:extra_olean:{extraPath}" :: forbiddenFound
          else if extName == implByExtName then
            forbiddenFound := s!"implemented_by:extra_olean:{extraPath}" :: forbiddenFound
          else if extName == externExtName then
            forbiddenFound := s!"extern_decl:extra_olean:{extraPath}" :: forbiddenFound
      for imp in md.imports do
        if !projectModSet.contains imp.module then
          let impIsSys ← do
            try
              let op ← findOLean imp.module
              isUnderSysroot op
            catch _ => pure false
          if impIsSys then
            extraSysImports := extraSysImports.insert imp.module
      let mut extraMap : Std.HashMap Name ConstantInfo := {}
      for j in [:md.constNames.size] do
        if j < md.constants.size then
          let n := md.constNames[j]!
          let ci := md.constants[j]!
          extraMap := extraMap.insert n ci
          if let some prev := allExtraConsts.get? n then
            if prev.type != ci.type || prev.value? != ci.value? || prev.levelParams != ci.levelParams then
              forbiddenFound := s!"divergent_extra_olean:{n}" :: forbiddenFound
          else
            allExtraConsts := allExtraConsts.insert n ci
      let lookupExtra (n : Name) : Option ConstantInfo :=
        match extraMap.get? n with
        | some ci => some ci
        | none => env.find? n
      let hasNameExtra (n : Name) : Bool :=
        extraMap.contains n || env.contains n
      let extraReprTargets := collectReprInstTargets md.constNames md.constants projectReprTargets
      let hasSafeParentExtra (name : Name) (cinfo : ConstantInfo) : Bool :=
        hasSafeParentWith lookupExtra hasNameExtra name cinfo
      for j in [:md.constNames.size] do
        if j < md.constants.size then
          let name := md.constNames[j]!
          let cinfo := md.constants[j]!
          if cinfo.getUsedConstantsAsSet.contains ``sorryAx then
            forbiddenFound := "sorryAx" :: forbiddenFound
          if let .str parent "_unsafe_rec" := name then
            let isSafeDef := match lookupExtra parent with
              | some (.defnInfo v) => v.safety == .safe
              | _ => false
            let isDerivedRepr := isDerivedReprPartialWith lookupExtra extraReprTargets parent
            if !isSafeDef && !isDerivedRepr then
              forbiddenFound := s!"partial_def:{parent}" :: forbiddenFound
          else if cinfo.isPartial then
            forbiddenFound := s!"partial_def:{name}" :: forbiddenFound
          if cinfo.isUnsafe then
            if !hasSafeParentExtra name cinfo then
              match cinfo with
              | .axiomInfo _ =>
                  forbiddenFound := s!"custom_axiom:{name}" :: forbiddenFound
              | _ =>
                  forbiddenFound := s!"unsafe_decl:{name}" :: forbiddenFound
          else
            match cinfo with
            | .axiomInfo _ =>
                forbiddenFound := s!"custom_axiom:{name}" :: forbiddenFound
            | _ => pure ()
    catch e =>
      let msg := (toString e).replace "\n" " "
      forbiddenFound := s!"corrupt_extra_olean:{extraPath}:{msg}" :: forbiddenFound
  -- G11a: Full Lean 4 Kernel `.olean` Replay (`lean4checker`-grade verification).
  -- Restrict `searchPathRef` strictly to sysroot paths before loading `baseEnv` so shadowed
  -- core `.olean`s in any project build directory can never contaminate the trusted base environment.
  let origSearchPath ← searchPathRef.get
  let mut sysOnlySearchPath : SearchPath := []
  for p in origSearchPath do
    if (← isUnderSysroot p) then
      sysOnlySearchPath := sysOnlySearchPath ++ [p]
  searchPathRef.set sysOnlySearchPath
  let baseImports : Array Import :=
    if baseImportSet.isEmpty then #[{ module := `Init }]
    else baseImportSet.toArray.map (fun m => { module := m })
  let mut replayedCount : Nat := 0
  let mut envBijectionOk : Bool := true
  let mut rwVerifiedCount : Nat := 0
  let mut checkersVerifiedCount : Nat := 0
  let mut pinnedVerifiedCount : Nat := 0
  let mut missingRwIds : List String := []
  try
    let baseEnv ← importModules baseImports {}
    for (name, _) in newConstants.toList do
      if baseEnv.contains name then
        forbiddenFound := s!"core_constant_shadow:{name}" :: forbiddenFound
    let replayedEnv ← baseEnv.replay newConstants
    replayedCount := newConstants.size
    -- RT3-4-1 Check A: Compiled `canonicalRuleTable` ↔ `expectedRuleIds` ↔ `RewriteSoundness.<id>_sound`
    -- non-triviality audit strictly inside the kernel-replayed `replayedEnv`.
    let tableName := mkMod ["ProofOven", "Kernel", "CryptoExpr", "canonicalRuleTable"]
    let compiledRuleIds : List String :=
      match replayedEnv.find? tableName with
      | some (.defnInfo v) => auditExtractRuleIdsFromExpr replayedEnv v.value
      | _ => []
    if compiledRuleIds.isEmpty then
      envBijectionOk := false
      forbiddenFound := "canonical_table_missing:ProofOven.Kernel.CryptoExpr.canonicalRuleTable" :: forbiddenFound
    else
      let dedupCompiled := compiledRuleIds.eraseDups
      if dedupCompiled.length != compiledRuleIds.length then
        envBijectionOk := false
        forbiddenFound := s!"canonical_table_mismatch:duplicate_entries({compiledRuleIds.length}->{dedupCompiled.length})" :: forbiddenFound
      if compiledRuleIds.length != expectedRuleIds.size then
        envBijectionOk := false
        forbiddenFound := s!"canonical_table_mismatch:len({compiledRuleIds.length}!={expectedRuleIds.size})" :: forbiddenFound
      for rid in expectedRuleIds do
        if !compiledRuleIds.contains rid then
          envBijectionOk := false
          forbiddenFound := s!"canonical_table_mismatch:missing_in_lean:{rid}" :: forbiddenFound
      for rid in dedupCompiled do
        if !expectedRuleIds.contains rid then
          envBijectionOk := false
          forbiddenFound := s!"canonical_table_mismatch:extra_in_lean:{rid}" :: forbiddenFound
    let rwNs := mkMod ["ProofOven", "Metatheory", "RewriteSoundness"]
    let allCheckRuleIds := (expectedRuleIds.toList ++ compiledRuleIds).eraseDups
    for rid in allCheckRuleIds do
      let thmName := Name.str rwNs (rid ++ "_sound")
      match replayedEnv.find? thmName with
      | some (.thmInfo v) =>
          let (hyps, concl) := auditStripBindersCollect [] v.type
          match auditTrivialReason replayedEnv hyps 6 concl with
          | some reason =>
              envBijectionOk := false
              missingRwIds := rid :: missingRwIds
              forbiddenFound := s!"vacuous_soundness_thm:{rid}:{reason}" :: forbiddenFound
          | none =>
              if hyps.any (auditIsAbsurdHyp replayedEnv) then
                envBijectionOk := false
                missingRwIds := rid :: missingRwIds
                forbiddenFound := s!"vacuous_soundness_thm:{rid}:absurd_hyp" :: forbiddenFound
              else if !concl.hasLooseBVars then
                envBijectionOk := false
                missingRwIds := rid :: missingRwIds
                forbiddenFound := s!"vacuous_soundness_thm:{rid}:closed_const_concl" :: forbiddenFound
              else if !auditHasStrictDomainConst concl then
                envBijectionOk := false
                missingRwIds := rid :: missingRwIds
                forbiddenFound := s!"vacuous_soundness_thm:{rid}:no_domain_const" :: forbiddenFound
              else
                rwVerifiedCount := rwVerifiedCount + 1
      | some _ =>
          envBijectionOk := false
          missingRwIds := rid :: missingRwIds
          forbiddenFound := s!"vacuous_soundness_thm:{rid}:not_thm_info" :: forbiddenFound
      | none =>
          envBijectionOk := false
          missingRwIds := rid :: missingRwIds
          forbiddenFound := s!"missing_soundness_thm:{rid}" :: forbiddenFound
    -- RT3-4-1 + Opus R2 Check B: Pinned kernel certificate checker non-degeneracy audit.
    for chkName in pinnedCheckers do
      match replayedEnv.find? chkName with
      | some ci =>
          if auditIsDegenerateChecker replayedEnv ci then
            forbiddenFound := s!"degenerate_kernel_checker:{chkName}" :: forbiddenFound
          else
            checkersVerifiedCount := checkersVerifiedCount + 1
      | none =>
          forbiddenFound := s!"missing_kernel_checker:{chkName}" :: forbiddenFound
    -- RT3-4-1 + Opus R2 Check C: Pinned kernel soundness theorems (hardcoded manifest, independent
    -- of editable `AxiomAudit.lean`) — must exist as `.thmInfo`, reference paired checker in
    -- hypotheses, and prove a non-trivial domain-bearing conclusion.
    for (thmName, chkName) in pinnedSoundnessThms do
      match replayedEnv.find? thmName with
      | some (.thmInfo v) =>
          let (hyps, concl) := auditStripBindersCollect [] v.type
          let hypUsesChk := hyps.any fun h => h.getUsedConstants.contains chkName
          if !hypUsesChk then
            forbiddenFound := s!"unlinked_kernel_soundness_thm:{thmName}:{chkName}" :: forbiddenFound
          else
            match auditTrivialReason replayedEnv hyps 6 concl with
            | some reason =>
                forbiddenFound := s!"vacuous_soundness_thm:{thmName}:{reason}" :: forbiddenFound
            | none =>
                if hyps.any (auditIsAbsurdHyp replayedEnv) then
                  forbiddenFound := s!"vacuous_soundness_thm:{thmName}:absurd_hyp" :: forbiddenFound
                else if !concl.hasLooseBVars then
                  forbiddenFound := s!"vacuous_soundness_thm:{thmName}:closed_const_concl" :: forbiddenFound
                else if !auditHasStrictDomainConst concl then
                  forbiddenFound := s!"vacuous_soundness_thm:{thmName}:no_domain_const" :: forbiddenFound
                else
                  pinnedVerifiedCount := pinnedVerifiedCount + 1
      | some _ =>
          forbiddenFound := s!"vacuous_soundness_thm:{thmName}:not_thm_info" :: forbiddenFound
      | none =>
          forbiddenFound := s!"missing_kernel_soundness_thm:{thmName}" :: forbiddenFound
    for thmName in pinnedStandaloneThms do
      match replayedEnv.find? thmName with
      | some (.thmInfo v) =>
          let (hyps, concl) := auditStripBindersCollect [] v.type
          match auditTrivialReason replayedEnv hyps 6 concl with
          | some reason =>
              forbiddenFound := s!"vacuous_soundness_thm:{thmName}:{reason}" :: forbiddenFound
          | none =>
              if hyps.any (auditIsAbsurdHyp replayedEnv) then
                forbiddenFound := s!"vacuous_soundness_thm:{thmName}:absurd_hyp" :: forbiddenFound
              else if !auditHasStrictDomainConst concl then
                forbiddenFound := s!"vacuous_soundness_thm:{thmName}:no_domain_const" :: forbiddenFound
              else
                pinnedVerifiedCount := pinnedVerifiedCount + 1
      | some _ =>
          forbiddenFound := s!"vacuous_soundness_thm:{thmName}:not_thm_info" :: forbiddenFound
      | none =>
          forbiddenFound := s!"missing_kernel_soundness_thm:{thmName}" :: forbiddenFound
    -- RT3-4-1 + Opus R2 Check D: Blanket sweep over EVERY `*_sound` theorem in `ProofOven.Kernel.*`
    -- and `ProofOven.Metatheory.*` inside `newConstants` to reject ANY vacuous soundness theorem.
    for (name, ci) in newConstants.toList do
      let ns := name.toString
      if (ns.startsWith "ProofOven.Kernel." || ns.startsWith "ProofOven.Metatheory.") && ns.endsWith "_sound" then
        match ci with
        | .thmInfo v =>
            let (hyps, concl) := auditStripBindersCollect [] v.type
            if let some reason := auditTrivialReason replayedEnv hyps 6 concl then
              forbiddenFound := s!"vacuous_soundness_thm:{ns}:{reason}" :: forbiddenFound
            else if hyps.any (auditIsAbsurdHyp replayedEnv) then
              forbiddenFound := s!"vacuous_soundness_thm:{ns}:absurd_hyp" :: forbiddenFound
        | _ => pure ()
    if !allExtraConsts.isEmpty then
      let mut extraReplayConsts : Std.HashMap Name ConstantInfo := {}
      for (name, cinfo) in allExtraConsts.toList do
        if let some existing := replayedEnv.find? name then
          if existing.type != cinfo.type || existing.value? != cinfo.value? || existing.levelParams != cinfo.levelParams then
            forbiddenFound := s!"divergent_extra_olean:{name}" :: forbiddenFound
        else
          extraReplayConsts := extraReplayConsts.insert name cinfo
      let mut extraReplayedEnv := replayedEnv
      if !extraReplayConsts.isEmpty then
        let mut combinedSys := baseImportSet
        for m in extraSysImports.toList do
          combinedSys := combinedSys.insert m
        let extraBaseEnv ←
          if combinedSys.size == baseImportSet.size then
            pure replayedEnv
          else
            let eb ← importModules (combinedSys.toArray.map (fun m => { module := m })) {}
            eb.replay newConstants
        extraReplayedEnv ← extraBaseEnv.replay extraReplayConsts
      -- Run CollectAxioms.collect uniformly over ALL extra .olean constants (`audit.rs` §5 #1).
      let mut extraCollectState : CollectAxioms.State := {}
      for (name, cinfo) in allExtraConsts.toList do
        match cinfo with
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
            if extraReplayConsts.contains name then
              checkedCount := checkedCount + 1
            let (_, st') := ((CollectAxioms.collect name).run extraReplayedEnv).run extraCollectState
            extraCollectState := st'
        | _ => pure ()
      for ax in extraCollectState.axioms do
        if !allowed.contains ax then
          forbiddenFound := s!"{ax}" :: forbiddenFound
  catch e =>
    envBijectionOk := false
    let msg := (toString e).replace "\n" " "
    forbiddenFound := s!"kernel_replay_failed:{msg}" :: forbiddenFound
  IO.println s!"AUDIT_ENV_CHECKED|{checkedCount}"
  IO.println s!"AUDIT_ENV_MODS|{requestedMods.size}"
  IO.println s!"AUDIT_ENV_REPLAYED|{replayedCount}"
  IO.println s!"AUDIT_ENV_BIJECTION_OK|{envBijectionOk}"
  IO.println s!"AUDIT_ENV_RW_VERIFIED|{rwVerifiedCount}"
  IO.println s!"AUDIT_ENV_CHECKERS_VERIFIED|{checkersVerifiedCount}"
  IO.println s!"AUDIT_ENV_PINNED_VERIFIED|{pinnedVerifiedCount}"
  for rid in missingRwIds.eraseDups do
    IO.println s!"AUDIT_ENV_MISSING_RW|{rid}"
  for f in forbiddenFound.eraseDups do
    IO.println s!"AUDIT_ENV_FORBIDDEN|{f}"
"#;

pub(crate) fn build_lean_audit_script(
    requested_modules: &BTreeMap<String, Vec<String>>,
    extra_workspace_oleans: &[PathBuf],
    rust_ids: &BTreeSet<String>,
) -> String {
    let mod_entries: Vec<String> = requested_modules
        .values()
        .map(|parts| {
            let elems = parts
                .iter()
                .map(|p| escape_lean_str(p))
                .collect::<Vec<_>>()
                .join(", ");
            format!("    mkMod [{elems}]")
        })
        .collect();

    let extra_olean_entries: Vec<String> = extra_workspace_oleans
        .iter()
        .map(|p| {
            format!(
                "    System.FilePath.mk {}",
                escape_lean_str(&p.to_string_lossy())
            )
        })
        .collect();

    let expected_rule_entries: Vec<String> = rust_ids
        .iter()
        .map(|rid| format!("    {}", escape_lean_str(rid)))
        .collect();

    let pinned_checker_entries: Vec<String> = PINNED_KERNEL_CHECKERS
        .iter()
        .map(|name| format!("    {}", lean_name_expr(name)))
        .collect();

    let pinned_soundness_entries: Vec<String> = PINNED_KERNEL_SOUNDNESS_THEOREMS
        .iter()
        .map(|(thm, chk)| format!("    ({}, {})", lean_name_expr(thm), lean_name_expr(chk)))
        .collect();

    let pinned_standalone_entries: Vec<String> = PINNED_STANDALONE_SOUNDNESS_THEOREMS
        .iter()
        .map(|thm| format!("    {}", lean_name_expr(thm)))
        .collect();

    let mut snippet = String::new();
    snippet.push_str(LEAN_AUDIT_HELPERS);
    snippet.push_str("  initSearchPath (← findSysroot)\n");
    snippet.push_str("  let mkMod (parts : List String) : Name :=\n");
    snippet.push_str("    parts.foldl Name.str Name.anonymous\n");
    snippet.push_str("  let requestedMods : Array Name := #[\n");
    snippet.push_str(&mod_entries.join(",\n"));
    snippet.push_str("\n  ]\n");
    snippet.push_str("  let extraOleanPaths : Array System.FilePath := #[\n");
    snippet.push_str(&extra_olean_entries.join(",\n"));
    snippet.push_str("\n  ]\n");
    snippet.push_str("  let expectedRuleIds : Array String := #[\n");
    snippet.push_str(&expected_rule_entries.join(",\n"));
    snippet.push_str("\n  ]\n");
    snippet.push_str("  let pinnedCheckers : Array Name := #[\n");
    snippet.push_str(&pinned_checker_entries.join(",\n"));
    snippet.push_str("\n  ]\n");
    snippet.push_str("  let pinnedSoundnessThms : Array (Name × Name) := #[\n");
    snippet.push_str(&pinned_soundness_entries.join(",\n"));
    snippet.push_str("\n  ]\n");
    snippet.push_str("  let pinnedStandaloneThms : Array Name := #[\n");
    snippet.push_str(&pinned_standalone_entries.join(",\n"));
    snippet.push_str("\n  ]\n");
    snippet.push_str(LEAN_AUDIT_SAFETY_DEFS);
    snippet.push_str(LEAN_AUDIT_REPLAY_BODY);
    snippet
}
