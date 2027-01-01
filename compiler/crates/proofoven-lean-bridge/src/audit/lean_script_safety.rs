//! Generated Lean 4 module-classification, LCNF safe-parent (`_elambda_*` / `_spec_*`),
//! and derived-`Repr` safety definitions used inside the `#eval show IO Unit` audit script.

pub(crate) const LEAN_AUDIT_SAFETY_DEFS: &str = r#"  let sysrootReal ← IO.FS.realPath (← findSysroot)
  let sysrootStr := sysrootReal.toString
  let sysrootPrefix := if sysrootStr.endsWith "/" then sysrootStr else sysrootStr ++ "/"
  let isUnderSysroot (p : System.FilePath) : IO Bool := do
    try
      let rp := (← IO.FS.realPath p).toString
      pure (rp == sysrootStr || rp.startsWith sysrootPrefix)
    catch _ => pure false
  let mods : Array Import := requestedMods.map (fun m => { module := m })
  let env ← importModules mods {}
  let isCoreNamespace (modName : Name) : Bool :=
    let ms := modName.toString
    ms == "Init" || ms.startsWith "Init." ||
    ms == "Std" || ms.startsWith "Std." ||
    ms == "Lean" || ms.startsWith "Lean." ||
    ms == "Lake" || ms.startsWith "Lake."
  let isKernelMod (modName : Name) : Bool :=
    let ms := modName.toString
    ms == "ProofOven.Kernel" || ms.startsWith "ProofOven.Kernel."
  let isForbiddenKernelImport (impName : Name) : Bool :=
    let ms := impName.toString
    ms == "Lean" || ms.startsWith "Lean." ||
    ms == "Lake" || ms.startsWith "Lake."
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let isLcnfAuxSuffix (s : String) : Bool :=
    s == "_cstage1" || s == "_cstage2" || s == "_rarg" || s == "_boxed" ||
    s.startsWith "_closed_" || s.startsWith "_elambda_" ||
    s.startsWith "_spec_" || s.startsWith "_lambda_" || s.startsWith "_jp_"
  let rec stripLcnfAux : Name → Name
    | .str p s => if isLcnfAuxSuffix s then stripLcnfAux p else .str p s
    | n => n
  let rec splitAtMarker : Name → Option (Name × Name)
    | .str p "_at" => some (p, .anonymous)
    | .str p s =>
        match splitAtMarker p with
        | some (pre, post) => some (pre, .str post s)
        | none => none
    | .num p k =>
        match splitAtMarker p with
        | some (pre, post) => some (pre, .num post k)
        | none => none
    | .anonymous => none
  let isSafeParentInfo (lookup : Name → Option ConstantInfo) (n : Name) : Bool :=
    match lookup n with
    | some ci =>
        !ci.isUnsafe &&
        (match ci with
          | .defnInfo v => v.safety == .safe
          | .opaqueInfo v => !v.isUnsafe
          | .recInfo _ => true
          | _ =>
              isAuxRecursor env n || isNoConfusion env n ||
              env.isProjectionFn n || Lean.Meta.isMatcherCore env n)
    | none => false
  let rec collectForallDoms (acc : List Expr) : Expr → List Expr × Expr
    | .mdata _ e => collectForallDoms acc e
    | .forallE _ dom body _ => collectForallDoms (acc ++ [dom]) body
    | e => (acc, e)
  let rec resultSortIsProp : Expr → Bool
    | .mdata _ e => resultSortIsProp e
    | .forallE _ _ body _ => resultSortIsProp body
    | .letE _ _ _ body _ => resultSortIsProp body
    | .sort .zero => true
    | _ => false
  let rec isNonZeroSort : Expr → Bool
    | .mdata _ e => isNonZeroSort e
    | .sort u => u.isNeverZero
    | _ => false
  let isEmptyTypeHead (t : Expr) : Bool :=
    let tf := auditStripMData (auditStripMData t).getAppFn
    tf.isConstOf ``False || tf.isConstOf ``Empty || tf.isConstOf ``PEmpty
  let rec isCodomainOfArgAux (seenArrow : Bool) (target : Nat) : Expr → Bool
    | .mdata _ e => isCodomainOfArgAux seenArrow target e
    | .forallE _ dom body _ =>
        if dom.hasLooseBVar target || isEmptyTypeHead dom || resultSortIsProp dom then false
        else isCodomainOfArgAux true (target + 1) body
    | .bvar i => seenArrow && i == target
    | _ => false
  let isCodomainOfArg (target : Nat) (e : Expr) : Bool :=
    isCodomainOfArgAux false target e
  let hasSafeParentWith
      (lookup : Name → Option ConstantInfo)
      (hasName : Name → Bool)
      (name : Name) (cinfo : ConstantInfo) : Bool :=
    -- Reject any declaration flagged as an auxiliary recursor, noConfusion, projection, matcher,
    -- recursor info, or `_unsafe_rec` wrapper.
    if isAuxRecursor env name || isNoConfusion env name ||
       env.isProjectionFn name || Lean.Meta.isMatcherCore env name ||
       (cinfo matches .recInfo _) ||
       (Lean.Compiler.isUnsafeRecName? name).isSome then
      false
    else
      let auxKindOk := match cinfo with
        -- Genuine Lean LCNF compiler auxiliary `defnInfo` decls NEVER have their own `_cstage1`
        -- child, whereas every user-written `unsafe def <safeParent>._closed_99` compiles to one.
        | .defnInfo _ => !hasName (name ++ `_cstage1)
        -- In Lean 4.16.0, compiler-generated unsafe `.axiomInfo` placeholders appear ONLY for
        -- `_elambda_*` (with `isEagerLambdaLiftingName` and a `_cstage1` child) and `_spec_*`
        -- (without `_cstage1`), and never inhabit `False`/`Empty`/`PEmpty`, a `.letE` body,
        -- a `Prop`/predicate binder (`... → Prop`), or an unconstrained polymorphic binder.
        -- A `.bvar` return is ONLY allowed for `_elambda_*` helpers when the referenced binder
        -- is a non-zero `Type`/`Sort u` (`u.isNeverZero`) appearing directly as the codomain of
        -- a later function argument `f : ... → b` (e.g. `splitOraclePair._elambda_1/_2`).
        | .axiomInfo av =>
            let isElambda : Bool :=
              match name with
              | .str _ s =>
                  s.startsWith "_elambda_" &&
                  Lean.Compiler.isEagerLambdaLiftingName name &&
                  hasName (name ++ `_cstage1)
              | _ => false
            let isSpec : Bool :=
              match name with
              | .str _ s =>
                  s.startsWith "_spec_" && !hasName (name ++ `_cstage1)
              | _ => false
            if !isElambda && !isSpec then false
            else
              let (doms, rawBody) := collectForallDoms [] av.type
              let rec peelSafeElambdaBody (depth : Nat) : Expr → Option (Nat × Expr)
                | .mdata _ e => peelSafeElambdaBody depth e
                | .letE _ ty _ b _ =>
                    if resultSortIsProp ty || isEmptyTypeHead ty then none
                    else peelSafeElambdaBody (depth + 1) b
                | orig@(.app f _) =>
                    match peelSafeElambdaBody depth f with
                    | some (d, .lam _ ty b _) =>
                        if resultSortIsProp ty || isEmptyTypeHead ty then none
                        else peelSafeElambdaBody (d + 1) b
                    | some (_, _) => some (depth, orig)
                    | none => none
                | e => some (depth, e)
              let peeledOpt : Option (Nat × Expr) :=
                let body := auditStripMData rawBody
                peelSafeElambdaBody 0 body
              match peeledOpt with
              | none => false
              | some (extraDepth, body) =>
                  let bfn := auditStripMData body.getAppFn
                  let badHead := bfn.isConstOf ``False || bfn.isConstOf ``Empty || bfn.isConstOf ``PEmpty ||
                    (bfn matches .letE ..) || (bfn matches .lam ..)
                  let badBVar : Bool :=
                    match bfn with
                    | .bvar idx =>
                        if !isElambda || idx < extraDepth then true
                        else
                          let domIdx := idx - extraDepth
                          let k := doms.length
                          if domIdx >= k then true
                          else
                            let b := k - 1 - domIdx
                            let bDom := auditStripMData (doms[b]!)
                            if resultSortIsProp bDom || !isNonZeroSort bDom then true
                            else
                              let later := (List.range k).drop (b + 1)
                              !(later.any fun j => isCodomainOfArg (j - 1 - b) (doms[j]!))
                    | _ => false
                  !(badHead || badBVar)
        -- Reject `.opaqueInfo`, `.inductInfo`, `.ctorInfo`, `.thmInfo`, `.recInfo`, `.quotInfo`.
        | _ => false
      if !auxKindOk then false
      else
        let base := stripLcnfAux name
        if base == name then false
        else if isSafeParentInfo lookup base then true
        else
          match splitAtMarker base with
          | some (callee, caller) =>
              let callerBase := stripLcnfAux caller
              let calleeOk := isSafeParentInfo lookup (stripLcnfAux callee)
              let callerOk := isSafeParentInfo lookup callerBase ||
                match callerBase with
                | .str p _ => isSafeParentInfo lookup p
                | _ => false
              calleeOk && callerOk
          | none => false
  let hasSafeParent (env : Environment) (name : Name) (cinfo : ConstantInfo) : Bool :=
    hasSafeParentWith env.find? env.contains name cinfo
  let rec stripLamsPure : Expr → Expr
    | .mdata _ e => stripLamsPure e
    | .lam _ _ body _ => stripLamsPure body
    | e => e
  let collectReprInstTargets
      (names : Array Name) (consts : Array ConstantInfo)
      (init : Std.HashMap Name (List Name)) : Std.HashMap Name (List Name) := Id.run do
    let mut m := init
    for j in [:names.size] do
      if j < consts.size then
        match consts[j]! with
        | .defnInfo dv =>
            if dv.safety == .safe then
              let (_, body) := collectForallDoms [] dv.type
              let body := auditStripMData body
              let bfn := auditStripMData body.getAppFn
              let bargs := body.getAppArgs
              if bfn.isConstOf ``Repr && bargs.size >= 1 then
                if let .const targetTy _ := auditStripMData (auditStripMData bargs[0]!).getAppFn then
                  let val := auditStripMData (stripLamsPure dv.value)
                  if (auditStripMData val.getAppFn).isConstOf ``Repr.mk && val.getAppArgs.size >= 2 then
                    let rp := auditStripMData (stripLamsPure val.getAppArgs[1]!)
                    if let .const u _ := auditStripMData rp.getAppFn then
                      m := m.insert u (targetTy :: m.getD u [])
        | _ => pure ()
    return m
  let isDerivedReprPartialWith
      (lookup : Name → Option ConstantInfo)
      (reprTargets : Std.HashMap Name (List Name))
      (parent : Name) : Bool :=
    if !parent.hasMacroScopes || !isPrivateName parent || (privateToUserName? parent).isNone then
      false
    else
      match lookup parent with
      | some (.opaqueInfo v) =>
          if v.isUnsafe then false
          else
            let (doms, ret) := collectForallDoms [] v.type
            let ret := auditStripMData ret
            if !ret.isConstOf ``Std.Format || doms.length < 2 then false
            else
              let precDom := auditStripMData doms[doms.length - 1]!
              let tgtDom := auditStripMData doms[doms.length - 2]!
              if !precDom.isConstOf ``Nat then false
              else
                match auditStripMData tgtDom.getAppFn with
                | .const tn _ =>
                    let isInduct := match lookup tn with
                      | some (.inductInfo _) => true
                      | _ => false
                    let nameMatches := match privateToUserName? parent.eraseMacroScopes, tn.eraseMacroScopes with
                      | some (.str rp rs), .str tp ts => rp == tp && rs == "repr" ++ ts
                      | _, _ => false
                    let valIsDefault := (auditStripMData (stripLamsPure v.value).getAppFn).isConstOf ``Inhabited.default
                    let hasMatchingReprInst := (reprTargets.getD parent []).contains tn
                    isInduct && nameMatches && valIsDefault && hasMatchingReprInst
                | _ => false
      | _ => false
"#;
