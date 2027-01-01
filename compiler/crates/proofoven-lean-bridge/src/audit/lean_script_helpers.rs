//! Generated Lean 4 helper definitions for kernel-replayed AST non-triviality
//! and rule-table extraction audits.

pub(crate) const LEAN_AUDIT_HELPERS: &str = r#"import Lean
open Lean

private def auditStripMData : Expr → Expr
  | .mdata _ e => auditStripMData e
  | e => e

private partial def auditStripBindersCollect (hyps : List Expr) : Expr → List Expr × Expr
  | .mdata _ e => auditStripBindersCollect hyps e
  | .forallE _ dom body _ =>
      let hyps' := (dom :: hyps).map (fun h => h.liftLooseBVars 0 1)
      auditStripBindersCollect hyps' body
  | .letE _ _ _ body _ =>
      let hyps' := hyps.map (fun h => h.liftLooseBVars 0 1)
      auditStripBindersCollect hyps' body
  | e => (hyps, e)

private def auditBetaApply (fn : Expr) (args : Array Expr) : Expr :=
  let rec go (e : Expr) (i : Nat) : Expr :=
    if h : i < args.size then
      match auditStripMData e with
      | .lam _ _ body _ => go (body.instantiate1 args[i]) (i + 1)
      | _ => mkAppN e (args.extract i args.size)
    else e
  go fn 0

private def auditUnfoldHeadOnce (env : Environment) (e : Expr) : Option Expr :=
  let e := auditStripMData e
  let fn := auditStripMData e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const n _ =>
      if n == ``True || n == ``False || n == ``Eq || n == ``HEq || n == ``Iff ||
         n == ``And || n == ``Or || n == ``Not || n == ``Exists || n == ``Nonempty ||
         n == ``LE.le || n == ``GE.ge then
        none
      else
        match env.find? n with
        | some (.defnInfo v) => some (auditBetaApply v.value args)
        | _ => none
  | _ => none

private def auditTrivialReason (env : Environment) (hyps : List Expr) : Nat → Expr → Option String
  | 0, _ => none
  | fuel + 1, e =>
    let e := auditStripMData e
    if hyps.any (fun h => auditStripMData h == e) then some "taut_hyp"
    else
      match e with
      | .forallE _ dom b _ =>
          let hyps' := (dom :: hyps).map (fun h => h.liftLooseBVars 0 1)
          auditTrivialReason env hyps' fuel b
      | .letE _ _ _ b _ =>
          let hyps' := hyps.map (fun h => h.liftLooseBVars 0 1)
          auditTrivialReason env hyps' fuel b
      | .bvar _ => some "bare_bvar"
      | .fvar _ => some "bare_fvar"
      | .sort _ => some "bare_sort"
      | .lit _ => some "bare_lit"
      | _ =>
          let fn := auditStripMData e.getAppFn
          let args := e.getAppArgs
          match fn with
          | .proj _ _ _ => none
          | .const n _ =>
              if n == ``True || n == ``False || n == ``Unit || n == ``PUnit ||
                 n == ``Empty || n == ``PEmpty then
                some s!"const:{n}"
              else if n == ``Eq && args.size == 3 then
                if auditStripMData args[1]! == auditStripMData args[2]! then some "refl_eq" else none
              else if n == ``HEq && args.size == 4 then
                if auditStripMData args[1]! == auditStripMData args[3]! then some "refl_heq" else none
              else if n == ``Iff && args.size == 2 then
                let l := auditStripMData args[0]!
                let r := auditStripMData args[1]!
                if l == r then some "refl_iff"
                else match auditTrivialReason env hyps fuel l, auditTrivialReason env hyps fuel r with
                     | some r1, some r2 => some s!"trivial_iff({r1},{r2})"
                     | _, _ => none
              else if (n == ``LE.le || n == ``GE.ge) && args.size == 4 then
                if auditStripMData args[2]! == auditStripMData args[3]! then some "refl_le" else none
              else if n == ``And && args.size == 2 then
                match auditTrivialReason env hyps fuel args[0]! with
                | some r => some s!"and_l({r})"
                | none => (auditTrivialReason env hyps fuel args[1]!).map (fun r => s!"and_r({r})")
              else if n == ``Or && args.size == 2 then
                match auditTrivialReason env hyps fuel args[0]! with
                | some r => some s!"or_l({r})"
                | none => (auditTrivialReason env hyps fuel args[1]!).map (fun r => s!"or_r({r})")
              else if n == ``Not && args.size == 1 then
                let inner := auditStripMData args[0]!
                if inner.isConstOf ``False || inner.isConstOf ``Empty || inner.isConstOf ``PEmpty then
                  some "not_false"
                else none
              else if n == ``Nonempty && args.size == 1 then
                let inner := auditStripMData args[0]!
                let ifn := auditStripMData inner.getAppFn
                match ifn with
                | .const cn _ =>
                    if cn == ``True || cn == ``Unit || cn == ``PUnit ||
                       cn == ``Nat || cn == ``Bool || cn == ``Int || cn == ``String then
                      some s!"trivial_nonempty:{cn}"
                    else none
                | _ => some "nonempty_nonconst"
              else if n == ``Exists && args.size == 2 then
                match auditStripMData args[1]! with
                | .lam _ _ b _ =>
                    let hyps' := hyps.map (fun h => h.liftLooseBVars 0 1)
                    (auditTrivialReason env hyps' fuel b).map (fun r => s!"exists({r})")
                | other => (auditTrivialReason env hyps fuel other).map (fun r => s!"exists_other({r})")
              else
                match auditUnfoldHeadOnce env e with
                | some unfolded => (auditTrivialReason env hyps fuel unfolded).map (fun r => s!"unfold({n}->{r})")
                | none => none
          | other => some s!"nonconst_fn:{other.ctorName}"

private def auditIsAbsurdHyp (env : Environment) (e : Expr) : Bool :=
  let (_, body) := auditStripBindersCollect [] e
  let body := auditStripMData body
  let fn := auditStripMData body.getAppFn
  let args := body.getAppArgs
  match fn with
  | .const n _ =>
      if n == ``False || n == ``Empty || n == ``PEmpty then true
      else if n == ``Eq && args.size == 3 then
        let l := auditStripMData args[1]!
        let r := auditStripMData args[2]!
        (l.isConstOf ``Bool.true && r.isConstOf ``Bool.false) ||
        (l.isConstOf ``Bool.false && r.isConstOf ``Bool.true) ||
        (match l, r with
         | .lit a, .lit b => a != b
         | _, _ => false) ||
        (l.isConstOf ``Nat.zero && (auditStripMData r.getAppFn).isConstOf ``Nat.succ) ||
        ((auditStripMData l.getAppFn).isConstOf ``Nat.succ && r.isConstOf ``Nat.zero) ||
        ((auditStripMData l.getAppFn).isConstOf ``Option.none && (auditStripMData r.getAppFn).isConstOf ``Option.some) ||
        ((auditStripMData l.getAppFn).isConstOf ``Option.some && (auditStripMData r.getAppFn).isConstOf ``Option.none)
      else if n == ``Not && args.size == 1 then
        (auditTrivialReason env [] 4 args[0]!).isSome
      else false
  | _ => false

private def auditHasStrictDomainConst (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    let s := n.toString
    s.startsWith "ProofOven." || s.startsWith "BitVec"

private partial def auditStripLams : Expr → Nat × Expr
  | .mdata _ e => auditStripLams e
  | .lam _ _ body _ =>
      let (n, b) := auditStripLams body
      (n + 1, b)
  | e => (0, e)

private def auditConstBoolVal (env : Environment) : Nat → Expr → Option Bool
  | 0, _ => none
  | fuel + 1, e =>
    let e := auditStripMData e
    if e.isConstOf ``Bool.true then some true
    else if e.isConstOf ``Bool.false then some false
    else
      let fn := auditStripMData e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .const n _ =>
          if n == ``Bool.not && args.size == 1 then
            (auditConstBoolVal env fuel args[0]!).map (!·)
          else if n == ``BEq.beq && args.size >= 4 then
            if auditStripMData args[2]! == auditStripMData args[3]! then some true else none
          else if n == ``bne && args.size >= 4 then
            if auditStripMData args[2]! == auditStripMData args[3]! then some false else none
          else if (n == ``Bool.and || n == ``and) && args.size == 2 then
            let l := auditConstBoolVal env fuel args[0]!
            let r := auditConstBoolVal env fuel args[1]!
            if l == some false || r == some false then some false
            else if l == some true && r == some true then some true
            else none
          else if (n == ``Bool.or || n == ``or) && args.size == 2 then
            let l := auditConstBoolVal env fuel args[0]!
            let r := auditConstBoolVal env fuel args[1]!
            if l == some true || r == some true then some true
            else if l == some false && r == some false then some false
            else none
          else if (n == ``ite || n == ``dite) && args.size >= 5 then
            let t := auditConstBoolVal env fuel args[3]!
            let f := auditConstBoolVal env fuel args[4]!
            if t.isSome && t == f then t else none
          else if n == ``cond && args.size >= 4 then
            let t := auditConstBoolVal env fuel args[2]!
            let f := auditConstBoolVal env fuel args[3]!
            if t.isSome && t == f then t else none
          else if n == ``decide && args.size >= 1 then
            if (auditTrivialReason env [] 4 args[0]!).isSome then some true else none
          else
            let isMatchLike := match n with
              | .str _ s => s.startsWith "match_" || s == "casesOn"
              | _ => false
            if isMatchLike && args.size >= 2 then
              let branchVals := (args.extract 1 args.size).filterMap fun a =>
                match auditStripMData a with
                | .lam _ _ _ _ => some (auditConstBoolVal env fuel (auditStripLams a).2)
                | _ => none
              if !branchVals.isEmpty && branchVals.all (· == some true) then some true
              else if !branchVals.isEmpty && branchVals.all (· == some false) then some false
              else none
            else
              match env.find? n with
              | some (.defnInfo d) => auditConstBoolVal env fuel (auditBetaApply d.value args)
              | _ => none
      | _ => none

private def auditIsDegenerateChecker (env : Environment) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo v =>
      let (arity, body) := auditStripLams v.value
      let body := auditStripMData body
      if arity == 0 || !body.hasLooseBVars then true
      else if (auditConstBoolVal env 6 body).isSome then true
      else
        let fn := auditStripMData body.getAppFn
        let args := body.getAppArgs
        match fn with
        | .const n _ =>
            if (n == ``ite || n == ``dite) && args.size >= 5 then
              auditStripMData args[3]! == auditStripMData args[4]!
            else if n == ``cond && args.size >= 4 then
              auditStripMData args[2]! == auditStripMData args[3]!
            else false
        | _ => false
  | _ => true

private partial def auditExtractRuleIdsFromExpr (env : Environment) : Expr → List String
  | e =>
    let e := auditStripMData e
    match e with
    | .const n _ =>
        match env.find? n with
        | some (.defnInfo v) => auditExtractRuleIdsFromExpr env v.value
        | _ => []
    | .app _ _ =>
        let fn := auditStripMData e.getAppFn
        let args := e.getAppArgs
        match fn with
        | .const `HAppend.hAppend _ =>
            if args.size >= 6 then
              auditExtractRuleIdsFromExpr env args[4]! ++ auditExtractRuleIdsFromExpr env args[5]!
            else []
        | .const `List.append _ =>
            if args.size >= 3 then
              auditExtractRuleIdsFromExpr env args[1]! ++ auditExtractRuleIdsFromExpr env args[2]!
            else []
        | .const `List.cons _ =>
            if args.size >= 3 then
              auditExtractRuleIdsFromExpr env args[1]! ++ auditExtractRuleIdsFromExpr env args[2]!
            else []
        | .const `List.nil _ => []
        | .const `ProofOven.Kernel.CryptoExpr.RewriteRule.mk _ =>
            if args.size >= 1 then
              match auditStripMData args[0]! with
              | .lit (.strVal s) => [s]
              | _ => []
            else []
        | _ => []
    | _ => []

#eval show IO Unit from do
"#;
