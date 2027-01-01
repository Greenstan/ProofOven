//! Pure-Init Lean 4 helper predicates matching `proofoven-certcheck` 1-to-1.

pub(super) const LEAN_V1_HELPERS: &str = r#"private def isUnicodeWhitespace (c : Char) : Bool :=
  let n := c.toNat
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
  n == 0x000B || n == 0x000C || n == 0x0085 || n == 0x00A0 ||
  n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 ||
  n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

private def isBlank (s : String) : Bool :=
  s.data.all isUnicodeWhitespace

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isValidBlake3Hex (s : String) : Bool :=
  s.data.length == 64 && s.data.all isLowerHexChar

private def isAllowedAxiom (ax : String) : Bool :=
  ax == "propext" || ax == "Classical.choice" || ax == "Quot.sound"

private def isZeroRatBound (b : RatBound) : Bool :=
  b.constPart.num == 0 && b.symTerms.all (fun p => p.2.num == 0)

private def lastToGame : List HopProof → Option String
  | [] => none
  | [h] => some h.toGame
  | _ :: rest => lastToGame rest

private def checkEndpoints (startGame endGame : String) (hops : List HopProof) : Bool :=
  match hops with
  | [] => startGame == endGame
  | h :: _ => (h.fromGame == startGame) && (lastToGame hops == some endGame)

private def toLowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def isAsciiAlphaNum (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, n :: ns => (h == n) && startsWithChars hs ns

private def containsChars : List Char → List Char → Bool
  | hay, needle =>
      if startsWithChars hay needle then true
      else match hay with
           | [] => false
           | _ :: rest => containsChars rest needle

private def containsSub (hay needle : String) : Bool :=
  containsChars (hay.data.map toLowerAsciiChar) (needle.data.map toLowerAsciiChar)

private def normAlphaNumLowerChars (s : String) : List Char :=
  (s.data.filter isAsciiAlphaNum).map toLowerAsciiChar

private def isUnchoppedMerkleDamgard (construction : String) : Bool :=
  let norm := normAlphaNumLowerChars construction
  let isMd := norm == "md".data || containsChars norm "merkledamgard".data
  let hasMit := containsChars norm "chop".data || containsChars norm "prefixfree".data ||
                containsChars norm "hmac".data || containsChars norm "nmac".data ||
                containsChars norm "widepipe".data
  isMd && !hasMit

private def isPqFamilyBase (base : List Char) : Bool :=
  let s := String.mk base
  s == "mlwe" || s == "rlwe" || s == "lwe" || s == "msis" || s == "sis" || s == "ringsis" ||
  s == "mlkem" || s == "mlkem512" || s == "mlkem768" || s == "mlkem1024" ||
  s == "kyber" || s == "kyber512" || s == "kyber768" || s == "kyber1024" ||
  s == "mldsa" || s == "mldsa44" || s == "mldsa65" || s == "mldsa87" ||
  s == "dilithium" || s == "dilithium2" || s == "dilithium3" || s == "dilithium5" ||
  s == "slhdsa" || s == "slhdsa128" || s == "slhdsa192" || s == "slhdsa256" ||
  s == "sphincs" || s == "ntru" || s == "ntcf" || s == "latticetlp" ||
  s == "pqtlp" || s == "lweltp" || s == "mlweltp" || s == "fndsa" || s == "falcon"

private def splitTopLevelPipeAux : List Char → Nat → List Char → List (List Char) → Option (List (List Char))
  | [], depth, cur, acc =>
      if depth != 0 then none
      else some (acc ++ [cur.reverse])
  | ch :: rest, depth, cur, acc =>
      if ch == '(' || ch == '[' || ch == '{' then
        splitTopLevelPipeAux rest (depth + 1) (ch :: cur) acc
      else if ch == ')' || ch == ']' || ch == '}' then
        if depth == 0 then none
        else splitTopLevelPipeAux rest (depth - 1) (ch :: cur) acc
      else if ch == '|' && depth == 0 then
        splitTopLevelPipeAux rest 0 [] (acc ++ [cur.reverse])
      else
        splitTopLevelPipeAux rest depth (ch :: cur) acc

private def takeBeforeParen : List Char → List Char
  | [] => []
  | '(' :: _ => []
  | c :: cs => c :: takeBeforeParen cs

private def stripStdAssumpPrefix (cs : List Char) : List Char :=
  let pref := "std.assump.".data
  if startsWithChars cs pref then cs.drop pref.length else cs

private def normDisjunctBase (cs : List Char) : List Char :=
  let trimmed := cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
  let lc := trimmed.map toLowerAsciiChar
  let noPrefix := stripStdAssumpPrefix lc
  let beforeParen := takeBeforeParen noPrefix
  (beforeParen.filter isAsciiAlphaNum).map toLowerAsciiChar

private def isPqHybridStr (s : String) : Bool :=
  match splitTopLevelPipeAux s.data 0 [] [] with
  | none => false
  | some parts =>
      if parts.length < 2 then false
      else
        let bases := parts.map normDisjunctBase
        if bases.any List.isEmpty then false
        else bases.any isPqFamilyBase

private def declGuardsAssumptionAsPqHybrid (decl target : String) : Bool :=
  let t := normDisjunctBase target.data
  match splitTopLevelPipeAux decl.data 0 [] [] with
  | none => false
  | some parts =>
      if parts.length < 2 then false
      else
        let bases := parts.map normDisjunctBase
        if bases.any List.isEmpty then false
        else
          bases.contains t && bases.any (fun b => b != t && isPqFamilyBase b)

private def isPqHybridAssumption (assump : String) (declared : List String) : Bool :=
  isPqHybridStr assump || declared.any (fun d => declGuardsAssumptionAsPqHybrid d assump)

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
