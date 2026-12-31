/-
  ProofOven.Kernel.CoreV3Hybrid
  Spec 15 Slice 4 — Generic Functor Composition `HybridPKE(K: KEM, D: SymEnc)`
  & 2-Step Hybrid Kernel (`Gate G-S4`).

  Deep-embedded generic KEM-DEM hybrid model over:
  - ANY lawful KEM `K` (`keygen`, `encaps`, `decaps`, `KeySpace`, correctness law),
  - ANY lawful symmetric cipher `D` (`encrypt`, `decrypt`, `idealCipher`, correctness law),
  - ANY isolated stateful randomized IND-CPA adversary `A`.

  Proves:
  - Exact triangle inequality `natDist_triangle`,
  - General 2-step hybrid chain triangle inequality `hybrid_chain_triangle`,
  - Exact 2-step KEM-DEM composition bound `hybrid_composition_bound`,
  - Exact ideal-game balance `hybridIdeal_half` (`2 * hybridIdeal M = totalHybridOutcomes M`),
  - End-to-end certificate checker soundness `checkHybridCertV3_sound`.

  Pure core Lean 4 (ZERO Mathlib, ZERO `sorry`, ONLY `[propext, Quot.sound]`).
-/

namespace ProofOven.Kernel.CoreV3Hybrid

/-! ## 1. Finite Sums, Indicators, and Exact Natural Distance -/

/-- Exact finite sum `∑_{c=0}^{n-1} f c` in `Nat` (no domain truncation). -/
def sumR : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

theorem sumR_congr {n : Nat} {f g : Nat → Nat} (h : ∀ c, c < n → f c = g c) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumR n f + f n = sumR n g + g n
    rw [ih (fun c hc => h c (by omega)), h n (by omega)]

theorem sumR_add (n : Nat) (f g : Nat → Nat) :
    sumR n (fun c => f c + g c) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumR n (fun c => f c + g c) + (f n + g n) = (sumR n f + f n) + (sumR n g + g n)
    rw [ih]; omega

theorem sumR_const (n k : Nat) : sumR n (fun _ => k) = n * k := by
  induction n with
  | zero => show 0 = 0 * k; rw [Nat.zero_mul]
  | succ n ih =>
    show sumR n (fun _ => k) + k = (n + 1) * k
    rw [ih, Nat.add_mul, Nat.one_mul]

def ind (b : Bool) : Nat := if b then 1 else 0
def bsum (f : Bool → Nat) : Nat := f false + f true

theorem ind_pair (x : Bool) : ind (x == false) + ind (x == true) = 1 := by
  cases x <;> rfl

theorem sumR_bsum_swap (n : Nat) (f : Nat → Bool → Nat) :
    sumR n (fun i => bsum (fun b => f i b)) = bsum (fun b => sumR n (fun i => f i b)) :=
  sumR_add n (fun i => f i false) (fun i => f i true)

/-- Exact symmetric absolute difference `|x - y|` on `Nat`. -/
def natDist (x y : Nat) : Nat :=
  if x >= y then x - y else y - x

theorem natDist_self (x : Nat) : natDist x x = 0 := by
  simp only [natDist]; split <;> omega

theorem natDist_comm (x y : Nat) : natDist x y = natDist y x := by
  simp only [natDist]; split <;> split <;> omega

/-- Exact triangle inequality for `natDist` (ZERO `sorry`, ZERO `Classical.choice`). -/
theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  simp only [natDist]
  split <;> split <;> split <;> omega

/-- General 2-step hybrid chain triangle inequality:
    for ANY game counts `G0, G1, G2`, `|G0 - G2| ≤ |G0 - G1| + |G1 - G2|`,
    and when bridged to KEM (`kemR, kemI`) and DEM (`demR, demI`),
    `|G0 - G2| ≤ |kemR - kemI| + |demR - demI|`. -/
theorem hybrid_chain_triangle (G0 G1 G2 kemR kemI demR demI : Nat)
    (h0 : G0 = kemR) (h1k : G1 = kemI) (h1d : G1 = demR) (h2 : G2 = demI) :
    natDist G0 G2 ≤ natDist kemR kemI + natDist demR demI := by
  rw [← h0, ← h1k, ← h1d, ← h2]
  exact natDist_triangle G0 G1 G2

/-! ## 2. Abstract Lawful KEM, Lawful DEM, and Isolated Stateful Adversary -/

/-- Abstract lawful Key Encapsulation Mechanism (`K : KEM`). -/
structure KemScheme where
  Pk : Type
  Sk : Type
  Ct : Type
  KeySpace : Type
  Rkg : Nat
  hRkg : 0 < Rkg
  Renc : Nat
  hRenc : 0 < Renc
  Rss : Nat
  hRss : 0 < Rss
  keygen : Nat → Pk × Sk
  encaps : Pk → Nat → Ct × KeySpace
  decaps : Sk → Ct → KeySpace
  sampleIdealKey : Nat → KeySpace
  constKeyVal : KeySpace
  correctness : ∀ rkg renc,
    let pairKg := keygen rkg
    let pairEnc := encaps pairKg.1 renc
    decaps pairKg.2 pairEnc.1 = pairEnc.2

/-- Abstract lawful Symmetric Encryption / DEM (`D : SymEnc`) over `KeySpace`,
    equipped with message length `msgLen` for equal-length IND-CPA admissibility (`AUD-KRN-09`). -/
structure DemScheme (KeySpace : Type) where
  Msg : Type
  SymCt : Type
  Rdem : Nat
  hRdem : 0 < Rdem
  encrypt : KeySpace → Msg → Nat → SymCt
  decrypt : KeySpace → SymCt → Msg
  idealCipher : Nat → SymCt
  correctness : ∀ k m r, decrypt k (encrypt k m r) = m
  msgLen : Msg → Nat := fun _ => 0

/-- Runtime value passed to the isolated IND-CPA adversary in the hybrid game. -/
inductive HybridVal (K : KemScheme) (D : DemScheme K.KeySpace) where
  | vPk (pk : K.Pk)
  | vKemCt (ct : K.Ct)
  | vKey (k : K.KeySpace)
  | vMsg (m : D.Msg)
  | vSymCt (c : D.SymCt)
  | vPair (a b : HybridVal K D)
  | vErr

/-- Isolated stateful randomized IND-CPA adversary `A` against `HybridPKE(K, D)`:
    observes only `pk`, the challenge `HybridVal`, its own opaque state `S`, and its own coins,
    and satisfies the IND-CPA equal-length plaintext condition `|m0| = |m1|` (`AUD-KRN-09`). -/
structure HybridAdversary (K : KemScheme) (D : DemScheme K.KeySpace) where
  S : Type
  Rchoose : Nat
  hRchoose : 0 < Rchoose
  Rguess : Nat
  hRguess : 0 < Rguess
  initState : S
  choose : S → K.Pk → Nat → D.Msg × D.Msg × S
  guess : S → HybridVal K D → Nat → Bool × S
  equalLen : ∀ st pk r, D.msgLen (choose st pk r).1 = D.msgLen (choose st pk r).2.1

/-- Full abstract KEM-DEM model quantifying over ANY lawful KEM `K`,
    ANY lawful symmetric cipher `D`, and ANY isolated stateful IND-CPA adversary `A`. -/
structure KemDemModel where
  K : KemScheme
  D : DemScheme K.KeySpace
  A : HybridAdversary K D

/-! ## 3. Deep-Embedded `HybridExpr` & 2-Step `HybridGame` AST -/

/-- Deep-embedded ciphertext/challenge expression for generic `HybridPKE(K, D)`. -/
inductive HybridExpr where
  | kemPk
  | kemCt
  | kemSsReal
  | kemSsIdeal
  | demEncrypt (key msg : HybridExpr)
  | demIdealCt
  | plainMsg
  | constKey
  | pair (a b : HybridExpr)
  | wrongHybridOp (tag : String)
  deriving Repr, DecidableEq

/-- Canonical 2-step hybrid games (`G0 → G1 → G2`). -/
inductive HybridGame where
  | gameReal   -- G0: HybridPKE(K, D) IND-CPA — encrypts m_b under kemSsReal
  | gameH1     -- G1: replaces kemSsReal with independent uniform kemSsIdeal (R_KEM hop)
  | gameIdeal  -- G2: replaces D.encrypt(kemSsIdeal, m_b) with ideal ciphertext (R_DEM hop)
  deriving Repr, DecidableEq

/-- Canonical challenge expression for `G0` (`gameReal`). -/
def gameRealExpr : HybridExpr :=
  .pair .kemCt (.demEncrypt .kemSsReal .plainMsg)

/-- Canonical challenge expression for `G1` (`gameH1`). -/
def gameH1Expr : HybridExpr :=
  .pair .kemCt (.demEncrypt .kemSsIdeal .plainMsg)

/-- Canonical challenge expression for `G2` (`gameIdeal`). -/
def gameIdealExpr : HybridExpr :=
  .pair .kemCt .demIdealCt

/-- Map each `HybridGame` to its deep-embedded `HybridExpr`. -/
def hybridGameExpr : HybridGame → HybridExpr
  | .gameReal => gameRealExpr
  | .gameH1 => gameH1Expr
  | .gameIdeal => gameIdealExpr

/-! ## 4. Exact Finite-Sum Denotational Semantics & Reductions `R_KEM`, `R_DEM` -/

/-- Evaluate a `HybridExpr` in a fixed execution trace of `M`. -/
def evalHybridExpr (M : KemDemModel)
    (pk : M.K.Pk) (kemCt : M.K.Ct) (ssReal ssIdeal : M.K.KeySpace)
    (msg : M.D.Msg) (rdem : Nat) : HybridExpr → HybridVal M.K M.D
  | .kemPk => .vPk pk
  | .kemCt => .vKemCt kemCt
  | .kemSsReal => .vKey ssReal
  | .kemSsIdeal => .vKey ssIdeal
  | .demEncrypt keyExpr msgExpr =>
    match evalHybridExpr M pk kemCt ssReal ssIdeal msg rdem keyExpr,
          evalHybridExpr M pk kemCt ssReal ssIdeal msg rdem msgExpr with
    | .vKey k, .vMsg m => .vSymCt (M.D.encrypt k m rdem)
    | _, _ => .vErr
  | .demIdealCt => .vSymCt (M.D.idealCipher rdem)
  | .plainMsg => .vMsg msg
  | .constKey => .vKey M.K.constKeyVal
  | .pair a b =>
    .vPair (evalHybridExpr M pk kemCt ssReal ssIdeal msg rdem a)
           (evalHybridExpr M pk kemCt ssReal ssIdeal msg rdem b)
  | .wrongHybridOp _ => .vErr

/-- Exact IND-CPA winning count of `M.A` when presented with challenge `cipherExpr`. -/
def evalHybridGame (M : KemDemModel) (cipherExpr : HybridExpr) : Nat :=
  sumR M.K.Rkg (fun rkg =>
    let pk := (M.K.keygen rkg).1
    sumR M.A.Rchoose (fun rch =>
      let res1 := M.A.choose M.A.initState pk rch
      let m0 := res1.1
      let m1 := res1.2.1
      let st1 := res1.2.2
      bsum (fun b =>
        let mb := if b then m1 else m0
        sumR M.K.Renc (fun renc =>
          let encRes := M.K.encaps pk renc
          sumR M.K.Rss (fun rss =>
            let ssIdeal := M.K.sampleIdealKey rss
            sumR M.D.Rdem (fun rdem =>
              let challenge := evalHybridExpr M pk encRes.1 encRes.2 ssIdeal mb rdem cipherExpr
              sumR M.A.Rguess (fun rgu =>
                ind ((M.A.guess st1 challenge rgu).1 == b))))))))

/-- Exact total outcome space size shared across `G0`, `G1`, `G2`, `R_KEM`, and `R_DEM`. -/
def totalHybridOutcomes (M : KemDemModel) : Nat :=
  2 * (M.K.Rkg * (M.A.Rchoose * (M.K.Renc * (M.K.Rss * (M.D.Rdem * M.A.Rguess)))))

/-- `G0`: Real `HybridPKE(K, D)` IND-CPA winning count. -/
def hybridReal (M : KemDemModel) : Nat := evalHybridGame M gameRealExpr

/-- `G1`: Intermediate hybrid (ideal KEM key, real DEM encryption) winning count. -/
def hybridH1 (M : KemDemModel) : Nat := evalHybridGame M gameH1Expr

/-- `G2`: Ideal hybrid (ideal KEM ciphertext + independent ideal DEM ciphertext) winning count. -/
def hybridIdeal (M : KemDemModel) : Nat := evalHybridGame M gameIdealExpr

/-- Explicit reduction `R_KEM(A)` interacting with the `KEM_IND_CPA(K)` challenger
    (`useIdealKey = false` for `KEM_Real`, `true` for `KEM_Ideal`). -/
def runKemReduction (M : KemDemModel) (useIdealKey : Bool) : Nat :=
  sumR M.K.Rkg (fun rkg =>
    let pk := (M.K.keygen rkg).1
    sumR M.A.Rchoose (fun rch =>
      let res1 := M.A.choose M.A.initState pk rch
      let m0 := res1.1
      let m1 := res1.2.1
      let st1 := res1.2.2
      bsum (fun b =>
        let mb := if b then m1 else m0
        sumR M.K.Renc (fun renc =>
          let encRes := M.K.encaps pk renc
          sumR M.K.Rss (fun rss =>
            let ssStar := if useIdealKey then M.K.sampleIdealKey rss else encRes.2
            sumR M.D.Rdem (fun rdem =>
              let ctDem := M.D.encrypt ssStar mb rdem
              let challenge := HybridVal.vPair (.vKemCt encRes.1) (.vSymCt ctDem)
              sumR M.A.Rguess (fun rgu =>
                ind ((M.A.guess st1 challenge rgu).1 == b))))))))

/-- `R_KEM(A)` run on `KEM_IND_CPA_Real(K)`. -/
def kemReal (M : KemDemModel) : Nat := runKemReduction M false

/-- `R_KEM(A)` run on `KEM_IND_CPA_Ideal(K)`. -/
def kemIdeal (M : KemDemModel) : Nat := runKemReduction M true

/-- Exact unnormalized distinguishing advantage `Adv_{KEM}(R_KEM(A))`. -/
def kemAdv (M : KemDemModel) : Nat := natDist (kemReal M) (kemIdeal M)

/-- Explicit reduction `R_DEM(A)` interacting with the `Sym_IND_CPA(D)` challenger
    (`useIdealCipher = false` for `DEM_Real`, `true` for `DEM_Ideal`).
    Notice `R_DEM(A)` never uses `ssReal` — it runs `K.encaps` honestly and forwards
    the DEM challenge ciphertext `ctDem`. -/
def runDemReduction (M : KemDemModel) (useIdealCipher : Bool) : Nat :=
  sumR M.K.Rkg (fun rkg =>
    let pk := (M.K.keygen rkg).1
    sumR M.A.Rchoose (fun rch =>
      let res1 := M.A.choose M.A.initState pk rch
      let m0 := res1.1
      let m1 := res1.2.1
      let st1 := res1.2.2
      bsum (fun b =>
        let mb := if b then m1 else m0
        sumR M.K.Renc (fun renc =>
          let kemCt := (M.K.encaps pk renc).1
          sumR M.K.Rss (fun rss =>
            let ssIdeal := M.K.sampleIdealKey rss
            sumR M.D.Rdem (fun rdem =>
              let ctDem := if useIdealCipher then M.D.idealCipher rdem
                           else M.D.encrypt ssIdeal mb rdem
              let challenge := HybridVal.vPair (.vKemCt kemCt) (.vSymCt ctDem)
              sumR M.A.Rguess (fun rgu =>
                ind ((M.A.guess st1 challenge rgu).1 == b))))))))

/-- `R_DEM(A)` run on `Sym_IND_CPA_Real(D)`. -/
def demReal (M : KemDemModel) : Nat := runDemReduction M false

/-- `R_DEM(A)` run on `Sym_IND_CPA_Ideal(D)`. -/
def demIdeal (M : KemDemModel) : Nat := runDemReduction M true

/-- Exact unnormalized distinguishing advantage `Adv_{DEM}(R_DEM(A))`. -/
def demAdv (M : KemDemModel) : Nat := natDist (demReal M) (demIdeal M)

/-! ## 5. Exact Hop Equivalences, Ideal-Half, and Composition Bound -/

theorem hybridReal_eq_kemReal (M : KemDemModel) : hybridReal M = kemReal M := rfl

theorem hybridH1_eq_kemIdeal (M : KemDemModel) : hybridH1 M = kemIdeal M := rfl

theorem hybridH1_eq_demReal (M : KemDemModel) : hybridH1 M = demReal M := rfl

theorem hybridIdeal_eq_demIdeal (M : KemDemModel) : hybridIdeal M = demIdeal M := rfl

/-- Exact 2-step KEM-DEM hybrid composition bound:
    for EVERY lawful KEM `K`, EVERY lawful DEM `D`, and EVERY isolated adversary `A`:
    `|Pr[G0] - Pr[G2]| ≤ Adv_KEM(R_KEM(A)) + Adv_DEM(R_DEM(A))`. -/
theorem hybrid_composition_bound (M : KemDemModel) :
    natDist (hybridReal M) (hybridIdeal M) ≤ kemAdv M + demAdv M :=
  hybrid_chain_triangle
    (hybridReal M) (hybridH1 M) (hybridIdeal M)
    (kemReal M) (kemIdeal M) (demReal M) (demIdeal M)
    (hybridReal_eq_kemReal M)
    (hybridH1_eq_kemIdeal M)
    (hybridH1_eq_demReal M)
    (hybridIdeal_eq_demIdeal M)

/-- Exact ideal-game balance: in `G2` (`pair kemCt demIdealCt`), the challenge carries
    zero information about the challenge bit `b`, so `M.A` wins with probability exactly `1/2`. -/
theorem hybridIdeal_half (M : KemDemModel) :
    2 * hybridIdeal M = totalHybridOutcomes M := by
  unfold hybridIdeal evalHybridGame gameIdealExpr totalHybridOutcomes
  have hInner :
      ∀ (pk : M.K.Pk) (st1 : M.A.S),
        bsum (fun b =>
          sumR M.K.Renc (fun renc =>
            let encRes := M.K.encaps pk renc
            sumR M.K.Rss (fun _ =>
              sumR M.D.Rdem (fun rdem =>
                let challenge := HybridVal.vPair (.vKemCt encRes.1) (.vSymCt (M.D.idealCipher rdem))
                sumR M.A.Rguess (fun rgu =>
                  ind ((M.A.guess st1 challenge rgu).1 == b)))))) =
        M.K.Renc * (M.K.Rss * (M.D.Rdem * M.A.Rguess)) := by
    intro pk st1
    rw [← sumR_bsum_swap]
    have h1 : ∀ renc,
        bsum (fun b =>
          sumR M.K.Rss (fun _ =>
            sumR M.D.Rdem (fun rdem =>
              sumR M.A.Rguess (fun rgu =>
                ind ((M.A.guess st1 (HybridVal.vPair (.vKemCt (M.K.encaps pk renc).1)
                      (.vSymCt (M.D.idealCipher rdem))) rgu).1 == b))))) =
        M.K.Rss * (M.D.Rdem * M.A.Rguess) := by
      intro renc
      rw [← sumR_bsum_swap]
      have h2 : ∀ (_ : Nat),
          bsum (fun b =>
            sumR M.D.Rdem (fun rdem =>
              sumR M.A.Rguess (fun rgu =>
                ind ((M.A.guess st1 (HybridVal.vPair (.vKemCt (M.K.encaps pk renc).1)
                      (.vSymCt (M.D.idealCipher rdem))) rgu).1 == b)))) =
          M.D.Rdem * M.A.Rguess := by
        intro _
        rw [← sumR_bsum_swap]
        have h3 : ∀ rdem,
            bsum (fun b =>
              sumR M.A.Rguess (fun rgu =>
                ind ((M.A.guess st1 (HybridVal.vPair (.vKemCt (M.K.encaps pk renc).1)
                      (.vSymCt (M.D.idealCipher rdem))) rgu).1 == b))) =
            M.A.Rguess := by
          intro rdem
          rw [← sumR_bsum_swap]
          have h4 : ∀ rgu,
              bsum (fun b =>
                ind ((M.A.guess st1 (HybridVal.vPair (.vKemCt (M.K.encaps pk renc).1)
                      (.vSymCt (M.D.idealCipher rdem))) rgu).1 == b)) = 1 := by
            intro rgu
            exact ind_pair _
          rw [sumR_congr (fun rgu _ => h4 rgu), sumR_const, Nat.mul_one]
        rw [sumR_congr (fun rdem _ => h3 rdem), sumR_const]
      rw [sumR_congr (fun rss _ => h2 rss), sumR_const]
    rw [sumR_congr (fun renc _ => h1 renc), sumR_const]
  have hMid :
      sumR M.K.Rkg (fun rkg =>
        sumR M.A.Rchoose (fun rch =>
          bsum (fun b =>
            sumR M.K.Renc (fun renc =>
              sumR M.K.Rss (fun _ =>
                sumR M.D.Rdem (fun rdem =>
                  sumR M.A.Rguess (fun rgu =>
                    ind ((M.A.guess (M.A.choose M.A.initState (M.K.keygen rkg).1 rch).2.2
                          (evalHybridExpr M (M.K.keygen rkg).1 (M.K.encaps (M.K.keygen rkg).1 renc).1
                            (M.K.encaps (M.K.keygen rkg).1 renc).2 (M.K.sampleIdealKey 0)
                            (if b then (M.A.choose M.A.initState (M.K.keygen rkg).1 rch).2.1
                             else (M.A.choose M.A.initState (M.K.keygen rkg).1 rch).1)
                            rdem (.pair .kemCt .demIdealCt)) rgu).1 == b)))))))) =
      M.K.Rkg * (M.A.Rchoose * (M.K.Renc * (M.K.Rss * (M.D.Rdem * M.A.Rguess)))) := by
    have step :
        ∀ rkg,
          sumR M.A.Rchoose (fun rch =>
            bsum (fun b =>
              sumR M.K.Renc (fun renc =>
                sumR M.K.Rss (fun _ =>
                  sumR M.D.Rdem (fun rdem =>
                    sumR M.A.Rguess (fun rgu =>
                      ind ((M.A.guess (M.A.choose M.A.initState (M.K.keygen rkg).1 rch).2.2
                            (HybridVal.vPair (.vKemCt (M.K.encaps (M.K.keygen rkg).1 renc).1)
                              (.vSymCt (M.D.idealCipher rdem))) rgu).1 == b))))))) =
          M.A.Rchoose * (M.K.Renc * (M.K.Rss * (M.D.Rdem * M.A.Rguess))) := by
      intro rkg
      rw [sumR_congr (fun rch _ =>
        hInner (M.K.keygen rkg).1 (M.A.choose M.A.initState (M.K.keygen rkg).1 rch).2.2),
        sumR_const]
    have hEq :
        ∀ rkg,
          sumR M.A.Rchoose (fun rch =>
            bsum (fun b =>
              sumR M.K.Renc (fun renc =>
                sumR M.K.Rss (fun _ =>
                  sumR M.D.Rdem (fun rdem =>
                    sumR M.A.Rguess (fun rgu =>
                      ind ((M.A.guess (M.A.choose M.A.initState (M.K.keygen rkg).1 rch).2.2
                            (evalHybridExpr M (M.K.keygen rkg).1 (M.K.encaps (M.K.keygen rkg).1 renc).1
                              (M.K.encaps (M.K.keygen rkg).1 renc).2 (M.K.sampleIdealKey 0)
                              (if b then (M.A.choose M.A.initState (M.K.keygen rkg).1 rch).2.1
                               else (M.A.choose M.A.initState (M.K.keygen rkg).1 rch).1)
                              rdem (.pair .kemCt .demIdealCt)) rgu).1 == b))))))) =
          M.A.Rchoose * (M.K.Renc * (M.K.Rss * (M.D.Rdem * M.A.Rguess))) := step
    rw [sumR_congr (fun rkg _ => hEq rkg), sumR_const]
  exact congrArg (2 * ·) hMid

/-! ## 6. Machine-Checkable `HybridCertV3` & End-to-End Soundness Theorem -/

/-- Returns `true` iff `c` is a Unicode `White_Space` character, matching Rust `char::is_whitespace()`. -/
def isUnicodeWsChar (c : Char) : Bool :=
  let n := c.toNat
  (n >= 0x0009 && n <= 0x000D) ||
  n == 0x0020 ||
  n == 0x0085 ||
  n == 0x00A0 ||
  n == 0x1680 ||
  (n >= 0x2000 && n <= 0x200A) ||
  n == 0x2028 ||
  n == 0x2029 ||
  n == 0x202F ||
  n == 0x205F ||
  n == 0x3000

/-- Kernel-reducible whitespace-blank check mirroring Rust `str::trim().is_empty()`. -/
def isBlankStr (s : String) : Bool :=
  s.data.all isUnicodeWsChar

/-- Spec 15 Slice 4 generic functor-composition certificate (`HybridPKE(K, D)`, `Opus:RT-4-7`). -/
structure HybridCertV3 where
  schemaVersion : Nat := 3
  kind : String := "hybrid_kem_dem"
  theoremName : String
  schemeName : String
  notionName : String
  kemParam : String
  demParam : String
  realCipherExpr : HybridExpr
  h1CipherExpr : HybridExpr
  idealCipherExpr : HybridExpr
  assumptions : List String
  claimedKemCoeff : Nat
  claimedDemCoeff : Nat
  coreDigest : String
  deriving Repr, DecidableEq

/-- Generic functor instantiation helper: instantiates `HybridPKE(K, D)` at concrete
    component names/assumptions `(kemAssump, demAssump)`. -/
def instantiateHybridPKE
    (schemeName kemParam demParam coreDigest : String)
    (kemCoeff demCoeff : Nat := 1)
    (theoremName : String := schemeName ++ "_ind_cpa")
    (notionName : String := "IND_CPA") : HybridCertV3 where
  theoremName := theoremName
  schemeName := schemeName
  notionName := notionName
  kemParam := kemParam
  demParam := demParam
  realCipherExpr := gameRealExpr
  h1CipherExpr := gameH1Expr
  idealCipherExpr := gameIdealExpr
  assumptions := [kemParam, demParam]
  claimedKemCoeff := kemCoeff
  claimedDemCoeff := demCoeff
  coreDigest := coreDigest

/-- Decidable kernel verifier for `HybridCertV3` (`R2-LEAN-08`, `G2`, `Opus:RT-4-7`, 1-to-1 mirror of `core_v3_hybrid.rs`):
    enforces `schemaVersion == 3`, `kind == "hybrid_kem_dem"`, non-empty `theoremName`,
    `notionName == "IND_CPA"`, and `cert.kemParam != cert.demParam`
    so forged metadata/notions (e.g. `IND_CCA2`) and duplicate single-assumption certificates are rejected. -/
def checkHybridCertV3 (cert : HybridCertV3) : Bool :=
  (cert.schemaVersion == 3) &&
  (cert.kind == "hybrid_kem_dem") &&
  !isBlankStr cert.theoremName &&
  !isBlankStr cert.schemeName &&
  (cert.notionName == "IND_CPA") &&
  !isBlankStr cert.kemParam &&
  !isBlankStr cert.demParam &&
  (cert.kemParam != cert.demParam) &&
  !isBlankStr cert.coreDigest &&
  (cert.realCipherExpr == gameRealExpr) &&
  (cert.h1CipherExpr == gameH1Expr) &&
  (cert.idealCipherExpr == gameIdealExpr) &&
  decide (cert.claimedKemCoeff ≥ 1) &&
  decide (cert.claimedDemCoeff ≥ 1) &&
  cert.assumptions.contains cert.kemParam &&
  cert.assumptions.contains cert.demParam

/-- Exact `[0, 1]`-scaled IND-CPA bit-guessing advantage (`|2 * Pr[Win] - 1| * total`, `R2-LEAN-08`). -/
def hybridBitGuessAdv (M : KemDemModel) (cipherExpr : HybridExpr) : Nat :=
  natDist (2 * evalHybridGame M cipherExpr) (totalHybridOutcomes M)

theorem natDist_mul_two (x y : Nat) : natDist (2 * x) (2 * y) = 2 * natDist x y := by
  simp only [natDist]
  split <;> split <;> omega

/-- Exact factor-of-2 scaling identity connecting `[0, 1]` bit-guessing advantage
    `hybridBitGuessAdv` with `[0, 1/2]` distance `natDist (hybridReal M) (hybridIdeal M)`. -/
theorem hybridBitGuessAdv_eq_two_mul_natDist (M : KemDemModel) :
    hybridBitGuessAdv M gameRealExpr = 2 * natDist (hybridReal M) (hybridIdeal M) := by
  unfold hybridBitGuessAdv hybridReal
  rw [← hybridIdeal_half M]
  exact natDist_mul_two (evalHybridGame M gameRealExpr) (hybridIdeal M)

/-- End-to-end semantic soundness of `checkHybridCertV3` in half-bit-guessing `[0, 1/2]` scale
    (ZERO `sorry`, ONLY `[propext, Quot.sound]`):
    `|Pr[G_real] - 1/2| ≤ claimedKemCoeff * Adv_KEM(R_KEM(A)) + claimedDemCoeff * Adv_DEM(R_DEM(A))`.
    See `checkHybridCertV3_bit_guess_sound` for the `[0, 1]` bit-guessing advantage scale
    (`|2 * Pr[G_real] - 1| ≤ 2 * claimedKemCoeff * Adv_KEM + 2 * claimedDemCoeff * Adv_DEM`). -/
theorem checkHybridCertV3_sound (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) (M : KemDemModel) :
    natDist (evalHybridGame M cert.realCipherExpr) (evalHybridGame M cert.idealCipherExpr) ≤
      cert.claimedKemCoeff * kemAdv M + cert.claimedDemCoeff * demAdv M := by
  simp only [checkHybridCertV3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hReal⟩, _hH1⟩, hIdeal⟩, hKem⟩, hDem⟩, _⟩, _⟩ := h
  rw [hReal, hIdeal]
  have hComp : natDist (evalHybridGame M gameRealExpr) (evalHybridGame M gameIdealExpr) ≤
      kemAdv M + demAdv M := hybrid_composition_bound M
  have hKemScale : kemAdv M ≤ cert.claimedKemCoeff * kemAdv M := by
    calc kemAdv M = 1 * kemAdv M := (Nat.one_mul _).symm
      _ ≤ cert.claimedKemCoeff * kemAdv M := Nat.mul_le_mul_right _ hKem
  have hDemScale : demAdv M ≤ cert.claimedDemCoeff * demAdv M := by
    calc demAdv M = 1 * demAdv M := (Nat.one_mul _).symm
      _ ≤ cert.claimedDemCoeff * demAdv M := Nat.mul_le_mul_right _ hDem
  omega

/-- Combined soundness theorem also establishing exact `1/2` balance of the ideal game. -/
theorem checkHybridCertV3_sound_with_ideal_half (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) (M : KemDemModel) :
    natDist (evalHybridGame M cert.realCipherExpr) (evalHybridGame M cert.idealCipherExpr) ≤
      cert.claimedKemCoeff * kemAdv M + cert.claimedDemCoeff * demAdv M ∧
    2 * evalHybridGame M cert.idealCipherExpr = totalHybridOutcomes M := by
  refine ⟨checkHybridCertV3_sound cert h M, ?_⟩
  simp only [checkHybridCertV3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hIdeal⟩, _⟩, _⟩, _⟩, _⟩ := h
  rw [hIdeal]
  exact hybridIdeal_half M

/-- Full `[0, 1]`-scaled IND-CPA bit-guessing advantage soundness theorem (`R2-LEAN-08`):
    establishes the exact factor-of-2 bit-guessing scaling
    `|2 * Pr[Win_real] - 1| ≤ 2 * claimedKemCoeff * Adv_KEM(R_KEM(A)) + 2 * claimedDemCoeff * Adv_DEM(R_DEM(A))`
    together with distinct KEM/DEM assumptions (`cert.kemParam ≠ cert.demParam`) and
    equal-length plaintext admissibility (`|m0| = |m1|`). -/
theorem checkHybridCertV3_bit_guess_sound (cert : HybridCertV3)
    (h : checkHybridCertV3 cert = true) (M : KemDemModel) :
    cert.kemParam ≠ cert.demParam ∧
    (∀ st pk r, M.D.msgLen (M.A.choose st pk r).1 = M.D.msgLen (M.A.choose st pk r).2.1) ∧
    hybridBitGuessAdv M cert.realCipherExpr ≤
      2 * cert.claimedKemCoeff * kemAdv M + 2 * cert.claimedDemCoeff * demAdv M := by
  have hBase := checkHybridCertV3_sound cert h M
  simp only [checkHybridCertV3, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hNe⟩, _⟩, hReal⟩, _⟩, hIdeal⟩, _⟩, _⟩, _⟩, _⟩ := h
  refine ⟨hNe, M.A.equalLen, ?_⟩
  rw [hReal] at hBase ⊢
  rw [hIdeal] at hBase
  rw [hybridBitGuessAdv_eq_two_mul_natDist M]
  have hMul := Nat.mul_le_mul_left 2 hBase
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at hMul
  exact hMul

/-! ## 7. Concrete Non-Vacuity Witness (`finKemDemModel`) -/

/-- Small finite lawful KEM over `Fin q` (additive key-derivation model). -/
def finKemScheme (q : Nat) (hq : 0 < q) : KemScheme where
  Pk := Fin q
  Sk := Fin q
  Ct := Fin q
  KeySpace := Fin q
  Rkg := q
  hRkg := hq
  Renc := q
  hRenc := hq
  Rss := q
  hRss := hq
  keygen rkg :=
    let k : Fin q := ⟨rkg % q, Nat.mod_lt _ hq⟩
    (k, k)
  encaps pk renc :=
    let r : Fin q := ⟨renc % q, Nat.mod_lt _ hq⟩
    let ss : Fin q := ⟨(pk.val + r.val) % q, Nat.mod_lt _ hq⟩
    (r, ss)
  decaps sk ct := ⟨(sk.val + ct.val) % q, Nat.mod_lt _ hq⟩
  sampleIdealKey rss := ⟨rss % q, Nat.mod_lt _ hq⟩
  constKeyVal := ⟨0, hq⟩
  correctness _ _ := rfl

/-- Small finite lawful DEM over `Fin q` (additive one-time pad). -/
def finDemScheme (q : Nat) (hq : 0 < q) : DemScheme (Fin q) where
  Msg := Fin q
  SymCt := Fin q
  Rdem := q
  hRdem := hq
  encrypt k m _ := ⟨(k.val + m.val) % q, Nat.mod_lt _ hq⟩
  decrypt k c := ⟨(c.val + q - k.val) % q, Nat.mod_lt _ hq⟩
  idealCipher rdem := ⟨rdem % q, Nat.mod_lt _ hq⟩
  correctness k m _ := by
    apply Fin.ext
    show ((k.val + m.val) % q + q - k.val) % q = m.val
    have hk : k.val < q := k.isLt
    have hm : m.val < q := m.isLt
    have hmod : (k.val + m.val) % q + q - k.val = (k.val + m.val) % q + (q - k.val) := by omega
    rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : k.val + m.val + (q - k.val) = m.val + q := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm]

/-- Concrete distinguishing adversary submitting `(0, 1)` and testing whether the
    DEM ciphertext equals `1` (breaks dropped-DEM and constant-key mutants with 100% win rate). -/
def finHybridDistinguisher (q : Nat) (hq : 1 < q) :
    HybridAdversary (finKemScheme q (by omega)) (finDemScheme q (by omega)) where
  S := Unit
  Rchoose := 1
  hRchoose := by decide
  Rguess := 1
  hRguess := by decide
  initState := ()
  choose _ _ _ := (⟨0, by omega⟩, ⟨1, hq⟩, ())
  guess _ challenge _ :=
    match challenge with
    | .vPair _ (.vSymCt c) => (c.val == 1, ())
    | .vPair _ (.vMsg m) => (m.val == 1, ())
    | _ => (false, ())
  equalLen _ _ _ := rfl

/-- Concrete non-vacuity witness for `KemDemModel`. -/
def finKemDemModel (q : Nat) (hq : 1 < q) : KemDemModel where
  K := finKemScheme q (by omega)
  D := finDemScheme q (by omega)
  A := finHybridDistinguisher q hq

end ProofOven.Kernel.CoreV3Hybrid
