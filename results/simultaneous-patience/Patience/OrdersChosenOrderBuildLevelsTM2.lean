module
public import Patience.OrdersChosenOrderDivisorTM2
public import Patience.OrdersRecipeLevelsCoreTM2

/-! # Standard buildLevels directly from the packed binary cap
The six live inputs belong to distinct actual preprocessing owners,
including the count-dependent binary ell owner selected by finite control. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenOrderBuildLevelsTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls Bounded)

abbrev Pref := ChosenOrderDivisorTM2.Bank
abbrev Core := RecipeLevelsCoreTM2.Bank
abbrev Bank := Pref ⊕ Core
abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderDivisorTM2.Alphabet k
  | .inr k => RecipeLevelsCoreTM2.Alphabet k

abbrev Register := ChosenOrderDivisorTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | pref (p : ChosenOrderDivisorTM2.Phase)
  | core (side : Bool) (p : RecipeLevelsCoreTM2.Phase)
  | done

instance : Inhabited Phase := ⟨.pref (.pref (.pref (.pref .seed)))⟩

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def exponentKey : Pref := .inl (.inl (.inl .rounds))
def innerEllKey (a : Bool) : ChosenOrderLengthTM2.Bank := ChosenOrderLengthTM2.slot (.cap (RecipeUnaryValueTM2.turn a .source))
def ellKey (a : Bool) : Pref := .inl (innerEllKey a)
def workKey : Pref := .inl (.inl (.inr .width))
def divisorKey : Pref := .inr .divisor
def zeroKey : Pref := .inl (.inl (.inr .zero1))
def countKey : Pref := .inl (.inl (.inr .zero2))
def capKey : Pref := .inl (.inl (.inl .output))

def prefLayout : Layout ChosenOrderDivisorTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def home (a : Bool) (k : Core) : Σ j : Bank, RecipeLevelsCoreTM2.Alphabet k ≃ Alphabet j :=
  match k with
  | .inl (.inl .exp) => ⟨.inl exponentKey,Equiv.refl Unit⟩
  | .inl (.inl .base) => ⟨.inl (ellKey a),by cases a <;> exact Equiv.refl Bool⟩
  | .inr (.inl (.inl .todo)) => ⟨.inl workKey,Equiv.refl Unit⟩
  | .inr (.inl (.inl .divisor)) => ⟨.inl divisorKey,Equiv.refl Bool⟩
  | .inr (.inl (.inl .zero)) => ⟨.inl zeroKey,Equiv.refl Bool⟩
  | .inr (.inl (.inr (.inl (.cap .source)))) => ⟨.inl countKey,Equiv.refl Bool⟩
  | k => ⟨.inr k,Equiv.refl _⟩

def slot (a : Bool) (k : Core) : Bank := (home a k).1

set_option synthInstance.maxSize 4096 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Pref ⊕ Core))

theorem slots_injective (a : Bool) : Function.Injective (slot a) := by
  cases a <;> (change ∀ x y : Core, slot _ x=slot _ y → x=y; decide)

def coreLayout (a : Bool) : Layout RecipeLevelsCoreTM2.Alphabet Alphabet :=
  ⟨⟨slot a,slots_injective a⟩,fun k => (home a k).2⟩

def machine (A : ℕ) : Phase → Stmt
  | .pref p => relocate prefLayout Phase.pref
      (fun r => .core (r.getD false) (.pow (.lit (.take (.literal 1)))))
      (ChosenOrderDivisorTM2.machine A p)
  | .core a p => relocate (coreLayout a) (Phase.core a) (fun _ => .done) (RecipeLevelsCoreTM2.machine p)
  | .done => .halt

def input (bs : List Bool) : Cfg := TM2.init (.inl (.inl (.inl (.inl .original)))) bs

private theorem prefView (s : Stacks) (k : Pref) : project prefLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤max (A+1) 2 := by
  cases p with
  | pref q => rw [machine,relocate_calls]; exact ChosenOrderDivisorTM2.stack_calls A q
  | core a q => rw [machine,relocate_calls]; exact (RecipeLevelsCoreTM2.stack_calls q).trans (le_max_right ..)
  | done => exact Nat.zero_le _


theorem cap_not_slot (a : Bool) : ∀ k, Sum.inl capKey≠slot a k := by
  cases a <;> decide

def readBase (s : Stacks) : Bool → List Bool
  | false => s (.inl (ellKey false))
  | true => s (.inl (ellKey true))

private theorem core_prepared (a : Bool) (s : Stacks) (u w : List Unit) (base d z acc : List Bool)
    (hU : s (.inl exponentKey)=u) (hW : s (.inl workKey)=w)
    (hB : readBase s a=base) (hD : s (.inl divisorKey)=d)
    (hZ : s (.inl zeroKey)=z) (hA : s (.inl countKey)=acc)
    (hFresh : ∀ k, s (.inr k)=[]) :
    project (coreLayout a) s=(RecipeLevelsCoreTM2.initial u w base d z acc none).stk := by
  funext k
  cases k with
  | inl k =>
    cases k with
    | inl k =>
      cases k with
      | exp => change List.map id (s (.inl exponentKey))=u;rw [List.map_id_fun];exact hU
      | base =>
        cases a with
        | false => change List.map id (readBase s false)=base; rw [List.map_id_fun]; exact hB
        | true => change List.map id (readBase s true)=base; rw [List.map_id_fun]; exact hB
      | _ => cases a <;> (change List.map _ (s (.inr _))=[]; rw [hFresh];rfl)
    | inr k => cases k <;> (change List.map _ (s (.inr _))=[]; rw [hFresh];rfl)
  | inr k =>
    cases k with
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | todo => change List.map id (s (.inl workKey))=w;rw [List.map_id_fun];exact hW
        | divisor => change List.map id (s (.inl divisorKey))=d;rw [List.map_id_fun];exact hD
        | zero => change List.map id (s (.inl zeroKey))=z;rw [List.map_id_fun];exact hZ
        | _ => cases a <;> (change List.map _ (s (.inr _))=[]; rw [hFresh];rfl)
      | inr k =>
        cases k with
        | inr k => change List.map _ (s (.inr _))=[]; rw [hFresh];rfl
        | inl k =>
          cases k with
          | todo => change List.map _ (s (.inr _))=[]; rw [hFresh];rfl
          | cap k =>
            cases k with
            | source => change List.map id (s (.inl countKey))=acc;rw [List.map_id_fun];exact hA
            | _ => change List.map _ (s (.inr _))=[]; rw [hFresh];rfl
    | inr k => cases k <;> (change List.map _ (s (.inr _))=[]; rw [hFresh];rfl)

def widthTicks (A w : ℕ) :=
  ChosenOrderDivisorTM2.prefixTicks A w+RecipeLevelsCoreTM2.price A (w+1)+1

theorem encoded_buildLevels {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    ∃ k≤widthTicks A w, ∃ s' : Stacks, ∃ v,
      Ticks (TM2.step (machine A)) k (input s) ⟨none,v,s'⟩ ∧
      s' (.inr (.inr (.inr .out)))=bits (initWidth A ell) (buildLevels A ell).1 ∧
      s' (.inl capKey)=bits ell R := by
  intro s ell
  let W := initWidth A ell
  let a := RecipeUnaryValueTM2.flipAfter ell false
  obtain ⟨i,hi,st,hI,hDiv,_,hE,hF⟩ := ChosenOrderDivisorTM2.encoded_prefix (A := A) hR
  have h0 : Related prefLayout Phase.pref
      (fun r => .core (r.getD false) (.pow (.lit (.take (.literal 1)))))
      (ChosenOrderDivisorTM2.input s) (input s) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [prefView]
    cases j with
    | inl j =>
      cases j with
      | inl j =>
        cases j with
        | inl j => cases j <;> rfl
        | inr j => cases j <;> rfl
      | inr j => cases j <;> rfl
    | inr j => cases j <;> rfl
  obtain ⟨t,hT,hP,hPt⟩ := halt_to_next prefLayout Phase.pref
    (fun r => .core (r.getD false) (.pow (.lit (.take (.literal 1)))))
    (ChosenOrderDivisorTM2.machine A) (machine A) (fun _ => rfl) hI h0
  have hframe (j : ChosenOrderLengthTM2.Pref)
      (h : ∀ b, Sum.inl j≠ChosenOrderLengthTM2.slot b) :
      t (.inl (.inl (.inl j)))=ChosenOrderSeedsTM2.owned s (bits ell R) ell (A+1) W j := by
    have e := congrFun hP (.inl (.inl j))
    rw [prefView] at e
    exact e.trans (hF j h)
  have hU : t (.inl exponentKey)=List.replicate (A+1) () :=
    hframe (.inl .rounds) (by intro b;cases b with | todo => decide | cap k => cases k <;> decide)
  have hW : t (.inl workKey)=List.replicate W () :=
    hframe (.inr .width) (by intro b;cases b with | todo => decide | cap k => cases k <;> decide)
  have hCap : t (.inl capKey)=bits ell R :=
    hframe (.inl .output) (by intro b;cases b with | todo => decide | cap k => cases k <;> decide)
  have hD : t (.inl divisorKey)=bits (W+1) 9 := by
    have e := congrFun hP divisorKey
    rw [prefView] at e
    exact e.trans hDiv
  have hZ' (j : ChosenOrderSeedsTM2.NewBank) (hj : j ≠ .zero0) :
      t (.inl (.inl (.inl (.inr j))))=ChosenOrderSeedsTM2.owned s (bits ell R) ell (A+1) W (.inr j) := by
    apply hframe
    intro b e
    cases b with
    | todo => cases e
    | cap k =>
      cases k with
      | source => exact hj (Sum.inr.inj (Sum.inl.inj e))
      | _ => cases e
  have hz : bits W 0=List.replicate W false := by
    induction W with
    | zero => rfl
    | succ n ih => exact congrArg (false::·) ih
  have hZ : t (.inl zeroKey)=bits W 0 := by rw [hz]; exact hZ' .zero1 (by decide)
  have hA : t (.inl countKey)=bits W 0 := by rw [hz]; exact hZ' .zero2 (by decide)
  have hB : readBase t a=bits W ell := by
    have hh : project ChosenOrderLengthTM2.numberLayout (project ChosenOrderDivisorTM2.prefLayout st)=
        RecipeUnaryValueTM2.owned a [] (bits W ell) [] [] := hE
    have e := congrFun hh (.cap (RecipeUnaryValueTM2.turn a .source))
    have het := congrFun hP (ellKey a)
    rw [prefView] at het
    cases ha' : a with
    | false =>
      rw [ha'] at e het
      change List.map id ((project ChosenOrderDivisorTM2.prefLayout st) (innerEllKey false))=bits W ell at e
      rw [List.map_id_fun,ChosenOrderDivisorTM2.prefView] at e
      exact het.trans e
    | true =>
      rw [ha'] at e het
      change List.map id ((project ChosenOrderDivisorTM2.prefLayout st) (innerEllKey true))=bits W ell at e
      rw [List.map_id_fun,ChosenOrderDivisorTM2.prefView] at e
      exact het.trans e
  have hFresh (k : Core) : t (.inr k)=[] := hPt _ (by intro j e; cases e)
  have he : 0<ell := Nat.succ_pos _
  obtain ⟨j,hj,v,z,hJ,hOut⟩ := RecipeLevelsCoreTM2.encoded_buildLevels A ell he (some a)
  let p : Cfg := ⟨some (.core a (.pow (.lit (.take (.literal 1))))),some a,t⟩
  have h1 : Related (coreLayout a) (Phase.core a) (fun _ => .done)
      (RecipeLevelsCoreTM2.initial (List.replicate (A+1) ()) (List.replicate W ()) (bits W ell)
        (bits (W+1) 9) (bits W 0) (bits W 0) (some a)) p := by
    refine ⟨rfl,rfl,?_⟩
    exact core_prepared a t _ _ _ _ _ _ hU hW hB hD hZ hA hFresh
  obtain ⟨f,hS,hQ,hG⟩ := halt_to_next (coreLayout a) (Phase.core a) (fun _ => .done)
    RecipeLevelsCoreTM2.machine (machine A) (fun _ => rfl) hJ h1
  have hResult := congrFun hQ (.inr (.inr .out))
  change List.map id (f (.inr (.inr (.inr .out)))) = _ at hResult
  rw [List.map_id_fun] at hResult
  have hCap' := hG (.inl capKey) (cap_not_slot a)
  change f (.inl capKey)=t (.inl capKey) at hCap'
  have hLen : ell≤w+1 := by
    by_cases hz : R=0
    · subst R
      exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.log_lt_of_lt_pow hz hR).le
  have hW' : W ≤ initWidth A (w+1) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hLen) _
  have hPre : i≤ChosenOrderDivisorTM2.prefixTicks A w := hi.trans (by
    unfold ChosenOrderDivisorTM2.prefixTicks
    have ht : 12*(inputLength R*(A+1)+5)≤12*((w+1)*(A+1)+5) := Nat.mul_le_mul_left _ hW'
    omega)
  have hCore : j≤RecipeLevelsCoreTM2.price A (w+1) := hj.trans (by
    let W' := initWidth A (w+1)
    change RecipePowerMachine.price W (A+1)+RecipeLogTM2.parsedLogPrice W W+26*W+20 ≤
      RecipePowerMachine.price W' (A+1)+RecipeLogTM2.parsedLogPrice W' W'+26*W'+20
    unfold RecipePowerMachine.price RecipePowerMachine.localPrice
      RecipeLogTM2.parsedLogPrice RecipeLogTM2.localPrice
    gcongr)
  have last : Ticks (TM2.step (machine A)) 1 ⟨some .done,v,f⟩ ⟨none,v,f⟩ := ticks_one rfl
  exact ⟨i+j+1,Nat.add_le_add_right (Nat.add_le_add hPre hCore) 1,f,v,
    ticks_join (ticks_join hT hS) last,hResult.trans hOut,hCap'.trans hCap⟩

open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)

private instance : Finite RecipePowerLoopTM2.Phase := by
  let f : RecipePowerLoopTM2.Phase →
      Fin 5 × Bool × (Option SqrtSquareWireTM2.Phase × Option MultiplicationTM2.Phase)
    | .ready b => (0,b,none,none)
    | .wire b p => (1,b,some p,none)
    | .mul b p => (2,b,none,some p)
    | .clear b => (3,b,none,none)
    | .done b => (4,b,none,none)
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

private instance : Finite RecipePowerTM2.Phase := by
  let f : RecipePowerTM2.Phase → SpanWordTransformTM2.Phase ⊕ (RecipePowerLoopTM2.Phase ⊕ Unit)
    | .lit p => .inl p
    | .pow p => .inr (.inl p)
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

private instance : Finite RecipeLevelsCoreTM2.Phase := by
  let f : RecipeLevelsCoreTM2.Phase → Fin 7 × Bool ×
      (Option RecipePowerTM2.Phase × Option RecipeLogTM2.Phase × Option CapIncrementTM2.Phase)
    | .pow p => (0,false,some p,none,none)
    | .log b p => (1,b,none,some p,none)
    | .readDividend => (2,false,none,none,none)
    | .readCount => (3,false,none,none,none)
    | .enterInc b => (4,b,none,none,none)
    | .inc b p => (5,b,none,none,some p)
    | .done => (6,false,none,none,none)
    | .invalid => (6,true,none,none,none)
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f,Prod.ext_iff])

instance : Finite Phase := by
  let f : Phase → ChosenOrderDivisorTM2.Phase ⊕ (Bool × RecipeLevelsCoreTM2.Phase ⊕ Unit)
    | .pref q => .inl q
    | .core b q => .inr (.inl (b,q))
    | .done => .inr (.inr ())
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .inl k => ChosenOrderDivisorTM2.bankSymbols k
  | .inr k => RecipeLevelsCoreTM2.bankSymbols k

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support (A : ℕ) : ∃ S, TM1.Supports (tr (machine A)) S := by
  have h : TM2.Supports (machine A) Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports (machine A) h⟩

def tapeInput (bs : List Bool) : TapeCfg Alphabet Phase Register :=
  TM1.init (trInit (.inl (.inl (.inl (.inl .original)))) bs)

theorem input_related (bs : List Bool) : TrCfg (input bs) (tapeInput bs) :=
  trCfg_init (Γ := Alphabet) (Λ := Phase) (σ := Register) (.inl (.inl (.inl (.inl .original)))) bs

theorem input_bound (bs : List Bool) : Bounded (input bs).stk bs.length := by
  intro k
  cases k with
  | inl k =>
    cases k with
    | inl k =>
      cases k with
      | inl k =>
        cases k with
        | inl k => cases k <;> first | exact le_rfl | exact Nat.zero_le _
        | inr k => cases k <;> exact Nat.zero_le _
      | inr k => cases k <;> exact Nat.zero_le _
    | inr k => cases k <;> exact Nat.zero_le _
  | inr k => exact Nat.zero_le _

def tapePolynomial (A w : ℕ) :=
  let T := widthTicks A w
  let B := max (A+1) 2
  T*(1+B*(2*(w+T*B)+3))

theorem encoded_buildLevels_one_tape {A w R : ℕ} (hR : R<2^w) :
    let s := bits w R
    let ell := inputLength R
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤tapePolynomial A w, ∃ s' : Stacks, ∃ v,
      TrCfg ⟨none,v,s'⟩ z ∧ Ticks (TM1.step (tr (machine A))) t (tapeInput s) z ∧
      s' (.inr (.inr (.inr .out)))=bits (initWidth A ell) (buildLevels A ell).1 ∧
      s' (.inl capKey)=bits ell R := by
  intro s ell
  obtain ⟨n,hn,st,v,hN,hOut,hCap⟩ := encoded_buildLevels (A := A) hR
  have hb : Bounded (input s).stk w := by simpa only [s,bits_length] using input_bound s
  let B := max (A+1) 2
  obtain ⟨z,t,ht,hZ,hT⟩ := CountedStackCompiler.translate_run (machine A) hN
    (input_related s) w B hb (stack_calls A)
  have hnB := Nat.mul_le_mul_right B hn
  have ho : 2*(w+n*B)+3≤2*(w+widthTicks A w*B)+3 := by omega
  change ∃ z, ∃ t≤widthTicks A w*(1+B*(2*(w+widthTicks A w*B)+3)), ∃ s', _
  exact ⟨z,t,ht.trans (Nat.mul_le_mul hn (Nat.add_le_add_left (Nat.mul_le_mul_left B ho) 1)),
    st,v,hZ,hT,hOut,hCap⟩

end Patience.Orders.Query.ChosenOrderBuildLevelsTM2
