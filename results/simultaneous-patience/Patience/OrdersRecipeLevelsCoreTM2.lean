module
public import Patience.OrdersRecipePowerTM2
public import Patience.OrdersRecipeLogTM2
public import Patience.OrdersCapIncrementTM2
public import Patience.OrdersRecipeLevelsMachine

/-! # Actual standard source buildLevels from prepared owned numeric banks
Power, source log and final increment run as a single Mathlib TM2
program. Two literal owner tags are consumed before selecting the actual
logarithm count bank for the source's final increment. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLevelsCoreTM2
open Turing Function Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Bank := RecipePowerTM2.Bank ⊕ (RecipeLogTM2.Bank ⊕ CapIncrementTM2.Bank)
abbrev Alphabet : Bank → Type
  | .inl k => RecipePowerTM2.Alphabet k
  | .inr (.inl k) => RecipeLogTM2.Alphabet k
  | .inr (.inr _) => Bool

instance bankSymbols : ∀ k : Bank, Fintype (Alphabet k)
  | .inl k => RecipePowerTM2.bankSymbols k
  | .inr (.inl k) => RecipeLogTM2.bankSymbols k
  | .inr (.inr _) => inferInstanceAs (Fintype Bool)

abbrev Register := RecipePowerTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | pow (p : RecipePowerTM2.Phase)
  | log (owner : Bool) (p : RecipeLogTM2.Phase)
  | readDividend | readCount | enterInc (owner : Bool)
  | inc (owner : Bool) (p : CapIncrementTM2.Phase)
  | done | invalid

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def powLayout : Layout RecipePowerTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def logSlot (b : Bool) : RecipeLogTM2.Bank → Bank
  | .inl .a0 => .inl (.inl (if b then .a1 else .a0))
  | k => .inr (.inl k)

def incSlot (b : Bool) : CapIncrementTM2.Bank → Bank
  | .source => .inr (.inl (.inr (.inl (.cap (if b then .out else .source)))))
  | k => .inr (.inr k)

def logLayout (b : Bool) : Layout RecipeLogTM2.Alphabet Alphabet :=
  ⟨⟨logSlot b,by
      intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => cases b <;> cases x <;> cases y <;> simp_all [logSlot]
        | inr y => cases x <;> simp_all [logSlot]
      | inr x =>
        cases y with
        | inl y => cases y <;> simp_all [logSlot]
        | inr y => simp_all [logSlot]⟩,
    fun k => match k with
      | .inl .a0 => by cases b <;> exact Equiv.refl Bool
      | .inl .todo => Equiv.refl Unit
      | .inl .divisor | .inl .zero | .inl .a1 | .inl .wireSave | .inl .wireOut | .inl .rem |
        .inl .divSave | .inl .packet | .inl (.cond _) | .inl .cmpL | .inl .cmpR => Equiv.refl Bool
      | .inr (.inl j) => Equiv.refl (RecipeUnaryValueTM2.Alphabet j)
      | .inr (.inr _) => Equiv.refl Bool⟩

def incLayout (b : Bool) : Layout CapIncrementTM2.Alphabet Alphabet :=
  ⟨⟨incSlot b,by intro x y h; cases b <;> cases x <;> cases y <;> simp_all [incSlot]⟩,
    fun k => match k with
      | .source => by cases b <;> exact Equiv.refl Bool
      | .litSave | .litRev | .literal | .saveL | .saveR | .reverse | .packet | .acc | .out =>
        Equiv.refl Bool⟩

def tags : Bank := .inr (.inl (.inr (.inr ())))

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .pow p => relocate powLayout Phase.pow
      (fun r => .log (r.getD false) (.read false false (.begin false))) (RecipePowerTM2.machine p)
  | .log b p => relocate (logLayout b) (Phase.log b) (fun _ => .readDividend) (RecipeLogTM2.machine p)
  | .readDividend => .pop tags (fun _ x => x) (.goto (fun
      | none => .invalid
      | some _ => .readCount))
  | .readCount => .pop tags (fun _ x => x) (.goto (fun
      | none => .invalid
      | some c => .enterInc c))
  | .enterInc b => .load (fun _ => none) (jump (.inc b (.lit (.take (.literal 1)))))
  | .inc b p => relocate (incLayout b) (Phase.inc b) (fun _ => .done) (CapIncrementTM2.machine p)
  | .done | .invalid => .halt

def banks (p : RecipePowerTM2.Stacks) (l : RecipeLogTM2.Stacks) (i : CapIncrementTM2.Stacks) : Stacks
  | .inl k => p k
  | .inr (.inl k) => l k
  | .inr (.inr k) => i k

def initial (exp stock : List Unit) (base d z acc : List Bool) (r : Register) : Cfg :=
  ⟨some (.pow (.lit (.take (.literal 1)))),r,
    banks (RecipePowerTM2.stackWords false exp base [])
      (RecipeLogTM2.state false false stock d z [] acc []) (CapIncrementTM2.owned [] [] [])⟩

private theorem powView (s : Stacks) (k : RecipePowerTM2.Bank) :
    project powLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | pow p => rw [machine,relocate_calls]; exact (RecipePowerTM2.stack_calls p).trans (by decide)
  | log b p => rw [machine,relocate_calls]; exact RecipeLogTM2.stack_calls p
  | inc b p => rw [machine,relocate_calls]; exact (CapIncrementTM2.stack_calls p).trans (by decide)
  | _ => decide +revert


private theorem logView {b : Bool} (stock : List Unit) (base output d z : List Bool)
    (p s : Stacks) (hp : project powLayout s=RecipePowerTM2.stackWords b [] base output)
    (hf : ∀ j, (∀ k, j≠powLayout.slot k)→s j=p j)
    (he : ∀ j : RecipeLogTM2.Bank, p (.inr (.inl j))=
      RecipeLogTM2.state false false stock d z [] z [] j) :
    project (logLayout b) s=
      RecipeLogTM2.state false false stock d z output z [] := by
  funext j
  cases j with
  | inl j =>
    cases j with
    | a0 =>
      cases b <;> (change List.map id _=_;rw [List.map_id_fun])
      · have e := congrFun hp (.inl .a0)
        rw [powView] at e
        exact e
      · have e := congrFun hp (.inl .a1)
        rw [powView] at e
        exact e
    | _ =>
      change List.map id _=_
      rw [List.map_id_fun]
      exact (hf _ (by intro k h; cases h)).trans (he _)
  | inr j =>
    cases j with
    | inl j =>
      change List.map id _=_
      rw [List.map_id_fun]
      exact (hf _ (by intro k h; cases h)).trans (he _)
    | inr j =>
      change List.map id _=_
      rw [List.map_id_fun]
      exact (hf _ (by intro k h; cases h)).trans (he _)

private theorem tagSteps (s : Stacks) (a c : Bool) (r : Register) (h : s tags=[a,c]) :
    Ticks (TM2.step machine) 3 ⟨some .readDividend,r,s⟩
      ⟨some (.inc c (.lit (.take (.literal 1)))),none,update s tags []⟩ := by
  let mid := update s tags ([c] : List Bool)
  have h0 : TM2.step machine ⟨some .readDividend,r,s⟩=some ⟨some .readCount,some a,mid⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,h]
    rfl
  have hm : mid tags=[c] := update_self _ _ _
  have h1 : TM2.step machine ⟨some .readCount,some a,mid⟩=
      some ⟨some (.enterInc c),some c,update s tags []⟩ := by
    simp only [TM2.step,machine,TM2.stepAux,hm]
    change some (⟨some (.enterInc c),some c,update mid tags []⟩ : Cfg)=_
    exact congrArg (fun stk => some (⟨some (.enterInc c),some c,stk⟩ : Cfg))
      (show update mid tags ([] : List Bool)=update s tags [] from update_idem ..)
  exact .cons h0 (.cons h1 (ticks_one rfl))

private theorem incSrc {b : Bool} (s : Stacks) :
    project (incLayout b) s .source=s (incSlot b .source) := by
  cases b <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem incOut (b : Bool) (s : Stacks) :
    project (incLayout b) s .out=s (.inr (.inr .out)) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

def price (A ell : ℕ) :=
  let w := initWidth A ell
  RecipePowerMachine.price w (A+1)+RecipeLogTM2.parsedLogPrice w w+26*w+20

theorem encoded_buildLevels (A ell : ℕ) (he : 0<ell) (r : Register) :
    let w := initWidth A ell
    ∃ k≤price A ell, ∃ v, ∃ s' : Stacks,
      Ticks (TM2.step machine) k (initial (List.replicate (A+1) ()) (List.replicate w ())
        (bits w ell) (bits (w+1) 9) (bits w 0) (bits w 0) r) ⟨none,v,s'⟩ ∧
      s' (.inr (.inr .out))=bits w (buildLevels A ell).1 := by
  intro w
  let x := ell^(A+1)
  let base := bits w ell
  let d := bits (w+1) 9
  let z := bits w 0
  let e := List.replicate (A+1) ()
  let stock := List.replicate w ()
  let init := initial e stock base d z z r
  obtain ⟨hw,hell,hx,h9,hInc⟩ := RecipeLevelsMachine.work_width_fits A ell
  obtain ⟨i,hi,hI⟩ := RecipePowerTM2.encoded_source_power hell he hx r
  let b := RecipePowerLoopTM2.outputSide (A+1) false
  have h0 : Related powLayout Phase.pow
      (fun r => .log (r.getD false) (.read false false (.begin false)))
      (RecipePowerTM2.initial e base r) init := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    rw [powView]
    rfl
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next powLayout Phase.pow
    (fun r => .log (r.getD false) (.read false false (.begin false)))
    RecipePowerTM2.machine machine (fun _ => rfl) hI h0
  let q : Cfg := ⟨some (.log b (.read false false (.begin false))),some b,s⟩
  have h1 : Related (logLayout b) (Phase.log b) (fun _ => .readDividend)
      (RecipeLogTM2.ready false false stock d z (bits w x) z (some b)) q := by
    refine ⟨rfl,rfl,?_⟩
    exact logView stock base (bits w x) d z init.stk s hP hF (fun _ => rfl)
  obtain ⟨j,hj,a',c',u,q',r',hJ⟩ := RecipeLogTM2.encoded_logRun (w := w) (b := 9) (s := w) (x := x)
    (by have h : 5≤w := hw;omega) (by decide) h9 le_rfl hx false false (some b)
  obtain ⟨t,hT,hQ,hG⟩ := halt_to_next (logLayout b) (Phase.log b) (fun _ => .readDividend)
    RecipeLogTM2.machine machine (fun _ => rfl) hJ h1
  have htags : t tags=[a',c'] := by
    have hE := congrFun hQ (.inr (.inr ()))
    change List.map id (t tags)=[a',c'] at hE
    rw [List.map_id_fun] at hE
    exact hE
  let l := (logRun w 9 w x).1
  let f := update t tags ([] : List Bool)
  have hCount : t (incSlot c' .source)=bits w l := by
    cases c'
    · have hE := congrFun hQ (.inr (.inl (.cap .source)))
      change List.map id (t (incSlot false .source))=bits w l at hE
      rw [List.map_id_fun] at hE
      exact hE
    · have hE := congrFun hQ (.inr (.inl (.cap .out)))
      change List.map id (t (incSlot true .source))=bits w l at hE
      rw [List.map_id_fun] at hE
      exact hE
  have hLog := logRun_spec w 9 w x (by have h : 5≤w := hw;omega) (by decide) h9 le_rfl hx
  have hLe : l≤w := by change (logRun w 9 w x).1≤w;rw [hLog.1];exact hLog.2.2
  have hL : l+1<2^w := (Nat.succ_le_succ hLe).trans_lt hInc
  obtain ⟨k,hk,rk,hK⟩ := CapIncrementTM2.encoded_increment hL
  let f0 : Cfg := ⟨some (.inc c' (.lit (.take (.literal 1)))),none,f⟩
  have spare (k : CapIncrementTM2.Bank) :
      f (.inr (.inr k))=[] := by
    have h0 : f (.inr (.inr k))=t (.inr (.inr k)) := update_of_ne (by intro e; cases e) ..
    have h1 := hG (.inr (.inr k)) (by
      intro p e
      cases p with
      | inl j => cases j <;> cases b <;> cases e
      | inr j => cases e)
    have h2' : s (.inr (.inr k))=[] := by
      rw [hF (.inr (.inr k)) (by intro j e; cases e)]
      cases k <;> rfl
    exact h0.trans (h1.trans h2')
  have h2 : Related (incLayout c') (Phase.inc c') (fun _ => .done)
      (CapIncrementTM2.input (bits w l)) f0 := by
    refine ⟨rfl,rfl,?_⟩
    rw [CapIncrementTM2.input_ownership]
    funext p
    cases p with
    | source =>
      rw [incSrc]
      change (update t tags ([] : List Bool)) (incSlot c' .source)=bits w l
      exact (update_of_ne (by cases c' <;> decide) ..).trans hCount
    | _ =>
      change List.map id _ = _
      rw [List.map_id_fun]
      first
      | exact spare .litSave
      | exact spare .litRev
      | exact spare .literal
      | exact spare .saveL
      | exact spare .saveR
      | exact spare .reverse
      | exact spare .packet
      | exact spare .acc
      | exact spare .out
  obtain ⟨v,hV,hW,_⟩ := halt_to_next (incLayout c') (Phase.inc c') (fun _ => .done)
    CapIncrementTM2.machine machine (fun _ => rfl) hK h2
  have hOut := congrFun hW CapIncrementTM2.Bank.out
  rw [incOut] at hOut
  have hl : (buildLevels A ell).1=l+1 := by
    change (plus w (logRun w 9 w (powW w ell (A+1)).1).1 1).1=l+1
    rw [powW_spec w ell (A+1) he hell hx]
    change (plus w l 1).1=l+1
    rw [plus_spec hL]
  have hRead := tagSteps t a' c' r' htags
  have hStop : Ticks (TM2.step machine) 1 ⟨some .done,rk,v⟩ ⟨none,rk,v⟩ := ticks_one rfl
  have hx0 := ticks_join hS hT
  have hx1 := ticks_join hx0 hRead
  have hx2 := ticks_join hx1 hV
  refine ⟨i+j+3+k+1,?_,rk,v,ticks_join hx2 hStop,?_⟩
  · change i+j+3+k+1≤RecipePowerMachine.price w (A+1)+RecipeLogTM2.parsedLogPrice w w+26*w+20
    have hi' : i≤RecipePowerMachine.price w (A+1)+2 := hi
    omega
  · rw [hl]
    exact hOut

end Patience.Orders.Query.RecipeLevelsCoreTM2
