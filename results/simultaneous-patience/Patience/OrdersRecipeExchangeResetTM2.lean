module
public import Patience.OrdersRecipeGeneratedExchangeTM2
public import Patience.OrdersRecipeGeneratedExchangeReset
public import Patience.OrdersStackActiveRetag
public import Patience.OrdersStackIndexedDrain

/-! # Real physical reset of the source exchange

The fourteen distinct retired words and two round tapes are physically
popped. The original level/template and the product remain in their
original owners throughout. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeExchangeResetTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
open RecipeGeneratedExchangeTM2 hiding machine initial price stack_calls
abbrev Source := RecipeGeneratedExchangeTM2.Phase

inductive Phase
  | generate (q : Source)
  | drain (e : Fin 13) (a b : Bool) (i : Fin 17)
  | done

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def banks (e : Fin 13) (a b : Bool) : Fin 16 → Bank :=
  ![bKey (.inl (.inr (.inl .out))), bKey (.inl (RecipeReserveBaseTM2.powerKey a)),
    bKey (.inr (.inl .literal)), bKey (.inr (.inl .out)), bKey (.inr (.inr .literal)),
    rKey (.inl (.inr (.inl .out))), rKey (.inl (RecipeRaisedFactorTM2.powerKey b)),
    rKey (.inr (.inl .literal)), rKey (.inr (.inl .out)), rKey (.inr (.inr .literal)),
    bKey bFactor, rKey rFactor,
    eKey (RecipeExchangeArithmeticTM2.lp (RecipeExchangeArithmeticTM2.powKey
      (RecipePowerLoopTM2.outputSide (12-e.val) false))),
    eKey (RecipeExchangeArithmeticTM2.rp (RecipeExchangeArithmeticTM2.powKey
      (RecipePowerLoopTM2.outputSide e.val false))),
    bKey (.inl (.inl .rounds)), rKey (.inl (.inl .rounds))]

abbrev outKey : Bank := eKey (RecipeExchangeArithmeticTM2.mk .accumulator)

def key (e : Fin 13) (a b : Bool) (i : ℕ) : Bank :=
  if h : i<16 then banks e a b ⟨i,h⟩ else outKey

def pc (e : Fin 13) (a b : Bool) (i : ℕ) : Phase :=
  .drain e a b ⟨min i 16,by omega⟩

def machine : Phase → Stmt
  | .generate (.parked e a b) => .goto (fun _ => .drain e a b 0)
  | .generate q => relocate StackActiveRetag.layout Phase.generate (fun _ => .done)
      (RecipeGeneratedExchangeTM2.machine q)
  | .drain e a b i =>
    if h : i.val<16 then StackBankDrain.loop (banks e a b ⟨i.val,h⟩)
      (.drain e a b i) (.drain e a b ⟨i.val+1,by omega⟩)
    else .goto (fun _ => .done)
  | .done => .halt

def initial (e : Fin 13) (u : List Unit) (t : List Bool) (v : Register) : Cfg :=
  StackActiveRetag.tagCfg Phase.generate (RecipeGeneratedExchangeTM2.initial e u t v)

def unclean (j w : ℕ) (e : Fin 13) (a b : Bool) (t : List Bool) : Stacks :=
  owned (baseFrame j w t a) (raisedFrame j w b) (exchangeFrame j w e)

def finished (j : List Unit) (t out : List Bool) : Stacks
  | .inl (.inl (.inl .ell)) => j
  | .inl (.inl (.inr (.inl .src))) => t
  | .inr (.inr (.inr (.inr (.inr .accumulator)))) => out
  | _ => []

def price (j w : ℕ) (e : Fin 13) := RecipeGeneratedExchangeTM2.price j w e+16*(w+3)+3

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | generate q =>
    cases q <;> first | exact Nat.zero_le _ |
      (simp only [machine,relocate_calls]; exact RecipeGeneratedExchangeTM2.stack_calls _)
  | drain e a b i =>
    simp only [machine]
    split
    · rw [StackBankDrain.stack_calls]
    · exact Nat.zero_le _
  | done => exact Nat.zero_le _

theorem indexed_code (e : Fin 13) (a b : Bool) (i : ℕ) (hi : i<16) :
    machine (pc e a b i)=StackBankDrain.loop (key e a b i) (pc e a b i) (pc e a b (i+1)) := by
  simp [pc,machine,key,hi,Nat.min_eq_left (by omega : i≤16)]

private theorem project_generation (q : Source) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RecipeGeneratedExchangeTM2.machine q) v s).l.isSome) :
    machine (.generate q)=relocate StackActiveRetag.layout Phase.generate (fun _ => .done)
      (RecipeGeneratedExchangeTM2.machine q) := by
  cases q <;> first | rfl | cases h

private theorem selected_length (s : Bool) (w x base : ℕ) :
    (if s then RecipePowerTM2.stackWords s [] (bits w base) (bits w x) (.inl .a1)
     else RecipePowerTM2.stackWords s [] (bits w base) (bits w x) (.inl .a0)).length=w := by
  cases s <;> exact bits_length _ _

theorem scheduled_length (j w : ℕ) (e : Fin 13) (a b : Bool) (t : List Bool) (i : Fin 16) :
    ((unclean j w e a b t) (banks e a b i)).length≤w+2 := by
  fin_cases i <;> cases a <;> cases b <;>
    simp [banks,unclean,owned,baseFrame,raisedFrame,exchangeFrame,
      RecipeReserveBaseTM2.finished,RecipeRaisedFactorTM2.finished,
      RecipeReserveBaseTM2.powerKey,RecipeRaisedFactorTM2.powerKey,
      RecipeReserveBasePrefixTM2.terminal,RecipeRaisedPowerPrefixTM2.terminal,
      RecipeExchangeArithmeticTM2.owned,RecipePowerTM2.stackWords,
      RecipePowerLoopTM2.owned,CapIncrementTM2.owned,CapScaleTM2.owned,
      RecipeRaisedScaleTM2.owned, bits_length]
  all_goals first
    | (cases h : RecipePowerLoopTM2.outputSide (12-e.val) false <;>
        simp [RecipeExchangeArithmeticTM2.powKey,bits_length] <;> omega)
    | (cases h : RecipePowerLoopTM2.outputSide e.val false <;>
        simp [RecipeExchangeArithmeticTM2.powKey,bits_length])

theorem finished_elsewhere (j : List Unit) (t out : List Bool) (e : Fin 13) (a b : Bool)
    (i : Fin 16) : finished j t out (banks e a b i)=[] := by
  fin_cases i <;> cases a <;> cases b <;> rfl

private theorem kept_ordinary {j w : ℕ} {e : Fin 13} {a b : Bool} {t : List Bool} (k : Bank)
    (hf : ∀ i : Fin 16, banks e a b i≠k) :
    unclean j w e a b t k=finished (List.replicate j ()) t (bits w (exchangeCode j e.val).val) k := by
  have w0 := hf 0
  have w1 := hf 1
  have w2 := hf 2
  have w3 := hf 3
  have w4 := hf 4
  have w5 := hf 5
  have w6 := hf 6
  have w7 := hf 7
  have w8 := hf 8
  have w9 := hf 9
  have wa := hf 10
  have wb := hf 11
  have wc := hf 12
  have wd := hf 13
  have we := hf 14
  have wf := hf 15
  change eKey (RecipeExchangeArithmeticTM2.lp (RecipeExchangeArithmeticTM2.powKey (RecipePowerLoopTM2.outputSide (12-e.val) false)))≠k at wc
  change eKey (RecipeExchangeArithmeticTM2.rp (RecipeExchangeArithmeticTM2.powKey (RecipePowerLoopTM2.outputSide e.val false)))≠k at wd
  change unclean j w e a b t k=_
  rcases k with (((k|(k|(k|k)))|(k|k))|(((k|(k|(k|k)))|(k|k))|((k|k)|((k|k)|(k|k)))))
  all_goals cases k
  all_goals first
    | rfl
    | exact False.elim (w0 rfl)
    | exact False.elim (w2 rfl)
    | exact False.elim (w3 rfl)
    | exact False.elim (w4 rfl)
    | exact False.elim (w5 rfl)
    | exact False.elim (w7 rfl)
    | exact False.elim (w8 rfl)
    | exact False.elim (w9 rfl)
    | exact False.elim (wa rfl)
    | exact False.elim (wb rfl)
    | exact False.elim (we rfl)
    | exact False.elim (wf rfl)
    | (cases a <;> first | rfl | exact False.elim (w1 rfl))
    | (cases b <;> first | rfl | exact False.elim (w6 rfl))
    | (cases h : RecipePowerLoopTM2.outputSide (12-e.val) false <;> rw [h] at wc <;> first
        | exact False.elim (wc rfl)
        | (simp [unclean,owned,exchangeFrame,RecipeExchangeArithmeticTM2.owned,
            RecipePowerTM2.stackWords,RecipePowerLoopTM2.owned,finished,h]; done))
    | (cases h : RecipePowerLoopTM2.outputSide e.val false <;> rw [h] at wd <;> first
        | exact False.elim (wd rfl)
        | (simp [unclean,owned,exchangeFrame,RecipeExchangeArithmeticTM2.owned,
            RecipePowerTM2.stackWords,RecipePowerLoopTM2.owned,finished,h]))

theorem encoded_reset {j w : ℕ} (t : List Bool) (ht : t.length=w) (e : Fin 13)
    (ha : baseFactor j<2^w) (hb : raisedFactor j<2^w) (hf : (exchangeCode j e.val).val<2^w)
    (v : Register) :
    ∃ k≤price j w e, ∃ z, Ticks (TM2.step machine) k (initial e (List.replicate j ()) t v)
      ⟨none,z,finished (List.replicate j ()) t (bits w (exchangeCode j e.val).val)⟩ := by
  obtain ⟨l,hl,a,b,z,L⟩ := RecipeGeneratedExchangeTM2.encoded_parked t ht e ha hb hf v
  let s := unclean j w e a b t
  let out := finished (List.replicate j ()) t (bits w (exchangeCode j e.val).val)
  have first := StackActiveRetag.copy_active Phase.generate (fun _ => .done)
    RecipeGeneratedExchangeTM2.machine machine project_generation L rfl
  change Ticks (TM2.step machine) l (initial e (List.replicate j ()) t v)
    ⟨some (.generate (.parked e a b)),z,s⟩ at first
  have next : Ticks (TM2.step machine) 1 ⟨some (.generate (.parked e a b)),z,s⟩
      ⟨some (pc e a b 0),z,s⟩ := ticks_one rfl
  obtain ⟨n,hn,r,f,R,hEmpty,hKeep⟩ := StackIndexedDrain.scan machine (key e a b) (pc e a b) 0 16 (w+2)
    (fun i _ hi => indexed_code e a b i hi) s z (by
      intro i _ hi
      have h : i<16 := hi
      change (unclean j w e a b t (key e a b i)).length≤w+2
      rw [key,dite_eq_left h]
      exact scheduled_length j w e a b t ⟨i,h⟩)
  have eq : f=out := by
    funext k
    by_cases hit : ∃ i : Fin 16, banks e a b i=k
    · obtain ⟨i,hi⟩ := hit
      have kill := hEmpty k ⟨i.val,by omega,i.isLt,by simpa [key,i.isLt] using hi⟩
      rw [kill,←hi]
      exact (finished_elsewhere (List.replicate j ()) t (bits w (exchangeCode j e.val).val) e a b i).symm
    · have keep := hKeep k (by
        intro i _ hi eq
        have h : i<16 := hi
        exact hit ⟨⟨i,h⟩,by simpa [key,h] using eq⟩)
      exact keep.trans (kept_ordinary k (fun i h => hit ⟨i,h⟩))
  rw [eq] at R
  have last₁ : Ticks (TM2.step machine) 1 ⟨some (pc e a b 16),r,out⟩
      ⟨some .done,r,out⟩ := ticks_one rfl
  have last₂ : Ticks (TM2.step machine) 1 ⟨some .done,r,out⟩ ⟨none,r,out⟩ := ticks_one rfl
  have path := ticks_join (ticks_join (ticks_join (ticks_join first next) R) last₁) last₂
  exact ⟨_,by unfold price; omega,r,path⟩

end Patience.Orders.Query.RecipeExchangeResetTM2
