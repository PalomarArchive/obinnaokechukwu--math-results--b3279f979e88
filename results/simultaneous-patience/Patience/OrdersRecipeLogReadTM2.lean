module
public import Patience.OrdersDivisionTM2
public import Patience.OrdersPreservedCompareTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersRecipeLogMachine

/-! # Original logarithm's division-and-zero-check stage as an actual TM2 program
The current dividend is copied/reversed and then physically retired. The
divisor and zero are restored; the quotient is in the other owner bank.
A real comparison supplies the continuation flag. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeLogReadTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

inductive Bank
  | todo | divisor | zero | a0 | a1 | wireSave | wireOut | rem | divSave | packet
  | cond (b : ConditionalTM2.Bank) | cmpL | cmpR
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .todo => Unit
  | _ => Bool

instance bankSymbols : ∀ k : Bank, Fintype (Alphabet k)
  | .todo => inferInstanceAs (Fintype Unit)
  | .divisor | .zero | .a0 | .a1 | .wireSave | .wireOut | .rem | .divSave | .packet
  | .cond _ | .cmpL | .cmpR => inferInstanceAs (Fintype Bool)

abbrev Register := DivisionTM2.Register
abbrev Stacks := ∀ k : Bank, List (Alphabet k)

inductive Phase
  | begin (a : Bool)
  | wire (a : Bool) (q : SqrtSquareWireTM2.Phase)
  | div (a : Bool) (q : DivisionTM2.Phase)
  | old (a : Bool)
  | rem (a : Bool)
  | compare (a : Bool) (q : PreservedCompareTM2.Phase)
  | done

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def oldSlot (a : Bool) : Bank := if a then .a1 else .a0
def newSlot (a : Bool) : Bank := oldSlot (!a)

def wireSlot (a : Bool) : SqrtSquareWireTM2.Bank → Bank
  | .source => oldSlot a
  | .saved => .wireSave
  | .reverse => .wireOut

def divSlot (a : Bool) : DivisionTM2.Bank → Bank
  | .dividend => .wireOut
  | .divisor => .divisor
  | .quotient => newSlot a
  | .remainder => .rem
  | .saved => .divSave
  | .packet => .packet
  | .inner k => .cond k

def cmpSlot (a : Bool) : PreservedCompareTM2.Bank → Bank
  | .left => .zero
  | .right => newSlot a
  | .saveL => .cmpL
  | .saveR => .cmpR

def wireLayout (a : Bool) : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot a,by intro x y h; cases a <;> cases x <;> cases y <;> simp_all [wireSlot,oldSlot]⟩,
    fun k => match k with
      | .source => by cases a <;> exact Equiv.refl Bool
      | .saved | .reverse => Equiv.refl Bool⟩

def divLayout (a : Bool) : Layout DivisionTM2.Alphabet Alphabet :=
  ⟨⟨divSlot a,by intro x y h; cases a <;> cases x <;> cases y <;> simp_all [divSlot,oldSlot,newSlot]⟩,
    fun k => match k with
      | .quotient => by cases a <;> exact Equiv.refl Bool
      | .dividend | .divisor | .remainder | .saved | .packet | .inner _ => Equiv.refl Bool⟩

def cmpLayout (a : Bool) : Layout PreservedCompareTM2.Alphabet Alphabet :=
  ⟨⟨cmpSlot a,by intro x y h; cases a <;> cases x <;> cases y <;> simp_all [cmpSlot,oldSlot,newSlot]⟩,
    fun k => match k with
      | .right => by cases a <;> exact Equiv.refl Bool
      | .left | .saveL | .saveR => Equiv.refl Bool⟩

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def oldBit (a : Bool) (_ : Register) (x : Option (Alphabet (oldSlot a))) : Register :=
  match a with
  | false => (by simpa only [oldSlot,Bool.false_eq_true,ite_false] using x : Option Bool)
  | true => (by simpa only [oldSlot,ite_true] using x : Option Bool)

def machine : Phase → Stmt
  | .begin a => .pop .todo (fun _ x => x.map (fun _ => false))
      (.branch Option.isSome (jump (.wire a .read)) (jump .done))
  | .wire a q => relocate (wireLayout a) (Phase.wire a) (fun _ => .div a (.initRead,.done))
      (SqrtSquareWireTM2.machine q)
  | .div a q => relocate (divLayout a) (Phase.div a) (fun _ => .old a) (DivisionTM2.machine q)
  | .old a => .pop (oldSlot a) (oldBit a)
      (.goto (fun | none => .rem a | some _ => .old a))
  | .rem a => .pop .rem (fun _ x => x)
      (.goto (fun | none => .compare a (.left false) | some _ => .rem a))
  | .compare a q => relocate (cmpLayout a) (Phase.compare a) (fun _ => .done) (PreservedCompareTM2.machine q)
  | .done => .halt

def owned (a : Bool) (todo : List Unit) (d z old new rev rem : List Bool) : Stacks
  | .todo => todo
  | .divisor => d
  | .zero => z
  | .a0 => if a then new else old
  | .a1 => if a then old else new
  | .wireOut => rev
  | .rem => rem
  | .wireSave | .divSave | .packet | .cond _ | .cmpL | .cmpR => []

def cfg (p : Phase) (v : Register) (s : Stacks) : Cfg := ⟨some p,v,s⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | wire a p => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls p
  | div a p => rw [machine,relocate_calls]; exact DivisionTM2.stack_calls p
  | compare a p => rw [machine,relocate_calls]; exact PreservedCompareTM2.stack_calls p
  | _ => first | exact le_rfl | exact Nat.zero_le _

private theorem wireView (a : Bool) (u : List Unit) (d z old : List Bool) :
    project (wireLayout a) (owned a u d z old [] [] [])=
      SqrtSquareWireTM2.bank (SqrtSquareWireMachine.start old) := by
  funext k
  cases a <;> cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem divView (a : Bool) (u : List Unit) (d z old : List Bool) :
    project (divLayout a) (owned a u d z old [] old.reverse [])=
      DivisionTM2.bank (DivisionMachine.start old.reverse d) := by
  funext k
  cases k with
  | inner j => cases a <;> cases j <;> rfl
  | _ => cases a <;> (change List.map id _=_; rw [List.map_id_fun]; rfl)

private theorem cmpView (a : Bool) (u : List Unit) (d z q : List Bool) :
    project (cmpLayout a) (owned a u d z [] q [] [])=
      PreservedCompareTM2.bank (PreservedCompareMachine.start z q) := by
  funext k
  cases a <;> cases k <;> (change List.map id _=_; rw [List.map_id_fun]; rfl)

private theorem wireFrame (a : Bool) (u : List Unit) (d z old : List Bool)
    (s : Stacks) (hp : project (wireLayout a) s=SqrtSquareWireTM2.bank ⟨.done,old,[],old.reverse⟩)
    (hf : ∀ j, (∀ k, j≠(wireLayout a).slot k) → s j=owned a u d z old [] [] [] j) :
    s=owned a u d z old [] old.reverse [] := by
  funext j
  cases a <;> cases j
  all_goals first
    | have e := congrFun hp SqrtSquareWireTM2.Bank.source
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp SqrtSquareWireTM2.Bank.saved
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp SqrtSquareWireTM2.Bank.reverse
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | apply hf
      intro k
      cases k <;> decide +revert

private theorem divFrame (a : Bool) (u : List Unit) (d z old q rem : List Bool)
    (s : Stacks) (hp : project (divLayout a) s=DivisionTM2.bank ⟨.done,[],d,q,rem,[],[],DivisionMachine.cleanInner⟩)
    (hf : ∀ j, (∀ k, j≠(divLayout a).slot k) → s j=owned a u d z old [] old.reverse [] j) :
    s=owned a u d z old q [] rem := by
  funext j
  cases a <;> cases j
  all_goals first
    | have e := congrFun hp DivisionTM2.Bank.dividend
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp DivisionTM2.Bank.divisor
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp DivisionTM2.Bank.quotient
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp DivisionTM2.Bank.remainder
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp DivisionTM2.Bank.saved
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp DivisionTM2.Bank.packet
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | rename_i b
      have e := congrFun hp (DivisionTM2.Bank.inner b)
      cases b <;> (change List.map id _ = _ at e; rw [List.map_id_fun] at e; exact e)
    | apply hf
      intro k
      cases k <;> decide +revert

private theorem cmpFrame (a : Bool) (u : List Unit) (d z q : List Bool) (b : Bool)
    (s : Stacks) (hp : project (cmpLayout a) s=PreservedCompareTM2.bank ⟨.done b,z,q,[],[]⟩)
    (hf : ∀ j, (∀ k, j≠(cmpLayout a).slot k) → s j=owned a u d z [] q [] [] j) :
    s=owned a u d z [] q [] [] := by
  funext j
  cases a <;> cases j
  all_goals first
    | have e := congrFun hp PreservedCompareTM2.Bank.left
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp PreservedCompareTM2.Bank.right
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp PreservedCompareTM2.Bank.saveL
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp PreservedCompareTM2.Bank.saveR
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | apply hf
      intro k
      cases k <;> decide +revert

theorem pop_todo (a : Bool) (u : List Unit) (d z x : List Bool) (r : Register) :
    TM2.step machine (cfg (.begin a) r (owned a (()::u) d z x [] [] []))=
      some (cfg (.wire a .read) (some false) (owned a u d z x [] [] [])) := by
  have h (b : Bool) : (owned b (()::u) d z x [] [] [] .todo).head?=some () := rfl
  cases a <;> simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq,jump,h,
    Option.map_some,Option.isSome_some,cond]
  all_goals congr 1
  all_goals funext k; cases k <;> rfl

theorem drain_old (a : Bool) (u : List Unit) (d z x q rem : List Bool) (r : Register) :
    Ticks (TM2.step machine) (x.length+1) (cfg (.old a) r (owned a u d z x q [] rem))
      (cfg (.rem a) none (owned a u d z [] q [] rem)) := by
  induction x generalizing r with
  | nil =>
    apply ticks_one
    cases a <;> simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> rfl
  | cons x xs ih =>
    refine .cons (b := cfg (.old a) (some x) (owned a u d z xs q [] rem)) ?_ (ih (some x))
    cases a <;> simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> rfl

theorem drain_rem (a : Bool) (u : List Unit) (d z q rem : List Bool) (r : Register) :
    Ticks (TM2.step machine) (rem.length+1) (cfg (.rem a) r (owned a u d z [] q [] rem))
      (cfg (.compare a (.left false)) none (owned a u d z [] q [] [])) := by
  induction rem generalizing r with
  | nil =>
    apply ticks_one
    simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  | cons x xs ih =>
    refine .cons (b := cfg (.rem a) (some x) (owned a u d z [] q [] xs)) ?_ (ih (some x))
    simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem quotient_and_test {w b x : ℕ} (hb : 2≤b) (hf : b<2^w) (hx : x<2^w) (a : Bool)
    (u : List Unit) (r : Register) :
    let quo := x/b
    let z := bits w 0
    let d := bits (w+1) b
    ∃ k≤22*w^2+57*w+21, Ticks (TM2.step machine) k
      (cfg (.begin a) r (owned a (()::u) d z (bits w x) [] [] []))
      ⟨none,some (decide (quo=0)),owned a u d z [] (bits w quo) [] []⟩ := by
  intro quo z d
  let old := bits w x
  let q := bits w quo
  let rem := bits (w+1) (x%b)
  obtain ⟨i,hi,v,hI⟩ := SqrtSquareWireTM2.encoded_wire old (some false)
  have h0 : Related (wireLayout a) (Phase.wire a) (fun _ => .div a (.initRead,.done))
      (SqrtSquareWireTM2.active (SqrtSquareWireMachine.start old) (some false))
      (cfg (.wire a .read) (some false) (owned a u d z old [] [] [])) :=
    ⟨rfl,rfl,wireView a u d z old⟩
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next (wireLayout a) (Phase.wire a) (fun _ => .div a (.initRead,.done))
    SqrtSquareWireTM2.machine machine (fun _ => rfl) hI h0
  have hst : s=owned a u d z old [] old.reverse [] := wireFrame a u d z old s hP hF
  rw [hst] at hS
  obtain ⟨j,hj,v',hJ⟩ := DivisionTM2.encoded_division w x b hx hf (by omega) v
  have h1 : Related (divLayout a) (Phase.div a) (fun _ => .old a)
      (DivisionTM2.active (DivisionMachine.start old.reverse d) v)
      (cfg (.div a (.initRead,.done)) v (owned a u d z old [] old.reverse [])) :=
    ⟨rfl,rfl,divView a u d z old⟩
  obtain ⟨t,hT,hQ,hG⟩ := halt_to_next (divLayout a) (Phase.div a) (fun _ => .old a)
    DivisionTM2.machine machine (fun _ => rfl) hJ h1
  have ht : t=owned a u d z old q [] rem := divFrame a u d z old q rem t hQ hG
  rw [ht] at hT
  obtain ⟨k,hk,hK⟩ := PreservedCompareTM2.encoded_compare w 0 quo none
  have hq : quo<2^w := (Nat.div_le_self ..).trans_lt hx
  have hh : 0<2^w := by positivity
  rw [conditional_spec hh hq] at hK
  simp only [Nat.le_zero] at hK
  have h2 : Related (cmpLayout a) (Phase.compare a) (fun _ => .done)
      (PreservedCompareTM2.active (PreservedCompareMachine.start z q) none)
      (cfg (.compare a (.left false)) none (owned a u d z [] q [] [])) :=
    ⟨rfl,rfl,cmpView a u d z q⟩
  obtain ⟨l,hL,hR,hW⟩ := halt_to_next (cmpLayout a) (Phase.compare a) (fun _ => .done)
    PreservedCompareTM2.machine machine (fun _ => rfl) hK h2
  have hl : l=owned a u d z [] q [] [] := cmpFrame a u d z q (decide (quo=0)) l hR hW
  rw [hl] at hL
  have stop : Ticks (TM2.step machine) 1
      ⟨some .done,some (decide (quo=0)),owned a u d z [] q [] []⟩
      ⟨none,some (decide (quo=0)),owned a u d z [] q [] []⟩ := ticks_one rfl
  refine ⟨1+i+j+(old.length+1)+(rem.length+1)+k+1,?_,?_⟩
  · simp only [old,bits_length] at hi
    simp only [old,rem,bits_length]
    omega
  · have t0 := ticks_join (ticks_one (pop_todo a u d z old r)) hS
    have t1 := ticks_join t0 hT
    have t2 := ticks_join t1 (drain_old a u d z old q rem v')
    have t3 := ticks_join t2 (drain_rem a u d z q rem none)
    have t4 := ticks_join t3 hL
    exact ticks_join t4 stop


end Patience.Orders.Query.RecipeLogReadTM2
