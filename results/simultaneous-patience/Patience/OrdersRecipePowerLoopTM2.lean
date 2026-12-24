module
public import Patience.OrdersMultiplicationTM2
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersRecipePowerMachine

/-! # Original standard physical power loop from a prepared accumulator
Each round physically consumes one unary exponent symbol, runs the
exact reverse-copy and source multiplier, and drains the old word.
The physical output bank is selected by a single finite side bit. -/
@[expose] public section
namespace Patience.Orders.Query.RecipePowerLoopTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

inductive Bank
  | exp | base | a0 | a1 | wireSave | wireOut | mulSave | packet | add (b : AdditionTM2.Bank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .exp => Unit
  | _ => Bool

instance bankSymbols : ∀ k : Bank, Fintype (Alphabet k)
  | .exp => inferInstanceAs (Fintype Unit)
  | .base | .a0 | .a1 | .wireSave | .wireOut | .mulSave | .packet | .add _ =>
    inferInstanceAs (Fintype Bool)

abbrev Register := MultiplicationTM2.Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

inductive Phase
  | ready (side : Bool)
  | wire (side : Bool) (p : SqrtSquareWireTM2.Phase)
  | mul (side : Bool) (p : MultiplicationTM2.Phase)
  | clear (side : Bool)
  | done (side : Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def wireSlot (a : Bool) : SqrtSquareWireTM2.Bank → Bank
  | .source => if a then .a1 else .a0
  | .saved => .wireSave
  | .reverse => .wireOut

def mulSlot (a : Bool) : MultiplicationTM2.Bank → Bank
  | .multiplier => .wireOut
  | .factor => .base
  | .accumulator => if a then .a0 else .a1
  | .saved => .mulSave
  | .packet => .packet
  | .inner k => .add k

def wireLayout (a : Bool) : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot a,by intro x y h; cases a <;> cases x <;> cases y <;> simp_all [wireSlot]⟩,
    fun k => match k with
      | .source => by cases a <;> exact Equiv.refl Bool
      | .saved | .reverse => Equiv.refl Bool⟩

def mulLayout (a : Bool) : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨mulSlot a,by intro x y h; cases a <;> cases x <;> cases y <;> simp_all [mulSlot]⟩,
    fun k => match k with
      | .accumulator => by cases a <;> exact Equiv.refl Bool
      | .multiplier | .factor | .saved | .packet | .inner _ => Equiv.refl Bool⟩

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def clearSlot (a : Bool) : Bank := if a then .a1 else .a0

def bitPop (a : Bool) (_ : Register) (x : Option (Alphabet (clearSlot a))) : Register :=
  match a with
  | false => (by simpa only [clearSlot, Bool.false_eq_true,ite_false] using x : Option Bool)
  | true => (by simpa only [clearSlot,ite_true] using x : Option Bool)

def machine : Phase → Stmt
  | .ready a => .pop .exp (fun _ x => x.map (fun _ => false))
      (.branch Option.isSome (jump (.wire a .read)) (jump (.done a)))
  | .wire a q => relocate (wireLayout a) (Phase.wire a) (fun _ => .mul a (.initRead,.done))
      (SqrtSquareWireTM2.machine q)
  | .mul a q => relocate (mulLayout a) (Phase.mul a) (fun _ => .clear a)
      (MultiplicationTM2.machine q)
  | .clear a => .pop (clearSlot a) (bitPop a) (.goto (fun
      | none => .ready (!a)
      | some _ => .clear a))
  | .done a => .load (fun _ => some a) .halt

def owned (a : Bool) (exp : List Unit) (base old new rev : List Bool) : Stacks
  | .exp => exp
  | .base => base
  | .a0 => if a then new else old
  | .a1 => if a then old else new
  | .wireOut => rev
  | .wireSave | .mulSave | .packet | .add _ => []

def cfg (p : Phase) (v : Register) (s : Stacks) : Cfg := ⟨some p,v,s⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | wire a q => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls q
  | mul a q => rw [machine,relocate_calls]; exact MultiplicationTM2.stack_calls q
  | _ => first | exact le_rfl | exact Nat.zero_le _

private theorem wireView (a : Bool) (exp : List Unit) (base old new rev : List Bool) :
    project (wireLayout a) (owned a exp base old new rev)=SqrtSquareWireTM2.bank ⟨.done,old,[],rev⟩ := by
  funext k
  cases a <;> cases k <;> (change List.map id _ = _; rw [List.map_id_fun]; rfl)

private theorem mulStartView (a : Bool) (exp : List Unit) (base old rev : List Bool) :
    project (mulLayout a) (owned a exp base old [] rev)=
      MultiplicationTM2.bank (MultiplicationMachine.start rev base) := by
  funext k
  cases k with
  | inner b => cases a <;> cases b <;> rfl
  | _ => cases a <;> (change List.map id _ = _; rw [List.map_id_fun]; rfl)

private theorem wireFrame (a : Bool) (exp : List Unit) (base old : List Bool)
    (s : Stacks) (hp : project (wireLayout a) s=SqrtSquareWireTM2.bank ⟨.done,old,[],old.reverse⟩)
    (hf : ∀ j, (∀ k, j≠(wireLayout a).slot k) → s j=owned a exp base old [] [] j) :
    s=owned a exp base old [] old.reverse := by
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

private theorem mulFrame (a : Bool) (exp : List Unit) (base old new : List Bool)
    (s : Stacks) (hp : project (mulLayout a) s=MultiplicationTM2.bank
      ⟨.done,[],base,new,[],[],MultiplicationMachine.cleanInner⟩)
    (hf : ∀ j, (∀ k, j≠(mulLayout a).slot k) → s j=owned a exp base old [] old.reverse j) :
    s=owned a exp base old new [] := by
  funext j
  cases a <;> cases j
  all_goals first
    | have e := congrFun hp MultiplicationTM2.Bank.multiplier
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp MultiplicationTM2.Bank.factor
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp MultiplicationTM2.Bank.accumulator
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp MultiplicationTM2.Bank.saved
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | have e := congrFun hp MultiplicationTM2.Bank.packet
      change List.map id _ = _ at e
      rw [List.map_id_fun] at e
      exact e
    | rename_i b
      have e := congrFun hp (MultiplicationTM2.Bank.inner b)
      cases b <;> (change List.map id _ = _ at e; rw [List.map_id_fun] at e; exact e)
    | apply hf
      intro k
      cases k <;> decide +revert

theorem pop_exp (a : Bool) (exp : List Unit) (base old : List Bool) (r : Register) :
    TM2.step machine (cfg (.ready a) r (owned a (()::exp) base old [] []))=
      some (cfg (.wire a .read) (some false) (owned a exp base old [] [])) := by
  have h (b : Bool) : (owned b (()::exp) base old [] [] .exp).head?=some () := rfl
  cases a <;> simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq,jump,h,
    Option.map_some,Option.isSome_some,cond]
  all_goals congr 1
  all_goals funext k; cases k <;> rfl

theorem empty_exp (a : Bool) (base old : List Bool) (r : Register) :
    TM2.step machine (cfg (.ready a) r (owned a [] base old [] []))=
      some (cfg (.done a) none (owned a [] base old [] [])) := by
  have h (b : Bool) : (owned b [] base old [] [] .exp).head?=none := rfl
  cases a <;> simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq,jump,h,
    Option.map_none,Option.isSome_none,cond]
  all_goals congr 1
  all_goals funext k; cases k <;> rfl

theorem clear_one (a : Bool) (exp : List Unit) (base : List Bool) (x : Bool)
    (xs out : List Bool) (r : Register) :
    TM2.step machine (cfg (.clear a) r (owned a exp base (x::xs) out []))=
      some (cfg (.clear a) (some x) (owned a exp base xs out [])) := by
  cases a <;> simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
  all_goals congr 1
  all_goals funext k; cases k <;> rfl

theorem clear_end (a : Bool) (exp : List Unit) (base out : List Bool) (r : Register) :
    TM2.step machine (cfg (.clear a) r (owned a exp base [] out []))=
      some (cfg (.ready (!a)) none (owned (!a) exp base out [] [])) := by
  cases a <;> simp only [machine,cfg,TM2.step,TM2.stepAux,Option.some.injEq]
  all_goals congr 1
  all_goals funext k; cases k <;> rfl

theorem clear_input (a : Bool) (exp : List Unit) (base old out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (old.length+1) (cfg (.clear a) r (owned a exp base old out []))
      (cfg (.ready (!a)) none (owned (!a) exp base out [] [])) := by
  induction old generalizing r with
  | nil => exact ticks_one (clear_end a exp base out r)
  | cons x xs ih => exact .cons (clear_one a exp base x xs out r) (ih (some x))

theorem one_round {w b x : ℕ} (hb : b<2^w) (hx : x<2^w) (hf : x*b<2^w)
    (a : Bool) (exp : List Unit) (r : Register) :
    ∃ n≤RecipePowerMachine.localPrice w,
      Ticks (TM2.step machine) n (cfg (.ready a) r (owned a (()::exp) (bits w b) (bits w x) [] []))
        (cfg (.ready (!a)) none (owned (!a) exp (bits w b) (bits w (x*b)) [] [])) := by
  let base := bits w b
  let old := bits w x
  obtain ⟨n,hn,v,hN⟩ := SqrtSquareWireTM2.encoded_wire old (some false)
  let c := cfg (.wire a .read) (some false) (owned a exp base old [] [])
  have h0 : Related (wireLayout a) (Phase.wire a) (fun _ => .mul a (.initRead,.done))
      (SqrtSquareWireTM2.active (SqrtSquareWireMachine.start old) (some false)) c :=
    ⟨rfl,rfl,wireView a exp base old [] []⟩
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next (wireLayout a) (Phase.wire a) (fun _ => .mul a (.initRead,.done))
    SqrtSquareWireTM2.machine machine (fun _ => rfl) hN h0
  have hs : s=owned a exp base old [] old.reverse := wireFrame a exp base old s hP hF
  rw [hs] at hS
  obtain ⟨m,hm,v',hM⟩ := MultiplicationTM2.encoded_product w x b hx hb hf v
  let q := cfg (.mul a (.initRead,.done)) v (owned a exp base old [] old.reverse)
  have h1 : Related (mulLayout a) (Phase.mul a) (fun _ => .clear a)
      (MultiplicationTM2.active (MultiplicationMachine.start old.reverse base) v) q :=
    ⟨rfl,rfl,mulStartView a exp base old old.reverse⟩
  obtain ⟨t,hT,hQ,hG⟩ := halt_to_next (mulLayout a) (Phase.mul a) (fun _ => .clear a)
    MultiplicationTM2.machine machine (fun _ => rfl) hM h1
  have ht : t=owned a exp base old (bits w (x*b)) [] := mulFrame a exp base old _ t hQ hG
  rw [ht] at hT
  refine ⟨1+n+m+(old.length+1),?_,?_⟩
  · have hn' : n≤5*w+3 := by simpa only [old,bits_length] using hn
    simp only [old,bits_length,RecipePowerMachine.localPrice]
    omega
  · exact ticks_join (ticks_join (ticks_join (ticks_one (pop_exp a exp base old r)) hS) hT)
      (clear_input a exp base old (bits w (x*b)) v')

def outputSide : ℕ → Bool → Bool
  | 0,a => a
  | n+1,a => outputSide n (!a)

theorem encoded_power {w b x n : ℕ} (hb : b<2^w) (hp : 0<b) (hf : x*b^n<2^w)
    (a : Bool) (r : Register) :
    ∃ k≤n*RecipePowerMachine.localPrice w+2,
      Ticks (TM2.step machine) k
        (cfg (.ready a) r (owned a (List.replicate n ()) (bits w b) (bits w x) [] []))
        ⟨none,some (outputSide n a),owned (outputSide n a) [] (bits w b) (bits w (x*b^n)) [] []⟩ := by
  induction n generalizing x a r with
  | zero =>
    simp only [pow_zero,Nat.mul_one,Nat.zero_mul,Nat.zero_add,outputSide,List.replicate_zero]
    exact ⟨2,le_rfl,.cons (empty_exp a (bits w b) (bits w x) r) (ticks_one rfl)⟩
  | succ n ih =>
    have he : x*b^(n+1)=(x*b)*b^n := by rw [pow_succ];ring
    rw [he] at hf
    have hx' : x*b<2^w := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)).trans_lt hf
    have hx : x<2^w := (Nat.le_mul_of_pos_right _ hp).trans_lt hx'
    obtain ⟨k,hk,hK⟩ := one_round hb hx hx' a (List.replicate n ()) r
    obtain ⟨l,hl,hL⟩ := ih hf (!a) none
    refine ⟨k+l,by rw [Nat.succ_mul];omega,?_⟩
    rw [he]
    exact ticks_join hK hL

end Patience.Orders.Query.RecipePowerLoopTM2
