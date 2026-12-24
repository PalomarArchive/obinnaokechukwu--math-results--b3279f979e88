module
public import Patience.OrdersCapIncrementTM2
public import Patience.OrdersRecipeLevelSeeds

/-! # Original repeated increment unary encoding on physical banks
Consume a real unary token per iteration. The exact CapIncrement
child acts on the current bank; the old and literal residue are
drained with real finite-stack transitions. A finite two-way owner
layout takes the newly produced bank in place, without a list copy. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeUnaryValueTM2
open Turing Function Patience.Orders.Binary
open StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

abbrev ChildBank := CapIncrementTM2.Bank
inductive Bank | todo | cap (k : ChildBank)
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .todo => Unit
  | .cap _ => Bool

abbrev Register := CapIncrementTM2.Register
abbrev Stacks := (k : Bank) → List (Alphabet k)

inductive Phase
  | ready (alt : Bool) | inc (alt : Bool) (p : CapIncrementTM2.Phase)
  | clearOld (alt : Bool) | clearOne (alt : Bool) | done (alt : Bool)

def phaseCode : Phase → Fin 5 × Bool × Option CapIncrementTM2.Phase
  | .ready a => (0,a,none)
  | .inc a p => (1,a,some p)
  | .clearOld a => (2,a,none)
  | .clearOne a => (3,a,none)
  | .done a => (4,a,none)

instance : Finite Phase := Finite.of_injective phaseCode
  (by intro a b h; cases a <;> cases b <;> simp_all [phaseCode,Prod.ext_iff])

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .todo => (inferInstance : Fintype Unit)
  | .cap _ => (inferInstance : Fintype Bool)

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def turn (alt : Bool) : ChildBank → ChildBank
  | .source => if alt then .out else .source
  | .out => if alt then .source else .out
  | k => k

theorem turn_twice (a : Bool) (k : ChildBank) : turn a (turn a k)=k := by
  cases a <;> cases k <;> rfl

def layout (a : Bool) : Layout CapIncrementTM2.Alphabet Alphabet :=
  ⟨⟨fun k => .cap (turn a k),by
      intro k l h
      have e := Bank.cap.inj h
      simpa only [turn_twice] using congrArg (turn a) e⟩,
    fun _ => Equiv.refl Bool⟩

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .ready a => .pop .todo (fun _ x => x.map (fun _ => false))
    (.branch Option.isSome (.load (fun _ => none) (jump (.inc a (.lit (.take (.literal 1))))))
      (jump (.done a)))
  | .inc a p => relocate (layout a) (Phase.inc a) (fun _ => .clearOld a) (CapIncrementTM2.machine p)
  | .clearOld a => .pop (.cap (turn a .source)) (fun _ x => x)
    (.goto (fun | none => .clearOne a | some _ => .clearOld a))
  | .clearOne a => .pop (.cap .literal) (fun _ x => x)
    (.goto (fun | none => .ready (!a) | some _ => .clearOne a))
  | .done a => .load (fun _ => some a) .halt

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | inc a p => rw [machine,relocate_calls]; exact CapIncrementTM2.stack_calls p
  | _ => first | exact le_rfl | exact Nat.zero_le _

def owned (a : Bool) (todo : List Unit) (old one out : List Bool) : Stacks
  | .todo => todo
  | .cap k => CapIncrementTM2.owned old one out (turn a k)

def openCfg (p : Phase) (r : Register) (s : Stacks) : Cfg := ⟨some p,r,s⟩

def ready (a : Bool) (todo : List Unit) (old : List Bool) : Cfg :=
  openCfg (.ready a) none (owned a todo old [] [])

theorem projection (a : Bool) (todo : List Unit) (old one out : List Bool) :
    project (layout a) (owned a todo old one out) = CapIncrementTM2.owned old one out := by
  funext k
  change (CapIncrementTM2.owned old one out (turn a (turn a k))).map id=_
  rw [turn_twice,List.map_id_fun]
  rfl

theorem framed (a : Bool) (todo : List Unit) (old one out : List Bool) (s : Stacks)
    (h : project (layout a) s=CapIncrementTM2.owned old one out) (ht : s .todo=todo) :
    s=owned a todo old one out := by
  funext k
  cases k with
  | todo => exact ht
  | cap k =>
    have e := congrFun h (turn a k)
    change (s (.cap (turn a (turn a k)))).map id=_ at e
    rw [turn_twice,List.map_id_fun] at e
    exact e

theorem ready_pop (a : Bool) (todo : List Unit) (old : List Bool) :
    TM2.step machine (ready a (()::todo) old) =
      some (openCfg (.inc a (.lit (.take (.literal 1)))) none (owned a todo old [] [])) := by
  have ht (b : Bool) : (owned b (()::todo) old [] [] .todo).head?=some () := rfl
  cases a <;>
    simp only [machine,TM2.step,TM2.stepAux,ready,openCfg,jump,Option.some.injEq,ht,Option.map_some,Option.isSome_some,cond]
  all_goals congr 1
  all_goals funext k; cases k with
    | todo => rfl
    | cap k => cases k <;> rfl

theorem ready_empty (a : Bool) (old : List Bool) :
    TM2.step machine (ready a [] old) =
      some (openCfg (.done a) none (owned a [] old [] [])) := by
  have ht (b : Bool) : (owned b [] old [] [] .todo).head?=none := rfl
  cases a <;>
    simp only [machine,TM2.step,TM2.stepAux,ready,openCfg,jump,Option.some.injEq,ht,Option.map_none,Option.isSome_none,cond]
  all_goals congr 1
  all_goals funext k; cases k with
    | todo => rfl
    | cap k => cases k <;> rfl

theorem drain_old_step (a : Bool) (todo : List Unit) (x : Bool) (xs lit out : List Bool) (r : Register) :
    TM2.step machine (openCfg (.clearOld a) r (owned a todo (x::xs) lit out))=
      some (openCfg (.clearOld a) (some x) (owned a todo xs lit out)) := by
  cases a <;>
    simp only [machine,TM2.step,TM2.stepAux,openCfg,Option.some.injEq]
  all_goals congr 1
  all_goals funext k; cases k with
    | todo => rfl
    | cap k => cases k <;> rfl

theorem drain_old_empty (a : Bool) (todo : List Unit) (lit out : List Bool) (r : Register) :
    TM2.step machine (openCfg (.clearOld a) r (owned a todo [] lit out))=
      some (openCfg (.clearOne a) none (owned a todo [] lit out)) := by
  cases a <;>
    simp only [machine,TM2.step,TM2.stepAux,openCfg,Option.some.injEq]
  all_goals congr 1
  all_goals funext k; cases k with
    | todo => rfl
    | cap k => cases k <;> rfl

theorem drain_lit_step (a : Bool) (todo : List Unit) (x : Bool) (xs out : List Bool) (r : Register) :
    TM2.step machine (openCfg (.clearOne a) r (owned a todo [] (x::xs) out))=
      some (openCfg (.clearOne a) (some x) (owned a todo [] xs out)) := by
  cases a <;>
    simp only [machine,TM2.step,TM2.stepAux,openCfg,Option.some.injEq]
  all_goals congr 1
  all_goals funext k; cases k with
    | todo => rfl
    | cap k => cases k <;> rfl

theorem drain_lit_empty (a : Bool) (todo : List Unit) (out : List Bool) (r : Register) :
    TM2.step machine (openCfg (.clearOne a) r (owned a todo [] [] out))=some (ready (!a) todo out) := by
  cases a <;>
    simp only [machine,TM2.step,TM2.stepAux,ready,openCfg,Option.some.injEq]
  all_goals congr 1
  all_goals funext k; cases k with
    | todo => rfl
    | cap k => cases k <;> rfl

theorem drain_old (a : Bool) (todo : List Unit) (old lit out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (old.length+1) (openCfg (.clearOld a) r (owned a todo old lit out))
      (openCfg (.clearOne a) none (owned a todo [] lit out)) := by
  induction old generalizing r with
  | nil => exact ticks_one (drain_old_empty a todo lit out r)
  | cons x xs ih => exact .cons (drain_old_step a todo x xs lit out r) (ih (some x))

theorem drain_literal (a : Bool) (todo : List Unit) (lit out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (lit.length+1) (openCfg (.clearOne a) r (owned a todo [] lit out))
      (ready (!a) todo out) := by
  induction lit generalizing r with
  | nil => exact ticks_one (drain_lit_empty a todo out r)
  | cons x xs ih => exact .cons (drain_lit_step a todo x xs out r) (ih (some x))

theorem increment_once {w x : ℕ} (h : x+1<2^w) (a : Bool) (todo : List Unit) :
    ∃ n≤28*w+17,
      Ticks (TM2.step machine) n (ready a (()::todo) (bits w x)) (ready (!a) todo (bits w (x+1))) := by
  let old := bits w x
  let lit := bits w 1
  let out := bits w (x+1)
  let q := openCfg (.inc a (.lit (.take (.literal 1)))) none (owned a todo old [] [])
  obtain ⟨n,hn,r,hN⟩ := CapIncrementTM2.encoded_increment h
  have hR : Related (layout a) (Phase.inc a) (fun _ => .clearOld a) (CapIncrementTM2.input old) q := by
    refine ⟨rfl,rfl,?_⟩
    rw [CapIncrementTM2.input_ownership]
    exact projection a todo old [] []
  obtain ⟨s,hS,hP,hF⟩ := halt_to_next (layout a) (Phase.inc a) (fun _ => .clearOld a)
    CapIncrementTM2.machine machine (fun _ => rfl) hN hR
  have hs : s=owned a todo old lit out := framed a todo old lit out s hP
    (hF .todo (fun k => by cases k <;> cases a <;> decide))
  rw [hs] at hS
  have d0 := drain_old a todo old lit out r
  have d1 := drain_literal a todo lit out none
  refine ⟨1+n+(old.length+1)+(lit.length+1),by simp only [old,lit,bits_length];omega,?_⟩
  exact ticks_join (ticks_join (ticks_join (ticks_one (ready_pop a todo old)) hS) d0) d1

def flipAfter : ℕ → Bool → Bool
  | 0,a => a
  | n+1,a => flipAfter n (!a)

theorem encoded_unary {w x n : ℕ} (h : x+n<2^w) (a : Bool) :
    ∃ k≤n*(28*w+17)+2,
      Ticks (TM2.step machine) k (ready a (List.replicate n ()) (bits w x))
        ⟨none,some (flipAfter n a),owned (flipAfter n a) [] (bits w (x+n)) [] []⟩ := by
  induction n generalizing x a with
  | zero =>
    refine ⟨2,by omega,?_⟩
    exact .cons (ready_empty a (bits w x)) (ticks_one rfl)
  | succ n ih =>
    have h1 : x+1<2^w := by omega
    have hsum : x+1+n<2^w := by omega
    obtain ⟨i,hi,hI⟩ := increment_once h1 a (List.replicate n ())
    obtain ⟨j,hj,hJ⟩ := ih hsum (!a)
    have he : x+1+n=x+(n+1) := by omega
    rw [he] at hJ
    exact ⟨i+j,by rw [Nat.succ_mul];omega,ticks_join hI hJ⟩

theorem source_endpoint {w x n : ℕ} (h : x+n<2^w) (a : Bool) :
    RecipeUnaryValueMachine.Within (n*(28*w+17)+1)
        (.ready (List.replicate n ()) (bits w x)) (.done (bits w (x+n))) ∧
    ∃ k≤n*(28*w+17)+2,
      Ticks (TM2.step machine) k (ready a (List.replicate n ()) (bits w x))
        ⟨none,some (flipAfter n a),owned (flipAfter n a) [] (bits w (x+n)) [] []⟩ :=
  ⟨RecipeUnaryValueMachine.input h,encoded_unary h a⟩

end Patience.Orders.Query.RecipeUnaryValueTM2
