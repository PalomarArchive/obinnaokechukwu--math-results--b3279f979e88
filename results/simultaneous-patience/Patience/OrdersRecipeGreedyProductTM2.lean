module
public import Patience.OrdersSqrtSquareWireTM2
public import Patience.OrdersMultiplicationTM2
public import Patience.OrdersRecipeGreedyTrialArithmetic

/-! # Real stored-word product used by the source greedy trial

Wire and physically reverse the left operand, then consume the
reversal as the actual schoolbook multiplier. Both original operands
remain owned; no fictitious precomputed reversed word is used. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeGreedyProductTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | left | right | wireSave | rev | out | mulSave | packet | inner (k : AdditionTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := MultiplicationTM2.Register
abbrev Stacks := Bank → List Bool

inductive Phase | wire (q : SqrtSquareWireTM2.Phase) | mul (q : MultiplicationTM2.Phase) | done
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def wireSlot : SqrtSquareWireTM2.Bank → Bank
  | .source => .left | .saved => .wireSave | .reverse => .rev

def mulSlot : MultiplicationTM2.Bank → Bank
  | .multiplier => .rev | .factor => .right | .accumulator => .out
  | .saved => .mulSave | .packet => .packet | .inner k => .inner k

def wireLayout : Layout SqrtSquareWireTM2.Alphabet Alphabet :=
  ⟨⟨wireSlot,by intro x y h; cases x <;> cases y <;> simp_all [wireSlot]⟩,fun _ => Equiv.refl Bool⟩
def mulLayout : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨mulSlot,by intro x y h; cases x <;> cases y <;> simp_all [mulSlot]⟩,fun _ => Equiv.refl Bool⟩

def machine : Phase → Stmt
  | .wire q => relocate wireLayout Phase.wire (fun _ => .mul (.initRead,.done)) (SqrtSquareWireTM2.machine q)
  | .mul q => relocate mulLayout Phase.mul (fun _ => .done) (MultiplicationTM2.machine q)
  | .done => .halt

def owned (left right out : List Bool) : Stacks
  | .left => left | .right => right | .out => out | _ => []

def input (a b : List Bool) (v : Register) : Cfg := ⟨some (.wire .read),v,owned a b []⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p with
  | wire q => rw [machine,relocate_calls]; exact SqrtSquareWireTM2.stack_calls q
  | mul q => rw [machine,relocate_calls]; exact MultiplicationTM2.stack_calls q
  | done => exact Nat.zero_le _

private theorem wireView (s : Stacks) (k : SqrtSquareWireTM2.Bank) :
    project wireLayout s k=s (wireSlot k) := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)
private theorem mulView (s : Stacks) (k : MultiplicationTM2.Bank) :
    project mulLayout s k=s (mulSlot k) := by
  cases k <;> (change List.map id _=_; rw [List.map_id_fun];rfl)

def price (w : ℕ) := 20*w^2+22*w+8

theorem encoded_product {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) (h : a*b<2^w) (v : Register) :
    ∃ n≤price w, ∃ z, Ticks (TM2.step machine) n (input (bits w a) (bits w b) v)
      ⟨none,z,owned (bits w a) (bits w b) (bits w (a*b))⟩ := by
  let A := bits w a
  let B := bits w b
  let out := bits w (a*b)
  obtain ⟨j,hj,u,hJ⟩ := SqrtSquareWireTM2.encoded_wire A v
  have R0 : Related wireLayout Phase.wire (fun _ => .mul (.initRead,.done))
      (SqrtSquareWireTM2.active (SqrtSquareWireMachine.start A) v) (input A B v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [wireView];cases k <;> rfl
  obtain ⟨s,S,SP,SF⟩ := halt_to_next wireLayout Phase.wire (fun _ => .mul (.initRead,.done))
    SqrtSquareWireTM2.machine machine (fun _ => rfl) hJ R0
  have l : s .left=A := by have z := congrFun SP SqrtSquareWireTM2.Bank.source; rwa [wireView] at z
  have r : s .right=B := SF _ (by intro k;cases k <;> decide)
  have rev : s .rev=A.reverse := by have z := congrFun SP SqrtSquareWireTM2.Bank.reverse; rwa [wireView] at z
  have save : s .wireSave=[] := by have z := congrFun SP SqrtSquareWireTM2.Bank.saved; rwa [wireView] at z
  obtain ⟨k,hk,z,hK⟩ := MultiplicationTM2.encoded_product w a b ha hb h u
  have R1 : Related mulLayout Phase.mul (fun _ => .done)
      (MultiplicationTM2.active (MultiplicationMachine.start A.reverse B) u)
      (⟨some (.mul (.initRead,.done)),u,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k; rw [mulView]
    cases k with
    | multiplier => exact rev
    | factor => exact r
    | inner k => cases k <;> exact SF _ (by intro j;cases j <;> decide)
    | _ => exact SF _ (by intro j;cases j <;> decide)
  obtain ⟨f,F,FP,FF⟩ := halt_to_next mulLayout Phase.mul (fun _ => .done)
    MultiplicationTM2.machine machine (fun _ => rfl) hK R1
  have eq : f=owned A B out := by
    funext j
    cases j with
    | left => exact (FF _ (by intro k;cases k <;> decide +revert)).trans l
    | wireSave => exact (FF _ (by intro k;cases k <;> decide +revert)).trans save
    | right => have e := congrFun FP MultiplicationTM2.Bank.factor; rwa [mulView] at e
    | out => have e := congrFun FP MultiplicationTM2.Bank.accumulator; rwa [mulView] at e
    | rev => have e := congrFun FP MultiplicationTM2.Bank.multiplier; rwa [mulView] at e
    | mulSave => have e := congrFun FP MultiplicationTM2.Bank.saved; rwa [mulView] at e
    | packet => have e := congrFun FP MultiplicationTM2.Bank.packet; rwa [mulView] at e
    | inner j =>
      have e := congrFun FP (MultiplicationTM2.Bank.inner j)
      rw [mulView] at e
      cases j <;> exact e
  rw [eq] at F
  have stop : Ticks (TM2.step machine) 1 ⟨some .done,z,owned A B out⟩ ⟨none,z,owned A B out⟩ :=
    ticks_one rfl
  refine ⟨_,?_,z,ticks_join (ticks_join S F) stop⟩
  simp only [A,bits_length] at hj
  unfold price
  omega

end Patience.Orders.Query.RecipeGreedyProductTM2
