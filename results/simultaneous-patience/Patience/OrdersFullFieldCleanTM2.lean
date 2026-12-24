module
public import Patience.OrdersFullFieldInputBound
public import Patience.OrdersEvalDrainTM2

/-! FullField's actual standard evaluator followed by an alternative fixed
inventory physical cleanup order. The source's semantic cleanup outcome
is exact: every owned scratch bank is empty, both external operand
owners and the computed Boolean are untouched. The controller does not
claim the original staged drain order. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.FullFieldCleanTM2
open Turing Function Patience.Orders
open Patience.Orders.Binary ConditionalTM2 CountedStackCompiler
abbrev Bank := FullFieldTM2.Bank
abbrev Alphabet := FullFieldTM2.Alphabet
abbrev Register := FullFieldTM2.Register
abbrev Stacks := FullFieldTM2.Stacks
noncomputable def inventory : List Bank := (Finset.univ.filter (fun b : Bank =>
  b≠FullFieldTM2.leftBank ∧ b≠FullFieldTM2.rightBank ∧ b≠FullFieldTM2.Bank.out)).toList
abbrev Phase := EvalDrainTM2.Phase (L:=FullFieldTM2.Phase) inventory
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def isEnd (p : FullFieldTM2.Phase) : Bool := decide (p.1=.done)
noncomputable def machine : Phase → Stmt :=
  EvalDrainTM2.machine inventory (0:K) isEnd FullFieldTM2.machine
noncomputable def finish : Phase := .inr ⟨inventory.length,by omega⟩
def input (degree : List Unit) (x y : Option (List K)) (v : Register) : Cfg :=
  let c := FullFieldMachine.start degree x y
  ⟨some (.inl (FullFieldMachine.control c)),v,FullFieldTM2.bank c⟩
noncomputable def price (a : ℕ) := FullFieldMachine.fieldPrice a+1+
  inventory.length*(a+4*FullFieldMachine.fieldPrice a+1)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 :=
  EvalDrainTM2.stack_calls inventory (0:K) isEnd FullFieldTM2.machine 4 FullFieldTM2.stack_calls p

theorem member_inventory (b : Bank) :
    b∈inventory ↔ b≠FullFieldTM2.leftBank ∧ b≠FullFieldTM2.rightBank ∧ b≠FullFieldTM2.Bank.out := by
  simp [inventory]

private theorem end_halt (p : FullFieldTM2.Phase) (h : isEnd p=true) : FullFieldTM2.machine p=.halt := by
  rcases p with ⟨p,x,y,m,e,d,s⟩
  simp [isEnd] at h
  subst p; rfl

/-- Exact field Boolean followed by actual physical all-owned-bank
cleanup. The only size premise is the initial actual stack-length
bound; the canonical encoded input discharges it separately. -/
theorem encoded_clean_bound (a : ℕ) (x y : Option (Word a)) (v : Register)
    (hB : Bounded (FullFieldTM2.input (List.replicate a ()) (x.map TernaryIterator.encode)
      (y.map TernaryIterator.encode) v).stk a) :
    let xs := x.map TernaryIterator.encode
    let ys := y.map TernaryIterator.encode
    ∃ k≤price a, ∃ z : Register, ∃ s : Stacks,
      Ticks (TM2.step machine) k (input (List.replicate a ()) xs ys v)
        ⟨some finish,z,s⟩ ∧
      s FullFieldTM2.leftBank=xs.getD [] ∧ s FullFieldTM2.rightBank=ys.getD [] ∧
      s .out=[(Gates.fullField a x y).1] ∧
      (∀ b, b≠FullFieldTM2.leftBank → b≠FullFieldTM2.rightBank → b≠FullFieldTM2.Bank.out → s b=[]) := by
  dsimp only
  let xs := x.map TernaryIterator.encode
  let ys := y.map TernaryIterator.encode
  let c := FullFieldMachine.start (List.replicate a ()) xs ys
  obtain ⟨t,ht,r,d,hD,hAns⟩ := FullFieldTM2.encoded_fullField a x y v
  obtain ⟨hd,hout,hleft,hright⟩ := hAns
  have he : isEnd (FullFieldMachine.control d)=true := by simp [isEnd,FullFieldMachine.control,hd]
  obtain ⟨k,hk,z,s,hS,hBound,hEmpty,hFrame⟩ := EvalDrainTM2.eval_drain inventory (0:K) isEnd FullFieldTM2.machine
    (fun p h=>end_halt p h) (FullFieldTM2.active c v) (FullFieldTM2.active d r)
    (FullFieldMachine.control c) (FullFieldMachine.control d) rfl rfl he hD a 4 hB FullFieldTM2.stack_calls
  refine ⟨k,?_,z,s,hS,?_,?_,?_,?_⟩
  · rw [Nat.mul_comm t 4] at hk
    apply hk.trans
    unfold price
    gcongr
  · have h := hFrame FullFieldTM2.leftBank (by simp [member_inventory])
    exact h.trans hleft
  · have h := hFrame FullFieldTM2.rightBank (by simp [member_inventory])
    exact h.trans hright
  · have h := hFrame FullFieldTM2.Bank.out (by simp [member_inventory])
    exact h.trans hout
  · intro b h1 h2 h3
    exact hEmpty b ((member_inventory b).mpr ⟨h1,h2,h3⟩)

/-- Unconditional exact canonical field query including the actual
physical cleanup, with no bounded-input premise left to the caller. -/
theorem encoded_clean (a : ℕ) (x y : Option (Word a)) (v : Register) :
    let xs := x.map TernaryIterator.encode
    let ys := y.map TernaryIterator.encode
    ∃ k≤price a, ∃ z : Register, ∃ s : Stacks,
      Ticks (TM2.step machine) k (input (List.replicate a ()) xs ys v)
        ⟨some finish,z,s⟩ ∧
      s FullFieldTM2.leftBank=xs.getD [] ∧ s FullFieldTM2.rightBank=ys.getD [] ∧
      s .out=[(Gates.fullField a x y).1] ∧
      (∀ b, b≠FullFieldTM2.leftBank → b≠FullFieldTM2.rightBank → b≠FullFieldTM2.Bank.out → s b=[]) :=
  encoded_clean_bound a x y v (FullFieldTM2.initial_bound a x y v)

end Patience.Orders.FieldSearch.FullFieldCleanTM2
