module
public import Patience.OrdersFactorEvalTM2
public import Patience.OrdersEvalDrainTM2

/-! # Charged physical retirement of the full factor evaluator.
The actual computed Boolean is preserved in its single output owner. Every
other bank, including decoder trit owners, unary copies and field output,
is physically popped by a fixed finite inventory. The semantic source
retirement endpoint is exact; the drain order need not match the staged one. -/
@[expose] public section
namespace Patience.Orders.Query.FactorAnswerCleanTM2
open Turing Patience.Orders.Binary Patience.Orders.FieldSearch Patience.Orders
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls Bounded)
abbrev Bank := FactorEvalTM2.Bank
abbrev Alphabet := FactorEvalTM2.Alphabet
abbrev Register := FactorEvalTM2.Register
abbrev Stacks := ∀ b,List (Alphabet b)
noncomputable def inventory : List Bank := (Finset.univ.filter (fun b : Bank => b≠.out)).toList
abbrev Phase := EvalDrainTM2.Phase (L:=FactorEvalTM2.Phase) inventory
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def isEnd : FactorEvalTM2.Phase → Bool | .done => true | _ => false
noncomputable def machine : Phase → Stmt :=
  EvalDrainTM2.machine inventory (.inr (.inr false)) isEnd FactorEvalTM2.machine
noncomputable def finish : Phase := .inr ⟨inventory.length,by omega⟩
def input (f : Factor) (x y : List Bool) (v : FactorDispatchInputsTM2.Register) : Cfg :=
  let s := FactorEvalTM2.start (FactorDispatchMachine.tag f) (FactorDispatchMachine.degree f) x y v
  ⟨some (.inl (.prep (.route (FactorDispatchMachine.tag f)))),s.var,s.stk⟩
noncomputable def evalPrice (w : ℕ) : Factor → ℕ
  | .two | .thirtySix => 2*w+6
  | .paley j => FactorEvalTM2.paleyPrice w (2*j+1)
noncomputable def price (w : ℕ) (f : Factor) : ℕ :=
  evalPrice w f+1+inventory.length*(max w (FactorDispatchMachine.degree f).length+4*evalPrice w f+1)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  have h := EvalDrainTM2.stack_calls inventory (Sum.inr (Sum.inr false) : FactorDispatchInputsTM2.Register ⊕ (FullFieldCleanTM2.Register ⊕ Bool)) isEnd FactorEvalTM2.machine 4 FactorEvalTM2.stack_calls p
  exact h.trans (by decide)

theorem member_inventory (b : Bank) : b∈inventory ↔ b≠.out := by simp [inventory]

theorem initial_bound (w : ℕ) (f : Factor) (i j : ℕ) (v : FactorDispatchInputsTM2.Register) :
    Bounded (FactorEvalTM2.start (FactorDispatchMachine.tag f) (FactorDispatchMachine.degree f) (bits w i) (bits w j) v).stk
      (max w (FactorDispatchMachine.degree f).length) := by
  intro b
  cases b with
  | prep b => cases b <;> first | exact Nat.zero_le _ | exact Nat.le_max_right _ _ | (change (bits w _).length≤_;rw [bits_length];exact Nat.le_max_left _ _)
  | field b => exact Nat.zero_le _
  | out => exact Nat.zero_le _

theorem actual_eval {w : ℕ} (hw : 3<2^w) (f : Factor) (i j : Fin (size f))
    (hi : i.val<2^w) (hj : j.val<2^w) (v : FactorDispatchInputsTM2.Register) :
    ∃ k≤evalPrice w f, ∃ z s,
      Ticks (TM2.step FactorEvalTM2.machine) k
        (FactorEvalTM2.start (FactorDispatchMachine.tag f) (FactorDispatchMachine.degree f) (bits w i.val) (bits w j.val) v)
        ⟨some .done,z,s⟩ ∧ s .out=[factorBit f i j] := by
  cases f with
  | two => exact FactorEvalTM2.encoded_fixed .two i j hi hj [] v
  | thirtySix => exact FactorEvalTM2.encoded_fixed .thirtySix i j hi hj [] v
  | paley t => exact FactorEvalTM2.encoded_paley hw t i j hi hj v

theorem encoded_clean {w : ℕ} (hw : 3<2^w) (f : Factor) (i j : Fin (size f))
    (hi : i.val<2^w) (hj : j.val<2^w) (v : FactorDispatchInputsTM2.Register) :
    ∃ k≤price w f, ∃ z s,
      Ticks (TM2.step machine) k (input f (bits w i.val) (bits w j.val) v) ⟨some finish,z,s⟩ ∧
      s .out=[factorBit f i j] ∧ ∀ b,b≠.out → s b=[] := by
  let a := FactorEvalTM2.start (FactorDispatchMachine.tag f) (FactorDispatchMachine.degree f) (bits w i.val) (bits w j.val) v
  obtain ⟨k,hk,z,s,e,ho⟩ := actual_eval hw f i j hi hj v
  obtain ⟨l,hl,z',t,g,hB,hEmpty,hFrame⟩ := EvalDrainTM2.eval_drain inventory (.inr (.inr false)) isEnd FactorEvalTM2.machine
    (by intro p h;cases p <;> first | rfl | cases h) a ⟨some .done,z,s⟩
    (.prep (.route (FactorDispatchMachine.tag f))) .done rfl rfl rfl e
    (max w (FactorDispatchMachine.degree f).length) 4 (initial_bound w f i.val j.val v) FactorEvalTM2.stack_calls
  refine ⟨l,?_,z',t,g,(hFrame .out (by simp [member_inventory])).trans ho,?_⟩
  · unfold price
    rw [Nat.mul_comm k 4] at hl
    exact hl.trans (by gcongr)
  · intro b hb
    exact hEmpty b ((member_inventory b).mpr hb)

end Patience.Orders.Query.FactorAnswerCleanTM2
