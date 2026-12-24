module
public import Patience.OrdersRecipeDigitReadTM2
public import Patience.OrdersRecipeTwoPrefixRecordsMachine

/-! # Actual finite standard selected-digit reversal
Each input digit is read and popped by the bounded standard reader,
then pushed to the reversed owner. Other banks remain untouched. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeDigitReverseTM2
open Turing Function Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := RecipeDigitReverseMachine.Config
abbrev Phase := RecipeDigitReverseMachine.Phase
abbrev Register := ConditionalTM2.Register
inductive Bank | input | output
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Fin 13
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def machine : Phase → Stmt
  | .read => RecipeDigitReadTM2.read .input (Equiv.refl _) RecipeDigitReverseMachine.Phase.push .done
  | .push m => .push .output (fun _ => m) (.goto fun _ => .read)
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .input => c.input
  | .output => c.output

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤14 := by
  cases p with
  | read => exact RecipeDigitReadTM2.read_calls _ _ _ _
  | push m => exact Nat.le_succ_of_le (by decide : 1≤13)
  | done => exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) :
    RecipeDigitReverseMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeDigitReverseMachine.run,RecipeDigitReverseMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipeDigitReverseMachine.step c) r') := by
  rcases c with ⟨p,d,out⟩
  cases p with
  | read =>
    refine ⟨none,?_⟩
    cases d with
    | nil =>
      rw [show TM2.step machine (active ⟨.read,[],out⟩ r)=
        some (TM2.stepAux (machine .read) r (bank ⟨.read,[],out⟩)) from rfl,machine,
        RecipeDigitReadTM2.read_empty Bank.input (Equiv.refl (Fin 13)) RecipeDigitReverseMachine.Phase.push .done r (bank ⟨.read,[],out⟩) rfl]
      rfl
    | cons x xs =>
      rw [show TM2.step machine (active ⟨.read,x::xs,out⟩ r)=
        some (TM2.stepAux (machine .read) r (bank ⟨.read,x::xs,out⟩)) from rfl,machine,
        RecipeDigitReadTM2.read_found Bank.input (Equiv.refl (Fin 13)) RecipeDigitReverseMachine.Phase.push .done r (bank ⟨.read,x::xs,out⟩) x xs rfl]
      congr 2; funext k; cases k <;> rfl
  | push m =>
    refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,RecipeDigitReverseMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  | done => exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipeDigitReverseMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v)
      (halted (RecipeDigitReverseMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · rw [source_still hc (n+1)]
      exact ⟨1,by omega,v,ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (RecipeDigitReverseMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_reverse (d out : List (Fin 13)) (v : Register) :
    ∃ n≤2*d.length+2, ∃ z, Ticks (TM2.step machine) n (active ⟨.read,d,out⟩ v)
      (halted ⟨.done,[],d.reverse++out⟩ z) := by
  have h := RecipeDigitReverseMachine.physical_reverse d out
  have hd : (RecipeDigitReverseMachine.run (2*d.length+1) ⟨.read,d,out⟩).pc=.done := by rw [h]
  obtain ⟨n,hn,z,ht⟩ := actual_execution _ _ v hd
  rw [h] at ht
  exact ⟨n,by omega,z,ht⟩

end Patience.Orders.Query.RecipeDigitReverseTM2
