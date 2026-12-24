module
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersCountedStackCompiler
public import Patience.OrdersRecipeReserveReturnStack

/-! # Original reserve continuation stack on standard finite stacks

The literal marker and bits share one finite ternary alphabet. Pop reads
only a cell and removes it before recording its bit in finite control. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeReserveReturnTM2
open Turing Patience.Orders.Binary RecipeReserveReturnStack
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := RecipeReserveReturnStack.Config
abbrev Register := RecipeLengthTM2.Register

inductive Bank | word | stack
deriving DecidableEq, Repr, Fintype

abbrev Alphabet : Bank → Type
  | .word => Bool
  | .stack => Option Bool

instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .word => inferInstanceAs (Fintype Bool)
  | .stack => inferInstanceAs (Fintype (Option Bool))

abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .mark => .push .stack (fun _ => none) (jump .readInput)
  | .readInput => .pop .word (fun _ x => x)
      (.goto (fun | none => .done | some b => .pushBit b))
  | .pushBit b => .push .stack (fun _ => some b) (jump .readInput)
  | .readStack => .pop .stack (fun _ x => x.join)
      (.goto (fun | none => .done | some b => .outputBit b))
  | .outputBit b => .push .word (fun _ => b) (jump .readStack)
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .word => c.word
  | .stack => c.stack

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) :
    RecipeReserveReturnStack.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeReserveReturnStack.run,RecipeReserveReturnStack.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipeReserveReturnStack.step c) r') := by
  rcases c with ⟨p,w,s⟩
  cases p
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeReserveReturnStack.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨w.head?,?_⟩
    cases w <;> simp only [active,TM2.step,machine,TM2.stepAux,RecipeReserveReturnStack.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeReserveReturnStack.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?.join,?_⟩
    cases s with
    | nil =>
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeReserveReturnStack.step,Option.some.injEq]
      congr 1; funext k; cases k <;> rfl
    | cons x xs =>
      cases x <;> simp only [active,TM2.step,machine,TM2.stepAux,RecipeReserveReturnStack.step,Option.some.injEq]
      all_goals congr
      all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,RecipeReserveReturnStack.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipeReserveReturnStack.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v)
      (halted (RecipeReserveReturnStack.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (RecipeReserveReturnStack.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_push (x : Word) (s : Stack) (v : Register) :
    ∃ k≤2*x.length+3, ∃ z, Ticks (TM2.step machine) k (active ⟨.mark,x,s⟩ v)
      (halted ⟨.done,[],frame x s⟩ z) := by
  have e := physical_push x s
  have h : (RecipeReserveReturnStack.run (2*x.length+2) ⟨.mark,x,s⟩).pc=.done := by rw [e]
  obtain ⟨k,hk,z,hK⟩ := actual_execution _ _ v h
  rw [e] at hK
  exact ⟨k,hk,z,hK⟩

theorem encoded_pop (x : Word) (s : Stack) (v : Register) :
    ∃ k≤2*x.length+2, ∃ z, Ticks (TM2.step machine) k (active ⟨.readStack,[],frame x s⟩ v)
      (halted ⟨.done,x,s⟩ z) := by
  have e := physical_pop x s
  have h : (RecipeReserveReturnStack.run (2*x.length+1) ⟨.readStack,[],frame x s⟩).pc=.done := by rw [e]
  obtain ⟨k,hk,z,hK⟩ := actual_execution _ _ v h
  rw [e] at hK
  exact ⟨k,hk,z,hK⟩

end Patience.Orders.Query.RecipeReserveReturnTM2
