module
public import Patience.OrdersRecipeGreedySuffixMachine
public import Patience.OrdersStackBankDrain

/-! # Actual unary-copy phase of source greedy reserve construction
Three real finite stack transitions per word symbol: consume the true
old owner and write each new owner individually. -/
@[expose] public section
namespace Patience.Orders.Query.RecipeUnaryTwinTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

inductive Bank | src | keep | copy
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Unit
abbrev Phase := RecipeUnaryTwinMachine.Phase
abbrev Register := ConditionalTM2.Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Source := RecipeUnaryTwinMachine.Config

def machine : Phase → Stmt
  | .read => .pop .src (fun _ x => x.map (fun _ => false))
      (.goto (fun | none => .done | some _ => .putFirst))
  | .putFirst => .push .keep (fun _ => ()) (.goto (fun _ => .putSecond))
  | .putSecond => .push .copy (fun _ => ()) (.goto (fun _ => .read))
  | .done => .halt

def bank (c : Source) : Bank → List Unit
  | .src => c.input | .keep => c.original | .copy => c.duplicate

def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩
def halted (c : Source) (v : Register) : Cfg := ⟨none,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) :
    RecipeUnaryTwinMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [RecipeUnaryTwinMachine.run,RecipeUnaryTwinMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (RecipeUnaryTwinMachine.step c) r') := by
  rcases c with ⟨p,u,y,z⟩
  cases p
  · cases u with
    | nil =>
      refine ⟨none,?_⟩
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeUnaryTwinMachine.step,Option.some.injEq]
      congr 1;funext k;cases k <;> rfl
    | cons x xs =>
      cases x
      refine ⟨some false,?_⟩
      simp only [active,TM2.step,machine,TM2.stepAux,RecipeUnaryTwinMachine.step,Option.some.injEq]
      congr 1;funext k;cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,RecipeUnaryTwinMachine.step,Option.some.injEq]
    congr 1;funext k;cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,RecipeUnaryTwinMachine.step,Option.some.injEq]
    congr 1;funext k;cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (RecipeUnaryTwinMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (RecipeUnaryTwinMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (RecipeUnaryTwinMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_twin (n : ℕ) (v : Register) :
    ∃ k≤3*n+2, ∃ z, Ticks (TM2.step machine) k (active (RecipeUnaryTwinMachine.start (List.replicate n ())) v)
      (halted ⟨.done,[],List.replicate n (),List.replicate n ()⟩ z) := by
  have e := RecipeUnaryTwinMachine.physical_copy n
  have hd : (RecipeUnaryTwinMachine.run (3*n+1) (RecipeUnaryTwinMachine.start (List.replicate n ()))).pc=.done := by
    rw [e]
  obtain ⟨k,hk,z,hK⟩ := actual_execution _ _ v hd
  rw [e] at hK
  exact ⟨k,hk,z,hK⟩

end Patience.Orders.Query.RecipeUnaryTwinTM2
