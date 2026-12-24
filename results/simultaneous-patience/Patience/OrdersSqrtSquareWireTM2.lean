module
public import Patience.OrdersRecipeLengthTM2

/-! # Original reverse-copy and restore subroutine as a standard stack program
The three real bit banks contain the original word, a saved pass, and its
reversed copy. Standard finite auxiliary register holds at most one bit. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtSquareWireTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := SqrtSquareWireMachine.Config
abbrev Phase := SqrtSquareWireMachine.Phase
abbrev Register := RecipeLengthTM2.Register

inductive Bank | source | saved | reverse
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .read => .pop .source (fun _ x => x) (.goto (fun
      | none => .restore
      | some x => .save x))
  | .save x => .push .saved (fun _ => x) (jump (.emit x))
  | .emit x => .push .reverse (fun _ => x) (jump .read)
  | .restore => .pop .saved (fun _ x => x) (.goto (fun
      | none => .done
      | some x => .put x))
  | .put x => .push .source (fun _ => x) (jump .restore)
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .source => c.src
  | .saved => c.saved
  | .reverse => c.rev

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (q : Phase) : stackCalls (machine q)≤1 := by
  cases q <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : SqrtSquareWireMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SqrtSquareWireMachine.run,SqrtSquareWireMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (SqrtSquareWireMachine.step c) r') := by
  rcases c with ⟨p,i,s,o⟩
  cases p
  · refine ⟨i.head?,?_⟩
    cases i <;> simp only [active,TM2.step,machine,TM2.stepAux,SqrtSquareWireMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtSquareWireMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtSquareWireMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,TM2.stepAux,SqrtSquareWireMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtSquareWireMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (SqrtSquareWireMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (SqrtSquareWireMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (SqrtSquareWireMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_wire (xs : List Bool) (v : Register) :
    ∃ n≤5*xs.length+3, ∃ z,
      Ticks (TM2.step machine) n (active (SqrtSquareWireMachine.start xs) v)
        (halted ⟨.done,xs,[],xs.reverse⟩ z) := by
  have h := SqrtSquareWireMachine.physical_square_wires xs
  have hd : (SqrtSquareWireMachine.run (SqrtSquareWireMachine.price xs.length)
      (SqrtSquareWireMachine.start xs)).pc=.done := by rw [h]
  obtain ⟨n,hn,z,ht⟩ := actual_execution _ (SqrtSquareWireMachine.start xs) v hd
  rw [h] at ht
  exact ⟨n,hn,z,ht⟩

end Patience.Orders.Query.SqrtSquareWireTM2
