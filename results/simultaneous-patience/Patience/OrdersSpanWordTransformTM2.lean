module
public import Patience.OrdersRecipeLengthTM2
public import Patience.OrdersSpanWordTransformMachine

/-! # Literal source width-preserving constant and mask transformation
Real primitive stack instructions, finite five-bit literal or Boolean
mask in control, and exact preservation of the original word. -/
@[expose] public section
namespace Patience.Orders.Query.SpanWordTransformTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := SpanWordTransformMachine.Config
abbrev Phase := SpanWordTransformMachine.Phase
abbrev Register := RecipeLengthTM2.Register

inductive Bank | src | save | rev | out
deriving DecidableEq, Repr, Fintype

abbrev Alphabet (_ : Bank) := Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)

def machine : Phase → Stmt
  | .take m => .pop .src (fun _ x => x) (.goto (fun
      | none => .restore
      | some x => .save m x))
  | .save m x => .push .save (fun _ => x) (jump (.write m x))
  | .write m x =>
    .push .rev (fun _ => SpanWordTransformMachine.digit m x) (jump (.take (SpanWordTransformMachine.next m)))
  | .restore => .pop .save (fun _ x => x) (.goto (fun
      | none => .reverse
      | some x => .put x))
  | .put x => .push .src (fun _ => x) (jump .restore)
  | .reverse => .pop .rev (fun _ x => x) (.goto (fun
      | none => .done
      | some x => .output x))
  | .output x => .push .out (fun _ => x) (jump .reverse)
  | .done => .halt

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .src => c.src
  | .save => c.save
  | .rev => c.rev
  | .out => c.out

def active (c : Source) (r : Register) : Cfg := ⟨some c.pc,r,bank c⟩
def halted (c : Source) (r : Register) : Cfg := ⟨none,r,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : SpanWordTransformMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SpanWordTransformMachine.run,SpanWordTransformMachine.step,h] using ih

theorem halting (c : Source) (r : Register) (h : c.pc=.done) :
    TM2.step machine (active c r)=some (halted c r) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (r : Register) (h : c.pc≠.done) :
    ∃ r', TM2.step machine (active c r)=some (active (SpanWordTransformMachine.step c) r') := by
  rcases c with ⟨p,s,t,a,o⟩
  cases p
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,TM2.stepAux,SpanWordTransformMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SpanWordTransformMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SpanWordTransformMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨t.head?,?_⟩
    cases t <;> simp only [active,TM2.step,machine,TM2.stepAux,SpanWordTransformMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SpanWordTransformMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,TM2.stepAux,SpanWordTransformMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨r,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SpanWordTransformMachine.step,Option.some.injEq]
    congr
    funext k; cases k <;> rfl
  · exact False.elim (h rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (SpanWordTransformMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (SpanWordTransformMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (SpanWordTransformMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_transform (m : SpanWordTransformMachine.Mode) (xs : List Bool) (v : Register) :
    ∃ k≤SpanWordTransformMachine.price xs.length+1, ∃ z,
      Ticks (TM2.step machine) k (active (SpanWordTransformMachine.start m xs) v)
        (halted ⟨.done,xs,[],[],SpanWordTransformMachine.word m xs⟩ z) := by
  have h := SpanWordTransformMachine.input m xs
  have hp : (SpanWordTransformMachine.run (SpanWordTransformMachine.price xs.length)
      (SpanWordTransformMachine.start m xs)).pc=.done := by rw [h]
  obtain ⟨k,hk,z,ht⟩ := actual_execution _ (SpanWordTransformMachine.start m xs) v hp
  rw [h] at ht
  exact ⟨k,hk,z,ht⟩

theorem encoded_literal (m : Fin 32) (xs : List Bool) (v : Register) :
    ∃ k≤7*xs.length+4, ∃ z,
      Ticks (TM2.step machine) k (active (SpanWordTransformMachine.start (.literal m) xs) v)
        (halted ⟨.done,xs,[],[],bits xs.length m.val⟩ z) := by
  obtain ⟨k,hk,z,h⟩ := encoded_transform (.literal m) xs v
  rw [SpanWordTransformMachine.word_literal] at h
  exact ⟨k,hk,z,h⟩

end Patience.Orders.Query.SpanWordTransformTM2
