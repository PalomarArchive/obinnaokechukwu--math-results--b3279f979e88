module
public import Patience.OrdersPreparedTapeCopiesMachine
public import Patience.OrdersCountedStackCompiler

/-! # Literal prepared factor tape three-way copy
The input tape is consumed; three independent output tapes restore the
original symbol order. The finite register holds at most one source symbol. -/
@[expose] public section
namespace Patience.Orders.Query.PreparedTapeCopiesTM2
open Turing Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Source := PreparedTapeCopiesMachine.Config
abbrev Phase := PreparedTapeCopiesMachine.Phase
abbrev Symbol := PreparedTapeCopiesMachine.Symbol
abbrev Lane := PreparedTapeCopiesMachine.Lane
abbrev Register := Option Symbol
inductive Bank | original | saved (k : Lane) | output (k : Lane)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Symbol
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def jump (p : Phase) : Stmt := .goto (fun _ => p)
def machine : Phase → Stmt
  | .scan => .pop .original (fun _ x => x) (.goto (fun | none => .reverse .a | some x => .writeA x))
  | .writeA x => .push (.saved .a) (fun _ => x) (jump (.writeB x))
  | .writeB x => .push (.saved .b) (fun _ => x) (jump (.writeC x))
  | .writeC x => .push (.saved .c) (fun _ => x) (jump .scan)
  | .reverse k => .pop (.saved k) (fun _ x => x) (.goto (fun | none => PreparedTapeCopiesMachine.nextLane k | some x => .put k x))
  | .put k x => .push (.output k) (fun _ => x) (jump (.reverse k))
  | .done => .halt
def bank (c : Source) : Bank → List Symbol
  | .original => c.original | .saved k => c.save.get k | .output k => c.out.get k
def active (c : Source) (v : Register) : Cfg := ⟨some c.phase,v,bank c⟩
def halted (c : Source) (v : Register) : Cfg := ⟨none,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source} (h : c.phase=.done) (n : ℕ) : PreparedTapeCopiesMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [PreparedTapeCopiesMachine.run,PreparedTapeCopiesMachine.step,h] using ih

theorem halting (c : Source) (v : Register) (h : c.phase=.done) :
    TM2.step machine (active c v)=some (halted c v) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (v : Register) (h : c.phase≠.done) :
    ∃ v', TM2.step machine (active c v)=some (active (PreparedTapeCopiesMachine.step c) v') := by
  rcases c with ⟨p,x,s,o⟩
  cases p <;> try contradiction
  · refine ⟨x.head?,?_⟩
    cases x <;> simp only [active,TM2.step,machine,TM2.stepAux,PreparedTapeCopiesMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,PreparedTapeCopiesMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,PreparedTapeCopiesMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,PreparedTapeCopiesMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · rename_i k
    rcases s with ⟨a,b,d⟩
    cases k
    · refine ⟨a.head?,?_⟩
      cases a <;> simp only [active,TM2.step,machine,TM2.stepAux,PreparedTapeCopiesMachine.step,PreparedTapeCopiesMachine.Banks.get,Option.some.injEq]
      all_goals congr
      all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
    · refine ⟨b.head?,?_⟩
      cases b <;> simp only [active,TM2.step,machine,TM2.stepAux,PreparedTapeCopiesMachine.step,PreparedTapeCopiesMachine.Banks.get,Option.some.injEq]
      all_goals congr
      all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
    · refine ⟨d.head?,?_⟩
      cases d <;> simp only [active,TM2.step,machine,TM2.stepAux,PreparedTapeCopiesMachine.step,PreparedTapeCopiesMachine.Banks.get,Option.some.injEq]
      all_goals congr
      all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)
  · rename_i k x'
    refine ⟨v,?_⟩
    cases k <;> simp only [active,TM2.step,machine,jump,TM2.stepAux,PreparedTapeCopiesMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl)

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (PreparedTapeCopiesMachine.run n c).phase=.done) :
    ∃ k≤n+1, ∃ z,Ticks (TM2.step machine) k (active c v) (halted (PreparedTapeCopiesMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.phase=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (PreparedTapeCopiesMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_three (s : List Symbol) (v : Register) :
    ∃ k≤10*s.length+5, ∃ z, Ticks (TM2.step machine) k
      (active (PreparedTapeCopiesMachine.start s) v)
      (halted ⟨.done,[],PreparedTapeCopiesMachine.Banks.empty,⟨s,s,s⟩⟩ z) := by
  have e := PreparedTapeCopiesMachine.physical_three s
  have h : (PreparedTapeCopiesMachine.run (PreparedTapeCopiesMachine.price s.length) (PreparedTapeCopiesMachine.start s)).phase=.done := by rw [e]
  obtain ⟨k,hk,z,t⟩ := actual_execution _ _ v h
  rw [e] at t
  exact ⟨k,hk,z,t⟩

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite _
noncomputable instance symbolFintype : Fintype Symbol := Fintype.ofFinite _

end Patience.Orders.Query.PreparedTapeCopiesTM2
