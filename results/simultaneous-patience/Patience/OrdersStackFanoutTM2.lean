module
public import Patience.OrdersStackFanoutMachine
public import Patience.OrdersCountedStackCompiler

/-! # Actual generic finite-alphabet restorative one/two-copy fanout. -/
@[expose] public section
namespace Patience.Orders.StackFanoutTM2
open Turing Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

variable {A : Type}
abbrev Source (A : Type) := StackFanoutMachine.Config A
abbrev Phase (A : Type) := StackFanoutMachine.PC A × Bool
abbrev Register (A : Type) := Option A
inductive Bank | source | scratch | copyA | copyB deriving DecidableEq, Repr, Fintype
abbrev Alphabet (A : Type) (_ : Bank) := A
abbrev Cfg (A : Type) := TM2.Cfg (Alphabet A) (Phase A) (Register A)
abbrev Stmt (A : Type) := TM2.Stmt (Alphabet A) (Phase A) (Register A)
def machine : Phase A → Stmt A
  | (.scan,b) => .pop .source (fun _ x => x) (.goto (fun | none => (.restore,b) | some x => (.save x,b)))
  | (.save x,b) => .push .scratch (fun _ => x) (.goto (fun _ => (.scan,b)))
  | (.restore,b) => .pop .scratch (fun _ x => x) (.goto (fun | none => (.done,b) | some x => (.replace x,b)))
  | (.replace x,b) => .push .source (fun _ => x) (.goto (fun _ => (.first x,b)))
  | (.first x,b) => .push .copyA (fun _ => x) (.goto (fun _ => (if b then .second x else .restore,b)))
  | (.second x,b) => .push .copyB (fun _ => x) (.goto (fun _ => (.restore,b)))
  | (.done,_) => .halt
def bank (c : Source A) : Bank → List A
  | .source => c.source | .scratch => c.scratch | .copyA => c.copyA | .copyB => c.copyB
def active (c : Source A) (v : Register A) : Cfg A := ⟨some (c.pc,c.twice),v,bank c⟩
def halted (c : Source A) (v : Register A) : Cfg A := ⟨none,v,bank c⟩

theorem stack_calls (p : Phase A) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,b⟩; cases p <;> first | exact le_rfl | exact Nat.zero_le _

theorem source_still {c : Source A} (h : c.pc=.done) (n : ℕ) : StackFanoutMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [StackFanoutMachine.run,StackFanoutMachine.step,h] using ih

theorem halting (c : Source A) (v : Register A) (h : c.pc=.done) :
    TM2.step machine (active c v)=some (halted c v) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source A) (v : Register A) (h : c.pc≠.done) :
    ∃ v', TM2.step machine (active c v)=some (active (StackFanoutMachine.step c) v') := by
  rcases c with ⟨p,b,x,s,y,z⟩
  cases p <;> try contradiction
  · refine ⟨x.head?,?_⟩
    cases x <;> simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨s.head?,?_⟩
    cases s <;> simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source A) (v : Register A)
    (h : (StackFanoutMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ z, Ticks (TM2.step machine) k (active c v) (halted (StackFanoutMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',e⟩ := step_refines c v hc
      obtain ⟨k,hk,z,t⟩ := ih (StackFanoutMachine.step c) v' h
      exact ⟨k+1,by omega,z,.cons e t⟩

theorem encoded_double (x : List A) (v : Register A) :
    ∃ k≤6*x.length+3, ∃ z, Ticks (TM2.step machine) k
      (active (StackFanoutMachine.start true x) v) (halted ⟨.done,true,x,[],x,x⟩ z) := by
  have e := StackFanoutMachine.fanout_double x
  have h : (StackFanoutMachine.run (6*x.length+2) (StackFanoutMachine.start true x)).pc=.done := by rw [e]
  obtain ⟨k,hk,z,t⟩ := actual_execution _ _ v h
  rw [e] at t
  exact ⟨k,hk,z,t⟩

theorem encoded_single (x : List A) (v : Register A) :
    ∃ k≤5*x.length+3, ∃ z, Ticks (TM2.step machine) k
      (active (StackFanoutMachine.start false x) v) (halted ⟨.done,false,x,[],x,[]⟩ z) := by
  have e := StackFanoutMachine.fanout_single x
  have h : (StackFanoutMachine.run (5*x.length+2) (StackFanoutMachine.start false x)).pc=.done := by rw [e]
  obtain ⟨k,hk,z,t⟩ := actual_execution _ _ v h
  rw [e] at t
  exact ⟨k,hk,z,t⟩

noncomputable instance phaseFintype [Finite A] : Fintype (Phase A) := Fintype.ofFinite _

end Patience.Orders.StackFanoutTM2
