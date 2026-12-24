module
public import Patience.OrdersSqrtInitMachine
public import Patience.OrdersRecipeLengthTM2

/-! # Standard square-root initializer
Every raw bit is consumed once, and physically restored into a padded
radicand. A real peek of the remaining raw stack decides the final low
hot marker. The loop counter uses an actual unary Unit alphabet. -/
@[expose] public section
namespace Patience.Orders.Query.SqrtInitTM2
open Turing Function Patience.Orders.Binary
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := SqrtInitMachine.Config
abbrev Phase := SqrtInitMachine.Phase
abbrev Register := RecipeLengthTM2.Register
inductive Bank | raw | revA | revHot | arg | hot | root | todo
deriving DecidableEq, Repr, Fintype
def Alphabet : Bank → Type | .todo => Unit | _ => Bool

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _ => p)
def machine : Phase → Stmt
  | .take => .pop .raw (fun _ x => x) (.goto (fun | none => .finalA | some b => .save b))
  | .save b => .push .revA (fun _ => b) (jump .lowHot)
  | .lowHot => .peek .raw (fun _ x => x) (.push .revHot (fun v => v.isNone) (jump .padA))
  | .padA => .push .arg (fun _ => false) (jump .padHot)
  | .padHot => .push .hot (fun _ => false) (jump .padR1)
  | .padR1 => .push .root (fun _ => false) (jump .padR2)
  | .padR2 => .push .root (fun _ => false) (jump .count)
  | .count => .push .todo (fun _ => ()) (jump .take)
  | .finalA => .push .arg (fun _ => false) (jump .finalHot)
  | .finalHot => .push .hot (fun _ => false) (jump .finalR)
  | .finalR => .push .root (fun _ => false) (jump .restoreA)
  | .restoreA => .pop .revA (fun _ x => x) (.goto (fun | none => .restoreHot | some b => .putA b))
  | .putA b => .push .arg (fun _ => b) (jump .restoreA)
  | .restoreHot => .pop .revHot (fun _ x => x) (.goto (fun | none => .done | some b => .putHot b))
  | .putHot b => .push .hot (fun _ => b) (jump .restoreHot)
  | .done => .halt

def bank (c : Source) : (b : Bank) → List (Alphabet b)
  | .raw => c.raw | .revA => c.revA | .revHot => c.revHot
  | .arg => c.arg | .hot => c.hot | .root => c.root | .todo => c.todo

def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩
def halted (c : Source) (v : Register) : Cfg := ⟨none,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p <;> decide +revert

theorem source_still {c : Source} (h : c.pc=.done) (n : ℕ) : SqrtInitMachine.run n c=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [SqrtInitMachine.run,SqrtInitMachine.step,h] using ih

theorem halting (c : Source) (v : Register) (h : c.pc=.done) :
    TM2.step machine (active c v)=some (halted c v) := by
  simp only [active,halted,TM2.step,h]
  rfl

theorem step_refines (c : Source) (v : Register) (h : c.pc≠.done) :
    ∃ v', TM2.step machine (active c v)=some (active (SqrtInitMachine.step c) v') := by
  rcases c with ⟨p,x,a,b,y,z,r,t⟩
  cases p <;> try contradiction
  · refine ⟨x.head?,?_⟩
    cases x <;> simp only [active,TM2.step,machine,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨x.head?,?_⟩
    cases x <;> simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨a.head?,?_⟩
    cases a <;> simp only [active,TM2.step,machine,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨b.head?,?_⟩
    cases b <;> simp only [active,TM2.step,machine,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    all_goals congr
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,SqrtInitMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl

theorem actual_execution (n : ℕ) (c : Source) (v : Register)
    (h : (SqrtInitMachine.run n c).pc=.done) :
    ∃ k≤n+1, ∃ v', Ticks (TM2.step machine) k
      (active c v) (halted (SqrtInitMachine.run n c) v') := by
  induction n generalizing c v with
  | zero => exact ⟨1,le_rfl,v,ticks_one (halting c v h)⟩
  | succ n ih =>
    by_cases hc : c.pc=.done
    · have e := source_still hc (n+1)
      exact ⟨1,by omega,v,by rw [e]; exact ticks_one (halting c v hc)⟩
    · obtain ⟨v',he⟩ := step_refines c v hc
      obtain ⟨k,hk,v'',ht⟩ := ih (SqrtInitMachine.step c) v' h
      exact ⟨k+1,by omega,v'',.cons he ht⟩

theorem encoded_init (xs : List Bool) (v : Register) :
    ∃ k≤12*xs.length+7, ∃ v', Ticks (TM2.step machine) k
      (active (SqrtInitMachine.start xs) v)
      (halted ⟨.done,[],[],[],xs++List.replicate (xs.length+1) false,
        SqrtInitMachine.marker xs++List.replicate (xs.length+1) false,List.replicate (2*xs.length+1) false,
        List.replicate xs.length ()⟩ v') := by
  have e := SqrtInitMachine.input xs
  have h : (SqrtInitMachine.run (12*xs.length+6) (SqrtInitMachine.start xs)).pc=.done := by rw [e]
  obtain ⟨k,hk,v',ht⟩ := actual_execution _ (SqrtInitMachine.start xs) v h
  rw [e] at ht
  exact ⟨k,hk,v',ht⟩

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

end Patience.Orders.Query.SqrtInitTM2
