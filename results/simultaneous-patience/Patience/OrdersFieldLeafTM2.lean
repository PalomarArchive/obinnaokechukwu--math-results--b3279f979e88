module
public import Patience.OrdersTernarySameMachine
public import Patience.OrdersTernaryLookupMachine
public import Patience.OrdersTernaryConvolutionMachine
public import Patience.OrdersStackFanoutMachine
public import Patience.OrdersCountedStackCompiler

/-! Standard finite-stack lowering of the literal ternary arithmetic
leaf transitions. Each label uses the actual source symbol operations;
terminal labels stutter for exact source step refinement. -/
@[expose] public section
namespace Patience.Orders.FieldSearch
open Turing
open Patience.Orders.Binary ConditionalTM2 CountedStackCompiler

namespace TernaryIteratorTM2
abbrev Source := TernaryIterator.Config
abbrev Phase := TernaryIterator.Control
abbrev Register := Option K
inductive Bank | word | work
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .word => K
  | .work => K
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b) := by
  intro b; cases b <;> infer_instance
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | .read b => .pop .word (fun _ x=>x) (.goto (fun | none=>.restore b | some x=>.put (TernaryIterator.digit b x).2 (TernaryIterator.digit b x).1))
  | .put b x => .push .work (fun _=>x) (jump (.read b))
  | .restore b => .pop .work (fun _ x=>x) (.goto (fun | none=>.ready b | some x=>.replace b x))
  | .replace b x => .push .word (fun _=>x) (jump (.restore b))
  | .ready b => .goto (fun _=>if b then .ready true else .read true)
def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .word => c.word
  | .work => c.work
def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> decide +revert

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (TernaryIterator.step c) z) := by
  rcases c with ⟨pc,word,work⟩
  cases pc
  · refine ⟨word.head?,?_⟩
    cases word <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryIterator.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryIterator.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨work.head?,?_⟩
    cases work <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryIterator.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryIterator.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · rename_i b
    cases b <;> exact ⟨v,rfl⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (TernaryIterator.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (TernaryIterator.step c) z
    exact ⟨u,.cons h ht⟩

end TernaryIteratorTM2

namespace TernarySameTM2
abbrev Source := TernarySameMachine.Config
abbrev Phase := TernarySameMachine.Control
abbrev Register := Option K
inductive Bank | left | right | saveL | saveR | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .left => K
  | .right => K
  | .saveL => K
  | .saveR => K
  | .out => Bool
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b) := by
  intro b; cases b <;> infer_instance
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | .left a => .pop .left (fun _ x=>x) (.goto (fun | none=>.endRight a | some x=>.right a x))
  | .right a x => .pop .right (fun _ y=>y) (.goto (fun | none=>.invalid | some y=>.saveLeft (a && TernarySameMachine.railEq x y) x y))
  | .saveLeft a x y => .push .saveL (fun _=>x) (jump (.saveRight a y))
  | .saveRight a y => .push .saveR (fun _=>y) (jump (.left a))
  | .endRight a => .peek .right (fun _ x=>x) (.goto (fun | none=>.backLeft a | some _=>.invalid))
  | .backLeft a => .pop .saveL (fun _ x=>x) (.goto (fun | none=>.emit a | some x=>.putLeft a x))
  | .putLeft a x => .push .left (fun _=>x) (jump (.backRight a))
  | .backRight a => .pop .saveR (fun _ x=>x) (.goto (fun | none=>.invalid | some y=>.putRight a y))
  | .putRight a y => .push .right (fun _=>y) (jump (.backLeft a))
  | .emit a => .push .out (fun _=>a) (jump .done)
  | .done => .goto (fun _=>.done)
  | .invalid => .goto (fun _=>.invalid)
def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .left => c.left
  | .right => c.right
  | .saveL => c.saveL
  | .saveR => c.saveR
  | .out => c.out
def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> decide +revert

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (TernarySameMachine.step c) z) := by
  rcases c with ⟨pc,left,right,saveL,saveR,out⟩
  cases pc
  · refine ⟨left.head?,?_⟩
    cases left <;> simp only [active,TM2.step,machine,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨right.head?,?_⟩
    cases right <;> simp only [active,TM2.step,machine,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨right.head?,?_⟩
    cases right <;> simp only [active,TM2.step,machine,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    all_goals rfl
  · refine ⟨saveL.head?,?_⟩
    cases saveL <;> simp only [active,TM2.step,machine,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨saveR.head?,?_⟩
    cases saveR <;> simp only [active,TM2.step,machine,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernarySameMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,TernarySameMachine.step]

  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,TernarySameMachine.step]

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (TernarySameMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (TernarySameMachine.step c) z
    exact ⟨u,.cons h ht⟩

end TernarySameTM2

namespace TernaryDifferenceTM2
abbrev Source := TernaryDifferenceMachine.Config
abbrev Phase := TernaryDifferenceMachine.Control
abbrev Register := Option K
inductive Bank | left | right | saveL | saveR | saveD | output
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .left => K
  | .right => K
  | .saveL => K
  | .saveR => K
  | .saveD => K
  | .output => K
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b) := by
  intro b; cases b <;> infer_instance
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | .readLeft => .pop .left (fun _ x=>x) (.goto (fun | none=>.checkRightEnd | some x=>.readRight x))
  | .readRight x => .pop .right (fun _ y=>y) (.goto (fun | none=>.malformed | some y=>.saveLeft x y))
  | .saveLeft x y => .push .saveL (fun _=>x) (jump (.saveRight x y))
  | .saveRight x y => .push .saveR (fun _=>y) (jump (.saveDifference x y))
  | .saveDifference x y => .push .saveD (fun _=>TernaryDifferenceMachine.pointDifference x y) (jump .readLeft)
  | .checkRightEnd => .peek .right (fun _ x=>x) (.goto (fun | none=>.backLeft | some _=>.malformed))
  | .backLeft => .pop .saveL (fun _ x=>x) (.goto (fun | none=>.done | some x=>.putLeft x))
  | .putLeft x => .push .left (fun _=>x) (jump .backRight)
  | .backRight => .pop .saveR (fun _ x=>x) (.goto (fun | none=>.malformed | some x=>.putRight x))
  | .putRight x => .push .right (fun _=>x) (jump .backDifference)
  | .backDifference => .pop .saveD (fun _ x=>x) (.goto (fun | none=>.malformed | some x=>.putDifference x))
  | .putDifference x => .push .output (fun _=>x) (jump .backLeft)
  | .done => .goto (fun _=>.done)
  | .malformed => .goto (fun _=>.malformed)
def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .left => c.left
  | .right => c.right
  | .saveL => c.saveL
  | .saveR => c.saveR
  | .saveD => c.saveD
  | .output => c.output
def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> decide +revert

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (TernaryDifferenceMachine.step c) z) := by
  rcases c with ⟨pc,left,right,saveL,saveR,saveD,output⟩
  cases pc
  · refine ⟨left.head?,?_⟩
    cases left <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨right.head?,?_⟩
    cases right <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨right.head?,?_⟩
    cases right <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    all_goals rfl
  · refine ⟨saveL.head?,?_⟩
    cases saveL <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨saveR.head?,?_⟩
    cases saveR <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨saveD.head?,?_⟩
    cases saveD <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryDifferenceMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,TernaryDifferenceMachine.step]

  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,TernaryDifferenceMachine.step]

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (TernaryDifferenceMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (TernaryDifferenceMachine.step c) z
    exact ⟨u,.cons h ht⟩

end TernaryDifferenceTM2

namespace TernaryLookupTM2
abbrev Source := TernaryLookupMachine.Config
abbrev Phase := TernaryLookupMachine.Control
abbrev Register := Option K
inductive Bank | word | index | work | output
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .word => K
  | .index => Unit
  | .work => K
  | .output => K
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b) := by
  intro b; cases b <;> infer_instance
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | .seek m => .pop .index (fun _ x=>x.map (fun _=>0)) (.goto (fun | none=>.peek m | some _=>.skip m))
  | .skip m => .pop .word (fun _ x=>x) (.goto (fun | none=>.discardIndex | some x=>.save m x))
  | .save m x => .push .work (fun _=>x) (jump (.seek m))
  | .peek m => .peek .word (fun _ x=>x) (.goto (fun | none=>.restore (if m then 1 else 0) | some x=>.restore x))
  | .discardIndex => .pop .index (fun _ x=>x.map (fun _=>0)) (.goto (fun | none=>.restore 0 | some _=>.discardIndex))
  | .restore a => .pop .work (fun _ x=>x) (.goto (fun | none=>.emit a | some x=>.putBack a x))
  | .putBack a x => .push .word (fun _=>x) (jump (.restore a))
  | .emit a => .push .output (fun _=>a) (jump .done)
  | .done => .goto (fun _=>.done)
def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .word => c.word
  | .index => c.index
  | .work => c.work
  | .output => c.output
def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  cases p <;> decide +revert

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (TernaryLookupMachine.step c) z) := by
  rcases c with ⟨pc,word,index,work,output⟩
  cases pc
  · refine ⟨index.head?.map (fun _=>0),?_⟩
    cases index <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryLookupMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨word.head?,?_⟩
    cases word <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryLookupMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryLookupMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨word.head?,?_⟩
    cases word <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryLookupMachine.step,Option.some.injEq]
    all_goals rfl
  · refine ⟨index.head?.map (fun _=>0),?_⟩
    cases index <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryLookupMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨work.head?,?_⟩
    cases work <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryLookupMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryLookupMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryLookupMachine.step,Option.some.injEq]
    (congr 1; funext k; cases k <;> rfl)
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,TernaryLookupMachine.step]

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (TernaryLookupMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (TernaryLookupMachine.step c) z
    exact ⟨u,.cons h ht⟩

end TernaryLookupTM2

namespace TernaryConvolutionTM2
abbrev Source := TernaryConvolutionMachine.Config
abbrev Phase := TernaryConvolutionMachine.Control
abbrev Register := Option K
inductive Bank | xs | ys | output
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .xs => K
  | .ys => K
  | .output => K
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b) := by
  intro b; cases b <;> infer_instance
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | .left a => .pop .xs (fun _ x=>x) (.goto (fun | none=>.emit a | some x=>.right a x))
  | .right a x => .pop .ys (fun _ y=>y) (.goto (fun | none=>.mismatch | some y=>.left (TernaryConvolutionMachine.digit a x y)))
  | .emit a => .peek .ys (fun _ x=>x) (.branch (fun v=>v.isNone) (.push .output (fun _=>a) (jump .done)) (jump .mismatch))
  | .done => .goto (fun _=>.done)
  | .mismatch => .goto (fun _=>.mismatch)
def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .xs => c.xs
  | .ys => c.ys
  | .output => c.output
def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p <;> decide +revert

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (TernaryConvolutionMachine.step c) z) := by
  rcases c with ⟨pc,xs,ys,output⟩
  cases pc
  · refine ⟨xs.head?,?_⟩
    cases xs <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryConvolutionMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨ys.head?,?_⟩
    cases ys <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryConvolutionMachine.step,Option.some.injEq]
    all_goals (congr 1; funext k; cases k <;> rfl)
  · refine ⟨ys.head?,?_⟩
    cases ys <;> simp [active,TM2.step,machine,jump,TM2.stepAux,TernaryConvolutionMachine.step,bank]
    all_goals funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,TernaryConvolutionMachine.step]

  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,TM2.stepAux,TernaryConvolutionMachine.step]

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (TernaryConvolutionMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (TernaryConvolutionMachine.step c) z
    exact ⟨u,.cons h ht⟩

end TernaryConvolutionTM2

end Patience.Orders.FieldSearch
