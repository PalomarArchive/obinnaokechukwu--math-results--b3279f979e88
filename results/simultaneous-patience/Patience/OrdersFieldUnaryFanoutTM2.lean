module
public import Patience.OrdersFieldFanoutStreamTM2
public import Patience.OrdersFieldLeafTM2

/-! The literal Unit fanout has the common field register. Its popped
unary tokens are represented by marker zero in finite control; physical
alphabet and stack ownership are unchanged. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.UnaryFanoutTM2
open Turing Patience.Orders.Binary ConditionalTM2 CountedStackCompiler
abbrev Source := StackFanoutMachine.Config Unit
abbrev Phase := StackFanoutMachine.PC Unit × Bool
abbrev Register := Option K
abbrev Bank := FieldFanoutActiveTM2.Bank
abbrev Alphabet (_ : Bank) := Unit
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def jump (b : Bool) (pc : StackFanoutMachine.PC Unit) : Stmt := .goto (fun _=>(pc,b))
def machine : Phase → Stmt
  | (.scan,b) => .pop .source (fun _ x=>x.map (fun _=>0)) (.goto (fun | none=>(.restore,b) | some _=>(.save (),b)))
  | (.save x,b) => .push .scratch (fun _=>x) (jump b .scan)
  | (.restore,b) => .pop .scratch (fun _ x=>x.map (fun _=>0)) (.goto (fun | none=>(.done,b) | some _=>(.replace (),b)))
  | (.replace x,b) => .push .source (fun _=>x) (jump b (.first x))
  | (.first x,b) => .push .copyA (fun _=>x) (jump b (if b then .second x else .restore))
  | (.second x,b) => .push .copyB (fun _=>x) (jump b .restore)
  | (.done,b) => jump b .done
abbrev bank := FieldFanoutActiveTM2.bank (A:=Unit)
def active (c : Source) (v : Register) : Cfg := ⟨some (c.pc,c.twice),v,bank c⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,b⟩
  cases p <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (StackFanoutMachine.step c) z) := by
  rcases c with ⟨pc,b,src,sc,a,z⟩
  cases pc
  · refine ⟨src.head?.map (fun _=>0),?_⟩
    cases src <;> simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    all_goals congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨sc.head?.map (fun _=>0),?_⟩
    cases sc <;> simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    all_goals congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · cases b <;> refine ⟨v,?_⟩
    all_goals simp only [active,TM2.step,machine,jump,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    all_goals congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact ⟨v,rfl⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (StackFanoutMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (StackFanoutMachine.step c) z
    exact ⟨u,.cons h ht⟩
end Patience.Orders.FieldSearch.UnaryFanoutTM2
