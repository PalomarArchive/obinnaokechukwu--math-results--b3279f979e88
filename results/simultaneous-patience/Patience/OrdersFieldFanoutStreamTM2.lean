module
public import Patience.OrdersStackFanoutMachine
public import Patience.OrdersCountedStackCompiler

/-! Actual standard fanout and convolution stream selection. Counts
are unary physical banks, and original fanout symbols really move. -/
@[expose] public section
namespace Patience.Orders.FieldFanoutActiveTM2
open Turing Patience.Orders.Binary ConditionalTM2 CountedStackCompiler
variable {A : Type}
abbrev Source := StackFanoutMachine.Config A
abbrev Phase := StackFanoutMachine.PC A × Bool
abbrev Register := Option A
inductive Bank | source | scratch | copyA | copyB
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (A : Type) (_ : Bank) := A
abbrev Cfg := TM2.Cfg (Alphabet A) (Phase (A:=A)) (Register (A:=A))
abbrev Stmt := TM2.Stmt (Alphabet A) (Phase (A:=A)) (Register (A:=A))

def jump (b : Bool) (pc : StackFanoutMachine.PC A) : Stmt (A:=A) := .goto (fun _=>(pc,b))
def machine : Phase (A:=A) → Stmt (A:=A)
  | (.scan,b) => .pop .source (fun _ x=>x) (.goto (fun | none=>(.restore,b) | some x=>(.save x,b)))
  | (.save x,b) => .push .scratch (fun _=>x) (jump b .scan)
  | (.restore,b) => .pop .scratch (fun _ x=>x) (.goto (fun | none=>(.done,b) | some x=>(.replace x,b)))
  | (.replace x,b) => .push .source (fun _=>x) (jump b (.first x))
  | (.first x,b) => .push .copyA (fun _=>x) (jump b (if b then .second x else .restore))
  | (.second x,b) => .push .copyB (fun _=>x) (jump b .restore)
  | (.done,b) => jump b .done

def bank (c : Source (A:=A)) : ∀ b : Bank, List (Alphabet A b)
  | .source => c.source | .scratch => c.scratch | .copyA => c.copyA | .copyB => c.copyB

def active (c : Source (A:=A)) (v : Register (A:=A)) : Cfg (A:=A) :=
  ⟨some (c.pc,c.twice),v,bank c⟩

theorem stack_calls (p : Phase (A:=A)) : stackCalls (machine p)≤1 := by
  rcases p with ⟨p,b⟩
  cases p <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1

theorem step_refines (c : Source (A:=A)) (v : Register (A:=A)) :
    ∃ z, TM2.step machine (active c v)=some (active (StackFanoutMachine.step c) z) := by
  rcases c with ⟨pc,b,src,sc,a,z⟩
  cases pc
  · refine ⟨src.head?,?_⟩
    cases src <;> simp only [active,TM2.step,machine,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    all_goals congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,StackFanoutMachine.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨sc.head?,?_⟩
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

theorem exact_run (n : ℕ) (c : Source (A:=A)) (v : Register (A:=A)) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (StackFanoutMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (StackFanoutMachine.step c) z
    exact ⟨u,.cons h ht⟩

end Patience.Orders.FieldFanoutActiveTM2

namespace Patience.Orders.FieldSearch.TernaryConvolutionStreamTM2
open Turing Patience.Orders.Binary ConditionalTM2 CountedStackCompiler
abbrev Source := TernaryConvolutionStream.Config
abbrev Phase := TernaryConvolutionStream.Control
abbrev Register := Option K
inductive Bank | word | count | backward | forward
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .count => Unit
  | _ => K
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b) := by intro b; cases b <;> infer_instance
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | .seek m f => .pop .count (fun _ x=>x.map (fun _=>0)) (.goto (fun | none=>if f then .flip else .done | some _=>.read m f))
  | .read m f => .pop .word (fun _ x=>x) (.goto (fun | none=>.save false f (if m then 1 else 0) | some x=>.save m f x))
  | .save m f x => .push .backward (fun _=>x) (jump (.seek m f))
  | .flip => .pop .backward (fun _ x=>x) (.goto (fun | none=>.done | some x=>.place x))
  | .place x => .push .forward (fun _=>x) (jump .flip)
  | .done => jump .done

def bank (c : Source) : ∀ b : Bank, List (Alphabet b)
  | .word => c.word | .count => c.count | .backward => c.backward | .forward => c.forward
def active (c : Source) (v : Register) : Cfg := ⟨some c.pc,v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by cases p <;> decide +revert

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (TernaryConvolutionStream.step c) z) := by
  rcases c with ⟨pc,w,n,b,f⟩
  cases pc
  · refine ⟨n.head?.map (fun _=>0),?_⟩
    cases n <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryConvolutionStream.step,Option.some.injEq]
    all_goals congr 1; funext k; cases k <;> rfl
  · refine ⟨w.head?,?_⟩
    cases w <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryConvolutionStream.step,Option.some.injEq]
    all_goals congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryConvolutionStream.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · refine ⟨b.head?,?_⟩
    cases b <;> simp only [active,TM2.step,machine,TM2.stepAux,TernaryConvolutionStream.step,Option.some.injEq]
    all_goals congr 1; funext k; cases k <;> rfl
  · refine ⟨v,?_⟩
    simp only [active,TM2.step,machine,jump,TM2.stepAux,TernaryConvolutionStream.step,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  · exact ⟨v,rfl⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (TernaryConvolutionStream.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (TernaryConvolutionStream.step c) z
    exact ⟨u,.cons h ht⟩

end Patience.Orders.FieldSearch.TernaryConvolutionStreamTM2
