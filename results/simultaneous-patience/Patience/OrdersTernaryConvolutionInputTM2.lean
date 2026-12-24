module
public import Patience.OrdersFieldLeafTM2
public import Patience.OrdersFieldFanoutStreamTM2
public import Patience.OrdersStackExactStep

/-! Actual standard convolution input: the stream builders and
multiply-add controller share the actual forward and reverse output
owners without any uncharged copying. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.TernaryConvolutionInputTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackExactStep ConditionalTM2 CountedStackCompiler
abbrev Source := TernaryConvolutionInput.Config
abbrev Phase := TernaryConvolutionInput.Control
abbrev Register := Option K
abbrev S := TernaryConvolutionStreamTM2.Bank
abbrev C := TernaryConvolutionTM2.Bank
inductive Bank | left (b : S) | right (b : S) | output
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
 | .left b | .right b => TernaryConvolutionStreamTM2.Alphabet b
 | .output => K
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .left b | .right b => TernaryConvolutionStreamTM2.bankSymbols b
  | .output => inferInstanceAs (Fintype K)
abbrev Stacks := ∀ b : Bank,List (Alphabet b)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def leftLayout : Layout TernaryConvolutionStreamTM2.Alphabet Alphabet :=
  ⟨⟨Bank.left,fun _ _ h=>Bank.left.inj h⟩,fun _=>Equiv.refl _⟩
def rightLayout : Layout TernaryConvolutionStreamTM2.Alphabet Alphabet :=
  ⟨⟨Bank.right,fun _ _ h=>Bank.right.inj h⟩,fun _=>Equiv.refl _⟩
def accSlot : C → Bank
  | .xs => .left .forward | .ys => .right .backward | .output => .output
def accLayout : Layout TernaryConvolutionTM2.Alphabet Alphabet :=
  ⟨⟨accSlot,by intro a b h; cases a <;> cases b <;> simp_all [accSlot]⟩,fun k=>by cases k <;> exact Equiv.refl _⟩

def leftTag (p : Phase) (q : TernaryConvolutionStream.Control) : Phase := {p with left:=q}
def rightTag (p : Phase) (q : TernaryConvolutionStream.Control) : Phase := {p with right:=q}
def accTag (p : Phase) (q : TernaryConvolutionMachine.Control) : Phase := {p with acc:=q}
def machine (p : Phase) : Stmt :=
  match p.phase with
  | .buildLeft =>
    if p.left=.done then .goto (fun _=>{p with phase:=.buildRight})
    else relocate leftLayout (leftTag p) (fun _=>p) (TernaryConvolutionStreamTM2.machine p.left)
  | .buildRight =>
    if p.right=.done then .goto (fun _=>{p with phase:=.accumulate})
    else relocate rightLayout (rightTag p) (fun _=>p) (TernaryConvolutionStreamTM2.machine p.right)
  | .accumulate => relocate accLayout (accTag p) (fun _=>p) (TernaryConvolutionTM2.machine p.acc)
/- The child terminal continuation is never called because these exact
source leaf steps are all active. The fallback label therefore remains
the current source control. -/

def bank (c : Source) : Stacks
  | .left b => TernaryConvolutionStreamTM2.bank c.left b
  | .right b => TernaryConvolutionStreamTM2.bank c.right b
  | .output => c.output
def active (c : Source) (v : Register) : Cfg := ⟨some (TernaryConvolutionInput.control c),v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  rcases p with ⟨p,l,r,a⟩
  cases p
  · simp only [machine]
    split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (TernaryConvolutionStreamTM2.stack_calls l).trans (by decide)
  · simp only [machine]
    split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (TernaryConvolutionStreamTM2.stack_calls r).trans (by decide)
  · simp only [machine,relocate_calls]; exact TernaryConvolutionTM2.stack_calls a

private theorem left_project (c : Source) :
    project leftLayout (bank c)=TernaryConvolutionStreamTM2.bank c.left := by
  funext b
  change List.map id _=_
  rw [List.map_id_fun]; rfl
private theorem right_project (c : Source) :
    project rightLayout (bank c)=TernaryConvolutionStreamTM2.bank c.right := by
  funext b
  change List.map id _=_
  rw [List.map_id_fun]; rfl
private theorem acc_project (c : Source) :
    project accLayout (bank c)=TernaryConvolutionTM2.bank (TernaryConvolutionInput.accView c) := by
  funext b
  cases b <;> (change List.map id _=_; rw [List.map_id_fun]; rfl)

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (TernaryConvolutionInput.step c) z) := by
  rcases c with ⟨p,l,r,a,out⟩
  cases p with
  | buildLeft =>
    let c : Source := ⟨.buildLeft,l,r,a,out⟩
    by_cases h : l.pc=.done
    · refine ⟨v,?_⟩
      simp [active,machine,TernaryConvolutionInput.step,TernaryConvolutionInput.control,h,TM2.step,TM2.stepAux]
      rfl
    · obtain ⟨z,hz⟩ := TernaryConvolutionStreamTM2.step_refines l v
      let t := {c with left:=TernaryConvolutionStream.step l}
      have e : TernaryConvolutionInput.step c=t := by simp [c,t,TernaryConvolutionInput.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c v)=some (active (TernaryConvolutionInput.step c) z)
      rw [e]
      apply embed_step leftLayout (leftTag (TernaryConvolutionInput.control c))
        (fun _=>TernaryConvolutionInput.control c) TernaryConvolutionStreamTM2.machine machine l.pc
        (TernaryConvolutionStream.step l).pc v z (bank c) (bank t)
      · simp [c,leftTag,TernaryConvolutionInput.control,machine,h]
      · rw [left_project,left_project]
        exact hz
      · intro j hj
        cases j with
        | left b => exact False.elim (hj b rfl)
        | right _ | output => rfl
  | buildRight =>
    let c : Source := ⟨.buildRight,l,r,a,out⟩
    by_cases h : r.pc=.done
    · refine ⟨v,?_⟩
      simp [active,machine,TernaryConvolutionInput.step,TernaryConvolutionInput.control,h,TM2.step,TM2.stepAux]
      rfl
    · obtain ⟨z,hz⟩ := TernaryConvolutionStreamTM2.step_refines r v
      let t := {c with right:=TernaryConvolutionStream.step r}
      have e : TernaryConvolutionInput.step c=t := by simp [c,t,TernaryConvolutionInput.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c v)=some (active (TernaryConvolutionInput.step c) z)
      rw [e]
      apply embed_step rightLayout (rightTag (TernaryConvolutionInput.control c))
        (fun _=>TernaryConvolutionInput.control c) TernaryConvolutionStreamTM2.machine machine r.pc
        (TernaryConvolutionStream.step r).pc v z (bank c) (bank t)
      · simp [c,rightTag,TernaryConvolutionInput.control,machine,h]
      · rw [right_project,right_project]
        exact hz
      · intro j hj
        cases j with
        | right b => exact False.elim (hj b rfl)
        | left _ | output => rfl
  | accumulate =>
    let c : Source := ⟨.accumulate,l,r,a,out⟩
    let t := TernaryConvolutionInput.step c
    obtain ⟨z,hz⟩ := TernaryConvolutionTM2.step_refines (TernaryConvolutionInput.accView c) v
    refine ⟨z,?_⟩
    change TM2.step machine (active c v)=some (active t z)
    apply embed_step accLayout (accTag (TernaryConvolutionInput.control c))
      (fun _=>TernaryConvolutionInput.control c) TernaryConvolutionTM2.machine machine a
      (TernaryConvolutionMachine.step (TernaryConvolutionInput.accView c)).pc v z (bank c) (bank t)
    · rfl
    · rw [acc_project,acc_project]
      exact hz
    · intro j hj
      cases j with
      | left k => cases k <;> first | rfl | exact False.elim (hj .xs rfl)
      | right k => cases k <;> first | rfl | exact False.elim (hj .ys rfl)
      | output => exact False.elim (hj .output rfl)

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (TernaryConvolutionInput.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (TernaryConvolutionInput.step c) z
    exact ⟨u,.cons h ht⟩

end Patience.Orders.FieldSearch.TernaryConvolutionInputTM2
