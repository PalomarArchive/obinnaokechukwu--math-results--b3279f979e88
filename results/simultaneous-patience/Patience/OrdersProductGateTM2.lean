module
public import Patience.OrdersTernaryConvolutionInputTM2
public import Patience.OrdersFieldUnaryFanoutTM2
public import Patience.OrdersProductGateMachine

/-! Actual standard lowering of one source product gate. Its convolution
reads the real copied factors and unary counts; the lookup consumes
the original unary index. Dormant alias slots have no duplicate data. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ProductGateTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackExactStep ConditionalTM2 CountedStackCompiler
abbrev Source := ProductGateMachine.Config
abbrev Phase := ProductGateMachine.Control
abbrev Register := Option K
abbrev F := FieldFanoutActiveTM2.Bank
abbrev C := TernaryConvolutionInputTM2.Bank
abbrev L := TernaryLookupTM2.Bank
inductive Bank | u (b : F) | v (b : F) | index (b : F) | conv (b : C) | lookup (b : L) | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
 | .u _ | .v _ => K
 | .index _ => Unit
 | .conv b => TernaryConvolutionInputTM2.Alphabet b
 | .lookup b => TernaryLookupTM2.Alphabet b
 | .out => Bool
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .u _ | .v _ => inferInstanceAs (Fintype K)
  | .index _ => inferInstanceAs (Fintype Unit)
  | .conv b => TernaryConvolutionInputTM2.bankSymbols b
  | .lookup b => TernaryLookupTM2.bankSymbols b
  | .out => inferInstanceAs (Fintype Bool)
abbrev Stacks := ∀ b : Bank,List (Alphabet b)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev control := ProductGateMachine.control

def uLayout : Layout (FieldFanoutActiveTM2.Alphabet K) Alphabet :=
  ⟨⟨Bank.u,fun _ _ h=>Bank.u.inj h⟩,fun _=>Equiv.refl _⟩
def vLayout : Layout (FieldFanoutActiveTM2.Alphabet K) Alphabet :=
  ⟨⟨Bank.v,fun _ _ h=>Bank.v.inj h⟩,fun _=>Equiv.refl _⟩
def indexLayout : Layout UnaryFanoutTM2.Alphabet Alphabet :=
  ⟨⟨Bank.index,fun _ _ h=>Bank.index.inj h⟩,fun _=>Equiv.refl _⟩
def convSlot : C → Bank
  | .left .word => .u .copyA
  | .right .word => .v .copyA
  | .left .count => .index .copyA
  | .right .count => .index .copyB
  | b => .conv b
def convLayout : Layout TernaryConvolutionInputTM2.Alphabet Alphabet :=
  ⟨⟨convSlot,by decide⟩,fun k=>by
    cases k with
    | left k | right k => cases k <;> exact Equiv.refl _
    | output => exact Equiv.refl _⟩
def lookupSlot : L → Bank
  | .index => .index .source
  | b => .lookup b
def lookupLayout : Layout TernaryLookupTM2.Alphabet Alphabet :=
  ⟨⟨lookupSlot,by intro a b h; cases a <;> cases b <;> simp_all [lookupSlot]⟩,
    fun k=>by cases k <;> exact Equiv.refl _⟩

def resultTag (p : Phase) (q : ProductGateMachine.Phase) : Phase :=
  (q,p.2)
def uTag (p : Phase) (q : StackFanoutMachine.PC K × Bool) : Phase :=
  (p.1,q,p.2.2)
def vTag (p : Phase) (q : StackFanoutMachine.PC K × Bool) : Phase :=
  (p.1,p.2.1,q,p.2.2.2)
def iTag (p : Phase) (q : UnaryFanoutTM2.Phase) : Phase :=
  (p.1,p.2.1,p.2.2.1,q,p.2.2.2.2)
def cTag (p : Phase) (q : TernaryConvolutionInput.Control) : Phase :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2.1,q,p.2.2.2.2.2)
def lTag (p : Phase) (q : TernaryLookupMachine.Control) : Phase :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,q)
def jump (p : Phase) (q : ProductGateMachine.Phase) : Stmt := .goto (fun _=>resultTag p q)

def machine (p : Phase) : Stmt :=
  match p.1 with
  | .copyLeft => if p.2.1.1=.done then jump p .copyRight else
      relocate uLayout (uTag p) (fun _=>p) (FieldFanoutActiveTM2.machine p.2.1)
  | .copyRight => if p.2.2.1.1=.done then jump p .copyIndex else
      relocate vLayout (vTag p) (fun _=>p) (FieldFanoutActiveTM2.machine p.2.2.1)
  | .copyIndex => if p.2.2.2.1.1=.done then jump p .addLeft else
      relocate indexLayout (iTag p) (fun _=>p) (UnaryFanoutTM2.machine p.2.2.2.1)
  | .addLeft => .push (.index .copyA) (fun _=>()) (jump p .addRight)
  | .addRight => .push (.index .copyB) (fun _=>()) (jump p .convolve)
  | .convolve =>
    if p.2.2.2.2.1.phase=.accumulate ∧ p.2.2.2.2.1.acc=.done then jump p .lookup else
      relocate convLayout (cTag p) (fun _=>p) (TernaryConvolutionInputTM2.machine p.2.2.2.2.1)
  | .lookup => if p.2.2.2.2.2=.done then jump p .loadProduct else
      relocate lookupLayout (lTag p) (fun _=>p) (TernaryLookupTM2.machine p.2.2.2.2.2)
  | .loadProduct => .pop (.conv .output) (fun _ x=>x) (.goto (fun
      | none=>resultTag p .mismatch | some x=>resultTag p (.loadTarget x)))
  | .loadTarget x => .pop (.lookup .output) (fun _ y=>y) (.goto (fun
      | none=>resultTag p .mismatch | some y=>resultTag p (.emit (Gates.eval (Gates.wire y x) Gates.eq))))
  | .emit b => .push .out (fun _=>b) (jump p .done)
  | .done => jump p .done
  | .mismatch => jump p .mismatch

def convBank (c : TernaryConvolutionInput.Config) : ∀ b : C,List (TernaryConvolutionInputTM2.Alphabet b)
  | .left .word | .right .word => []
  | .left .count | .right .count => []
  | b => TernaryConvolutionInputTM2.bank c b
def lookupBank (c : TernaryLookupMachine.Config) : ∀ b : L,List (TernaryLookupTM2.Alphabet b)
  | .index => []
  | b => TernaryLookupTM2.bank c b
def bank (c : Source) : Stacks
  | .u b => FieldFanoutActiveTM2.bank c.u b
  | .v b => FieldFanoutActiveTM2.bank c.v b
  | .index b => UnaryFanoutTM2.bank c.index b
  | .conv b => convBank c.conv b
  | .lookup b => lookupBank c.lookup b
  | .out => c.out

def active (c : Source) (v : Register) : Cfg := ⟨some (control c),v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  rcases p with ⟨p,u,v,i,c,l⟩
  cases p <;> simp only [machine]
  · split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (FieldFanoutActiveTM2.stack_calls u).trans (by decide)
  · split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (FieldFanoutActiveTM2.stack_calls v).trans (by decide)
  · split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (UnaryFanoutTM2.stack_calls i).trans (by decide)
  · exact (by decide : 1≤2)
  · exact (by decide : 1≤2)
  · split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact TernaryConvolutionInputTM2.stack_calls c
  · split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (TernaryLookupTM2.stack_calls l).trans (by decide)
  all_goals first | exact Nat.zero_le _ | exact (by decide : 1≤2)

private theorem u_project (c : Source) : project uLayout (bank c)=FieldFanoutActiveTM2.bank c.u := by
  funext b; change List.map id _=_; rw [List.map_id_fun]; rfl
private theorem v_project (c : Source) : project vLayout (bank c)=FieldFanoutActiveTM2.bank c.v := by
  funext b; change List.map id _=_; rw [List.map_id_fun]; rfl
private theorem i_project (c : Source) : project indexLayout (bank c)=UnaryFanoutTM2.bank c.index := by
  funext b; change List.map id _=_; rw [List.map_id_fun]; rfl
private theorem c_project (c : Source) :
    project convLayout (bank c)=TernaryConvolutionInputTM2.bank (ProductGateMachine.convolutionView c) := by
  funext b
  cases b with
  | left b | right b => cases b <;> (change List.map id _=_; rw [List.map_id_fun]; rfl)
  | output => change List.map id _=_; rw [List.map_id_fun]; rfl
private theorem l_project (c : Source) :
    project lookupLayout (bank c)=TernaryLookupTM2.bank (ProductGateMachine.lookupView c) := by
  funext b; cases b <;> (change List.map id _=_; rw [List.map_id_fun]; rfl)

theorem step_refines (c : Source) (r : Register) :
    ∃ z, TM2.step machine (active c r)=some (active (ProductGateMachine.step c) z) := by
  rcases c with ⟨p,u,v,i,cv,l,o⟩
  cases p with
  | copyLeft =>
    let c : Source := ⟨.copyLeft,u,v,i,cv,l,o⟩
    by_cases h : u.pc=.done
    · refine ⟨r,?_⟩
      simp [active,ProductGateMachine.control,ProductGateMachine.step,machine,jump,resultTag,h,TM2.step,TM2.stepAux]
      rfl
    · obtain ⟨z,hz⟩ := FieldFanoutActiveTM2.step_refines u r
      let t := {c with u:=StackFanoutMachine.step u}
      have e : ProductGateMachine.step c=t := by simp [c,t,ProductGateMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (ProductGateMachine.step c) z)
      rw [e]
      apply embed_step uLayout (uTag (control c)) (fun _=>control c) FieldFanoutActiveTM2.machine machine
        (u.pc,u.twice) ((StackFanoutMachine.step u).pc,(StackFanoutMachine.step u).twice) r z (bank c) (bank t)
      · simp [c,uTag,ProductGateMachine.control,machine,h]
      · rw [u_project,u_project]; exact hz
      · intro j hj; cases j with | u b => exact False.elim (hj b rfl) | _ => rfl
  | copyRight =>
    let c : Source := ⟨.copyRight,u,v,i,cv,l,o⟩
    by_cases h : v.pc=.done
    · refine ⟨r,?_⟩
      simp [active,ProductGateMachine.control,ProductGateMachine.step,machine,jump,resultTag,h,TM2.step,TM2.stepAux]
      rfl
    · obtain ⟨z,hz⟩ := FieldFanoutActiveTM2.step_refines v r
      let t := {c with v:=StackFanoutMachine.step v}
      have e : ProductGateMachine.step c=t := by simp [c,t,ProductGateMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (ProductGateMachine.step c) z)
      rw [e]
      apply embed_step vLayout (vTag (control c)) (fun _=>control c) FieldFanoutActiveTM2.machine machine
        (v.pc,v.twice) ((StackFanoutMachine.step v).pc,(StackFanoutMachine.step v).twice) r z (bank c) (bank t)
      · simp [c,vTag,ProductGateMachine.control,machine,h]
      · rw [v_project,v_project]; exact hz
      · intro j hj; cases j with | v b => exact False.elim (hj b rfl) | _ => rfl
  | copyIndex =>
    let c : Source := ⟨.copyIndex,u,v,i,cv,l,o⟩
    by_cases h : i.pc=.done
    · refine ⟨r,?_⟩
      simp [active,ProductGateMachine.control,ProductGateMachine.step,machine,jump,resultTag,h,TM2.step,TM2.stepAux]
      rfl
    · obtain ⟨z,hz⟩ := UnaryFanoutTM2.step_refines i r
      let t := {c with index:=StackFanoutMachine.step i}
      have e : ProductGateMachine.step c=t := by simp [c,t,ProductGateMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (ProductGateMachine.step c) z)
      rw [e]
      apply embed_step indexLayout (iTag (control c)) (fun _=>control c) UnaryFanoutTM2.machine machine
        (i.pc,i.twice) ((StackFanoutMachine.step i).pc,(StackFanoutMachine.step i).twice) r z (bank c) (bank t)
      · simp [c,iTag,ProductGateMachine.control,machine,h]
      · rw [i_project,i_project]; exact hz
      · intro j hj; cases j with | index b => exact False.elim (hj b rfl) | _ => rfl
  | addLeft =>
    refine ⟨r,?_⟩
    simp only [active,ProductGateMachine.control,ProductGateMachine.step,machine,jump,resultTag,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl)
  | addRight =>
    refine ⟨r,?_⟩
    simp only [active,ProductGateMachine.control,ProductGateMachine.step,machine,jump,resultTag,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl)
  | convolve =>
    let c : Source := ⟨.convolve,u,v,i,cv,l,o⟩
    by_cases h : cv.stage=.accumulate ∧ cv.acc=.done
    · refine ⟨r,?_⟩
      simp [active,ProductGateMachine.control,ProductGateMachine.step,machine,jump,resultTag,h,TernaryConvolutionInput.control,TM2.step,TM2.stepAux]
      rfl
    · let x := ProductGateMachine.convolutionView c
      let y := TernaryConvolutionInput.step x
      let t := ProductGateMachine.convolutionWrite c y
      obtain ⟨z,hz⟩ := TernaryConvolutionInputTM2.step_refines x r
      have e : ProductGateMachine.step c=t := by simp [c,t,x,y,ProductGateMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (ProductGateMachine.step c) z)
      rw [e]
      apply embed_step convLayout (cTag (control c)) (fun _=>control c) TernaryConvolutionInputTM2.machine machine
        (TernaryConvolutionInput.control x) (TernaryConvolutionInput.control y) r z (bank c) (bank t)
      · simp [c,x,cTag,ProductGateMachine.control,ProductGateMachine.convolutionView,TernaryConvolutionInput.control,machine,h]
      · rw [c_project,c_project,ProductGateMachine.convolution_alias]; exact hz
      · intro j hj
        cases j with
        | u b => cases b <;> first | rfl | exact False.elim (hj (.left .word) rfl)
        | v b => cases b <;> first | rfl | exact False.elim (hj (.right .word) rfl)
        | index b => cases b <;> first | rfl | exact False.elim (hj (.left .count) rfl) | exact False.elim (hj (.right .count) rfl)
        | conv b => cases b with
          | left b => cases b with
            | word | count => rfl
            | backward => exact False.elim (hj (.left .backward) rfl)
            | forward => exact False.elim (hj (.left .forward) rfl)
          | right b => cases b with
            | word | count => rfl
            | backward => exact False.elim (hj (.right .backward) rfl)
            | forward => exact False.elim (hj (.right .forward) rfl)
          | output => exact False.elim (hj .output rfl)
        | lookup _ | out => rfl
  | lookup =>
    let c : Source := ⟨.lookup,u,v,i,cv,l,o⟩
    by_cases h : l.pc=.done
    · refine ⟨r,?_⟩
      simp [active,ProductGateMachine.control,ProductGateMachine.step,machine,jump,resultTag,h,TM2.step,TM2.stepAux]
      rfl
    · let x := ProductGateMachine.lookupView c
      let y := TernaryLookupMachine.step x
      let t := ProductGateMachine.lookupWrite c y
      obtain ⟨z,hz⟩ := TernaryLookupTM2.step_refines x r
      have e : ProductGateMachine.step c=t := by simp [c,t,x,y,ProductGateMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c r)=some (active (ProductGateMachine.step c) z)
      rw [e]
      apply embed_step lookupLayout (lTag (control c)) (fun _=>control c) TernaryLookupTM2.machine machine
        x.pc y.pc r z (bank c) (bank t)
      · simp [c,x,lTag,ProductGateMachine.control,ProductGateMachine.lookupView,machine,h]
      · rw [l_project,l_project,ProductGateMachine.lookup_alias]; exact hz
      · intro j hj
        cases j with
        | index b => cases b <;> first | rfl | exact False.elim (hj .index rfl)
        | lookup b => cases b with
          | index => rfl
          | word => exact False.elim (hj .word rfl)
          | work => exact False.elim (hj .work rfl)
          | output => exact False.elim (hj .output rfl)
        | u _ | v _ | conv _ | out => rfl
  | loadProduct =>
    refine ⟨cv.output.head?,?_⟩
    rcases cv with ⟨stage,cl,cr,acc,out⟩
    cases out <;> simp only [active,ProductGateMachine.control,ProductGateMachine.step,machine,resultTag,TM2.step,TM2.stepAux,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> first | rfl | (rename_i b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl))
  | loadTarget x =>
    refine ⟨l.output.head?,?_⟩
    rcases l with ⟨pc,w,n,s,out⟩
    cases out <;> simp only [active,ProductGateMachine.control,ProductGateMachine.step,machine,resultTag,TM2.step,TM2.stepAux,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl)
  | emit b =>
    refine ⟨r,?_⟩
    simp only [active,ProductGateMachine.control,ProductGateMachine.step,machine,jump,resultTag,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext k; cases k <;> rfl
  | done | mismatch => exact ⟨r,rfl⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (ProductGateMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (ProductGateMachine.step c) z
    exact ⟨u,.cons h ht⟩

end Patience.Orders.FieldSearch.ProductGateTM2
