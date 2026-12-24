module
public import Patience.OrdersSquareWitnessSelectorTM2
public import Patience.OrdersSquareOuterCorrect
public import Patience.OrdersFullFieldMachine

/-! # Actual standard outer square selector
Build the actual y candidate from the modulus bank. Every y uses the
real inner selector; clear only the failed v word, increment y and
restart finite controls. The modulus and target words have single owners. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareOuterTM2
open Turing Function Patience.Orders Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls)
abbrev Source := SquareOuterMachine.Config
abbrev Phase := SquareOuterMachine.Control
abbrev Register := Option K
abbrev Inner := SquareWitnessSelectorTM2.Bank
inductive Bank | inner (k : Inner) | scratch | out deriving DecidableEq,Fintype
abbrev Alphabet : Bank → Type
  | .inner k => SquareWitnessSelectorTM2.Alphabet k
  | .scratch => K
  | .out => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev yBank : Bank := .inner SquareWitnessSelectorTM2.yBank
abbrev vBank : Bank := .inner SquareWitnessSelectorTM2.vBank
abbrev modulus : Bank := .inner SquareWitnessSelectorTM2.modulus
abbrev target : Bank := .inner SquareWitnessSelectorTM2.target


def bank (c : Source) : Stacks
  | .inner k => SquareWitnessSelectorTM2.bank c.inner k
  | .scratch => c.scratch
  | .out => c.out
def active (c : Source) (v : Register) : Cfg :=
  ⟨some (SquareOuterMachine.control c),v,bank c⟩
def innerLayout : Layout SquareWitnessSelectorTM2.Alphabet Alphabet :=
  ⟨⟨Bank.inner,fun _ _ h => Bank.inner.inj h⟩,fun _ => Equiv.refl _⟩
def iterSlot : TernaryIteratorTM2.Bank → Bank
  | .word => yBank
  | .work => .scratch
def iterLayout : Layout TernaryIteratorTM2.Alphabet Alphabet :=
  ⟨⟨iterSlot,by decide⟩,fun k=>by cases k <;> exact Equiv.refl K⟩

def setPhase (c : Phase) (p : SquareOuterMachine.Phase) : Phase := (p,c.2)
def setInner (c : Phase) (q : SquareWitnessSelector.Control) : Phase := (c.1,q,c.2.2)
def setIter (c : Phase) (q : TernaryIterator.Control) : Phase := (c.1,c.2.1,q)
def restartInner (c : SquareWitnessSelector.Control) : SquareWitnessSelector.Control :=
  ⟨.seed,SquareWitnessSelectorTM2.restartScan c.2.1,.read true⟩
def nextCandidate (c : Phase) : Phase := (.test,restartInner c.2.1,.read true)

def machine (c : Phase) : Stmt :=
  let ⟨p,s,i⟩ := c
  match p with
  | .seed => .pop modulus (fun _ x=>x)
      (.goto (fun | none => setPhase c .restore | some x => setPhase c (.save x)))
  | .save x => .push .scratch (fun _=>x) (.goto (fun _=>setPhase c .zero))
  | .zero => .push yBank (fun _=>0) (.goto (fun _=>setPhase c .seed))
  | .restore => .pop .scratch (fun _ x=>x)
      (.goto (fun | none=>setPhase c .test | some x=>setPhase c (.replace x)))
  | .replace x => .push modulus (fun _=>x) (.goto (fun _=>setPhase c .restore))
  | .test =>
    if s.1=.done then
      .pop (.inner .out) (fun _ x=>x.map RootScanTM2.boolReg)
        (.goto (fun
          | none=>setPhase c .invalid
          | some x=>setPhase c (if x=1 then .emit true else .clear)))
    else relocate innerLayout (setInner c) (fun _=>c) (SquareWitnessSelectorTM2.machine s)
  | .clear => .pop vBank (fun _ x=>x)
      (.goto (fun | none=>setPhase c .advance | some _=>c))
  | .advance =>
    match i with
    | .ready true => .goto (fun _=>setPhase c (.emit false))
    | .ready false => .goto (fun _=>nextCandidate c)
    | q => relocate iterLayout (setIter c) (fun _=>c) (TernaryIteratorTM2.machine q)
  | .emit b => .push .out (fun _=>b) (.goto (fun _=>setPhase c .done))
  | .done | .invalid => .goto (fun _=>c)

theorem stack_calls (c : Phase) : stackCalls (machine c)≤4 := by
  rcases c with ⟨p,s,i⟩
  cases p with
  | test =>
    simp only [machine]
    split
    · exact (show 1≤4 by decide)
    · rw [relocate_calls];exact SquareWitnessSelectorTM2.stack_calls s
  | advance =>
    cases i with
    | ready b => cases b <;> exact Nat.zero_le _
    | _ => simp only [machine,relocate_calls];exact (TernaryIteratorTM2.stack_calls _).trans (by decide)
  | _ => first | exact Nat.zero_le _ | exact (show 1≤4 by decide)

private theorem inner_project (c : Source) :
    project innerLayout (bank c)=SquareWitnessSelectorTM2.bank c.inner := by
  funext k
  change List.map id _=_
  rw [List.map_id_fun];rfl
private theorem iter_project (c : Source) :
    project iterLayout (bank c)=TernaryIteratorTM2.bank (SquareOuterMachine.iterView c) := by
  funext k
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem inner_frame (c : Source) (g : SquareWitnessSelector.Config) (k : Bank)
    (h : ∀ z,k≠innerLayout.slot z) : bank {c with inner:=g} k=bank c k := by
  cases k with
  | inner k => exact False.elim (h k rfl)
  | _ => rfl

theorem set_modulus_bank (c : Source) (xs : List K) :
    bank (SquareOuterMachine.setModulus c xs)=update (bank c) modulus xs := by
  funext k
  fin_cases k <;> rfl
theorem set_target_bank (c : Source) (xs : List K) :
    bank (FullFieldMachine.setSquareX c xs)=update (bank c) target xs := by
  funext k
  fin_cases k <;> rfl
theorem set_y_bank (c : Source) (xs : List K) :
    bank (SquareOuterMachine.setCandidate c xs)=update (bank c) yBank xs := by
  funext k
  fin_cases k <;> rfl
theorem set_v_bank (c : Source) (xs : List K) :
    bank (SquareOuterMachine.setWitness c xs)=update (bank c) vBank xs := by
  funext k
  fin_cases k <;> rfl

private theorem iter_frame (c : Source) (g : TernaryIterator.Config) (k : Bank)
    (h : ∀ z,k≠iterLayout.slot z) : bank (SquareOuterMachine.iterWrite c g) k=bank c k := by
  cases k with
  | scratch => exact False.elim (h .work rfl)
  | out => rfl
  | inner k =>
    change bank (SquareOuterMachine.setCandidate c g.word) (.inner k)=_
    have hn : Bank.inner k≠yBank := h .word
    rw [set_y_bank,Function.update_of_ne hn]

private theorem inner_child (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (relocate innerLayout (setInner (SquareOuterMachine.control c))
      (fun _=>SquareOuterMachine.control c) (SquareWitnessSelectorTM2.machine (SquareWitnessSelector.control c.inner))) v (bank c)=
      active {c with inner:=SquareWitnessSelector.step c.inner} r := by
  obtain ⟨r,h⟩ := SquareWitnessSelectorTM2.step_refines c.inner v
  refine ⟨r,?_⟩
  exact SquareStackAux.embed_aux innerLayout (setInner (SquareOuterMachine.control c))
    (fun _=>SquareOuterMachine.control c) (SquareWitnessSelectorTM2.machine (SquareWitnessSelector.control c.inner))
    (SquareWitnessSelector.control (SquareWitnessSelector.step c.inner)) v r (bank c)
    (bank {c with inner:=SquareWitnessSelector.step c.inner})
    (by rw [inner_project,inner_project];exact Option.some.inj h) (inner_frame c _)
private theorem iter_child (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (relocate iterLayout (setIter (SquareOuterMachine.control c))
      (fun _=>SquareOuterMachine.control c) (TernaryIteratorTM2.machine c.iter)) v (bank c)=
      active (SquareOuterMachine.iterWrite c (TernaryIterator.step (SquareOuterMachine.iterView c))) r := by
  let g := SquareOuterMachine.iterView c
  let t := TernaryIterator.step g
  obtain ⟨r,h⟩ := TernaryIteratorTM2.step_refines g v
  refine ⟨r,?_⟩
  exact SquareStackAux.embed_aux iterLayout (setIter (SquareOuterMachine.control c))
    (fun _=>SquareOuterMachine.control c) (TernaryIteratorTM2.machine c.iter) t.pc v r (bank c)
    (bank (SquareOuterMachine.iterWrite c t))
    (by rw [iter_project,iter_project,SquareOuterMachine.iter_alias];exact Option.some.inj h) (iter_frame c _)

private theorem restart_inner_control (s : SquareWitnessSelector.Config) :
    SquareWitnessSelector.control (SquareOuterMachine.restart s)=restartInner (SquareWitnessSelector.control s) := rfl
private theorem modulus_word (c : Source) : bank c modulus=SquareOuterMachine.modulus c := rfl
private theorem candidate_word (c : Source) : bank c yBank=SquareOuterMachine.candidate c := rfl
private theorem witness_word (c : Source) : bank c vBank=SquareOuterMachine.witness c := rfl

theorem step_refines (c : Source) (v : Register) :
    ∃ r, TM2.step machine (active c v)=some (active (SquareOuterMachine.step c) r) := by
  cases hp : c.phase with
  | seed =>
    refine ⟨(SquareOuterMachine.modulus c).head?,?_⟩
    cases h : SquareOuterMachine.modulus c <;> simp only [active,TM2.step,SquareOuterMachine.control,machine,hp,
      SquareOuterMachine.step,TM2.stepAux,modulus_word,h,setPhase,List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact h.symm
  | zero =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,SquareOuterMachine.control,machine,hp,SquareOuterMachine.step,
      TM2.stepAux,candidate_word,setPhase]
    congr 1;congr 1;funext k;fin_cases k <;> rfl
  | replace x =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,SquareOuterMachine.control,machine,hp,SquareOuterMachine.step,
      TM2.stepAux,modulus_word,setPhase]
    congr 1;congr 1;funext k;fin_cases k <;> rfl
  | test =>
    by_cases h : c.inner.phase=.done
    · refine ⟨c.inner.out.head?.map RootScanTM2.boolReg,?_⟩
      cases he : c.inner.out with
      | nil =>
        simp only [active,TM2.step,SquareOuterMachine.control,SquareWitnessSelector.control,machine,hp,h,
          ite_true,SquareOuterMachine.step,TM2.stepAux,bank,SquareWitnessSelectorTM2.bank,he,setPhase,List.head?,List.tail]
        congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact he.symm
      | cons b bs =>
        cases b <;> simp only [active,TM2.step,SquareOuterMachine.control,SquareWitnessSelector.control,machine,hp,h,
          ite_true,SquareOuterMachine.step,TM2.stepAux,bank,SquareWitnessSelectorTM2.bank,he,setPhase,RootScanTM2.boolReg,
          List.head?,List.tail,Option.map]
        all_goals congr 1;congr 1;funext k;fin_cases k <;> rfl
    · obtain ⟨r,hr⟩ := inner_child c v
      refine ⟨r,?_⟩
      have e : machine (SquareOuterMachine.control c)=relocate innerLayout (setInner (SquareOuterMachine.control c))
          (fun _=>SquareOuterMachine.control c) (SquareWitnessSelectorTM2.machine (SquareWitnessSelector.control c.inner)) := by
        simp only [machine,SquareOuterMachine.control,SquareWitnessSelector.control,hp,h,ite_false]
      have hs : SquareOuterMachine.step c={c with inner:=SquareWitnessSelector.step c.inner} := by
        simp only [SquareOuterMachine.step,hp,h,ite_false]
      rw [active,TM2.step,e,hs,hr]
  | advance =>
    cases hi : c.iter with
    | ready b =>
      cases b <;> refine ⟨v,?_⟩ <;>
        simp only [active,TM2.step,SquareOuterMachine.control,machine,hp,SquareOuterMachine.step,
          TM2.stepAux,hi,nextCandidate,restart_inner_control,setPhase]
      all_goals rfl
    | _ =>
      obtain ⟨r,hr⟩ := iter_child c v
      refine ⟨r,?_⟩
      have e : machine (SquareOuterMachine.control c)=relocate iterLayout (setIter (SquareOuterMachine.control c))
          (fun _=>SquareOuterMachine.control c) (TernaryIteratorTM2.machine c.iter) := by
        simp only [machine,SquareOuterMachine.control,hp,hi]
      have hs : SquareOuterMachine.step c=SquareOuterMachine.iterWrite c
          (TernaryIterator.step (SquareOuterMachine.iterView c)) := by
        simp only [SquareOuterMachine.step,hp,hi]
      rw [active,TM2.step,e,hs,hr]
  | clear =>
    refine ⟨(SquareOuterMachine.witness c).head?,?_⟩
    cases he : SquareOuterMachine.witness c <;> simp only [active,TM2.step,SquareOuterMachine.control,
      machine,hp,SquareOuterMachine.step,TM2.stepAux,witness_word,he,setPhase,List.head?,List.tail,SquareOuterMachine.setWitness,SquareWitnessSelector.setCandidate]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact he.symm
  | restore =>
    refine ⟨c.scratch.head?,?_⟩
    cases he : c.scratch <;> simp only [active,TM2.step,SquareOuterMachine.control,machine,hp,
      SquareOuterMachine.step,TM2.stepAux,bank,he,setPhase,List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> rfl
  | save | emit =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,SquareOuterMachine.control,machine,hp,
      SquareOuterMachine.step,TM2.stepAux,setPhase]
    congr 1;congr 1;funext k;fin_cases k <;> rfl
  | done | invalid =>
    exact ⟨v,by simp only [active,TM2.step,SquareOuterMachine.control,machine,hp,SquareOuterMachine.step,TM2.stepAux]⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ r,Ticks (TM2.step machine) n (active c v) (active (SquareOuterMachine.run n c) r) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := step_refines c v
    obtain ⟨s,hs⟩ := ih (SquareOuterMachine.step c) r
    exact ⟨s,.cons h hs⟩

end Patience.Orders.FieldSearch.SquareOuterTM2
