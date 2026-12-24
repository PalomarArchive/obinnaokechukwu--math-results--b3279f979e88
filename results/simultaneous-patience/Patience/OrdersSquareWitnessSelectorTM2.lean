module
public import Patience.OrdersRootScanTM2
public import Patience.OrdersSquareWitnessSelectorCorrect

/-! # Actual standard inner square witness selector
The zero candidate is built from the real y bank; every candidate uses
the actual root scan. Clear the persistent index before incrementing the
actual v trits, and restart only finite controls on the next iteration. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SquareWitnessSelectorTM2
open Turing Function Patience.Orders Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls)
abbrev Source := SquareWitnessSelector.Config
abbrev Phase := SquareWitnessSelector.Control
abbrev Register := Option K
abbrev Scan := RootScanTM2.Bank
inductive Bank | scan (k : Scan) | scratch | out deriving DecidableEq,Fintype
abbrev Alphabet : Bank → Type
  | .scan k => RootScanTM2.Alphabet k
  | .scratch => K
  | .out => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev yBank : Bank := .scan RootScanTM2.yBank
abbrev vBank : Bank := .scan RootScanTM2.vBank
abbrev modulus : Bank := .scan RootScanTM2.modulus
abbrev target : Bank := .scan RootScanTM2.target
abbrev indexBank : Bank := .scan RootScanTM2.indexBank

def bank (c : Source) : Stacks
  | .scan k => RootScanTM2.bank c.scan k
  | .scratch => c.scratch
  | .out => c.out
def active (c : Source) (v : Register) : Cfg :=
  ⟨some (SquareWitnessSelector.control c),v,bank c⟩
def scanLayout : Layout RootScanTM2.Alphabet Alphabet :=
  ⟨⟨Bank.scan,fun _ _ h => Bank.scan.inj h⟩,fun _ => Equiv.refl _⟩
def iterSlot : TernaryIteratorTM2.Bank → Bank
  | .word => vBank
  | .work => .scratch
def iterLayout : Layout TernaryIteratorTM2.Alphabet Alphabet :=
  ⟨⟨iterSlot,by decide⟩,fun k=>by cases k <;> exact Equiv.refl K⟩

def setPhase (c : Phase) (p : SquareWitnessSelector.Phase) : Phase := (p,c.2)
def setScan (c : Phase) (q : RootScanMachine.Control) : Phase := (c.1,q,c.2.2)
def setIter (c : Phase) (q : TernaryIterator.Control) : Phase := (c.1,c.2.1,q)
def restartScan (c : RootScanMachine.Control) : RootScanMachine.Control :=
  let ⟨_,_,b,g,_⟩ := c
  ⟨.init,.scan,b,g,true⟩
def nextCandidate (c : Phase) : Phase := (.test,restartScan c.2.1,.read true)

def machine (c : Phase) : Stmt :=
  let ⟨p,s,i⟩ := c
  match p with
  | .seed => .pop yBank (fun _ x=>x)
      (.goto (fun | none => setPhase c .restore | some x => setPhase c (.save x)))
  | .save x => .push .scratch (fun _=>x) (.goto (fun _=>setPhase c .zero))
  | .zero => .push vBank (fun _=>0) (.goto (fun _=>setPhase c .seed))
  | .restore => .pop .scratch (fun _ x=>x)
      (.goto (fun | none=>setPhase c .test | some x=>setPhase c (.replace x)))
  | .replace x => .push yBank (fun _=>x) (.goto (fun _=>setPhase c .restore))
  | .test =>
    if s.1=.done then
      .pop (.scan .out) (fun _ x=>x.map RootScanTM2.boolReg)
        (.goto (fun
          | none=>setPhase c .invalid
          | some x=>setPhase c (if x=1 then .emit true else .clear)))
    else relocate scanLayout (setScan c) (fun _=>c) (RootScanTM2.machine s)
  | .clear => .pop indexBank (fun _ x=>x.map (fun _=>0))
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
    · rw [relocate_calls];exact RootScanTM2.stack_calls s
  | advance =>
    cases i with
    | ready b => cases b <;> exact Nat.zero_le _
    | _ => simp only [machine,relocate_calls];exact (TernaryIteratorTM2.stack_calls _).trans (by decide)
  | _ => first | exact Nat.zero_le _ | exact (show 1≤4 by decide)

private theorem scan_project (c : Source) :
    project scanLayout (bank c)=RootScanTM2.bank c.scan := by
  funext k
  change List.map id _=_
  rw [List.map_id_fun];rfl
private theorem iter_project (c : Source) :
    project iterLayout (bank c)=TernaryIteratorTM2.bank (SquareWitnessSelector.iterView c) := by
  funext k
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem scan_frame (c : Source) (g : RootScanMachine.Config) (k : Bank)
    (h : ∀ z,k≠scanLayout.slot z) : bank {c with scan:=g} k=bank c k := by
  cases k with
  | scan k => exact False.elim (h k rfl)
  | _ => rfl

theorem set_y_bank (c : Source) (xs : List K) :
    bank (SquareWitnessSelector.setY c xs)=update (bank c) yBank xs := by
  funext k
  fin_cases k <;> rfl
theorem set_v_bank (c : Source) (xs : List K) :
    bank (SquareWitnessSelector.setCandidate c xs)=update (bank c) vBank xs := by
  funext k
  fin_cases k <;> rfl

private theorem iter_frame (c : Source) (g : TernaryIterator.Config) (k : Bank)
    (h : ∀ z,k≠iterLayout.slot z) : bank (SquareWitnessSelector.iterWrite c g) k=bank c k := by
  cases k with
  | scratch => exact False.elim (h .work rfl)
  | out => rfl
  | scan k =>
    change bank (SquareWitnessSelector.setCandidate c g.word) (.scan k)=_
    have hn : Bank.scan k≠vBank := h .word
    rw [set_v_bank,Function.update_of_ne hn]

private theorem scan_child (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (relocate scanLayout (setScan (SquareWitnessSelector.control c))
      (fun _=>SquareWitnessSelector.control c) (RootScanTM2.machine (RootScanMachine.control c.scan))) v (bank c)=
      active {c with scan:=RootScanMachine.step c.scan} r := by
  obtain ⟨r,h⟩ := RootScanTM2.step_refines c.scan v
  refine ⟨r,?_⟩
  exact SquareStackAux.embed_aux scanLayout (setScan (SquareWitnessSelector.control c))
    (fun _=>SquareWitnessSelector.control c) (RootScanTM2.machine (RootScanMachine.control c.scan))
    (RootScanMachine.control (RootScanMachine.step c.scan)) v r (bank c)
    (bank {c with scan:=RootScanMachine.step c.scan})
    (by rw [scan_project,scan_project];exact Option.some.inj h) (scan_frame c _)
private theorem iter_child (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (relocate iterLayout (setIter (SquareWitnessSelector.control c))
      (fun _=>SquareWitnessSelector.control c) (TernaryIteratorTM2.machine c.iter)) v (bank c)=
      active (SquareWitnessSelector.iterWrite c (TernaryIterator.step (SquareWitnessSelector.iterView c))) r := by
  let g := SquareWitnessSelector.iterView c
  let t := TernaryIterator.step g
  obtain ⟨r,h⟩ := TernaryIteratorTM2.step_refines g v
  refine ⟨r,?_⟩
  exact SquareStackAux.embed_aux iterLayout (setIter (SquareWitnessSelector.control c))
    (fun _=>SquareWitnessSelector.control c) (TernaryIteratorTM2.machine c.iter) t.pc v r (bank c)
    (bank (SquareWitnessSelector.iterWrite c t))
    (by rw [iter_project,iter_project,SquareWitnessSelector.iter_alias];exact Option.some.inj h) (iter_frame c _)

private theorem restart_scan_control (s : RootScanMachine.Config) :
    RootScanMachine.control (SquareWitnessSelector.restart s)=restartScan (RootScanMachine.control s) := rfl

private theorem first_word (c : Source) : bank c yBank=c.scan.gate.y.source := rfl
private theorem candidate_word (c : Source) : bank c vBank=SquareWitnessSelector.candidate c := rfl

theorem step_refines (c : Source) (v : Register) :
    ∃ r, TM2.step machine (active c v)=some (active (SquareWitnessSelector.step c) r) := by
  cases hp : c.phase with
  | seed =>
    refine ⟨c.scan.gate.y.source.head?,?_⟩
    cases h : c.scan.gate.y.source <;> simp only [active,TM2.step,SquareWitnessSelector.control,machine,hp,
      SquareWitnessSelector.step,TM2.stepAux,first_word,h,setPhase,List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact h.symm
  | zero =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,SquareWitnessSelector.control,machine,hp,SquareWitnessSelector.step,
      TM2.stepAux,candidate_word,setPhase]
    congr 1;congr 1;funext k;fin_cases k <;> rfl
  | replace x =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,SquareWitnessSelector.control,machine,hp,SquareWitnessSelector.step,
      TM2.stepAux,first_word,setPhase]
    congr 1;congr 1;funext k;fin_cases k <;> rfl
  | test =>
    by_cases h : c.scan.phase=.done
    · refine ⟨c.scan.out.head?.map RootScanTM2.boolReg,?_⟩
      cases he : c.scan.out with
      | nil =>
        simp only [active,TM2.step,SquareWitnessSelector.control,RootScanMachine.control,machine,hp,h,
          ite_true,SquareWitnessSelector.step,TM2.stepAux,bank,RootScanTM2.bank,he,setPhase,List.head?,List.tail]
        congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact he.symm
      | cons b bs =>
        cases b <;> simp only [active,TM2.step,SquareWitnessSelector.control,RootScanMachine.control,machine,hp,h,
          ite_true,SquareWitnessSelector.step,TM2.stepAux,bank,RootScanTM2.bank,he,setPhase,RootScanTM2.boolReg,
          List.head?,List.tail,Option.map]
        all_goals congr 1;congr 1;funext k;fin_cases k <;> rfl
    · obtain ⟨r,hr⟩ := scan_child c v
      refine ⟨r,?_⟩
      have e : machine (SquareWitnessSelector.control c)=relocate scanLayout (setScan (SquareWitnessSelector.control c))
          (fun _=>SquareWitnessSelector.control c) (RootScanTM2.machine (RootScanMachine.control c.scan)) := by
        simp only [machine,SquareWitnessSelector.control,RootScanMachine.control,hp,h,ite_false]
      have hs : SquareWitnessSelector.step c={c with scan:=RootScanMachine.step c.scan} := by
        simp only [SquareWitnessSelector.step,hp,h,ite_false]
      rw [active,TM2.step,e,hs,hr]
  | advance =>
    cases hi : c.iter with
    | ready b =>
      cases b <;> refine ⟨v,?_⟩ <;>
        simp only [active,TM2.step,SquareWitnessSelector.control,machine,hp,SquareWitnessSelector.step,
          TM2.stepAux,hi,nextCandidate,restart_scan_control,setPhase]
      all_goals rfl
    | _ =>
      obtain ⟨r,hr⟩ := iter_child c v
      refine ⟨r,?_⟩
      have e : machine (SquareWitnessSelector.control c)=relocate iterLayout (setIter (SquareWitnessSelector.control c))
          (fun _=>SquareWitnessSelector.control c) (TernaryIteratorTM2.machine c.iter) := by
        simp only [machine,SquareWitnessSelector.control,hp,hi]
      have hs : SquareWitnessSelector.step c=SquareWitnessSelector.iterWrite c
          (TernaryIterator.step (SquareWitnessSelector.iterView c)) := by
        simp only [SquareWitnessSelector.step,hp,hi]
      rw [active,TM2.step,e,hs,hr]
  | clear =>
    refine ⟨c.scan.index.source.head?.map (fun _=>0),?_⟩
    cases he : c.scan.index.source <;> simp only [active,TM2.step,SquareWitnessSelector.control,
      RootScanMachine.control,machine,hp,SquareWitnessSelector.step,TM2.stepAux,
      bank,RootScanTM2.bank,FieldFanoutActiveTM2.bank,he,setPhase,List.head?,List.tail,Option.map]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact he.symm
  | restore =>
    refine ⟨c.scratch.head?,?_⟩
    cases he : c.scratch <;> simp only [active,TM2.step,SquareWitnessSelector.control,machine,hp,
      SquareWitnessSelector.step,TM2.stepAux,bank,he,setPhase,List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> rfl
  | save | emit =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,SquareWitnessSelector.control,machine,hp,
      SquareWitnessSelector.step,TM2.stepAux,setPhase]
    congr 1;congr 1;funext k;fin_cases k <;> rfl
  | done | invalid =>
    exact ⟨v,by simp only [active,TM2.step,SquareWitnessSelector.control,machine,hp,SquareWitnessSelector.step,TM2.stepAux]⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ r,Ticks (TM2.step machine) n (active c v) (active (SquareWitnessSelector.run n c) r) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := step_refines c v
    obtain ⟨s,hs⟩ := ih (SquareWitnessSelector.step c) r
    exact ⟨s,.cons h hs⟩

end Patience.Orders.FieldSearch.SquareWitnessSelectorTM2
