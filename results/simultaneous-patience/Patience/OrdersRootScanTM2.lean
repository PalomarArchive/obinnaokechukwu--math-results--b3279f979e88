module
public import Patience.OrdersRootGateTM2
public import Patience.OrdersFieldUnaryFanoutTM2
public import Patience.OrdersRootScanCorrect

/-! # Actual standard root scan
One actual persistent unary index and its fanout copy lend the index to
each root gate. Five residual trit owners are popped one symbol at a time.
The advance instruction resets only finite controls and pushes one token. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.RootScanTM2
open Turing Function Patience.Orders Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls)
abbrev Source := RootScanMachine.Config
abbrev Phase := RootScanMachine.Control
abbrev Register := Option K
abbrev Fan := FieldFanoutActiveTM2.Bank
abbrev Gate := RootGateTM2.Bank
inductive Bank
  | index (b : Fan) | remaining | scratch | gate (b : Gate) | out
deriving DecidableEq, Fintype
abbrev Alphabet : Bank → Type
  | .index _ | .remaining => Unit
  | .scratch => K
  | .gate k => RootGateTM2.Alphabet k
  | .out => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def bank (c : Source) : Stacks
  | .index k => FieldFanoutActiveTM2.bank c.index k
  | .remaining => c.remaining
  | .scratch => c.scratch
  | .gate .index => []
  | .gate k => RootGateTM2.bank c.gate k
  | .out => c.out
def active (c : Source) (v : Register) : Cfg := ⟨some (RootScanMachine.control c),v,bank c⟩
def gateSlot : Gate → Bank
  | .index => .index .copyA
  | k => .gate k
def gateLayout : Layout RootGateTM2.Alphabet Alphabet :=
  ⟨⟨gateSlot,by intro x y h;cases x <;> cases y <;> simp_all [gateSlot]⟩,
    fun k => by cases k <;> exact Equiv.refl _⟩
def indexLayout : Layout (FieldFanoutActiveTM2.Alphabet Unit) Alphabet :=
  ⟨⟨Bank.index,fun _ _ h => Bank.index.inj h⟩,fun _ => Equiv.refl Unit⟩
abbrev modulus : Bank := .gate (.multiple (.u .source))
abbrev target : Bank := .gate (.lookup .word)
abbrev yBank : Bank := .gate (.y .source)
abbrev vBank : Bank := .gate (.multiple (.v .source))
abbrev indexBank : Bank := .index .source

def residualKey : RootScanMachine.Residual → Bank
  | .y => .gate (.y .copyA)
  | .yyLeft => .gate (.square (.u .copyA))
  | .yyRight => .gate (.square (.v .copyA))
  | .mvLeft => .gate (.multiple (.u .copyA))
  | .mvRight => .gate (.multiple (.v .copyA))

def setPhase (c : Phase) (p : RootScanMachine.Phase) : Phase := (p,c.2)
def setIndex (c : Phase) (q : FieldFanoutActiveTM2.Phase (A:=Unit)) : Phase :=
  let ⟨p,_,_,g,b⟩ := c
  ⟨p,q.1,q.2,g,b⟩
def setGate (c : Phase) (q : RootGateMachine.Control) : Phase :=
  let ⟨p,i,b,_,a⟩ := c
  ⟨p,i,b,q,a⟩
def setAcc (c : Phase) (a : Bool) : Phase :=
  let ⟨p,i,b,g,_⟩ := c
  ⟨p,i,b,g,a⟩
def restartProd (ml mr : Bool) (g : ProductGateMachine.Control) : ProductGateMachine.Control :=
  let ⟨_,u,v,i,_,_⟩ := g
  ⟨.copyLeft,(.scan,u.2),(.scan,v.2),(.scan,i.2),
    ⟨.buildLeft,.seek ml true,.seek mr false,.left 0⟩,.seek true⟩
def restartGate (g : RootGateMachine.Control) : RootGateMachine.Control :=
  let ⟨_,_,b,s,m,_⟩ := g
  ⟨.copyY,.scan,b,restartProd false false s,restartProd true false m,.seek false⟩
def nextAdvance (c : Phase) : Phase :=
  let ⟨_,_,b,g,a⟩ := c
  ⟨.next,.scan,b,restartGate g,a⟩

def boolReg (b : Bool) : K := if b then 1 else 0
def drainStmt (r : RootScanMachine.Residual) (c : Phase) : Stmt :=
  let q := .goto (fun | none => setPhase c (RootScanMachine.afterDrain r) | some _ => c)
  match r with
  | .y => .pop (.gate (.y .copyA)) (fun _ x => x) q
  | .yyLeft => .pop (.gate (.square (.u .copyA))) (fun _ x => x) q
  | .yyRight => .pop (.gate (.square (.v .copyA))) (fun _ x => x) q
  | .mvLeft => .pop (.gate (.multiple (.u .copyA))) (fun _ x => x) q
  | .mvRight => .pop (.gate (.multiple (.v .copyA))) (fun _ x => x) q
def machine (c : Phase) : Stmt :=
  let ⟨p,i,b,g,a⟩ := c
  match p with
  | .init => .pop target (fun _ x => x)
      (.goto (fun | none => setPhase c .initLeading | some x => setPhase c (.initSave x)))
  | .initSave x => .push .scratch (fun _ => x) (.goto (fun _ => setPhase c .initMark))
  | .initMark => .push .remaining (fun _ => ()) (.goto (fun _ => setPhase c .initMarkAgain))
  | .initMarkAgain => .push .remaining (fun _ => ()) (.goto (fun _ => setPhase c .init))
  | .initLeading => .push .remaining (fun _ => ()) (.goto (fun _ => setPhase c .restore))
  | .restore => .pop .scratch (fun _ x => x)
      (.goto (fun | none => setPhase c .next | some x => setPhase c (.replace x)))
  | .replace x => .push target (fun _ => x) (.goto (fun _ => setPhase c .restore))
  | .next => .pop .remaining (fun _ x => x.map (fun _ => 0))
      (.goto (fun | none => setPhase c .emit | some _ => setPhase c .copyIndex))
  | .copyIndex =>
    if i=.done then .goto (fun _ => setPhase c .gate)
    else relocate indexLayout (setIndex c) (fun _ => c) (UnaryFanoutTM2.machine (i,b))
  | .gate =>
    if g.1=.done then
      .pop (.gate .out) (fun _ x => x.map boolReg)
        (.goto (fun
          | none => setPhase c .mismatch
          | some x => setPhase (setAcc c (a && (x==1))) (.drain .y)))
    else relocate gateLayout (setGate c) (fun _ => c) (RootGateTM2.machine g)
  | .drain r => drainStmt r c
  | .advance => .push indexBank (fun _ => ()) (.goto (fun _ => nextAdvance c))
  | .emit => .push .out (fun _ => a) (.goto (fun _ => setPhase c .done))
  | .done | .mismatch => .goto (fun _ => c)

theorem stack_calls (c : Phase) : stackCalls (machine c)≤4 := by
  rcases c with ⟨p,i,b,g,a⟩
  cases p with
  | copyIndex =>
    simp only [machine]
    split
    · exact Nat.zero_le _
    · rw [relocate_calls];exact (UnaryFanoutTM2.stack_calls (i,b)).trans (by decide)
  | gate =>
    simp only [machine]
    split
    · exact (show 1≤4 by decide)
    · rw [relocate_calls];exact RootGateTM2.stack_calls g
  | drain r => cases r <;> exact (show 1≤4 by decide)
  | _ => first | exact Nat.zero_le _ | exact (show 1≤4 by decide)

private theorem index_project (c : Source) :
    project indexLayout (bank c)=FieldFanoutActiveTM2.bank c.index := by
  funext k
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem gate_project (c : Source) :
    project gateLayout (bank c)=RootGateTM2.bank (RootScanMachine.gateView c) := by
  funext k
  fin_cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem index_frame (c : Source) (g : StackFanoutMachine.Config Unit) (k : Bank)
    (h : ∀ z, k≠indexLayout.slot z) : bank {c with index:=g} k=bank c k := by
  cases k with
  | index k => exact False.elim (h k rfl)
  | gate k => cases k <;> rfl
  | _ => rfl
private theorem gate_frame (c : Source) (g : RootGateMachine.Config) (k : Bank)
    (h : ∀ z, k≠gateLayout.slot z) : bank (RootScanMachine.gateWrite c g) k=bank c k := by
  cases k with
  | index k => cases k <;> first | rfl | exact False.elim (h .index rfl)
  | gate k =>
    by_cases hk : Bank.gate k=gateLayout.slot k
    · exact False.elim (h k hk)
    · cases k <;> first | rfl | exact False.elim (hk rfl)
  | _ => rfl

private theorem index_child (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (relocate indexLayout (setIndex (RootScanMachine.control c))
      (fun _ => RootScanMachine.control c) (UnaryFanoutTM2.machine (c.index.pc,c.index.twice))) v (bank c)=
      active {c with index := StackFanoutMachine.step c.index} r := by
  obtain ⟨r,h⟩ := UnaryFanoutTM2.step_refines c.index v
  refine ⟨r,?_⟩
  exact SquareStackAux.embed_aux indexLayout (setIndex (RootScanMachine.control c))
    (fun _ => RootScanMachine.control c) (UnaryFanoutTM2.machine (c.index.pc,c.index.twice))
    ((StackFanoutMachine.step c.index).pc,(StackFanoutMachine.step c.index).twice) v r
    (bank c) (bank {c with index:=StackFanoutMachine.step c.index})
    (by rw [index_project,index_project];exact Option.some.inj h)
    (index_frame c _)
private theorem gate_child (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (relocate gateLayout (setGate (RootScanMachine.control c))
      (fun _ => RootScanMachine.control c) (RootGateTM2.machine (RootGateMachine.control c.gate))) v (bank c)=
      active (RootScanMachine.gateWrite c (RootGateMachine.step (RootScanMachine.gateView c))) r := by
  let g := RootScanMachine.gateView c
  let t := RootGateMachine.step g
  obtain ⟨r,h⟩ := RootGateTM2.step_refines g v
  refine ⟨r,?_⟩
  exact SquareStackAux.embed_aux gateLayout (setGate (RootScanMachine.control c))
    (fun _ => RootScanMachine.control c) (RootGateTM2.machine (RootGateMachine.control g))
    (RootGateMachine.control t) v r (bank c) (bank (RootScanMachine.gateWrite c t))
    (by rw [gate_project,gate_project,RootScanMachine.gate_alias];exact Option.some.inj h)
    (gate_frame c _)

private theorem restart_control (g : RootGateMachine.Config) :
    RootGateMachine.control (RootScanMachine.restart g)=restartGate (RootGateMachine.control g) := rfl

theorem step_refines (c : Source) (v : Register) :
    ∃ r, TM2.step machine (active c v)=some (active (RootScanMachine.step c) r) := by
  cases hp : c.phase with
  | copyIndex =>
    by_cases h : c.index.pc=.done
    · refine ⟨v,?_⟩
      have e : machine (RootScanMachine.control c)=.goto (fun _=>setPhase (RootScanMachine.control c) .gate) := by
        simp only [machine,RootScanMachine.control,hp,h,ite_true]
      have hs : RootScanMachine.step c={c with phase:=.gate} := by simp only [RootScanMachine.step,hp,h,ite_true]
      rw [active,TM2.step,e,hs]
      rfl
    · obtain ⟨r,hr⟩ := index_child c v
      refine ⟨r,?_⟩
      have e : machine (RootScanMachine.control c)=relocate indexLayout (setIndex (RootScanMachine.control c))
          (fun _=>RootScanMachine.control c) (UnaryFanoutTM2.machine (c.index.pc,c.index.twice)) := by
        simp only [machine,RootScanMachine.control,hp,h,ite_false]
      have hs : RootScanMachine.step c={c with index:=StackFanoutMachine.step c.index} := by
        simp only [RootScanMachine.step,hp,h,ite_false]
      rw [active,TM2.step,e,hs,hr]
  | gate =>
    by_cases h : c.gate.phase=.done
    · refine ⟨c.gate.out.head?.map boolReg,?_⟩
      cases he : c.gate.out with
      | nil =>
        simp only [active,TM2.step,RootScanMachine.control,machine,hp,RootGateMachine.control,h,
          ite_true,RootScanMachine.step,TM2.stepAux,bank,RootGateTM2.bank,he,setPhase,List.head?,List.tail]
        congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact he.symm
      | cons b bs =>
        cases b <;> simp only [active,TM2.step,RootScanMachine.control,machine,hp,RootGateMachine.control,h,
          ite_true,RootScanMachine.step,TM2.stepAux,bank,RootGateTM2.bank,he,setPhase,setAcc,boolReg,List.head?,List.tail,
          Option.map]
        all_goals congr 1;congr 1;funext k;fin_cases k <;> rfl
    · obtain ⟨r,hr⟩ := gate_child c v
      refine ⟨r,?_⟩
      have e : machine (RootScanMachine.control c)=relocate gateLayout (setGate (RootScanMachine.control c))
          (fun _=>RootScanMachine.control c) (RootGateTM2.machine (RootGateMachine.control c.gate)) := by
        simp only [machine,RootScanMachine.control,hp,RootGateMachine.control,h,ite_false]
      have hs : RootScanMachine.step c=RootScanMachine.gateWrite c (RootGateMachine.step (RootScanMachine.gateView c)) := by
        simp only [RootScanMachine.step,hp,h,ite_false]
      rw [active,TM2.step,e,hs,hr]
  | init =>
    refine ⟨c.gate.lookup.word.head?,?_⟩
    cases h : c.gate.lookup.word <;> simp only [active,TM2.step,RootScanMachine.control,machine,hp,
      RootScanMachine.step,TM2.stepAux,bank,RootGateTM2.bank,TernaryLookupTM2.bank,h,setPhase,List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact h.symm
  | restore =>
    refine ⟨c.scratch.head?,?_⟩
    cases h : c.scratch <;> simp only [active,TM2.step,RootScanMachine.control,machine,hp,
      RootScanMachine.step,TM2.stepAux,bank,h,setPhase,List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> rfl
  | next =>
    refine ⟨c.remaining.head?.map (fun _=>0),?_⟩
    cases h : c.remaining <;> simp only [active,TM2.step,RootScanMachine.control,machine,hp,
      RootScanMachine.step,TM2.stepAux,bank,h,setPhase,List.head?,List.tail,Option.map]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> rfl
  | drain r =>
    refine ⟨(RootScanMachine.residual r c.gate).head?,?_⟩
    cases h : RootScanMachine.residual r c.gate <;> cases r <;> simp only [RootScanMachine.residual] at h <;>
      simp only [active,TM2.step,RootScanMachine.control,machine,hp,RootScanMachine.step,
        TM2.stepAux,drainStmt,RootScanMachine.residual,RootScanMachine.setResidual,RootGateTM2.bank,
        ProductGateTM2.bank,FieldFanoutActiveTM2.bank,bank,h,setPhase,List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact h.symm
  | advance =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,RootScanMachine.control,machine,hp,RootScanMachine.step,
      TM2.stepAux,nextAdvance,restart_control]
    congr 1;congr 1;funext k;fin_cases k <;> rfl
  | done | mismatch =>
    exact ⟨v,by simp only [active,TM2.step,RootScanMachine.control,machine,hp,RootScanMachine.step,TM2.stepAux]⟩
  | _ =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,RootScanMachine.control,machine,hp,RootScanMachine.step,TM2.stepAux,setPhase]
    congr 1;congr 1;funext k;fin_cases k <;> rfl

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ r,Ticks (TM2.step machine) n (active c v) (active (RootScanMachine.run n c) r) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := step_refines c v
    obtain ⟨s,hs⟩ := ih (RootScanMachine.step c) r
    exact ⟨s,.cons h hs⟩

end Patience.Orders.FieldSearch.RootScanTM2
