module
public import Patience.OrdersProductGateTM2
public import Patience.OrdersRootGateCorrect
public import Patience.OrdersSquareStackAux

/-! # Standard root quotient coefficient gate
Both convolutions use exactly the source shared unary index and y
owners. The child lookup handoff tests the actual two empty scratch
banks using bounded peeks, not merely its control tag. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.RootGateTM2
open Turing Function Patience.Orders Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks)
open CountedStackCompiler (stackCalls)
open StoredConvolutionFrame (handoff)
abbrev Source := RootGateMachine.Config
abbrev Phase := RootGateMachine.Control
abbrev Register := Option K
abbrev Fan := FieldFanoutActiveTM2.Bank
abbrev Prod := ProductGateTM2.Bank
abbrev Lookup := TernaryLookupTM2.Bank
inductive Bank
  | y (b : Fan) | index | square (b : Prod) | multiple (b : Prod)
  | lookup (b : Lookup) | out
deriving DecidableEq, Fintype
abbrev Alphabet : Bank → Type
  | .y _ => K
  | .index => Unit
  | .square k | .multiple k => ProductGateTM2.Alphabet k
  | .lookup k => TernaryLookupTM2.Alphabet k
  | .out => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def bank (c : Source) : Stacks
  | .y k => FieldFanoutActiveTM2.bank c.y k
  | .index => c.index
  | .square (.u .source) | .square (.v .source) | .square (.index .source) => []
  | .square k => ProductGateTM2.bank c.square k
  | .multiple (.index .source) => []
  | .multiple k => ProductGateTM2.bank c.multiple k
  | .lookup .index => []
  | .lookup k => TernaryLookupTM2.bank c.lookup k
  | .out => c.out

def active (c : Source) (v : Register) : Cfg := ⟨some (RootGateMachine.control c),v,bank c⟩

def convSlot (b : Bool) : Prod → Bank
  | .u .source => if b then .y .source else .multiple (.u .source)
  | .v .source => if b then .y .copyA else .multiple (.v .source)
  | .index .source => .index
  | k => if b then .square k else .multiple k

theorem conv_inj (b : Bool) : Injective (convSlot b) := by
  cases b <;> decide

def convLayout (b : Bool) : Layout ProductGateTM2.Alphabet Alphabet :=
  ⟨⟨convSlot b,conv_inj b⟩,fun k => by
    cases b <;> cases k <;> first | exact Equiv.refl _ | (rename_i z; cases z <;> exact Equiv.refl _)⟩

def yLayout : Layout (FieldFanoutActiveTM2.Alphabet K) Alphabet :=
  ⟨⟨Bank.y,fun _ _ h => Bank.y.inj h⟩,fun _ => Equiv.refl K⟩

def lookupSlot : Lookup → Bank
  | .index => .index
  | k => .lookup k

def lookupLayout : Layout TernaryLookupTM2.Alphabet Alphabet :=
  ⟨⟨lookupSlot,by decide⟩,fun k => by cases k <;> exact Equiv.refl _⟩

def setPhase (c : Phase) (p : RootGateMachine.Phase) : Phase :=
  (p,c.2)
def setY (c : Phase) (p : FieldFanoutActiveTM2.Phase (A:=K)) : Phase :=
  let ⟨ph,_,_,s,m,l⟩ := c
  ⟨ph,p.1,p.2,s,m,l⟩
def setConv (c : Phase) (b : Bool) (p : ProductGateMachine.Control) : Phase :=
  let ⟨ph,y,t,s,m,l⟩ := c
  if b then ⟨ph,y,t,p,m,l⟩ else ⟨ph,y,t,s,p,l⟩
def setLookup (c : Phase) (p : TernaryLookupMachine.Control) : Phase :=
  let ⟨ph,y,t,s,m,_⟩ := c
  ⟨ph,y,t,s,m,p⟩

def convControl (g : ProductGateMachine.Control) : Prop :=
  g.1=.lookup ∧ g.2.2.2.2.2=.seek true
instance (g : ProductGateMachine.Control) : Decidable (convControl g) :=
  inferInstanceAs (Decidable (_ ∧ _))

def convNext (b : Bool) (c : Phase) : Stmt :=
  .goto (fun _ => setPhase c (if b then .convolution false else .lookup))
def convChild (b : Bool) (c : Phase) (g : ProductGateMachine.Control) : Stmt :=
  relocate (convLayout b) (setConv c b) (fun _ => c) (ProductGateTM2.machine g)
def peekWord (b : Bool) (q : Stmt) : Stmt :=
  if b then .peek (.square (.lookup .word)) (fun _ x => x) q
  else .peek (.multiple (.lookup .word)) (fun _ x => x) q
def peekWork (b : Bool) (q : Stmt) : Stmt :=
  if b then .peek (.square (.lookup .work)) (fun _ x => x) q
  else .peek (.multiple (.lookup .work)) (fun _ x => x) q
def convStmt (b : Bool) (c : Phase) (g : ProductGateMachine.Control) : Stmt :=
  let child := convChild b c g
  if convControl g then
    peekWord b
      (.branch (fun r => r.isNone)
        (peekWork b
          (.branch (fun r => r.isNone) (convNext b c) child))
        child)
  else child

def machine (c : Phase) : Stmt :=
  let ⟨ph,y,b,s,m,l⟩ := c
  match ph with
  | .copyY =>
    if y=.done then .goto (fun _ => setPhase c (.convolution true))
    else relocate yLayout (setY c) (fun _ => c) (FieldFanoutActiveTM2.machine (y,b))
  | .convolution side => convStmt side c (if side then s else m)
  | .lookup =>
    if l=.done then .goto (fun _ => setPhase c .loadSquare)
    else relocate lookupLayout (setLookup c) (fun _ => c) (TernaryLookupTM2.machine l)
  | .loadSquare => .pop (.square (.conv .output)) (fun _ x => x)
      (.goto (fun | none => setPhase c .mismatch | some x => setPhase c (.loadMultiple x)))
  | .loadMultiple x => .pop (.multiple (.conv .output)) (fun _ z => z)
      (.goto (fun | none => setPhase c .mismatch | some z => setPhase c (.loadTarget x z)))
  | .loadTarget x z => .pop (.lookup .output) (fun _ r => r)
      (.goto (fun
        | none => setPhase c .mismatch
        | some r => setPhase c (.emit (Gates.eval (Gates.wire x (Gates.decode (Gates.run Gates.add r z))) Gates.eq))))
  | .emit b => .push .out (fun _ => b) (.goto (fun _ => setPhase c .done))
  | .done | .mismatch => .goto (fun _ => c)

private theorem conv_calls (b : Bool) (c : Phase) (g : ProductGateMachine.Control) :
    stackCalls (convStmt b c g)≤4 := by
  have h := ProductGateTM2.stack_calls g
  cases b <;> unfold convStmt <;> split <;>
    simp only [peekWord,peekWork,Bool.false_eq_true,ite_false,ite_true,stackCalls,convChild,relocate_calls,convNext] <;> omega

theorem stack_calls (c : Phase) : stackCalls (machine c)≤4 := by
  rcases c with ⟨p,y,b,s,m,l⟩
  cases p with
  | copyY =>
    simp only [machine]
    split
    · exact Nat.zero_le _
    · rw [relocate_calls]
      exact (FieldFanoutActiveTM2.stack_calls (y,b)).trans (by decide)
  | convolution b => exact conv_calls b _ _
  | lookup =>
    simp only [machine]
    split
    · exact Nat.zero_le _
    · rw [relocate_calls]
      exact (TernaryLookupTM2.stack_calls l).trans (by decide)
  | _ => first | exact Nat.zero_le _ | exact (show 1≤4 by decide)

private theorem y_project (c : Source) : project yLayout (bank c)=FieldFanoutActiveTM2.bank c.y := by
  funext k
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem lookup_project (c : Source) :
    project lookupLayout (bank c)=TernaryLookupTM2.bank (RootGateMachine.lookupView c) := by
  funext k
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem conv_project (b : Bool) (c : Source) :
    project (convLayout b) (bank c)=ProductGateTM2.bank (RootGateMachine.convView b c) := by
  funext k
  cases b <;> cases k <;> first |
    (change List.map id _=_;rw [List.map_id_fun];rfl) |
    (rename_i z;cases z <;> (change List.map id _=_;rw [List.map_id_fun];rfl))

private theorem y_frame (c : Source) (g : StackFanoutMachine.Config K) (k : Bank)
    (h : ∀ z, k≠yLayout.slot z) : bank {c with y:=g} k=bank c k := by
  cases k with
  | y k => exact False.elim (h k rfl)
  | square k | multiple k => fin_cases k <;> rfl
  | lookup k => cases k <;> rfl
  | _ => rfl

private theorem lookup_frame (c : Source) (g : TernaryLookupMachine.Config) (k : Bank)
    (h : ∀ z, k≠lookupLayout.slot z) : bank (RootGateMachine.lookupWrite c g) k=bank c k := by
  cases k with
  | index => exact False.elim (h .index rfl)
  | lookup k =>
    by_cases hk : Bank.lookup k=lookupLayout.slot k
    · exact False.elim (h k hk)
    · cases k <;> first | rfl | exact False.elim (hk rfl)
  | square k | multiple k => fin_cases k <;> rfl
  | _ => rfl

private theorem conv_frame (b : Bool) (c : Source) (g : ProductGateMachine.Config) (k : Bank)
    (h : ∀ z, k≠(convLayout b).slot z) : bank (RootGateMachine.convWrite b c g) k=bank c k := by
  cases b with
  | false =>
    cases k with
    | index => exact False.elim (h (.index .source) rfl)
    | multiple k =>
      by_cases hk : Bank.multiple k=(convLayout false).slot k
      · exact False.elim (h k hk)
      · fin_cases k <;> first | rfl | exact False.elim (hk rfl)
    | square k => fin_cases k <;> rfl
    | lookup k => cases k <;> rfl
    | _ => rfl
  | true =>
    cases k with
    | index => exact False.elim (h (.index .source) rfl)
    | y k =>
      cases k <;> first | rfl | exact False.elim (h (.u .source) rfl) | exact False.elim (h (.v .source) rfl)
    | square k =>
      by_cases hk : Bank.square k=(convLayout true).slot k
      · exact False.elim (h k hk)
      · fin_cases k <;> first | rfl | exact False.elim (hk rfl)
    | multiple k => fin_cases k <;> rfl
    | lookup k => cases k <;> rfl
    | _ => rfl

private theorem y_child (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (relocate yLayout (setY (RootGateMachine.control c))
      (fun _ => RootGateMachine.control c) (FieldFanoutActiveTM2.machine (c.y.pc,c.y.twice))) v (bank c)=
      active {c with y := StackFanoutMachine.step c.y} r := by
  obtain ⟨r,h⟩ := FieldFanoutActiveTM2.step_refines c.y v
  refine ⟨r,?_⟩
  have he := SquareStackAux.embed_aux yLayout (setY (RootGateMachine.control c))
    (fun _ => RootGateMachine.control c) (FieldFanoutActiveTM2.machine (c.y.pc,c.y.twice))
    ((StackFanoutMachine.step c.y).pc,(StackFanoutMachine.step c.y).twice) v r
    (bank c) (bank {c with y:=StackFanoutMachine.step c.y})
    (by rw [y_project,y_project];exact Option.some.inj h)
    (y_frame c _)
  exact he

private theorem lookup_child (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (relocate lookupLayout (setLookup (RootGateMachine.control c))
      (fun _ => RootGateMachine.control c) (TernaryLookupTM2.machine c.lookup.pc)) v (bank c)=
      active (RootGateMachine.lookupWrite c (TernaryLookupMachine.step (RootGateMachine.lookupView c))) r := by
  let g := RootGateMachine.lookupView c
  let t := TernaryLookupMachine.step g
  obtain ⟨r,h⟩ := TernaryLookupTM2.step_refines g v
  refine ⟨r,?_⟩
  have he := SquareStackAux.embed_aux lookupLayout (setLookup (RootGateMachine.control c))
    (fun _ => RootGateMachine.control c) (TernaryLookupTM2.machine c.lookup.pc) t.pc v r
    (bank c) (bank (RootGateMachine.lookupWrite c t))
    (by rw [lookup_project,lookup_project,RootGateMachine.lookup_alias];exact Option.some.inj h)
    (lookup_frame c _)
  exact he

private theorem conv_child (b : Bool) (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (convChild b (RootGateMachine.control c)
      (ProductGateMachine.control (RootGateMachine.convView b c))) v (bank c)=
      active (RootGateMachine.convWrite b c (ProductGateMachine.step (RootGateMachine.convView b c))) r := by
  let g := RootGateMachine.convView b c
  let t := ProductGateMachine.step g
  obtain ⟨r,h⟩ := ProductGateTM2.step_refines g v
  refine ⟨r,?_⟩
  have he := SquareStackAux.embed_aux (convLayout b) (setConv (RootGateMachine.control c) b)
    (fun _ => RootGateMachine.control c) (ProductGateTM2.machine (ProductGateMachine.control g))
    (ProductGateMachine.control t) v r (bank c) (bank (RootGateMachine.convWrite b c t))
    (by rw [conv_project,conv_project,RootGateMachine.convolution_alias];exact Option.some.inj h)
    (conv_frame b c _)
  cases b <;> exact he

private theorem conv_control_eq (b : Bool) (c : Source) :
    ProductGateMachine.control (RootGateMachine.convView b c)=
      if b then ProductGateMachine.control c.square else ProductGateMachine.control c.multiple := by
  cases b <;> rfl

private theorem word_view_true (c : Source) : bank c (.square (.lookup .word))=c.square.lookup.word := rfl
private theorem word_view_false (c : Source) : bank c (.multiple (.lookup .word))=c.multiple.lookup.word := rfl
private theorem work_view_true (c : Source) : bank c (.square (.lookup .work))=c.square.lookup.work := rfl
private theorem work_view_false (c : Source) : bank c (.multiple (.lookup .work))=c.multiple.lookup.work := rfl

private theorem conv_step (b : Bool) (c : Source) (v : Register) :
    ∃ r, TM2.stepAux (convStmt b (RootGateMachine.control c)
      (ProductGateMachine.control (RootGateMachine.convView b c))) v (bank c)=
      active (if handoff (RootGateMachine.convView b c) then
        {c with phase := if b then .convolution false else .lookup}
        else RootGateMachine.convWrite b c (ProductGateMachine.step (RootGateMachine.convView b c))) r := by
  let g := RootGateMachine.convView b c
  change ∃ r, TM2.stepAux (convStmt b (RootGateMachine.control c) (ProductGateMachine.control g)) v (bank c)=
    active (if handoff g then {c with phase:=if b then .convolution false else .lookup}
      else RootGateMachine.convWrite b c (ProductGateMachine.step g)) r
  by_cases h : convControl (ProductGateMachine.control g)
  · have hp : g.phase=.lookup ∧ g.lookup.pc=.seek true := h
    cases hw : g.lookup.word with
    | nil =>
      cases hz : g.lookup.work with
      | nil =>
        have hh : handoff g := ⟨hp.1,hp.2,hw,hz⟩
        refine ⟨none,?_⟩
        rw [convStmt,ite_eq_left h,ite_eq_left hh]
        cases b with
        | false =>
          have hw' : bank c (.multiple (.lookup .word))=[] := hw
          have hz' : bank c (.multiple (.lookup .work))=[] := hz
          simp only [peekWord,peekWork,ite_false,Bool.false_eq_true,TM2.stepAux,hw',hz',List.head?_nil,
            Option.isNone_none,Bool.cond_true,convNext]
          rfl
        | true =>
          have hw' : bank c (.square (.lookup .word))=[] := hw
          have hz' : bank c (.square (.lookup .work))=[] := hz
          simp only [peekWord,peekWork,ite_true,TM2.stepAux,hw',hz',List.head?_nil,
            Option.isNone_none,Bool.cond_true,convNext]
          rfl
      | cons x xs =>
        have hh : ¬handoff g := by intro e;have h0 := hz.symm.trans e.2.2.2;cases h0
        obtain ⟨r,hr⟩ := conv_child b c (some x)
        refine ⟨r,?_⟩
        rw [convStmt,ite_eq_left h,ite_eq_right hh]
        cases b with
        | false =>
          have hw' : bank c (.multiple (.lookup .word))=[] := hw
          have hz' : bank c (.multiple (.lookup .work))=x::xs := hz
          simp only [peekWord,peekWork,ite_false,Bool.false_eq_true,TM2.stepAux,hw',hz',
            List.head?_nil,List.head?_cons,Option.isNone_none,Option.isNone_some,Bool.cond_true,Bool.cond_false]
          exact hr
        | true =>
          have hw' : bank c (.square (.lookup .word))=[] := hw
          have hz' : bank c (.square (.lookup .work))=x::xs := hz
          simp only [peekWord,peekWork,ite_true,TM2.stepAux,hw',hz',List.head?_nil,List.head?_cons,
            Option.isNone_none,Option.isNone_some,Bool.cond_true,Bool.cond_false]
          exact hr
    | cons x xs =>
      have hh : ¬handoff g := by intro e;have h0 := hw.symm.trans e.2.2.1;cases h0
      obtain ⟨r,hr⟩ := conv_child b c (some x)
      refine ⟨r,?_⟩
      rw [convStmt,ite_eq_left h,ite_eq_right hh]
      cases b with
      | false =>
        have hw' : bank c (.multiple (.lookup .word))=x::xs := hw
        simp only [peekWord,ite_false,Bool.false_eq_true,TM2.stepAux,hw',List.head?_cons,Option.isNone_some,Bool.cond_false]
        exact hr
      | true =>
        have hw' : bank c (.square (.lookup .word))=x::xs := hw
        simp only [peekWord,ite_true,TM2.stepAux,hw',List.head?_cons,Option.isNone_some,Bool.cond_false]
        exact hr
  · have hh : ¬handoff g := fun e => h ⟨e.1,e.2.1⟩
    obtain ⟨r,hr⟩ := conv_child b c v
    refine ⟨r,?_⟩
    rw [convStmt,ite_eq_right h,ite_eq_right hh]
    exact hr

theorem step_refines (c : Source) (v : Register) :
    ∃ r, TM2.step machine (active c v)=some (active (RootGateMachine.step c) r) := by
  cases hp : c.phase with
  | copyY =>
    by_cases h : c.y.pc=.done
    · refine ⟨v,?_⟩
      have e : machine (RootGateMachine.control c)=
          .goto (fun _=>setPhase (RootGateMachine.control c) (.convolution true)) := by
        simp only [RootGateMachine.control,machine,hp,h,ite_true]
      have hs : RootGateMachine.step c={c with phase:=.convolution true} := by
        simp only [RootGateMachine.step,hp,h,ite_true]
      rw [active,TM2.step,e,hs]
      rfl
    · obtain ⟨r,hr⟩ := y_child c v
      refine ⟨r,?_⟩
      have e : machine (RootGateMachine.control c)=relocate yLayout (setY (RootGateMachine.control c))
          (fun _=>RootGateMachine.control c) (FieldFanoutActiveTM2.machine (c.y.pc,c.y.twice)) := by
        simp only [machine,RootGateMachine.control,hp,h,ite_false]
      have hs : RootGateMachine.step c={c with y:=StackFanoutMachine.step c.y} := by
        simp only [RootGateMachine.step,hp,h,ite_false]
      rw [active,TM2.step,e,hs,hr]
  | convolution b =>
    obtain ⟨r,hr⟩ := conv_step b c v
    refine ⟨r,?_⟩
    have e : machine (RootGateMachine.control c)=
        convStmt b (RootGateMachine.control c) (ProductGateMachine.control (RootGateMachine.convView b c)) := by
      rw [conv_control_eq]
      simp only [machine,RootGateMachine.control,hp]
    have hs : RootGateMachine.step c=if handoff (RootGateMachine.convView b c) then
        {c with phase:=if b then .convolution false else .lookup}
        else RootGateMachine.convWrite b c (ProductGateMachine.step (RootGateMachine.convView b c)) := by
      simp only [RootGateMachine.step,hp]
    rw [active,TM2.step,e,hs,hr]
  | lookup =>
    by_cases h : c.lookup.pc=.done
    · refine ⟨v,?_⟩
      have e : machine (RootGateMachine.control c)=
          .goto (fun _=>setPhase (RootGateMachine.control c) .loadSquare) := by
        simp only [RootGateMachine.control,machine,hp,h,ite_true]
      have hs : RootGateMachine.step c={c with phase:=.loadSquare} := by
        simp only [RootGateMachine.step,hp,h,ite_true]
      rw [active,TM2.step,e,hs]
      rfl
    · obtain ⟨r,hr⟩ := lookup_child c v
      refine ⟨r,?_⟩
      have e : machine (RootGateMachine.control c)=relocate lookupLayout (setLookup (RootGateMachine.control c))
          (fun _=>RootGateMachine.control c) (TernaryLookupTM2.machine c.lookup.pc) := by
        simp only [machine,RootGateMachine.control,hp,h,ite_false]
      have hs : RootGateMachine.step c=RootGateMachine.lookupWrite c (TernaryLookupMachine.step (RootGateMachine.lookupView c)) := by
        simp only [RootGateMachine.step,hp,h,ite_false]
      rw [active,TM2.step,e,hs,hr]
  | loadSquare =>
    refine ⟨c.square.conv.output.head?,?_⟩
    cases h : c.square.conv.output <;>
      simp only [active,TM2.step,RootGateMachine.control,machine,hp,RootGateMachine.step,
        TM2.stepAux,bank,ProductGateTM2.bank,ProductGateTM2.convBank,TernaryConvolutionInputTM2.bank,h,setPhase,
        List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact h.symm
  | loadMultiple x =>
    refine ⟨c.multiple.conv.output.head?,?_⟩
    cases h : c.multiple.conv.output <;>
      simp only [active,TM2.step,RootGateMachine.control,machine,hp,RootGateMachine.step,
        TM2.stepAux,bank,ProductGateTM2.bank,ProductGateTM2.convBank,TernaryConvolutionInputTM2.bank,h,setPhase,
        List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact h.symm
  | loadTarget x m =>
    refine ⟨c.lookup.output.head?,?_⟩
    cases h : c.lookup.output <;>
      simp only [active,TM2.step,RootGateMachine.control,machine,hp,RootGateMachine.step,
        TM2.stepAux,bank,TernaryLookupTM2.bank,h,setPhase,List.head?,List.tail]
    all_goals congr 1;congr 1;funext k;fin_cases k <;> first | rfl | exact h.symm
  | emit b =>
    refine ⟨v,?_⟩
    simp only [active,TM2.step,RootGateMachine.control,machine,hp,RootGateMachine.step,TM2.stepAux,setPhase]
    congr 1;congr 1;funext k;fin_cases k <;> rfl
  | done | mismatch =>
    exact ⟨v,by simp only [active,TM2.step,RootGateMachine.control,machine,hp,RootGateMachine.step,TM2.stepAux]⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ r,Ticks (TM2.step machine) n (active c v) (active (RootGateMachine.run n c) r) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := step_refines c v
    obtain ⟨s,hs⟩ := ih (RootGateMachine.step c) r
    exact ⟨s,.cons h hs⟩

end Patience.Orders.FieldSearch.RootGateTM2
