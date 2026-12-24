module
public import Patience.OrdersSplitDegreeTM2
public import Patience.OrdersFieldUnaryFanoutTM2
public import Patience.OrdersStackExactStep
public import Patience.OrdersModulusDegreeMachine

/-! Standard actual exhaustive degree scan of the modulus. The split
degree's real unary input aliases the produced index copy, the target
word is restored physically, and residual candidates are drained. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ModulusDegreeTM2
open Turing Function Patience.Orders
open Patience.Orders.Binary StackLinker StackExactStep ConditionalTM2 CountedStackCompiler
abbrev Source := ModulusDegreeMachine.Config
abbrev Phase := ModulusDegreeMachine.Control
abbrev Register := Option K
abbrev S := SplitDegreeTM2.Bank
abbrev F := UnaryFanoutTM2.Bank
inductive Bank | split (b : S) | index (b : F) | remaining | scratch | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .split b => SplitDegreeTM2.Alphabet b
  | .index _ | .remaining => Unit
  | .scratch => K
  | .out => Bool
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .split b => SplitDegreeTM2.bankSymbols b
  | .index _ | .remaining => inferInstanceAs (Fintype Unit)
  | .scratch => inferInstanceAs (Fintype K)
  | .out => inferInstanceAs (Fintype Bool)
abbrev Stacks := ∀ b : Bank,List (Alphabet b)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev control := ModulusDegreeMachine.control

abbrev wordBank : Bank := .split SplitDegreeTM2.wordW
abbrev residualBank : Bank := .split SplitDegreeTM2.wordU
def splitSlot : S → Bank
  | .degree => .index .copyA
  | b => .split b
def splitLayout : Layout SplitDegreeTM2.Alphabet Alphabet :=
  ⟨⟨splitSlot,by intro a b h; cases a <;> cases b <;> simp_all [splitSlot]⟩,
    fun b=>by cases b <;> exact Equiv.refl _⟩
def indexLayout : Layout UnaryFanoutTM2.Alphabet Alphabet :=
  ⟨⟨Bank.index,fun _ _ h=>Bank.index.inj h⟩,fun _=>Equiv.refl _⟩
def phaseTag (p : Phase) (q : ModulusDegreeMachine.Phase) : Phase := (q,p.2)
def splitTag (p : Phase) (q : SplitDegreeMachine.Control) : Phase := (p.1,q,p.2.2)
def indexTag (p : Phase) (q : UnaryFanoutTM2.Phase) : Phase := (p.1,p.2.1,q.1,q.2,p.2.2.2.2)
def accTag (p : Phase) (a : Bool) : Phase := (p.1,p.2.1,p.2.2.1,p.2.2.2.1,a)
def restartSplit (p : SplitDegreeMachine.Control) : SplitDegreeMachine.Control :=
  (.seedFirst,SplitDegreeTM2.resetControl p.2.1,.read true,true)
def advanceControl (p : Phase) : Phase :=
  (.next,restartSplit p.2.1,.scan,p.2.2.2.1,p.2.2.2.2)

def jump (p : Phase) (q : ModulusDegreeMachine.Phase) : Stmt := .goto (fun _=>phaseTag p q)

def machine (p : Phase) : Stmt :=
  match p.1 with
  | .seed => .pop wordBank (fun _ x=>x) (.goto (fun
      | none=>phaseTag p .restore | some x=>phaseTag p (.save x)))
  | .save x => .push .scratch (fun _=>x) (jump p .mark)
  | .mark => .push .remaining (fun _=>()) (jump p .seed)
  | .restore => .pop .scratch (fun _ x=>x) (.goto (fun
      | none=>phaseTag p .next | some x=>phaseTag p (.replace x)))
  | .replace x => .push wordBank (fun _=>x) (jump p .restore)
  | .next => .pop .remaining (fun _ x=>x.map (fun _=>0)) (.goto (fun
      | none=>phaseTag p .emit | some _=>phaseTag p .copyDegree))
  | .copyDegree =>
    if p.2.2.1=.done then jump p .test else
      relocate indexLayout (indexTag p) (fun _=>p) (UnaryFanoutTM2.machine (p.2.2.1,p.2.2.2.1))
  | .test =>
    if p.2.1.1=.done then
      .pop (.split .out) (fun _ x=>x.map (fun b=>if b then 1 else 0)) (.goto (fun
        | none=>phaseTag p .invalid
        | some x=>accTag (phaseTag p .clear) (p.2.2.2.2 && decide (x=1))))
    else relocate splitLayout (splitTag p) (fun _=>p) (SplitDegreeTM2.machine p.2.1)
  | .clear => .pop residualBank (fun _ x=>x) (.goto (fun
      | none=>phaseTag p .advance | some _=>p))
  | .advance => .push (.index .source) (fun _=>()) (.goto (fun _=>advanceControl p))
  | .emit => .push .out (fun _=>p.2.2.2.2) (jump p .done)
  | .done => jump p .done
  | .invalid => jump p .invalid

def splitBank (c : SplitDegreeMachine.Config) : ∀ b : S,List (SplitDegreeTM2.Alphabet b)
  | .degree => []
  | b => SplitDegreeTM2.bank c b
def bank (c : Source) : Stacks
  | .split b => splitBank c.split b
  | .index b => UnaryFanoutTM2.bank c.index b
  | .remaining => c.remaining
  | .scratch => c.scratch
  | .out => c.out
def active (c : Source) (v : Register) : Cfg := ⟨some (control c),v,bank c⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  rcases p with ⟨p,s,i,b,a⟩
  cases p <;> simp only [machine]
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (UnaryFanoutTM2.stack_calls (i,b)).trans (by decide)
  · split
    · exact Nat.le_succ 1
    · rw [relocate_calls]; exact SplitDegreeTM2.stack_calls s
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.zero_le _
  · exact Nat.zero_le _
private theorem index_project (c : Source) : project indexLayout (bank c)=UnaryFanoutTM2.bank c.index := by
  funext b
  change List.map id _=_
  rw [List.map_id_fun]; rfl
private theorem split_project (c : Source) :
    project splitLayout (bank c)=SplitDegreeTM2.bank (ModulusDegreeMachine.splitView c) := by
  funext b
  cases b <;> (change List.map id _=_; rw [List.map_id_fun]; rfl)

-- Direct source record projections from the physical aliases.
theorem word_view (c : Source) : bank c wordBank=ModulusDegreeMachine.word c := rfl
theorem residual_view (c : Source) : bank c residualBank=ModulusDegreeMachine.residual c := rfl

theorem set_word_bank (c : Source) (xs : List K) :
    bank (ModulusDegreeMachine.setWord c xs)=Function.update (bank c) wordBank xs := by
  funext b
  cases b with
  | split b =>
    cases b with
    | row b =>
      change SplitDegreeTM2.bank {c.split with row:=SplitFactorRowMachine.setW c.split.row xs} (.row b)=_
      rw [SplitDegreeTM2.bank_setWordW]
      by_cases h : SplitDegreeTM2.Bank.row b=SplitDegreeTM2.wordW
      · cases h; rfl
      · rw [Function.update_of_ne h,Function.update_of_ne (fun e=>h (Bank.split.inj e))]
        rfl
    | _ => rfl
  | _ => rfl

theorem set_residual_bank (c : Source) (xs : List K) :
    bank (ModulusDegreeMachine.setResidual c xs)=Function.update (bank c) residualBank xs := by
  funext b
  cases b with
  | split b =>
    cases b with
    | row b =>
      change SplitDegreeTM2.bank {c.split with row:=SplitFactorRowMachine.setU c.split.row xs} (.row b)=_
      rw [SplitDegreeTM2.bank_setWordU]
      by_cases h : SplitDegreeTM2.Bank.row b=SplitDegreeTM2.wordU
      · cases h; rfl
      · rw [Function.update_of_ne h,Function.update_of_ne (fun e=>h (Bank.split.inj e))]
        rfl
    | _ => rfl
  | _ => rfl

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (ModulusDegreeMachine.step c) z) := by
  rcases c with ⟨p,s,i,n,w,a,o⟩
  cases p with
  | seed =>
    let c : Source := ⟨.seed,s,i,n,w,a,o⟩
    refine ⟨(ModulusDegreeMachine.word c).head?,?_⟩
    change TM2.step machine (active c v)=some (active (ModulusDegreeMachine.step c) _)
    cases h : ModulusDegreeMachine.word c with
    | nil =>
      have e : ModulusDegreeMachine.step c={c with phase:=.restore} := by
        change (match ModulusDegreeMachine.word c with | []=>_ | x::xs=>_) = _
        rw [h]
      rw [e]
      have hv : bank c wordBank=[] := (word_view c).trans h
      simp only [active,machine,ModulusDegreeMachine.control,c,TM2.step,TM2.stepAux,phaseTag] at ⊢
      rw [show bank ⟨.seed,s,i,n,w,a,o⟩ wordBank=[] from hv]
      simp only [List.head?_nil,List.tail_nil,Option.some.injEq]
      congr 1
      funext b
      by_cases hb : b=wordBank
      · subst b; rw [Function.update_self]; exact hv.symm
      · rw [Function.update_of_ne hb]; rfl
    | cons x xs =>
      have e : ModulusDegreeMachine.step c={ModulusDegreeMachine.setWord c xs with phase:=.save x} := by
        change (match ModulusDegreeMachine.word c with | []=>_ | x::xs=>_) = _
        rw [h]
      rw [e]
      have hv : bank c wordBank=x::xs := (word_view c).trans h
      have hb : bank {ModulusDegreeMachine.setWord c xs with phase:=.save x}=Function.update (bank c) wordBank xs := set_word_bank c xs
      change TM2.step machine (active c v)=some ⟨some (phaseTag (control c) (.save x)),
        (x::xs).head?,bank {ModulusDegreeMachine.setWord c xs with phase:=.save x}⟩
      rw [hb]
      simp only [active,machine,ModulusDegreeMachine.control,c,TM2.step,TM2.stepAux,phaseTag]
      rw [show bank ⟨.seed,s,i,n,w,a,o⟩ wordBank=x::xs from hv]
      rfl
  | save x =>
    refine ⟨v,?_⟩
    simp only [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,jump,phaseTag,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext b; cases b <;> rfl
  | mark =>
    refine ⟨v,?_⟩
    simp only [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,jump,phaseTag,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext b; cases b <;> rfl
  | restore =>
    refine ⟨w.head?,?_⟩
    cases w <;> simp only [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,phaseTag,TM2.step,TM2.stepAux,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> rfl
  | replace x =>
    let c : Source := ⟨.replace x,s,i,n,w,a,o⟩
    refine ⟨v,?_⟩
    have hb : bank (ModulusDegreeMachine.step c)=Function.update (bank c) wordBank (x::ModulusDegreeMachine.word c) :=
      set_word_bank c _
    change TM2.step machine (active c v)=some ⟨some (phaseTag (control c) .restore),v,bank (ModulusDegreeMachine.step c)⟩
    rw [hb]
    simp only [active,machine,ModulusDegreeMachine.control,c,jump,phaseTag,TM2.step,TM2.stepAux]
    rfl
  | next =>
    refine ⟨n.head?.map (fun _=>0),?_⟩
    cases n <;> simp only [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,phaseTag,TM2.step,TM2.stepAux,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> rfl
  | copyDegree =>
    let c : Source := ⟨.copyDegree,s,i,n,w,a,o⟩
    by_cases h : i.pc=.done
    · refine ⟨v,?_⟩
      simp [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,jump,phaseTag,h,TM2.step,TM2.stepAux]
      rfl
    · obtain ⟨z,hz⟩ := UnaryFanoutTM2.step_refines i v
      let t := {c with index:=StackFanoutMachine.step i}
      have e : ModulusDegreeMachine.step c=t := by simp [c,t,ModulusDegreeMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c v)=some (active (ModulusDegreeMachine.step c) z)
      rw [e]
      apply embed_step indexLayout (indexTag (control c)) (fun _=>control c) UnaryFanoutTM2.machine machine
        (i.pc,i.twice) ((StackFanoutMachine.step i).pc,(StackFanoutMachine.step i).twice) v z (bank c) (bank t)
      · simp [c,indexTag,ModulusDegreeMachine.control,machine,h]
      · rw [index_project,index_project]; exact hz
      · intro j hj; cases j with | index b => exact False.elim (hj b rfl) | _ => rfl
  | test =>
    let c : Source := ⟨.test,s,i,n,w,a,o⟩
    by_cases h : s.phase=.done
    · refine ⟨s.out.head?.map (fun b=>if b then 1 else 0),?_⟩
      rcases s with ⟨sp,row,d,it,sw,sa,out⟩
      change sp=.done at h
      subst sp
      cases out with
      | nil =>
        simp [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,phaseTag,
          SplitDegreeMachine.control,TM2.step,TM2.stepAux,bank,splitBank,SplitDegreeTM2.bank]
        funext b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl)
      | cons b bs =>
        cases b <;> simp [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,phaseTag,accTag,
          SplitDegreeMachine.control,TM2.step,TM2.stepAux,bank,splitBank,SplitDegreeTM2.bank]
        all_goals funext b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl)
    · let x := ModulusDegreeMachine.splitView c
      let y := SplitDegreeMachine.step x
      let t := ModulusDegreeMachine.splitWrite c y
      obtain ⟨z,hz⟩ := SplitDegreeTM2.step_refines x v
      have e : ModulusDegreeMachine.step c=t := by simp [c,t,x,y,ModulusDegreeMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c v)=some (active (ModulusDegreeMachine.step c) z)
      rw [e]
      apply embed_step splitLayout (splitTag (control c)) (fun _=>control c) SplitDegreeTM2.machine machine
        (SplitDegreeMachine.control x) (SplitDegreeMachine.control y) v z (bank c) (bank t)
      · simp [c,x,splitTag,ModulusDegreeMachine.control,ModulusDegreeMachine.splitView,SplitDegreeMachine.control,machine,h]
      · rw [split_project,split_project,ModulusDegreeMachine.split_alias]; exact hz
      · intro j hj
        cases j with
        | index b => cases b <;> first | rfl | exact False.elim (hj .degree rfl)
        | split b => cases b with
          | degree => rfl
          | row b => exact False.elim (hj (.row b) rfl)
          | work => exact False.elim (hj .work rfl)
          | out => exact False.elim (hj .out rfl)
        | remaining | scratch | out => rfl
  | clear =>
    let c : Source := ⟨.clear,s,i,n,w,a,o⟩
    refine ⟨(ModulusDegreeMachine.residual c).head?,?_⟩
    change TM2.step machine (active c v)=some (active (ModulusDegreeMachine.step c) _)
    cases h : ModulusDegreeMachine.residual c with
    | nil =>
      have e : ModulusDegreeMachine.step c={c with phase:=.advance} := by
        change (match ModulusDegreeMachine.residual c with | []=>_ | x::xs=>_) = _
        rw [h]
      rw [e]
      have hv : bank c residualBank=[] := (residual_view c).trans h
      simp only [active,machine,ModulusDegreeMachine.control,c,TM2.step,TM2.stepAux,phaseTag]
      rw [show bank ⟨.clear,s,i,n,w,a,o⟩ residualBank=[] from hv]
      simp only [List.head?_nil,List.tail_nil,Option.some.injEq]
      congr 1
      funext b
      by_cases hb : b=residualBank
      · subst b; rw [Function.update_self]; exact hv.symm
      · rw [Function.update_of_ne hb]; rfl
    | cons x xs =>
      have e : ModulusDegreeMachine.step c=ModulusDegreeMachine.setResidual c xs := by
        change (match ModulusDegreeMachine.residual c with | []=>_ | x::xs=>_) = _
        rw [h]
      rw [e]
      have hv : bank c residualBank=x::xs := (residual_view c).trans h
      have hb := set_residual_bank c xs
      change TM2.step machine (active c v)=some ⟨some (control c),(x::xs).head?,bank (ModulusDegreeMachine.setResidual c xs)⟩
      rw [hb]
      simp only [active,machine,ModulusDegreeMachine.control,c,TM2.step,TM2.stepAux]
      rw [show bank ⟨.clear,s,i,n,w,a,o⟩ residualBank=x::xs from hv]
      rfl
  | advance =>
    refine ⟨v,?_⟩
    simp only [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,advanceControl,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1
    (funext b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl))
  | emit =>
    refine ⟨v,?_⟩
    simp only [active,ModulusDegreeMachine.control,ModulusDegreeMachine.step,machine,jump,phaseTag,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext b; cases b <;> rfl
  | done | invalid => exact ⟨v,rfl⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (ModulusDegreeMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (ModulusDegreeMachine.step c) z
    exact ⟨u,.cons h ht⟩
end Patience.Orders.FieldSearch.ModulusDegreeTM2
