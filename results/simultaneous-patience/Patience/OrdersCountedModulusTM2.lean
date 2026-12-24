module
public import Patience.OrdersModulusDegreeTM2
public import Patience.OrdersFieldLeafTM2
public import Patience.OrdersCountedModulusMachine

/-! The original first-success counted modulus search, standard stack
lowering. Every degree token is physically consumed, all actual trit
candidates advance in the original order, and resets affect only finite
control after the persistent index has been physically cleared. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.CountedModulusTM2
open Turing Function Patience.Orders
open Patience.Orders.Binary StackLinker StackExactStep ConditionalTM2 CountedStackCompiler
abbrev Source := CountedModulusMachine.Config
abbrev Phase := CountedModulusMachine.Control
abbrev Register := Option K
abbrev M := ModulusDegreeTM2.Bank
inductive Bank | scan (b : M) | degree | work | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .scan b => ModulusDegreeTM2.Alphabet b
  | .degree => Unit
  | .work => K
  | .out => Bool
instance bankSymbols : ∀ b : Bank,Fintype (Alphabet b)
  | .scan b => ModulusDegreeTM2.bankSymbols b
  | .degree => inferInstanceAs (Fintype Unit)
  | .work => inferInstanceAs (Fintype K)
  | .out => inferInstanceAs (Fintype Bool)
abbrev Stacks := ∀ b : Bank,List (Alphabet b)
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev control := CountedModulusMachine.control

abbrev candidateBank : Bank := .scan ModulusDegreeTM2.wordBank
def scanLayout : Layout ModulusDegreeTM2.Alphabet Alphabet :=
  ⟨⟨Bank.scan,fun _ _ h=>Bank.scan.inj h⟩,fun _=>Equiv.refl _⟩
def iterSlot : TernaryIteratorTM2.Bank → Bank
  | .word => candidateBank
  | .work => .work
def iterLayout : Layout TernaryIteratorTM2.Alphabet Alphabet :=
  ⟨⟨iterSlot,by intro a b h; cases a <;> cases b <;> simp_all [iterSlot,candidateBank]⟩,
    fun b=>by cases b <;> exact Equiv.refl _⟩
def phaseTag (p : Phase) (q : CountedModulusMachine.Phase) : Phase := (q,p.2)
def scanTag (p : Phase) (q : ModulusDegreeMachine.Control) : Phase := (p.1,q,p.2.2)
def iterTag (p : Phase) (q : TernaryIterator.Control) : Phase := (p.1,p.2.1,q)
def restartScan (p : ModulusDegreeMachine.Control) : ModulusDegreeMachine.Control :=
  (.seed,p.2.1,.scan,p.2.2.2.1,true)
def jump (p : Phase) (q : CountedModulusMachine.Phase) : Stmt := .goto (fun _=>phaseTag p q)

def machine (p : Phase) : Stmt :=
  match p.1 with
  | .seed => .pop .degree (fun _ x=>x.map (fun _=>0)) (.goto (fun
      | none=>phaseTag p .test | some _=>phaseTag p .pushZero))
  | .pushZero => .push candidateBank (fun _=>0) (jump p .seed)
  | .test =>
    if p.2.1.1=.done then
      .pop (.scan .out) (fun _ x=>x.map (fun b=>if b then 1 else 0)) (.goto (fun
        | none=>phaseTag p .invalid
        | some x=>phaseTag p (if x=1 then .emit true else .clear)))
    else relocate scanLayout (scanTag p) (fun _=>p) (ModulusDegreeTM2.machine p.2.1)
  | .clear => .pop (.scan (.index .source)) (fun _ x=>x.map (fun _=>0)) (.goto (fun
      | none=>phaseTag p .advance | some _=>p))
  | .advance =>
    match p.2.2 with
    | .ready true => jump p (.emit false)
    | .ready false => .goto (fun _=>(.test,restartScan p.2.1,.read true))
    | _ => relocate iterLayout (iterTag p) (fun _=>p) (TernaryIteratorTM2.machine p.2.2)
  | .emit b => .push .out (fun _=>b) (jump p .done)
  | .done => jump p .done
  | .invalid => jump p .invalid

def bank (c : Source) : Stacks
  | .scan b => ModulusDegreeTM2.bank c.scan b
  | .degree => c.degree
  | .work => c.work
  | .out => c.out
def active (c : Source) (v : Register) : Cfg := ⟨some (control c),v,bank c⟩
theorem candidate_view (c : Source) : bank c candidateBank=CountedModulusMachine.candidate c :=
  ModulusDegreeTM2.word_view c.scan

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  rcases p with ⟨p,s,i⟩
  cases p <;> simp only [machine]
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · split
    · exact Nat.le_succ 1
    · rw [relocate_calls]; exact ModulusDegreeTM2.stack_calls s
  · exact Nat.le_succ 1
  · cases i <;> first | (rename_i b; cases b <;> exact Nat.zero_le _) |
       (rw [relocate_calls]; exact (TernaryIteratorTM2.stack_calls _).trans (by decide))
  · exact Nat.le_succ 1
  · exact Nat.zero_le _
  · exact Nat.zero_le _
private theorem scan_project (c : Source) : project scanLayout (bank c)=ModulusDegreeTM2.bank c.scan := by
  funext b; change List.map id _=_; rw [List.map_id_fun]; rfl
private theorem iter_project (c : Source) : project iterLayout (bank c)=TernaryIteratorTM2.bank (CountedModulusMachine.iterView c) := by
  funext b; cases b <;> (change List.map id _=_; rw [List.map_id_fun]; rfl)

theorem set_candidate_bank (c : Source) (xs : List K) :
    bank (CountedModulusMachine.setCandidate c xs)=Function.update (bank c) candidateBank xs := by
  funext b
  cases b with
  | scan b =>
    change ModulusDegreeTM2.bank (ModulusDegreeMachine.setWord c.scan xs) b=_
    rw [ModulusDegreeTM2.set_word_bank]
    by_cases h : b=ModulusDegreeTM2.wordBank
    · subst b; rfl
    · rw [Function.update_of_ne h,Function.update_of_ne (fun e=>h (Bank.scan.inj e))]; rfl
  | _ => rfl

private theorem iterator_step (c : Source) (v : Register)
    (hp : c.phase=.advance) (hn : ∀ b,c.iter≠.ready b) :
    ∃ z, TM2.step machine (active c v)=some (active (CountedModulusMachine.step c) z) := by
  let x := CountedModulusMachine.iterView c
  let y := TernaryIterator.step x
  let t := CountedModulusMachine.iterWrite c y
  obtain ⟨z,hz⟩ := TernaryIteratorTM2.step_refines x v
  have he : CountedModulusMachine.step c=t := by
    rcases c with ⟨p,s,d,it,w,o⟩
    change p=.advance at hp
    subst p
    cases it <;> first | rfl | (rename_i b; exact False.elim (hn b rfl))
  refine ⟨z,?_⟩
  rw [he]
  apply embed_step iterLayout (iterTag (control c)) (fun _=>control c) TernaryIteratorTM2.machine machine
    x.pc y.pc v z (bank c) (bank t)
  · rcases c with ⟨p,s,d,it,w,o⟩
    change p=.advance at hp
    subst p
    cases it <;> first | rfl | (rename_i b; exact False.elim (hn b rfl))
  · rw [iter_project,iter_project,CountedModulusMachine.iter_alias]; exact hz
  · intro j hj
    cases j with
    | work => exact False.elim (hj .work rfl)
    | degree | out => rfl
    | scan b =>
      have hne : b≠ModulusDegreeTM2.wordBank := fun e=>hj .word (by rw [e]; rfl)
      change ModulusDegreeTM2.bank (ModulusDegreeMachine.setWord c.scan y.word) b=ModulusDegreeTM2.bank c.scan b
      rw [ModulusDegreeTM2.set_word_bank,Function.update_of_ne hne]

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (CountedModulusMachine.step c) z) := by
  rcases c with ⟨p,s,d,it,w,o⟩
  cases p with
  | seed =>
    refine ⟨d.head?.map (fun _=>0),?_⟩
    cases d <;> simp only [active,CountedModulusMachine.control,CountedModulusMachine.step,machine,phaseTag,TM2.step,TM2.stepAux,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> rfl
  | pushZero =>
    let c : Source := ⟨.pushZero,s,d,it,w,o⟩
    refine ⟨v,?_⟩
    have hb : bank (CountedModulusMachine.step c)=Function.update (bank c) candidateBank
        (0::CountedModulusMachine.candidate c) := set_candidate_bank c _
    change TM2.step machine (active c v)=some ⟨some (phaseTag (control c) .seed),v,bank (CountedModulusMachine.step c)⟩
    rw [hb]
    rfl
  | test =>
    let c : Source := ⟨.test,s,d,it,w,o⟩
    by_cases h : s.phase=.done
    · refine ⟨s.out.head?.map (fun b=>if b then 1 else 0),?_⟩
      rcases s with ⟨sp,split,i,n,sw,a,out⟩
      change sp=.done at h
      subst sp
      cases out with
      | nil =>
        simp [active,CountedModulusMachine.control,CountedModulusMachine.step,machine,phaseTag,
          ModulusDegreeMachine.control,TM2.step,TM2.stepAux,bank,ModulusDegreeTM2.bank]
        funext b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl)
      | cons b bs =>
        cases b <;> simp [active,CountedModulusMachine.control,CountedModulusMachine.step,machine,phaseTag,
          ModulusDegreeMachine.control,TM2.step,TM2.stepAux,bank,ModulusDegreeTM2.bank]
        all_goals funext b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl)
    · obtain ⟨z,hz⟩ := ModulusDegreeTM2.step_refines s v
      let t := {c with scan:=ModulusDegreeMachine.step s}
      have e : CountedModulusMachine.step c=t := by simp [c,t,CountedModulusMachine.step,h]
      refine ⟨z,?_⟩
      change TM2.step machine (active c v)=some (active (CountedModulusMachine.step c) z)
      rw [e]
      apply embed_step scanLayout (scanTag (control c)) (fun _=>control c) ModulusDegreeTM2.machine machine
        (ModulusDegreeMachine.control s) (ModulusDegreeMachine.control (ModulusDegreeMachine.step s)) v z (bank c) (bank t)
      · simp [c,scanTag,CountedModulusMachine.control,ModulusDegreeMachine.control,machine,h]
      · rw [scan_project,scan_project]; exact hz
      · intro j hj; cases j with | scan b => exact False.elim (hj b rfl) | _ => rfl
  | clear =>
    refine ⟨s.index.source.head?.map (fun _=>0),?_⟩
    rcases s with ⟨sp,split,i,n,sw,a,out⟩
    rcases i with ⟨ip,tw,src,sc,ia,ib⟩
    cases src <;> simp only [active,CountedModulusMachine.control,CountedModulusMachine.step,machine,phaseTag,
      ModulusDegreeMachine.control,TM2.step,TM2.stepAux,Option.some.injEq]
    all_goals congr 1; funext b; cases b <;> first | rfl | (rename_i b; cases b <;> first | rfl | (rename_i b; cases b <;> rfl))
  | advance =>
    cases it with
    | ready b =>
      cases b
      · refine ⟨v,?_⟩
        simp only [active,CountedModulusMachine.control,CountedModulusMachine.step,machine,restartScan,
          CountedModulusMachine.restart,ModulusDegreeMachine.control,TM2.step,TM2.stepAux,Option.some.injEq]
        congr 1
      · exact ⟨v,rfl⟩
    | read a => exact iterator_step _ v rfl (by intro b h; cases h)
    | put a x => exact iterator_step _ v rfl (by intro b h; cases h)
    | restore a => exact iterator_step _ v rfl (by intro b h; cases h)
    | replace a x => exact iterator_step _ v rfl (by intro b h; cases h)
  | emit b =>
    refine ⟨v,?_⟩
    simp only [active,CountedModulusMachine.control,CountedModulusMachine.step,machine,jump,phaseTag,TM2.step,TM2.stepAux,Option.some.injEq]
    congr 1; funext b; cases b <;> rfl
  | done | invalid => exact ⟨v,rfl⟩

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (CountedModulusMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := step_refines c v
    obtain ⟨u,ht⟩ := ih (CountedModulusMachine.step c) z
    exact ⟨u,.cons h ht⟩
end Patience.Orders.FieldSearch.CountedModulusTM2
