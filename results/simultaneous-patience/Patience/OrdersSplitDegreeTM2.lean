module
public import Patience.OrdersSplitFactorRowTM2
public import Patience.OrdersSplitDegreeCorrect
public import Patience.OrdersModulusDegreeMachine

/-! # Exact standard degree-fixed exhaustive split
The source unary degree counter physically seeds u. The complete v-row
is evaluated for each u, its residual v bank physically drained, and
the actual finite odometer advances u. No source branch is short-circuited. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitDegreeTM2
open Turing Function Patience.Orders Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := SplitDegreeMachine.Config
abbrev Phase := SplitDegreeMachine.Control
abbrev Register := Option K
inductive Bank | row (b : SplitFactorRowTM2.Bank) | degree | work | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .row b => SplitFactorRowTM2.Alphabet b
  | .degree => Unit
  | .work => K
  | .out => Bool
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .row b => SplitFactorRowTM2.bankSymbols b
  | .degree => inferInstanceAs (Fintype Unit)
  | .work => inferInstanceAs (Fintype K)
  | .out => inferInstanceAs (Fintype Bool)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

abbrev wordW : Bank := .row SplitFactorRowTM2.wordW
abbrev wordU : Bank := .row SplitFactorRowTM2.wordU
abbrev wordV : Bank := .row SplitFactorRowTM2.wordV

def rowLayout : Layout SplitFactorRowTM2.Alphabet Alphabet :=
  ⟨⟨Bank.row,fun _ _ h=>Bank.row.inj h⟩,fun _=>Equiv.refl _⟩
def iterSlot : TernaryIteratorTM2.Bank → Bank
  | .word => wordU
  | .work => .work
def iterLayout : Layout TernaryIteratorTM2.Alphabet Alphabet :=
  ⟨⟨iterSlot,by intro a b h;cases a <;> cases b <;> simp_all [iterSlot,wordU]⟩,fun k=>by cases k <;> exact Equiv.refl K⟩

def bank (c : Source) : Stacks
  | .row b => SplitFactorRowTM2.bank c.row b
  | .degree => c.degree
  | .work => c.work
  | .out => c.out

def active (c : Source) (v : Register) : Cfg :=
  ⟨some (SplitDegreeMachine.control c),v,bank c⟩

def tagRow (it : TernaryIterator.Control) (b : Bool) (s : SplitFactorRowMachine.Control) : Phase :=
  ⟨.test,s,it,b⟩
def tagIter (s : SplitFactorRowMachine.Control) (b : Bool) (it : TernaryIterator.Control) : Phase :=
  ⟨.advance,s,it,b⟩

def resetControl (s : SplitFactorRowMachine.Control) : SplitFactorRowMachine.Control :=
  ⟨.seedSkip,SplitFactorRowTM2.resetControl s.2.1,.read true,true⟩

theorem reset_control (r : SplitFactorRowMachine.Config) :
    SplitFactorRowMachine.control (SplitDegreeMachine.restart r)=resetControl (SplitFactorRowMachine.control r) := rfl

def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | ⟨.seedFirst,s,it,b⟩ => .pop .degree (fun _ x=>x.map fun _=>0)
      (.goto (fun | none => ⟨.emit,s,it,b⟩ | some _ => ⟨.pushZero,s,it,b⟩))
  | ⟨.seedMore,s,it,b⟩ => .pop .degree (fun _ x=>x.map fun _=>0)
      (.goto (fun | none => ⟨.test,s,it,b⟩ | some _ => ⟨.pushZero,s,it,b⟩))
  | ⟨.pushZero,s,it,b⟩ => .push wordU (fun _=>0) (jump ⟨.seedMore,s,it,b⟩)
  | ⟨.test,s,it,b⟩ =>
      if s.1=.done then .pop (.row .out) (fun _ x=>x.map fun y=>if y then 1 else 0)
        (.goto (fun | none => ⟨.invalid,s,it,b⟩ | some y => ⟨.clear,s,it,b && (y==1)⟩))
      else relocate rowLayout (tagRow it b) (fun _=>⟨.invalid,s,it,b⟩) (SplitFactorRowTM2.machine s)
  | ⟨.clear,s,it,b⟩ => .pop wordV (fun _ x=>x)
      (.goto (fun | none => ⟨.advance,s,it,b⟩ | some _ => ⟨.clear,s,it,b⟩))
  | ⟨.advance,s,.ready true,b⟩ => jump ⟨.emit,s,.ready true,b⟩
  | ⟨.advance,s,.ready false,b⟩ => jump ⟨.test,resetControl s,.read true,b⟩
  | ⟨.advance,s,it,b⟩ => relocate iterLayout (tagIter s b) (fun _=>⟨.invalid,s,it,b⟩) (TernaryIteratorTM2.machine it)
  | ⟨.emit,s,it,b⟩ => .push .out (fun _=>b) (jump ⟨.done,s,it,b⟩)
  | ⟨.done,s,it,b⟩ => jump ⟨.done,s,it,b⟩
  | ⟨.invalid,s,it,b⟩ => jump ⟨.invalid,s,it,b⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  rcases p with ⟨p,s,it,b⟩
  cases p <;> simp only [machine]
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · split
    · exact Nat.le_succ 1
    · rw [relocate_calls]; exact SplitFactorRowTM2.stack_calls _
  · exact Nat.le_succ 1
  · cases it <;> first | (rename_i e;cases e <;> exact Nat.zero_le _) |
      (rw [relocate_calls];exact (TernaryIteratorTM2.stack_calls _).trans (by decide))
  · exact Nat.le_succ 1
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem bank_wordW (c : Source) : bank c wordW=SplitFactorRowMachine.wordW c.row := rfl
theorem bank_wordU (c : Source) : bank c wordU=SplitDegreeMachine.candidate c := rfl
theorem bank_wordV (c : Source) : bank c wordV=SplitDegreeMachine.residual c := rfl

theorem bank_setWordW (c : Source) (xs : List K) :
    bank {c with row:=SplitFactorRowMachine.setW c.row xs}=update (bank c) wordW xs := by
  funext k
  cases k with
  | row b => rw [show bank {c with row:=SplitFactorRowMachine.setW c.row xs} (.row b)=SplitFactorRowTM2.bank (SplitFactorRowMachine.setW c.row xs) b from rfl,SplitFactorRowTM2.bank_setWordW]
             by_cases h : b=SplitFactorRowTM2.wordW
             · subst b; rfl
             · rw [update_of_ne h,update_of_ne (fun e => h (Bank.row.inj e))];rfl
  | _ => rfl

theorem bank_setWordU (c : Source) (xs : List K) :
    bank {c with row:=SplitFactorRowMachine.setU c.row xs}=update (bank c) wordU xs := by
  funext k
  cases k with
  | row b => rw [show bank {c with row:=SplitFactorRowMachine.setU c.row xs} (.row b)=SplitFactorRowTM2.bank (SplitFactorRowMachine.setU c.row xs) b from rfl,SplitFactorRowTM2.bank_setWordU]
             by_cases h : b=SplitFactorRowTM2.wordU
             · subst b; rfl
             · rw [update_of_ne h,update_of_ne (fun e => h (Bank.row.inj e))];rfl
  | _ => rfl

theorem bank_setWordV (c : Source) (xs : List K) :
    bank (SplitDegreeMachine.setResidual c xs)=update (bank c) wordV xs := by
  funext k
  cases k with
  | row b => rw [show bank (SplitDegreeMachine.setResidual c xs) (.row b)=SplitFactorRowTM2.bank (SplitFactorRowMachine.setV c.row xs) b from rfl,SplitFactorRowTM2.bank_setWordV]
             by_cases h : b=SplitFactorRowTM2.wordV
             · subst b; rfl
             · rw [update_of_ne h,update_of_ne (fun e => h (Bank.row.inj e))];rfl
  | _ => rfl

theorem bank_restart (c : Source) : bank (ModulusDegreeMachine.restart c)=bank c := by
  funext k
  cases k <;> rfl

theorem row_view (c : Source) :
    project rowLayout (bank c)=SplitFactorRowTM2.bank c.row := by
  funext k
  change List.map id _ = _
  rw [List.map_id_fun];rfl

theorem row_frame (c : Source) (z : SplitFactorRowMachine.Config) :
    ∀ b, (∀ k,b≠rowLayout.slot k) → bank {c with row:=z} b=bank c b := by
  intro b hb
  cases b with
  | row k => exact False.elim (hb k rfl)
  | _ => rfl

theorem iter_view (c : Source) :
    project iterLayout (bank c)=TernaryIteratorTM2.bank (SplitDegreeMachine.iterView c) := by
  funext k
  cases k <;> change List.map id _ = _ <;> rw [List.map_id_fun] <;> rfl

theorem iter_frame (c : Source) (z : TernaryIterator.Config) :
    ∀ b, (∀ k,b≠iterLayout.slot k) → bank (SplitDegreeMachine.iterWrite c z) b=bank c b := by
  intro b hb
  cases b with
  | work => exact False.elim (hb .work rfl)
  | row k =>
    cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
        (rename_i k;cases k <;> first | rfl | (exfalso; exact hb .word rfl))))
  | _ => rfl

theorem row_step (c : Source) (v : Register)
    (hp : c.phase=.test) (hc : c.row.phase≠.done) :
    ∃ z, TM2.step machine (active c v)=some
      (active {c with row:=SplitFactorRowMachine.step c.row} z) := by
  obtain ⟨z,h⟩ := SplitFactorRowTM2.step_refines c.row v
  refine ⟨z,?_⟩
  have hq : SplitDegreeMachine.control c=tagRow c.iter c.acc (SplitFactorRowMachine.control c.row) := by
    simp only [SplitDegreeMachine.control,tagRow,hp]
  have hq' : SplitDegreeMachine.control {c with row:=SplitFactorRowMachine.step c.row}=
      tagRow c.iter c.acc (SplitFactorRowMachine.control (SplitFactorRowMachine.step c.row)) := by
    simp only [SplitDegreeMachine.control,tagRow,hp]
  unfold active
  rw [hq,hq']
  apply StackExactStep.embed_step rowLayout (tagRow c.iter c.acc)
    (fun _=>⟨.invalid,SplitFactorRowMachine.control c.row,c.iter,c.acc⟩)
    SplitFactorRowTM2.machine machine
  · simp only [tagRow,machine,SplitFactorRowMachine.control,hc,ite_false]
  · simpa only [row_view,SplitFactorRowTM2.active] using h
  · exact row_frame c _

theorem iter_step (c : Source) (v : Register) (hp : c.phase=.advance)
    (hReady : ∀ b,c.iter≠.ready b) :
    ∃ z, TM2.step machine (active c v)=some
      (active (SplitDegreeMachine.iterWrite c (TernaryIterator.step (SplitDegreeMachine.iterView c))) z) := by
  let q := SplitDegreeMachine.iterView c
  let q' := TernaryIterator.step q
  let t := SplitDegreeMachine.iterWrite c q'
  obtain ⟨z,h⟩ := TernaryIteratorTM2.step_refines q v
  refine ⟨z,?_⟩
  have hq : SplitDegreeMachine.control c=
      tagIter (SplitFactorRowMachine.control c.row) c.acc q.pc := by simp only [SplitDegreeMachine.control,tagIter,hp,q,SplitDegreeMachine.iterView]
  have hq' : SplitDegreeMachine.control t=
      tagIter (SplitFactorRowMachine.control c.row) c.acc q'.pc := by
    simp only [t,SplitDegreeMachine.iterWrite,SplitDegreeMachine.setCandidate,SplitFactorRowMachine.setU,SplitFactorRowMachine.setWords,
      SplitDegreeMachine.control,SplitFactorRowMachine.control,ProductScanMachine.control,ProductGateMachine.control,tagIter,hp]
  unfold active
  rw [hq,hq']
  apply StackExactStep.embed_step iterLayout (tagIter (SplitFactorRowMachine.control c.row) c.acc)
    (fun _=>⟨.invalid,SplitFactorRowMachine.control c.row,c.iter,c.acc⟩)
    TernaryIteratorTM2.machine machine
  · unfold q SplitDegreeMachine.iterView tagIter
    cases he : c.iter <;> first | rfl | (exfalso; exact hReady _ he)
  · rw [iter_view,iter_view,SplitDegreeMachine.iterator_alias]
    exact h
  · exact iter_frame c q'

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (SplitDegreeMachine.step c) z) := by
  cases hp : c.phase with
  | test =>
    by_cases hc : c.row.phase=.done
    · cases hO : c.row.out with
      | nil =>
        refine ⟨none,?_⟩
        simp only [active,SplitDegreeMachine.control,hp,SplitFactorRowMachine.control,machine,hc,ite_eq_left,
          TM2.step,TM2.stepAux,bank,SplitFactorRowTM2.bank,hO,SplitDegreeMachine.step,Option.some.injEq]
        congr 1; funext k; cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (change []=c.row.out; exact hO.symm))
      | cons b bs =>
        refine ⟨some (if b then 1 else 0),?_⟩
        cases b <;> simp only [active,SplitDegreeMachine.control,hp,SplitFactorRowMachine.control,machine,hc,ite_eq_left,
          TM2.step,TM2.stepAux,bank,SplitFactorRowTM2.bank,hO,SplitDegreeMachine.step,Option.some.injEq]
        all_goals congr 1
        all_goals funext k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl)
    · obtain ⟨z,h⟩ := row_step c v hp hc
      exact ⟨z,by simpa only [SplitDegreeMachine.step,hp,hc,ite_false] using h⟩
  | advance =>
    cases hi : c.iter with
    | ready b =>
      cases b <;> refine ⟨v,?_⟩ <;>
        simp only [active,SplitDegreeMachine.control,hp,hi,machine,jump,
          TM2.step,TM2.stepAux,SplitDegreeMachine.step,reset_control,Option.some.injEq]
      all_goals congr 1
    | _ =>
      obtain ⟨z,h⟩ := iter_step c v hp (by intro b h;rw [hi] at h;cases h)
      exact ⟨z,by simpa only [SplitDegreeMachine.step,hp,hi] using h⟩
  | seedFirst | seedMore =>
    refine ⟨c.degree.head?.map (fun _=>0),?_⟩
    cases hd : c.degree <;>
      simp only [active,SplitDegreeMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        hd,SplitDegreeMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k;cases k <;> rfl
  | clear =>
    refine ⟨(SplitDegreeMachine.residual c).head?,?_⟩
    cases hw : SplitDegreeMachine.residual c <;>
      simp only [active,SplitDegreeMachine.control,machine,TM2.step,TM2.stepAux,bank_wordV,hw,List.head?_cons,SplitDegreeMachine.step,SplitDegreeMachine.setResidual,hp,Option.some.injEq]
    all_goals congr 1
    all_goals (funext k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
        (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (change []=SplitDegreeMachine.residual c; exact hw.symm))))))
  | done | invalid =>
    exact ⟨v,by simp only [active,SplitDegreeMachine.control,hp,machine,jump,TM2.step,TM2.stepAux,SplitDegreeMachine.step]⟩
  | _ =>
    refine ⟨v,?_⟩
    simp only [active,SplitDegreeMachine.control,hp,machine,jump,TM2.step,TM2.stepAux,
      SplitDegreeMachine.step,Option.some.injEq]
    congr 1
    funext k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
        (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl))))

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (SplitDegreeMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨v',h⟩ := step_refines c v
    obtain ⟨z,hz⟩ := ih (SplitDegreeMachine.step c) v'
    exact ⟨z,.cons h hz⟩

def restartControl (q : SplitDegreeMachine.Control) : SplitDegreeMachine.Control :=
  ⟨.seedFirst,resetControl q.2.1,.read true,true⟩
theorem restart_control (c : Source) :
    SplitDegreeMachine.control (ModulusDegreeMachine.restart c)=restartControl (SplitDegreeMachine.control c) := rfl

theorem encoded_split {a : ℕ} (w : Word a) (d : Fin a) (v : Register) :
    ∃ k≤2*d.val+1+3^d.val*SplitDegreeMachine.sitePrice a d.val, ∃ r c,
      Ticks (TM2.step machine) k
        (active (SplitDegreeMachine.start (TernaryIterator.encode w) (List.replicate d.val ())) v)
        (active c r) ∧
      c.phase=.done ∧ c.out=[(Gates.splitRun w d).1] ∧ c.degree=[] ∧
      bank c wordW=TernaryIterator.encode w := by
  obtain ⟨k,hk,hp,ho,hd,hw⟩ := SplitDegreeMachine.splitRun_input w d
  obtain ⟨r,h⟩ := exact_run k (SplitDegreeMachine.start (TernaryIterator.encode w) (List.replicate d.val ())) v
  refine ⟨k,hk,r,_,h,hp,ho,hd,?_⟩
  rw [bank_wordW]
  exact hw

end Patience.Orders.FieldSearch.SplitDegreeTM2
