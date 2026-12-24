module
public import Patience.OrdersProductScanTM2
public import Patience.OrdersFieldLeafTM2
public import Patience.OrdersSplitFactorRowCorrect

/-! # Exact standard split factor row
Target and current factors occupy the actual product-scan owner banks.
The source v odometer aliases its real word owner and the physical
work bank; each completed product scan is drained and its control
restarted without overwriting data. Every source candidate is visited. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.SplitFactorRowTM2
open Turing Function Patience.Orders Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := SplitFactorRowMachine.Config
abbrev Phase := SplitFactorRowMachine.Control
abbrev Register := Option K
inductive Bank | scan (b : ProductScanTM2.Bank) | workW | workU | iterWork | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .scan b => ProductScanTM2.Alphabet b
  | .out => Bool
  | _ => K
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .scan b => ProductScanTM2.bankSymbols b
  | .out => inferInstanceAs (Fintype Bool)
  | .workW | .workU | .iterWork => inferInstanceAs (Fintype K)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

abbrev wordW : Bank := .scan (.gate (.lookup .word))
abbrev wordU : Bank := .scan (.gate (.u .source))
abbrev wordV : Bank := .scan (.gate (.v .source))

def scanLayout : Layout ProductScanTM2.Alphabet Alphabet :=
  ⟨⟨Bank.scan,fun _ _ h=>Bank.scan.inj h⟩,fun _=>Equiv.refl _⟩
def iterSlot : TernaryIteratorTM2.Bank → Bank
  | .word => wordV
  | .work => .iterWork
def iterLayout : Layout TernaryIteratorTM2.Alphabet Alphabet :=
  ⟨⟨iterSlot,by intro a b h;cases a <;> cases b <;> simp_all [iterSlot,wordV]⟩,fun k=>by cases k <;> exact Equiv.refl K⟩

def bank (c : Source) : Stacks
  | .scan b => ProductScanTM2.bank c.scan b
  | .workW => c.workW
  | .workU => c.workU
  | .iterWork => c.iterWork
  | .out => c.out

def active (c : Source) (v : Register) : Cfg :=
  ⟨some (SplitFactorRowMachine.control c),v,bank c⟩

def tagScan (it : TernaryIterator.Control) (b : Bool) (s : ProductScanMachine.Control) : Phase :=
  ⟨.test,s,it,b⟩
def tagIter (s : ProductScanMachine.Control) (b : Bool) (it : TernaryIterator.Control) : Phase :=
  ⟨.advance,s,it,b⟩

def resetControl (s : ProductScanMachine.Control) : ProductScanMachine.Control :=
  ⟨.init,.scan,s.2.2.1,s.2.2.2.1,true⟩

theorem reset_control (s : ProductScanMachine.Config) :
    ProductScanMachine.control (SplitFactorRowMachine.restart s)=resetControl (ProductScanMachine.control s) := rfl

def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | ⟨.seedSkip,s,it,b⟩ => .pop wordU (fun _ x=>x)
      (.goto (fun | none => ⟨.seedRest,s,it,b⟩ | some x => ⟨.saveU x,s,it,b⟩))
  | ⟨.saveU x,s,it,b⟩ => .push .workU (fun _=>x) (jump ⟨.skipW,s,it,b⟩)
  | ⟨.skipW,s,it,b⟩ => .pop wordW (fun _ x=>x)
      (.goto (fun | none => ⟨.invalid,s,it,b⟩ | some x => ⟨.saveW x,s,it,b⟩))
  | ⟨.saveW x,s,it,b⟩ => .push .workW (fun _=>x) (jump ⟨.seedSkip,s,it,b⟩)
  | ⟨.seedRest,s,it,b⟩ => .pop wordW (fun _ x=>x)
      (.goto (fun | none => ⟨.restoreW,s,it,b⟩ | some x => ⟨.saveTail x,s,it,b⟩))
  | ⟨.saveTail x,s,it,b⟩ => .push .workW (fun _=>x) (jump ⟨.pushZero,s,it,b⟩)
  | ⟨.pushZero,s,it,b⟩ => .push wordV (fun _=>0) (jump ⟨.seedRest,s,it,b⟩)
  | ⟨.restoreW,s,it,b⟩ => .pop .workW (fun _ x=>x)
      (.goto (fun | none => ⟨.restoreU,s,it,b⟩ | some x => ⟨.putW x,s,it,b⟩))
  | ⟨.putW x,s,it,b⟩ => .push wordW (fun _=>x) (jump ⟨.restoreW,s,it,b⟩)
  | ⟨.restoreU,s,it,b⟩ => .pop .workU (fun _ x=>x)
      (.goto (fun | none => ⟨.test,s,it,b⟩ | some x => ⟨.putU x,s,it,b⟩))
  | ⟨.putU x,s,it,b⟩ => .push wordU (fun _=>x) (jump ⟨.restoreU,s,it,b⟩)
  | ⟨.test,s,it,b⟩ =>
      if s.1=.done then .pop (.scan .out) (fun _ x=>x.map fun y=>if y then 1 else 0)
        (.goto (fun | none => ⟨.invalid,s,it,b⟩ | some y => ⟨.clear,s,it,b && !(y==1)⟩))
      else relocate scanLayout (tagScan it b) (fun _=>⟨.invalid,s,it,b⟩) (ProductScanTM2.machine s)
  | ⟨.clear,s,it,b⟩ => .pop (.scan (.index .source)) (fun _ x=>x.map fun _=>0)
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
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · split
    · exact Nat.le_succ 1
    · rw [relocate_calls]; exact ProductScanTM2.stack_calls _
  · exact Nat.le_succ 1
  · cases it <;> first | (rename_i e;cases e <;> exact Nat.zero_le _) |
      (rw [relocate_calls];exact (TernaryIteratorTM2.stack_calls _).trans (by decide))
  · exact Nat.le_succ 1
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem bank_wordW (c : Source) : bank c wordW=SplitFactorRowMachine.wordW c := rfl
theorem bank_wordU (c : Source) : bank c wordU=SplitFactorRowMachine.wordU c := rfl
theorem bank_wordV (c : Source) : bank c wordV=SplitFactorRowMachine.wordV c := rfl

theorem bank_setWordW (c : Source) (xs : List K) :
    bank (SplitFactorRowMachine.setW c xs)=update (bank c) wordW xs := by
  funext k
  cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
    (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl)))
theorem bank_setWordU (c : Source) (xs : List K) :
    bank (SplitFactorRowMachine.setU c xs)=update (bank c) wordU xs := by
  funext k
  cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
    (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl)))
theorem bank_setWordV (c : Source) (xs : List K) :
    bank (SplitFactorRowMachine.setV c xs)=update (bank c) wordV xs := by
  funext k
  cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
    (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl)))

theorem scan_view (c : Source) :
    project scanLayout (bank c)=ProductScanTM2.bank c.scan := by
  funext k
  change List.map id _ = _
  rw [List.map_id_fun];rfl

theorem scan_frame (c : Source) (z : ProductScanMachine.Config) :
    ∀ b, (∀ k,b≠scanLayout.slot k) → bank {c with scan:=z} b=bank c b := by
  intro b hb
  cases b with
  | scan k => exact False.elim (hb k rfl)
  | _ => rfl

theorem iter_view (c : Source) :
    project iterLayout (bank c)=TernaryIteratorTM2.bank (SplitFactorRowMachine.iterView c) := by
  funext k
  cases k <;> change List.map id _ = _ <;> rw [List.map_id_fun] <;> rfl

theorem iter_frame (c : Source) (z : TernaryIterator.Config) :
    ∀ b, (∀ k,b≠iterLayout.slot k) → bank (SplitFactorRowMachine.iterWrite c z) b=bank c b := by
  intro b hb
  cases b with
  | iterWork => exact False.elim (hb .work rfl)
  | scan k =>
    cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
        (exfalso; exact hb .word rfl)))
  | _ => rfl

theorem scan_step (c : Source) (v : Register)
    (hp : c.phase=.test) (hc : c.scan.phase≠.done) :
    ∃ z, TM2.step machine (active c v)=some
      (active {c with scan:=ProductScanMachine.step c.scan} z) := by
  obtain ⟨z,h⟩ := ProductScanTM2.step_refines c.scan v
  refine ⟨z,?_⟩
  have hq : SplitFactorRowMachine.control c=tagScan c.iter c.acc (ProductScanMachine.control c.scan) := by
    simp only [SplitFactorRowMachine.control,tagScan,hp]
  have hq' : SplitFactorRowMachine.control {c with scan:=ProductScanMachine.step c.scan}=
      tagScan c.iter c.acc (ProductScanMachine.control (ProductScanMachine.step c.scan)) := by
    simp only [SplitFactorRowMachine.control,tagScan,hp]
  unfold active
  rw [hq,hq']
  apply StackExactStep.embed_step scanLayout (tagScan c.iter c.acc)
    (fun _=>⟨.invalid,ProductScanMachine.control c.scan,c.iter,c.acc⟩)
    ProductScanTM2.machine machine
  · simp only [tagScan,machine,ProductScanMachine.control,hc,ite_false]
  · simpa only [scan_view,ProductScanTM2.active] using h
  · exact scan_frame c _

theorem iter_step (c : Source) (v : Register) (hp : c.phase=.advance)
    (hReady : ∀ b,c.iter≠.ready b) :
    ∃ z, TM2.step machine (active c v)=some
      (active (SplitFactorRowMachine.iterWrite c (TernaryIterator.step (SplitFactorRowMachine.iterView c))) z) := by
  let q := SplitFactorRowMachine.iterView c
  let q' := TernaryIterator.step q
  let t := SplitFactorRowMachine.iterWrite c q'
  obtain ⟨z,h⟩ := TernaryIteratorTM2.step_refines q v
  refine ⟨z,?_⟩
  have hq : SplitFactorRowMachine.control c=
      tagIter (ProductScanMachine.control c.scan) c.acc q.pc := by simp only [SplitFactorRowMachine.control,tagIter,hp,q,SplitFactorRowMachine.iterView]
  have hq' : SplitFactorRowMachine.control t=
      tagIter (ProductScanMachine.control c.scan) c.acc q'.pc := by
    simp only [t,SplitFactorRowMachine.iterWrite,SplitFactorRowMachine.setV,SplitFactorRowMachine.setWords,
      SplitFactorRowMachine.control,ProductScanMachine.control,ProductGateMachine.control,tagIter,hp]
  unfold active
  rw [hq,hq']
  apply StackExactStep.embed_step iterLayout (tagIter (ProductScanMachine.control c.scan) c.acc)
    (fun _=>⟨.invalid,ProductScanMachine.control c.scan,c.iter,c.acc⟩)
    TernaryIteratorTM2.machine machine
  · unfold q SplitFactorRowMachine.iterView tagIter
    cases he : c.iter <;> first | rfl | (exfalso; exact hReady _ he)
  · rw [iter_view,iter_view,SplitFactorRowMachine.iter_alias]
    exact h
  · exact iter_frame c q'

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (SplitFactorRowMachine.step c) z) := by
  cases hp : c.phase with
  | test =>
    by_cases hc : c.scan.phase=.done
    · cases hO : c.scan.out with
      | nil =>
        refine ⟨none,?_⟩
        simp only [active,SplitFactorRowMachine.control,hp,ProductScanMachine.control,machine,hc,ite_eq_left,
          TM2.step,TM2.stepAux,bank,ProductScanTM2.bank,hO,SplitFactorRowMachine.step,Option.some.injEq]
        congr 1; funext k; cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (change []=c.scan.out; exact hO.symm))
      | cons b bs =>
        refine ⟨some (if b then 1 else 0),?_⟩
        cases b <;> simp only [active,SplitFactorRowMachine.control,hp,ProductScanMachine.control,machine,hc,ite_eq_left,
          TM2.step,TM2.stepAux,bank,ProductScanTM2.bank,hO,SplitFactorRowMachine.step,Option.some.injEq]
        all_goals congr 1
        all_goals funext k; cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl)))
    · obtain ⟨z,h⟩ := scan_step c v hp hc
      exact ⟨z,by simpa only [SplitFactorRowMachine.step,hp,hc,ite_false] using h⟩
  | advance =>
    cases hi : c.iter with
    | ready b =>
      cases b <;> refine ⟨v,?_⟩ <;>
        simp only [active,SplitFactorRowMachine.control,hp,hi,machine,jump,
          TM2.step,TM2.stepAux,SplitFactorRowMachine.step,reset_control,Option.some.injEq]
      all_goals congr 1
    | _ =>
      obtain ⟨z,h⟩ := iter_step c v hp (by intro b h;rw [hi] at h;cases h)
      exact ⟨z,by simpa only [SplitFactorRowMachine.step,hp,hi] using h⟩
  | seedSkip =>
    refine ⟨(SplitFactorRowMachine.wordU c).head?,?_⟩
    cases hu : SplitFactorRowMachine.wordU c <;>
      simp only [active,SplitFactorRowMachine.control,hp,machine,TM2.step,TM2.stepAux,
        bank_wordU,hu,SplitFactorRowMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (change []=SplitFactorRowMachine.wordU c; exact hu.symm))))
  | skipW | seedRest =>
    refine ⟨(SplitFactorRowMachine.wordW c).head?,?_⟩
    cases hw : SplitFactorRowMachine.wordW c <;>
      simp only [active,SplitFactorRowMachine.control,hp,machine,TM2.step,TM2.stepAux,
        bank_wordW,hw,SplitFactorRowMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (change []=SplitFactorRowMachine.wordW c; exact hw.symm))))
  | restoreW =>
    refine ⟨c.workW.head?,?_⟩
    cases hw : c.workW <;>
      simp only [active,SplitFactorRowMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        hw,SplitFactorRowMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k;cases k <;> rfl
  | restoreU =>
    refine ⟨c.workU.head?,?_⟩
    cases hu : c.workU <;>
      simp only [active,SplitFactorRowMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        hu,SplitFactorRowMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k;cases k <;> rfl
  | clear =>
    refine ⟨c.scan.index.source.head?.map (fun _=>0),?_⟩
    cases hi : c.scan.index.source <;>
      simp only [active,SplitFactorRowMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        ProductScanTM2.bank,FieldFanoutActiveTM2.bank,hi,SplitFactorRowMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (change []=c.scan.index.source; exact hi.symm) | (rename_i k;cases k <;> rfl)))
  | done | invalid =>
    exact ⟨v,by simp only [active,SplitFactorRowMachine.control,hp,machine,jump,TM2.step,TM2.stepAux,SplitFactorRowMachine.step]⟩
  | _ =>
    refine ⟨v,?_⟩
    simp only [active,SplitFactorRowMachine.control,hp,machine,jump,TM2.step,TM2.stepAux,
      SplitFactorRowMachine.step,Option.some.injEq]
    congr 1
    funext k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl)))

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (SplitFactorRowMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨v',h⟩ := step_refines c v
    obtain ⟨z,hz⟩ := ih (SplitFactorRowMachine.step c) v'
    exact ⟨z,.cons h hz⟩

theorem encoded_row {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d) (r : Register) :
    ∃ k≤8*a+4+3^(a-d)*SplitFactorRowMachine.sitePrice a (a-d), ∃ last z,
      Ticks (TM2.step machine) k
        (active (SplitFactorRowMachine.start (TernaryIterator.encode w) (TernaryIterator.encode u)) r)
        (active (SplitFactorRowMachine.finish (TernaryIterator.encode w) (TernaryIterator.encode u)
          (List.replicate (a-d) 0) (SplitFactorRowMachine.sourceRow w u).1 last) z) := by
  obtain ⟨k,hk,last,h⟩ := SplitFactorRowMachine.row_input hd w u
  obtain ⟨z,hz⟩ := exact_run k _ r
  rw [h] at hz
  exact ⟨k,hk,last,z,hz⟩

end Patience.Orders.FieldSearch.SplitFactorRowTM2
