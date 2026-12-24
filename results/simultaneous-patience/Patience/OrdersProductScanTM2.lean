module
public import Patience.OrdersProductGateTM2
public import Patience.OrdersStackExactStep
public import Patience.OrdersProductScanCorrect

/-! # Actual exhaustive product scan on standard finite physical stacks
The gate's logical unary input aliases the scan's actual index.copyA
owner; its parked slot is not a second stack. The scan restores the target,
physically drains both factor copy remnants, ANDs every genuine gate result
and performs a finite metadata reset between all sites, even false. -/
@[expose] public section
namespace Patience.Orders.FieldSearch.ProductScanTM2
open Turing Function Patience.Orders Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_one)
open CountedStackCompiler (stackCalls)

abbrev Source := ProductScanMachine.Config
abbrev Phase := ProductScanMachine.Control
abbrev Register := Option K

inductive Bank
  | index (b : FieldFanoutActiveTM2.Bank)
  | remaining | scratch | gate (b : ProductGateTM2.Bank) | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet : Bank → Type
  | .index _ | .remaining => Unit
  | .scratch => K
  | .gate b => ProductGateTM2.Alphabet b
  | .out => Bool
instance bankSymbols : ∀ b : Bank, Fintype (Alphabet b)
  | .index _ | .remaining => inferInstanceAs (Fintype Unit)
  | .scratch => inferInstanceAs (Fintype K)
  | .gate b => ProductGateTM2.bankSymbols b
  | .out => inferInstanceAs (Fintype Bool)
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stacks := ∀ b : Bank, List (Alphabet b)

def indexLayout : Layout (FieldFanoutActiveTM2.Alphabet Unit) Alphabet :=
  ⟨⟨Bank.index,fun _ _ h=>Bank.index.inj h⟩,fun _=>Equiv.refl Unit⟩
def gateSlot : ProductGateTM2.Bank → Bank
  | .index .source => .index .copyA
  | k => .gate k
theorem gateSlot_cases (k : ProductGateTM2.Bank) :
    gateSlot k=if k=.index .source then .index .copyA else .gate k := by
  cases k <;> first | rfl | (rename_i k;cases k <;> rfl)
theorem gateSlot_injective : Injective gateSlot := by
  intro a b h
  rw [gateSlot_cases,gateSlot_cases] at h
  by_cases ha : a=.index .source <;> by_cases hb : b=.index .source <;>
    simp_all only [ite_true,ite_false,Bank.gate.injEq,reduceCtorEq]
def gateLayout : Layout ProductGateTM2.Alphabet Alphabet :=
  ⟨⟨gateSlot,gateSlot_injective⟩,
    fun k => by cases k <;> first | exact Equiv.refl _ | (rename_i a; cases a <;> exact Equiv.refl _)⟩

def bank (c : Source) : Stacks
  | .index b => FieldFanoutActiveTM2.bank c.index b
  | .remaining => c.remaining
  | .scratch => c.scratch
  | .gate (.index .source) => []
  | .gate b => ProductGateTM2.bank c.gate b
  | .out => c.out

def active (c : Source) (v : Register) : Cfg :=
  ⟨some (ProductScanMachine.control c),v,bank c⟩

def tagIndex (g : ProductGateMachine.Control) (b : Bool)
    (p : StackFanoutMachine.PC Unit × Bool) : Phase := ⟨.copyIndex,p.1,p.2,g,b⟩
def tagGate (i : StackFanoutMachine.PC Unit) (tw : Bool) (b : Bool)
    (g : ProductGateMachine.Control) : Phase := ⟨.gate,i,tw,g,b⟩

def resetControl (g : ProductGateMachine.Control) : ProductGateMachine.Control :=
  ⟨.copyLeft,(.scan,g.2.1.2),(.scan,g.2.2.1.2),(.scan,g.2.2.2.1.2),
    ⟨.buildLeft,.seek true true,.seek true false,.left 0⟩,.seek true⟩

theorem reset_control (g : ProductGateMachine.Config) :
    ProductGateMachine.control (ProductScanMachine.restart g)=resetControl (ProductGateMachine.control g) := rfl

def jump (p : Phase) : Stmt := .goto (fun _=>p)
def machine : Phase → Stmt
  | ⟨.init,ip,tw,g,b⟩ => .pop (.gate (.lookup .word)) (fun _ x=>x)
      (.goto (fun | none => ⟨.initLeading,ip,tw,g,b⟩ | some x => ⟨.initSave x,ip,tw,g,b⟩))
  | ⟨.initSave x,ip,tw,g,b⟩ => .push .scratch (fun _=>x) (jump ⟨.initMark,ip,tw,g,b⟩)
  | ⟨.initMark,ip,tw,g,b⟩ => .push .remaining (fun _=>()) (jump ⟨.init,ip,tw,g,b⟩)
  | ⟨.initLeading,ip,tw,g,b⟩ => .push .remaining (fun _=>()) (jump ⟨.restore,ip,tw,g,b⟩)
  | ⟨.restore,ip,tw,g,b⟩ => .pop .scratch (fun _ x=>x)
      (.goto (fun | none => ⟨.next,ip,tw,g,b⟩ | some x => ⟨.replace x,ip,tw,g,b⟩))
  | ⟨.replace x,ip,tw,g,b⟩ => .push (.gate (.lookup .word)) (fun _=>x) (jump ⟨.restore,ip,tw,g,b⟩)
  | ⟨.next,ip,tw,g,b⟩ => .pop .remaining (fun _ x=>x.map fun _=>0)
      (.goto (fun | none => ⟨.emit,ip,tw,g,b⟩ | some _ => ⟨.copyIndex,ip,tw,g,b⟩))
  | ⟨.copyIndex,ip,tw,g,b⟩ =>
      if ip=.done then jump ⟨.gate,ip,tw,g,b⟩ else
        relocate indexLayout (tagIndex g b) (fun _=>⟨.gate,ip,tw,g,b⟩) (UnaryFanoutTM2.machine (ip,tw))
  | ⟨.gate,ip,tw,g,b⟩ =>
      if g.1=.done then .pop (.gate .out) (fun _ x=>x.map fun z=>if z then 1 else 0)
        (.goto (fun | none => ⟨.mismatch,ip,tw,g,b⟩ | some z => ⟨.drainLeft,ip,tw,g,b && (z==1)⟩))
      else relocate gateLayout (tagGate ip tw b) (fun _=>⟨.mismatch,ip,tw,g,b⟩) (ProductGateTM2.machine g)
  | ⟨.drainLeft,ip,tw,g,b⟩ => .pop (.gate (.u .copyA)) (fun _ x=>x)
      (.goto (fun | none => ⟨.drainRight,ip,tw,g,b⟩ | some _ => ⟨.drainLeft,ip,tw,g,b⟩))
  | ⟨.drainRight,ip,tw,g,b⟩ => .pop (.gate (.v .copyA)) (fun _ x=>x)
      (.goto (fun | none => ⟨.advance,ip,tw,g,b⟩ | some _ => ⟨.drainRight,ip,tw,g,b⟩))
  | ⟨.advance,_,tw,g,b⟩ => .push (.index .source) (fun _=>()) (jump ⟨.next,.scan,tw,resetControl g,b⟩)
  | ⟨.emit,ip,tw,g,b⟩ => .push .out (fun _=>b) (jump ⟨.done,ip,tw,g,b⟩)
  | ⟨.done,ip,tw,g,b⟩ => jump ⟨.done,ip,tw,g,b⟩
  | ⟨.mismatch,ip,tw,g,b⟩ => jump ⟨.mismatch,ip,tw,g,b⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  rcases p with ⟨p,ip,tw,g,b⟩
  cases p <;> simp only [machine]
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · split
    · exact Nat.zero_le _
    · rw [relocate_calls]; exact (UnaryFanoutTM2.stack_calls _).trans (by decide)
  · split
    · exact Nat.le_succ 1
    · rw [relocate_calls]; exact ProductGateTM2.stack_calls _
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.le_succ 1
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem index_view (c : Source) :
    project indexLayout (bank c)=FieldFanoutActiveTM2.bank c.index := by
  funext k
  change List.map id _ = _
  rw [List.map_id_fun]; rfl

theorem gate_view (c : Source) :
    project gateLayout (bank c)=ProductGateTM2.bank (ProductScanMachine.gateView c) := by
  funext k
  cases k <;> first | (change List.map id _ = _;rw [List.map_id_fun];rfl) |
    (rename_i b;cases b <;> change List.map id _ = _ <;> rw [List.map_id_fun] <;> rfl)

theorem index_frame (c : Source) (z : StackFanoutMachine.Config Unit) :
    ∀ b, (∀ k,b≠indexLayout.slot k) → bank {c with index:=z} b=bank c b := by
  intro b hb
  cases b with
  | index k => exact False.elim (hb k rfl)
  | gate k => cases k <;> first | rfl | (rename_i b; cases b <;> rfl)
  | _ => rfl

theorem gate_frame (c : Source) (z : ProductGateMachine.Config) :
    ∀ b, (∀ k,b≠gateLayout.slot k) → bank (ProductScanMachine.gateWrite c z) b=bank c b := by
  intro b hb
  cases b with
  | index k =>
    cases k <;> first | rfl | (exfalso; exact hb (.index .source) rfl)
  | gate k =>
    by_cases h : k=.index .source
    · subst k; rfl
    · have e : gateSlot k=.gate k := by
        cases k <;> first | rfl |
          (rename_i b;cases b <;> first | rfl | contradiction)
      exact False.elim (hb k e.symm)
  | _ => rfl

theorem index_step (c : Source) (v : Register)
    (hp : c.phase=.copyIndex) (hi : c.index.pc≠.done) :
    ∃ z, TM2.step machine (active c v)=some
      (active {c with index:=StackFanoutMachine.step c.index} z) := by
  obtain ⟨z,h⟩ := UnaryFanoutTM2.step_refines c.index v
  refine ⟨z,?_⟩
  have hq : ProductScanMachine.control c=tagIndex (ProductGateMachine.control c.gate) c.acc (c.index.pc,c.index.twice) := by
    simp only [ProductScanMachine.control,tagIndex,hp]
  have hq' : ProductScanMachine.control {c with index:=StackFanoutMachine.step c.index}=
      tagIndex (ProductGateMachine.control c.gate) c.acc ((StackFanoutMachine.step c.index).pc,(StackFanoutMachine.step c.index).twice) := by
    simp only [ProductScanMachine.control,tagIndex,hp]
  unfold active
  rw [hq,hq']
  apply StackExactStep.embed_step indexLayout (tagIndex (ProductGateMachine.control c.gate) c.acc)
    (fun _=>⟨.gate,c.index.pc,c.index.twice,ProductGateMachine.control c.gate,c.acc⟩)
    UnaryFanoutTM2.machine machine
  · simp only [tagIndex,machine,hi,ite_false]
  · simpa only [index_view,UnaryFanoutTM2.active] using h
  · exact index_frame c _

theorem gate_step (c : Source) (v : Register)
    (hp : c.phase=.gate) (hg : c.gate.phase≠.done) :
    ∃ z, TM2.step machine (active c v)=some
      (active (ProductScanMachine.gateWrite c (ProductGateMachine.step (ProductScanMachine.gateView c))) z) := by
  let q := ProductScanMachine.gateView c
  let q' := ProductGateMachine.step q
  let t := ProductScanMachine.gateWrite c q'
  obtain ⟨z,h⟩ := ProductGateTM2.step_refines q v
  refine ⟨z,?_⟩
  have hq : ProductScanMachine.control c=
      tagGate c.index.pc c.index.twice c.acc (ProductGateMachine.control q) := by
    simp only [ProductScanMachine.control,tagGate,hp,q,ProductScanMachine.gateView,ProductGateMachine.control]
  have hq' : ProductScanMachine.control t=
      tagGate c.index.pc c.index.twice c.acc (ProductGateMachine.control q') := by
    simp only [t,ProductScanMachine.gateWrite,ProductScanMachine.control,ProductGateMachine.control,tagGate,hp]
  unfold active
  rw [hq,hq']
  apply StackExactStep.embed_step gateLayout (tagGate c.index.pc c.index.twice c.acc)
    (fun _=>⟨.mismatch,c.index.pc,c.index.twice,ProductGateMachine.control q,c.acc⟩)
    ProductGateTM2.machine machine
  · simp only [tagGate,machine,q,ProductScanMachine.gateView,ProductGateMachine.control,hg,ite_false]
  · rw [gate_view,gate_view,ProductScanMachine.gate_alias]
    exact h
  · exact gate_frame c q'

theorem step_refines (c : Source) (v : Register) :
    ∃ z, TM2.step machine (active c v)=some (active (ProductScanMachine.step c) z) := by
  cases hp : c.phase with
  | copyIndex =>
    by_cases hi : c.index.pc=.done
    · refine ⟨v,?_⟩
      simp only [active,ProductScanMachine.control,hp,machine,hi,ite_eq_left,jump,TM2.step,TM2.stepAux,ProductScanMachine.step]
      rfl
    · obtain ⟨z,h⟩ := index_step c v hp hi
      exact ⟨z,by simpa only [ProductScanMachine.step,hp,hi,ite_false] using h⟩
  | gate =>
    by_cases hg : c.gate.phase=.done
    · cases hO : c.gate.out with
      | nil =>
        refine ⟨none,?_⟩
        simp only [active,ProductScanMachine.control,hp,ProductGateMachine.control,machine,hg,ite_eq_left,
          TM2.step,TM2.stepAux,bank,ProductGateTM2.bank,hO,ProductScanMachine.step,Option.some.injEq]
        congr 1
        funext k; cases k <;> first | rfl | (rename_i k; cases k <;> first | rfl | simp [bank,ProductGateTM2.bank,hO])
      | cons b bs =>
        refine ⟨some (if b then 1 else 0),?_⟩
        cases b <;> simp only [active,ProductScanMachine.control,hp,ProductGateMachine.control,machine,hg,ite_eq_left,
          TM2.step,TM2.stepAux,bank,ProductGateTM2.bank,hO,ProductScanMachine.step,Option.some.injEq]
        all_goals congr 1
        all_goals funext k; cases k <;> first | rfl | (rename_i k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl))
    · obtain ⟨z,h⟩ := gate_step c v hp hg
      exact ⟨z,by simpa only [ProductScanMachine.step,hp,hg,ite_false] using h⟩
  | init =>
    refine ⟨c.gate.lookup.word.head?,?_⟩
    cases hW : c.gate.lookup.word <;>
      simp only [active,ProductScanMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        ProductGateTM2.bank,ProductGateTM2.lookupBank,TernaryLookupTM2.bank,hW,ProductScanMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | (change [] = c.gate.lookup.word; exact hW.symm)))
  | restore =>
    refine ⟨c.scratch.head?,?_⟩
    cases hs : c.scratch <;>
      simp only [active,ProductScanMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        hs,ProductScanMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> first | rfl | (simp [bank,hs]; done) |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl))
  | next =>
    refine ⟨c.remaining.head?.map (fun _=>0),?_⟩
    cases hn : c.remaining <;>
      simp only [active,ProductScanMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        hn,ProductScanMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> first | rfl | (simp [bank,hn]; done) |
      (rename_i k;cases k <;> first | rfl | (rename_i k;cases k <;> rfl))
  | drainLeft =>
    refine ⟨c.gate.u.copyA.head?,?_⟩
    cases hU : c.gate.u.copyA <;>
      simp only [active,ProductScanMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        ProductGateTM2.bank,FieldFanoutActiveTM2.bank,hU,ProductScanMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | simp [bank,ProductGateTM2.bank,FieldFanoutActiveTM2.bank,hU]))
  | drainRight =>
    refine ⟨c.gate.v.copyA.head?,?_⟩
    cases hV : c.gate.v.copyA <;>
      simp only [active,ProductScanMachine.control,hp,machine,TM2.step,TM2.stepAux,bank,
        ProductGateTM2.bank,FieldFanoutActiveTM2.bank,hV,ProductScanMachine.step,Option.some.injEq]
    all_goals congr 1
    all_goals funext k; cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
      (rename_i k;cases k <;> first | rfl | simp [bank,ProductGateTM2.bank,FieldFanoutActiveTM2.bank,hV]))
  | advance =>
    refine ⟨v,?_⟩
    simp only [active,ProductScanMachine.control,hp,machine,jump,TM2.step,TM2.stepAux,
      ProductScanMachine.step,reset_control,Option.some.injEq]
    congr 1
    funext k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
      (rename_i k;cases k <;> rfl))
  | done | mismatch =>
    exact ⟨v,by simp only [active,ProductScanMachine.control,hp,machine,jump,TM2.step,TM2.stepAux,ProductScanMachine.step]⟩
  | _ =>
    refine ⟨v,?_⟩
    simp only [active,ProductScanMachine.control,hp,machine,jump,TM2.step,TM2.stepAux,
      ProductScanMachine.step,Option.some.injEq]
    congr 1
    funext k;cases k <;> first | rfl | (rename_i k;cases k <;> first | rfl |
      (rename_i k;cases k <;> rfl))

theorem exact_run (n : ℕ) (c : Source) (v : Register) :
    ∃ z, Ticks (TM2.step machine) n (active c v) (active (ProductScanMachine.run n c) z) := by
  induction n generalizing c v with
  | zero => exact ⟨v,.nil _⟩
  | succ n ih =>
    obtain ⟨v',h⟩ := step_refines c v
    obtain ⟨z,hz⟩ := ih (ProductScanMachine.step c) v'
    exact ⟨z,.cons h hz⟩

theorem encoded_scan {a d : ℕ} (hd : d≤a) (w : Word a) (u : Word d)
    (v : Word (a-d)) (r : Register) :
    ∃ k≤(a+1)*(32*a+45)+5*a+5, ∃ z,
      Ticks (TM2.step machine) k
        (active (ProductScanMachine.start (TernaryIterator.encode w) (TernaryIterator.encode u) (TernaryIterator.encode v)) r)
        (active (ProductScanMachine.finish (TernaryIterator.encode w) (TernaryIterator.encode u)
          (TernaryIterator.encode v) (a+1) (Gates.productRun w u v).1) z) := by
  obtain ⟨k,hk,h⟩ := ProductScanMachine.productRun_input hd w u v
  obtain ⟨z,hz⟩ := exact_run k _ r
  rw [h] at hz
  exact ⟨k,hk,z,hz⟩

end Patience.Orders.FieldSearch.ProductScanTM2
