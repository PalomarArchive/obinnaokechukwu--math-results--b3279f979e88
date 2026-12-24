module
public import Patience.OrdersBimatrixCorePrepTM2
public import Patience.OrdersRectangleFinalCoreTM2
public import Patience.EqualizerBimatrix

/-! # Actual binary bimatrix payoff entry
The two added actions are selected by real binary comparisons with N−2.
Core entries invoke the already verified actual rectangle payoff program
on two independently owned core dimensions, rank one and quantum one.
The binary complement reads the genuine core output bit, complements in
finite control, and emits the exact width word by a real literal scan.
No precomputed core size, tag, payoff, or complement is supplied. -/
@[expose] public section
namespace Patience.Orders.Query.BimatrixEntryTM2
open Turing Patience.Orders.Binary StackLinker StackRegisterLinker
open RectangleFinalCoreLayout (Register rawReg)
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)
abbrev Place := BimatrixClassifyTM2.Place
abbrev CoreBank := RectangleFinalCoreLayout.Bank
abbrev CorePhase := RectangleFinalCoreTM2.Phase
abbrev CoreOutcome := RectangleFinalCoreLayout.Outcome
abbrev Raw := RectangleRawSimpleTM2.Bank
abbrev Front := BimatrixFrontTM2.Bank
abbrev Prep := BimatrixCorePrepTM2.Bank

def auxBit (side : Bool) (r c : Place) : Bool :=
  if side then
    match r,c with
    | .core,.one | .one,.two | .two,.core => true
    | _,_ => false
  else
    match r,c with
    | .one,.one | .two,.two => true
    | _,_ => false

def sourceEntry (A N : ℕ) (side : Bool) (i j : ℕ) : ℕ :=
  let n := N-2
  match BimatrixClassifyTM2.classify n i,BimatrixClassifyTM2.classify n j with
  | .core,.core =>
    let g := rectPayoff A n n 1 1 i j
    if side then 1-g else g
  | r,c => (auxBit side r c).toNat

inductive Bank | raw (b : Raw) | front (b : Front) | prep (b : Prep)
  | core (b : CoreBank) | emit (b : SpanWordTransformTM2.Bank) | result
deriving DecidableEq
def Alphabet : Bank → Type
  | .core b => RectangleFinalCoreLayout.Alphabet b
  | _ => Bool
abbrev Stacks := ∀ k,List (Alphabet k)
inductive Phase | front (p : BimatrixFrontTM2.Phase) | prep (p : BimatrixCorePrepTM2.Phase)
  | core (p : CorePhase) | emit (p : SpanWordTransformTM2.Phase) | done | invalid
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev rawN : Raw := .inl .rows
abbrev rawI : Raw := .inl .rowIndex
abbrev rawJ : Raw := .inl .columnIndex
def rawLayout : Layout RectangleRawSimpleTM2.Alphabet Alphabet :=
  ⟨⟨Bank.raw,fun _ _ h=>Bank.raw.inj h⟩,fun _=>Equiv.refl Bool⟩
def frontSlot : Front → Bank
  | .size => .raw rawN | .row => .raw rawI | .col => .raw rawJ | b => .front b
def frontLayout : Layout BimatrixFrontTM2.Alphabet Alphabet :=
  ⟨⟨frontSlot,by intro a b h;cases a <;> cases b <;> simp_all [frontSlot,rawN,rawI,rawJ]⟩,fun k=>by cases k <;> rfl⟩
def prepSlot : Prep → Bank
  | .template => .raw rawN | .base => .front .base | b => .prep b
def prepLayout : Layout BimatrixCorePrepTM2.Alphabet Alphabet :=
  ⟨⟨prepSlot,by intro a b h;cases a <;> cases b <;> simp_all [prepSlot]⟩,fun k=>by cases k <;> rfl⟩
abbrev key (k : RectangleFrontTM2.Bank) : CoreBank := RectangleFinalCoreLayout.rawSlot (.inl k)
def coreHome (b : CoreBank) : Σ k : Bank, RectangleFinalCoreLayout.Alphabet b ≃ Alphabet k :=
  if h : b=key .rows then ⟨.front .base,by subst b;exact Equiv.refl Bool⟩
  else if h : b=key .columns then ⟨.prep .baseCopy,by subst b;exact Equiv.refl Bool⟩
  else if h : b=key .rank then ⟨.prep .rank,by subst b;exact Equiv.refl Bool⟩
  else if h : b=key .quantum then ⟨.prep .quantum,by subst b;exact Equiv.refl Bool⟩
  else if h : b=key .rowIndex then ⟨.raw rawI,by subst b;exact Equiv.refl Bool⟩
  else if h : b=key .columnIndex then ⟨.raw rawJ,by subst b;exact Equiv.refl Bool⟩
  else ⟨.core b,Equiv.refl _⟩
def coreSlot (b : CoreBank) : Bank := (coreHome b).1
def coreLayout : Layout RectangleFinalCoreLayout.Alphabet Alphabet :=
  ⟨⟨coreSlot,by
      intro a b h
      unfold coreSlot coreHome at h
      split_ifs at h <;> simp_all [rawI,rawJ]⟩,fun b=>(coreHome b).2⟩
def emitSlot : SpanWordTransformTM2.Bank → Bank
  | .src => .raw rawN | .out => .result | b => .emit b
def emitLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> simp_all [emitSlot]⟩,fun k=>by cases k <;> rfl⟩
def coreOut (o : CoreOutcome) : Bank := coreSlot (RectangleFinalCoreLayout.outBank o)
def coreSymbols (o : CoreOutcome) : Alphabet (coreOut o) ≃ Bool :=
  (coreLayout.symbols (RectangleFinalCoreLayout.outBank o)).symm.trans (RectangleFinalCoreLayout.outSymbols o)
def emitStart (b : Bool) : Phase := .emit (.take (.literal (if b then 1 else 0)))
def route (side : Bool) : Place → Place → Phase
  | .core,.core => .prep (.scan 0 (.take (.mask true)))
  | r,c => emitStart (auxBit side r c)
def readBit (side : Bool) (v : Register) : Phase :=
  match rawReg.get v with
  | some b => emitStart (if side then !b else b)
  | none => .invalid
noncomputable def machine (A : ℕ) (side : Bool) : Phase → Stmt
  | .front (.done r c) => .goto (fun _=>route side r c)
  | .front p => relocate frontLayout Phase.front (fun _=>.invalid) (liftStmt rawReg (BimatrixFrontTM2.machine p))
  | .prep .done => .load (fun _=>rawReg.put none) (.goto (fun _=>.core RectangleFinalCoreTM2.start))
  | .prep p => relocate prepLayout Phase.prep (fun _=>.invalid) (liftStmt rawReg (BimatrixCorePrepTM2.machine p))
  | .core (.done o) => .peek (coreOut o) (fun _ b=>rawReg.put (b.map (coreSymbols o))) (.goto (readBit side))
  | .core p => relocate coreLayout Phase.core (fun _=>.invalid) (RectangleFinalCoreTM2.machine A p)
  | .emit p => relocate emitLayout Phase.emit (fun _=>.done) (liftStmt rawReg (SpanWordTransformTM2.machine p))
  | .done => .load (fun _=>rawReg.put none) .halt
  | .invalid => .halt

def start : Phase := .front (.literal (.take (.literal 2)))
def owned (s : RectangleRawSimpleTM2.Stacks) : Stacks
  | .raw b => s b
  | _ => []
def input (w N i j : ℕ) : Cfg :=
  ⟨some start,rawReg.put none,owned (RectangleRawSimpleTM2.rawInput w N 0 0 0 i j none).stk⟩
def mode : Phase → Option Unit | .done => some () | _ => none
def outBank (_ : Unit) : Bank := .result
def outSymbols (_ : Unit) : Alphabet .result ≃ Bool := Equiv.refl Bool
def price (A w : ℕ) : ℕ := RectangleFinalCoreTM2.price A w+140*w+86
def maxCalls (A : ℕ) := RectangleFinalCoreTM2.maxCalls A

theorem halts (A : ℕ) (side : Bool) (s : Stacks) (v : Register) :
    TM2.step (machine A side) ⟨some .done,v,s⟩=some ⟨none,rawReg.put none,s⟩ := rfl

theorem raw_project (w N i j : ℕ) :
    project rawLayout (input w N i j).stk=(RectangleRawSimpleTM2.rawInput w N 0 0 0 i j none).stk := by
  funext b;change List.map id _=_;exact List.map_id _
theorem raw_frame (w N i j : ℕ) (b : Bank) (h : ∀ k,b≠rawLayout.slot k) : (input w N i j).stk b=[] := by
  cases b <;> first | rfl | exact False.elim (h _ rfl)

theorem stack_calls (A : ℕ) (side : Bool) (p : Phase) : stackCalls (machine A side p)≤maxCalls A := by
  cases p with
  | front p => cases p <;> first | exact Nat.zero_le _ | (change stackCalls (relocate frontLayout Phase.front (fun _=>.invalid) (liftStmt rawReg (BimatrixFrontTM2.machine _)))≤maxCalls A;rw [relocate_calls,lift_calls];exact (BimatrixFrontTM2.stack_calls _).trans (by unfold maxCalls RectangleFinalCoreTM2.maxCalls;omega))
  | prep p => cases p <;> first | exact Nat.zero_le _ | (change stackCalls (relocate prepLayout Phase.prep (fun _=>.invalid) (liftStmt rawReg (BimatrixCorePrepTM2.machine _)))≤maxCalls A;rw [relocate_calls,lift_calls];exact (BimatrixCorePrepTM2.stack_calls _).trans (by unfold maxCalls RectangleFinalCoreTM2.maxCalls;omega))
  | core p =>
    cases p <;> first | (exact (by unfold maxCalls RectangleFinalCoreTM2.maxCalls;omega : 1≤maxCalls A)) | (change stackCalls (relocate coreLayout Phase.core (fun _=>.invalid) (RectangleFinalCoreTM2.machine A _))≤maxCalls A;rw [relocate_calls];exact RectangleFinalCoreTM2.stack_calls _ _)
  | emit p => rw [machine,relocate_calls,lift_calls];exact (SpanWordTransformTM2.stack_calls _).trans (by unfold maxCalls RectangleFinalCoreTM2.maxCalls;omega)
  | _ => exact Nat.zero_le _


private theorem front_code (A : ℕ) (side : Bool) (p : BimatrixFrontTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (liftStmt rawReg (BimatrixFrontTM2.machine p)) v (project frontLayout s)).l.isSome) :
    machine A side (.front p)=relocate frontLayout Phase.front (fun _=>.invalid)
      (liftStmt rawReg (BimatrixFrontTM2.machine p)) := by
  cases p <;> first | rfl | cases h
private theorem prep_code (A : ℕ) (side : Bool) (p : BimatrixCorePrepTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (liftStmt rawReg (BimatrixCorePrepTM2.machine p)) v (project prepLayout s)).l.isSome) :
    machine A side (.prep p)=relocate prepLayout Phase.prep (fun _=>.invalid)
      (liftStmt rawReg (BimatrixCorePrepTM2.machine p)) := by
  cases p <;> first | rfl | cases h
private theorem core_code (A : ℕ) (side : Bool) (p : CorePhase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RectangleFinalCoreTM2.machine A p) v (project coreLayout s)).l.isSome) :
    machine A side (.core p)=relocate coreLayout Phase.core (fun _=>.invalid)
      (RectangleFinalCoreTM2.machine A p) := by
  cases p <;> first | rfl | cases h

private theorem front_run {w N i j A : ℕ} (hN : N<2^w) (hN2 : 2≤N) (hi : i<2^w) (hj : j<2^w) (side : Bool) :
    ∃ k≤112*w+66, ∃ z s,
      Ticks (TM2.step (machine A side)) k (input w N i j)
        ⟨some (.front (.done (BimatrixClassifyTM2.classify (N-2) i) (BimatrixClassifyTM2.classify (N-2) j))),rawReg.put z,s⟩ ∧
      s (.raw rawN)=bits w N ∧ s (.front .base)=bits w (N-2) ∧
      s (.raw rawI)=bits w i ∧ s (.raw rawJ)=bits w j ∧
      (∀ b,(∀ k,b≠frontSlot k)→s b=(input w N i j).stk b) := by
  obtain ⟨k,hk,z,t,e,hN',hB,hI,hJ⟩ := BimatrixFrontTM2.encoded_front hN hN2 hi hj none
  obtain ⟨s,f,hp,hf⟩ := StackActiveRelocate.active_to_next frontLayout Phase.front (fun _=>.invalid)
    (liftStmt rawReg ∘ BimatrixFrontTM2.machine) (machine A side) (front_code A side)
    (lift_run rawReg _ e) (b:=input w N i j) (by
      refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> first | rfl | (change List.map id _=_;rw [List.map_id];rfl))
  have h₁ := congrFun hp BimatrixFrontTM2.Bank.size
  change List.map id (s (.raw rawN))=t .size at h₁
  rw [List.map_id] at h₁
  have h₂ := congrFun hp BimatrixFrontTM2.Bank.base
  change List.map id (s (.front .base))=t .base at h₂
  rw [List.map_id] at h₂
  have h₃ := congrFun hp BimatrixFrontTM2.Bank.row
  change List.map id (s (.raw rawI))=t .row at h₃
  rw [List.map_id] at h₃
  have h₄ := congrFun hp BimatrixFrontTM2.Bank.col
  change List.map id (s (.raw rawJ))=t .col at h₄
  rw [List.map_id] at h₄
  exact ⟨k,hk,z,s,f,h₁.trans hN',h₂.trans hB,h₃.trans hI,h₄.trans hJ,hf⟩

private theorem emit_run {w N A : ℕ} (side b : Bool) (s : Stacks) (z : Option Bool)
    (hN : s (.raw rawN)=bits w N) (he : ∀ k,s (.emit k)=[]) (ho : s .result=[]) :
    ∃ k≤7*w+4, ∃ z' t,
      Ticks (TM2.step (machine A side)) k ⟨some (emitStart b),rawReg.put z,s⟩
        ⟨some .done,rawReg.put z',t⟩ ∧ t .result=bits w b.toNat := by
  let n := bits w N
  let r : Fin 32 := if b then 1 else 0
  obtain ⟨k,hk,z',e⟩ := SpanWordTransformTM2.encoded_literal r n z
  rw [show n.length=w from bits_length ..] at hk e
  obtain ⟨t,f,hp,hf⟩ := halt_to_next emitLayout Phase.emit (fun _=>.done)
    (liftStmt rawReg ∘ SpanWordTransformTM2.machine) (machine A side) (fun _=>rfl)
    (lift_run rawReg _ e) (b:=⟨some (emitStart b),rawReg.put z,s⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext j
      cases j with
      | src => change List.map id (s (.raw rawN))=n;rw [List.map_id,hN]
      | out => change List.map id (s .result)=[];rw [List.map_id,ho]
      | save => change List.map id (s (.emit .save))=[];rw [List.map_id,he]
      | rev => change List.map id (s (.emit .rev))=[];rw [List.map_id,he])
  have h := congrFun hp SpanWordTransformTM2.Bank.out
  change List.map id (t .result)=bits w r.val at h
  rw [List.map_id] at h
  have hr : r.val=b.toNat := by cases b <;> rfl
  exact ⟨k,hk,z',t,f,by rwa [hr] at h⟩

private theorem core_initial_other (w n i j : ℕ) (b : CoreBank)
    (h₁ : b≠key .rows) (h₂ : b≠key .columns) (h₃ : b≠key .rank)
    (h₄ : b≠key .quantum) (h₅ : b≠key .rowIndex) (h₆ : b≠key .columnIndex) :
    (RectangleFinalCoreTM2.input w n n 1 1 i j).stk b=[] := by
  by_cases h : ∃ k,b=RectangleFinalCoreLayout.rawLayout.slot k
  · obtain ⟨k,rfl⟩ := h
    have hp := congrFun (RectangleFinalCoreTM2.raw_project w n n 1 1 i j) k
    change List.map id ((RectangleFinalCoreTM2.input w n n 1 1 i j).stk (RectangleFinalCoreLayout.rawLayout.slot k))=_ at hp
    rw [List.map_id] at hp
    rw [hp]
    rcases k with (k|(k|k))
    · cases k <;> first | rfl | exact False.elim (h₁ rfl) | exact False.elim (h₂ rfl) | exact False.elim (h₃ rfl) |
        exact False.elim (h₄ rfl) | exact False.elim (h₅ rfl) | exact False.elim (h₆ rfl)
    · cases k <;> rfl
    · cases k <;> rfl
  · exact RectangleFinalCoreTM2.raw_frame w n n 1 1 i j b (fun k e=>h ⟨k,e⟩)

private theorem core_project (w n i j : ℕ) (s : Stacks)
    (hn : s (.front .base)=bits w n) (hc : s (.prep .baseCopy)=bits w n)
    (hr : s (.prep .rank)=bits w 1) (hq : s (.prep .quantum)=bits w 1)
    (hi : s (.raw rawI)=bits w i) (hj : s (.raw rawJ)=bits w j)
    (he : ∀ b,s (.core b)=[]) :
    project coreLayout s=(RectangleFinalCoreTM2.input w n n 1 1 i j).stk := by
  funext b
  have hraw (k : RectangleFrontTM2.Bank) :=
    congrFun (RectangleFinalCoreTM2.raw_project w n n 1 1 i j) (.inl k)
  by_cases h₁ : b=key .rows
  · subst b
    change List.map id (s (.front .base))=_
    rw [List.map_id,hn]
    have h := hraw .rows
    change List.map id ((RectangleFinalCoreTM2.input w n n 1 1 i j).stk (key .rows))=bits w n at h
    rw [List.map_id] at h
    exact h.symm
  by_cases h₂ : b=key .columns
  · subst b
    change List.map id (s (.prep .baseCopy))=_
    rw [List.map_id,hc]
    have h := hraw .columns
    change List.map id ((RectangleFinalCoreTM2.input w n n 1 1 i j).stk (key .columns))=bits w n at h
    rw [List.map_id] at h
    exact h.symm
  by_cases h₃ : b=key .rank
  · subst b
    change List.map id (s (.prep .rank))=_
    rw [List.map_id,hr]
    have h := hraw .rank
    change List.map id ((RectangleFinalCoreTM2.input w n n 1 1 i j).stk (key .rank))=bits w 1 at h
    rw [List.map_id] at h
    exact h.symm
  by_cases h₄ : b=key .quantum
  · subst b
    change List.map id (s (.prep .quantum))=_
    rw [List.map_id,hq]
    have h := hraw .quantum
    change List.map id ((RectangleFinalCoreTM2.input w n n 1 1 i j).stk (key .quantum))=bits w 1 at h
    rw [List.map_id] at h
    exact h.symm
  by_cases h₅ : b=key .rowIndex
  · subst b
    change List.map id (s (.raw rawI))=_
    rw [List.map_id,hi]
    have h := hraw .rowIndex
    change List.map id ((RectangleFinalCoreTM2.input w n n 1 1 i j).stk (key .rowIndex))=bits w i at h
    rw [List.map_id] at h
    exact h.symm
  by_cases h₆ : b=key .columnIndex
  · subst b
    change List.map id (s (.raw rawJ))=_
    rw [List.map_id,hj]
    have h := hraw .columnIndex
    change List.map id ((RectangleFinalCoreTM2.input w n n 1 1 i j).stk (key .columnIndex))=bits w j at h
    rw [List.map_id] at h
    exact h.symm
  rw [core_initial_other w n i j b h₁ h₂ h₃ h₄ h₅ h₆]
  unfold project
  have hs : s (coreLayout.slot b)=[] := by
    change s (coreSlot b)=[]
    have hs' : coreSlot b=.core b := by simp [coreSlot,coreHome,h₁,h₂,h₃,h₄,h₅,h₆]
    exact hs'.symm ▸ he b
  rw [hs];rfl

private theorem core_slot_frame (b : Bank) (hRawI : b≠.raw rawI) (hRawJ : b≠.raw rawJ)
    (hB : b≠.front .base) (hCopy : b≠.prep .baseCopy) (hRank : b≠.prep .rank)
    (hQ : b≠.prep .quantum) (hCore : ∀ k,b≠.core k) : ∀ k,b≠coreLayout.slot k := by
  intro k
  change b≠coreSlot k
  unfold coreSlot coreHome
  split_ifs <;> first | assumption | exact hCore _

private theorem bit_read {w g : ℕ} (hw : 0<w) (hg : g≤1) :
    (bits w g).head?=some (decide (g=1)) := by
  cases w with
  | zero => omega
  | succ w => have h : g%2=g := Nat.mod_eq_of_lt (by omega);simp [bits,h]


private theorem classify_core (n i : ℕ) :
    BimatrixClassifyTM2.classify n i=.core ↔ i<n := by
  unfold BimatrixClassifyTM2.classify
  split_ifs <;> simp_all

private theorem prep_run {A w N B : ℕ} (side : Bool) (s : Stacks) (z : Option Bool)
    (hN : s (.raw rawN)=bits w N) (hB : s (.front .base)=bits w B)
    (he : ∀ b,s (.prep b)=[]) :
    ∃ k≤21*w+12, ∃ z' t,
      Ticks (TM2.step (machine A side)) k
        ⟨some (.prep (.scan 0 (.take (.mask true)))),rawReg.put z,s⟩
        ⟨some (.prep .done),rawReg.put z',t⟩ ∧
      t (.raw rawN)=bits w N ∧ t (.front .base)=bits w B ∧
      t (.prep .baseCopy)=bits w B ∧ t (.prep .rank)=bits w 1 ∧
      t (.prep .quantum)=bits w 1 ∧
      (∀ b,(∀ k,b≠prepSlot k)→t b=s b) := by
  obtain ⟨k,hk,z',e⟩ := BimatrixCorePrepTM2.encoded_prep w N B z
  obtain ⟨t,T,hp,hf⟩ := StackActiveRelocate.active_to_next prepLayout Phase.prep (fun _=>.invalid)
    (liftStmt rawReg ∘ BimatrixCorePrepTM2.machine) (machine A side) (prep_code A side)
    (lift_run rawReg _ e) (b:=⟨some (.prep (.scan 0 (.take (.mask true)))),rawReg.put z,s⟩) (by
      refine ⟨rfl,rfl,?_⟩
      funext b
      cases b <;> change List.map id _=_ <;> rw [List.map_id] <;> first | exact hN | exact hB | exact he _)
  have hn := congrFun hp BimatrixCorePrepTM2.Bank.template
  change List.map id (t (.raw rawN))=bits w N at hn
  have hb := congrFun hp BimatrixCorePrepTM2.Bank.base
  change List.map id (t (.front .base))=bits w B at hb
  have hc := congrFun hp BimatrixCorePrepTM2.Bank.baseCopy
  change List.map id (t (.prep .baseCopy))=bits w B at hc
  have hr := congrFun hp BimatrixCorePrepTM2.Bank.rank
  change List.map id (t (.prep .rank))=bits w 1 at hr
  have hq := congrFun hp BimatrixCorePrepTM2.Bank.quantum
  change List.map id (t (.prep .quantum))=bits w 1 at hq
  simp only [List.map_id] at hn hb hc hr hq
  exact ⟨k,hk,z',t,T,hn,hb,hc,hr,hq,hf⟩

theorem encoded {A w N i j : ℕ} (side : Bool)
    (hN : N<2^w) (hN2 : 2≤N) (hi : i<N) (hj : j<N) :
    ∃ k≤price A w, ∃ z s,
      Ticks (TM2.step (machine A side)) k (input w N i j) ⟨some .done,z,s⟩ ∧
      s .result=bits w (sourceEntry A N side i j) := by
  obtain ⟨k,hk,z,s,T,hn,hb,hir,hjr,hf⟩ := front_run (A:=A) hN hN2 (hi.trans hN) (hj.trans hN) side
  have hp : ∀ b,s (.prep b)=[] := fun b => hf _ (by intro x;cases x <;> simp [frontSlot])
  have hc : ∀ b,s (.core b)=[] := fun b => hf _ (by intro x;cases x <;> simp [frontSlot])
  have he : ∀ b,s (.emit b)=[] := fun b => hf _ (by intro x;cases x <;> simp [frontSlot])
  have ho : s .result=[] := hf _ (by intro x;cases x <;> simp [frontSlot])
  by_cases H : BimatrixClassifyTM2.classify (N-2) i=.core ∧ BimatrixClassifyTM2.classify (N-2) j=.core
  · rw [H.1,H.2] at T
    have e : Ticks (TM2.step (machine A side)) 1
        ⟨some (.front (.done .core .core)),rawReg.put z,s⟩
        ⟨some (.prep (.scan 0 (.take (.mask true)))),rawReg.put z,s⟩ := ticks_one rfl
    obtain ⟨l,hl,z',t,U,hn',hb',hcopy,hr,hq,ht⟩ := prep_run (A:=A) side s z hn hb hp
    have hir' : t (.raw rawI)=bits w i := (ht _ (by intro x;cases x <;> simp [prepSlot,rawI,rawN])).trans hir
    have hjr' : t (.raw rawJ)=bits w j := (ht _ (by intro x;cases x <;> simp [prepSlot,rawJ,rawN])).trans hjr
    have hc' : ∀ b,t (.core b)=[] := fun b => (ht _ (by intro x;cases x <;> simp [prepSlot])).trans (hc b)
    have he' : ∀ b,t (.emit b)=[] := fun b => (ht _ (by intro x;cases x <;> simp [prepSlot])).trans (he b)
    have ho' : t .result=[] := (ht _ (by intro x;cases x <;> simp [prepSlot])).trans ho
    have e' : Ticks (TM2.step (machine A side)) 1 ⟨some (.prep .done),rawReg.put z',t⟩
        ⟨some (.core RectangleFinalCoreTM2.start),rawReg.put none,t⟩ := ticks_one rfl
    have hfit : N-2<2^w := by omega
    have h1 : 1<2^w := by omega
    obtain ⟨m,hm,v,o,f,V,hout⟩ := RectangleFinalCoreTM2.encoded
      (A:=A) (m:=N-2) (n:=N-2) (rank:=1) (q:=1)
      hfit hfit h1 (by decide) h1 (hi.trans hN) (hj.trans hN)
    obtain ⟨u,W,hu,uf⟩ := StackActiveRelocate.active_to_next coreLayout Phase.core (fun _=>.invalid)
      (RectangleFinalCoreTM2.machine A) (machine A side) (core_code A side) V
      (b:=⟨some (.core RectangleFinalCoreTM2.start),rawReg.put none,t⟩)
      ⟨rfl,rfl,core_project w (N-2) i j t hb' hcopy hr hq hir' hjr' hc'⟩
    let g := rectPayoff A (N-2) (N-2) 1 1 i j
    have hw : 0<w := by cases w <;> simp_all
    have hg : g≤1 := by
      have h := RectanglePayoffHeadTM2.rectPayoff_fits (A:=A) (w:=1) (m:=N-2) (n:=N-2)
        (rank:=1) (q:=1) (i:=i) (j:=j) (by decide) (by decide) (by decide)
      exact Nat.le_of_lt_succ h
    have hword : (u (coreOut o)).map (coreSymbols o)=bits w g := by
      have h := congrArg (RectangleSerialCoreTM2.outputWord RectangleFinalCoreLayout.outBank
        RectangleFinalCoreLayout.outSymbols o) hu
      change (u (coreLayout.slot (RectangleFinalCoreLayout.outBank o))).map
        ((RectangleFinalCoreLayout.outSymbols o) ∘ (coreLayout.symbols (RectangleFinalCoreLayout.outBank o)).symm)=_
      simpa only [RectangleSerialCoreTM2.outputWord,project,List.map_map] using h.trans hout
    let bit := decide (g=1)
    have hpeek : (u (coreOut o)).head?.map (coreSymbols o)=some bit := by
      have h := congrArg List.head? hword
      rw [List.head?_map,bit_read hw hg] at h
      exact h
    let b := if side then !bit else bit
    have e'' : Ticks (TM2.step (machine A side)) 1 ⟨some (.core (.done o)),v,u⟩
        ⟨some (emitStart b),rawReg.put (some bit),u⟩ := by
      apply ticks_one
      simp [TM2.step,machine,TM2.stepAux,hpeek,readBit,b,rawReg]
    have hNu : u (.raw rawN)=bits w N := (uf _ (core_slot_frame _ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simp) )).trans hn'
    have heu : ∀ b,u (.emit b)=[] := fun b => (uf _ (core_slot_frame _ (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp))).trans (he' b)
    have hou : u .result=[] := (uf _ (core_slot_frame _ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simp))).trans ho'
    obtain ⟨r,hr',v',s',E,hout'⟩ := emit_run (A:=A) side b u (some bit) hNu heu hou
    have hs : sourceEntry A N side i j=b.toNat := by
      unfold sourceEntry
      dsimp only
      rw [H.1,H.2]
      change (if side then 1-g else g)=b.toNat
      have h : g=0 ∨ g=1 := by omega
      rcases h with h|h <;> cases side <;> simp [b,bit,h]
    refine ⟨k+1+l+1+m+1+r,by unfold price;omega,rawReg.put v',s',?_,by rw [hs];exact hout'⟩
    exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join T e) U) e') W) e'') E
  · let a := BimatrixClassifyTM2.classify (N-2) i
    let c := BimatrixClassifyTM2.classify (N-2) j
    have hroute : route side a c=emitStart (auxBit side a c) := by
      change ¬(a=.core ∧ c=.core) at H
      generalize ha : a = a' at H ⊢
      generalize hc : c = c' at H ⊢
      cases a' <;> cases c' <;> first | rfl | exact False.elim (H ⟨rfl,rfl⟩)
    have hs : sourceEntry A N side i j=(auxBit side a c).toNat := by
      unfold sourceEntry
      change (match a,c with | .core,.core => _ | r,c => (auxBit side r c).toNat)=_
      change ¬(a=.core ∧ c=.core) at H
      generalize ha : a = a' at H ⊢
      generalize hc : c = c' at H ⊢
      cases a' <;> cases c' <;> first | rfl | exact False.elim (H ⟨rfl,rfl⟩)
    have e : Ticks (TM2.step (machine A side)) 1
        ⟨some (.front (.done a c)),rawReg.put z,s⟩
        ⟨some (emitStart (auxBit side a c)),rawReg.put z,s⟩ := by
      apply ticks_one
      change some (⟨some (route side a c),rawReg.put z,s⟩ : Cfg)=_
      rw [hroute]
    obtain ⟨r,hr,v,t,E,hout⟩ := emit_run (A:=A) side (auxBit side a c) s z hn he ho
    exact ⟨k+1+r,by unfold price;omega,rawReg.put v,t,ticks_join (ticks_join T e) E,by rw [hs];exact hout⟩

end Patience.Orders.Query.BimatrixEntryTM2
