module
public import Patience.OrdersChosenPreparedOneTape
public import Patience.OrdersPreparedTensorFinite
public import Patience.OrdersRecipePreparedQueryLoadTM2
public import Patience.OrdersActualPreparedReaderClock
public import Patience.OrdersRectangleSerialCoreRegisterTM2

/-! # Binary order bound and selected Hadamard entry on one physical core
The supplied arbitrary cap R feeds the real chosen-order and prepared stream
machine directly. Index words stay in their true input owners until the two
standard charged address resizes. The existing prepared reader consumes the
actual stream on its original owner. One final push prepends the computed
Boolean sign to the existing canonical chosen integer, with no copy of either
large output and no use of a rectangle-derived cap. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenEntryCoreTM2
open Turing Function Patience.Orders.Binary
open StackLinker StackRegisterLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev P := ChosenPreparedStreamTM2.Bank
abbrev L := RecipePreparedQueryLoadTM2.Bank
abbrev Q := PreparedTensorReadTM2.Bank
abbrev Raw := RectangleRawSimpleTM2.Bank
abbrev Bank := P ⊕ (L ⊕ (Q ⊕ Raw))
abbrev Register := Option Bool × PreparedTensorReadTM2.Register
abbrev Alphabet : Bank → Type
  | .inl b => ChosenPreparedStreamTM2.Alphabet b
  | .inr (.inl b) => RecipePreparedQueryLoadTM2.Alphabet b
  | .inr (.inr (.inl b)) => PreparedTensorReadTM2.Alphabet b
  | .inr (.inr (.inr _)) => Bool
abbrev Stacks := ∀ b : Bank,List (Alphabet b)

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (P ⊕ (L ⊕ (Q ⊕ Raw))))

def rawReg : RegisterView (Option Bool) Register := ⟨Prod.fst,fun v => (v,none),fun _ => rfl⟩
def queryReg : RegisterView PreparedTensorReadTM2.Register Register := ⟨Prod.snd,fun v => (none,v),fun _ => rfl⟩
theorem default_register : (default : Register)=rawReg.put none := rfl

inductive Phase
  | prepare (p : ChosenPreparedStreamTM2.Phase)
  | load (p : RecipePreparedQueryLoadTM2.Phase)
  | ready
  | read (p : PreparedTensorReadTM2.Phase)
  | done | bad
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev capKey : Bank := .inl ChosenPreparedStreamTM2.inputKey
abbrev orderKey : Bank := .inl ChosenPreparedStreamTM2.numericKey
abbrev tapeKey : Bank := .inl ChosenPreparedStreamTM2.preparedKey
abbrev modelKey : Bank := .inl ChosenPreparedStreamTM2.originalKey
abbrev stub (k : Raw) : Bank := .inr (.inr (.inr k))
abbrev rowKey : Bank := stub (.inl .rowIndex)
abbrev colKey : Bank := stub (.inl .columnIndex)
abbrev loadKey (k : L) : Bank := .inr (.inl k)
abbrev queryKey (k : Q) : Bank := .inr (.inr (.inl k))
def rawSlot : Raw → Bank
  | .inl .rows => capKey
  | k => stub k
private theorem rawSlot_if (k : Raw) : rawSlot k=if k=(.inl .rows : Raw) then capKey else stub k := by
  rcases k with (k|k)
  · cases k <;> rfl
  · rfl
def rawLayout : Layout RectangleRawSimpleTM2.Alphabet Alphabet :=
  ⟨⟨rawSlot,by
    intro a b E
    rw [rawSlot_if,rawSlot_if] at E
    by_cases ha : a=(.inl .rows : Raw) <;> by_cases hb : b=(.inl .rows : Raw) <;> simp_all⟩,
    fun b => by rcases b with (b|b);cases b <;> exact Equiv.refl Bool;exact Equiv.refl Bool⟩
def prepLayout : Layout ChosenPreparedStreamTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def loadSlot : L → Bank
  | .template => modelKey | .stream => tapeKey | .rawRow => rowKey | .rawCol => colKey
  | b => loadKey b
def loadLayout : Layout RecipePreparedQueryLoadTM2.Alphabet Alphabet :=
  ⟨⟨loadSlot,by intro a b h;cases a <;> cases b <;> simp_all [loadSlot]⟩,
    fun b => by cases b <;> exact Equiv.refl _⟩
def querySlot : Q → Bank
  | .input .source => tapeKey
  | .input (.radix (.raw true)) => loadKey .row
  | .input (.radix (.raw false)) => loadKey .col
  | b => queryKey b

def queryLayout : Layout PreparedTensorReadTM2.Alphabet Alphabet :=
  ⟨⟨querySlot,by
      intro a b h
      cases a <;> cases b
      all_goals try cases_type PreparedHeadInputsTM2.Bank
      all_goals try cases_type PreparedHeadInputsTM2.Bank
      all_goals try cases_type RadixFactorHeadInputsTM2.Bank
      all_goals try cases_type RadixFactorHeadInputsTM2.Bank
      all_goals (repeat' cases_type Bool) <;> simp_all [querySlot]⟩,
    fun k => by
      cases k with
      | input b =>
        cases b with
        | radix b => cases b <;> first | rfl | (rename_i a;cases a <;> rfl)
        | _ => rfl
      | factor _ => rfl⟩

def start : Phase := .prepare default
def readSeed : PreparedTensorReadTM2.Register := PreparedTensorReadTM2.headReg.put (none,none)
def readStart : PreparedTensorReadTM2.Phase := .parse true (.parse .readTag)

noncomputable def machine (A : ℕ) : Phase → Stmt
  | .prepare p => relocate prepLayout Phase.prepare (fun _ => .load (.resize true .target))
      (liftStmt rawReg (ChosenPreparedStreamTM2.machine A p))
  | .load p => relocate loadLayout Phase.load (fun _ => .ready)
      (liftStmt rawReg (RecipePreparedQueryLoadTM2.machine p))
  | .ready => .load (fun _ => queryReg.put readSeed) (.goto (fun _ => .read readStart))
  | .read (.done b) => .push orderKey (fun _ => b) (.goto (fun _ => .done))
  | .read p => relocate queryLayout Phase.read (fun _ => .bad)
      (liftStmt queryReg (PreparedTensorReadTM2.machine p))
  | .done => .load (fun _ => rawReg.put none) .halt
  | .bad => .halt

def mode : Phase → Option Unit | .done => some () | _ => none
def outBank (_ : Unit) : Bank := orderKey
def outSymbols (_ : Unit) : Alphabet orderKey ≃ Bool := Equiv.refl Bool

def frame (s : ChosenPreparedStreamTM2.Stacks) (r : RectangleRawSimpleTM2.Stacks) : Stacks
  | .inl b => s b
  | .inr (.inr (.inr (.inl .rows))) => []
  | .inr (.inr (.inr b)) => r b
  | .inr _ => []
def input (u R i j : ℕ) : Cfg :=
  ⟨some start,rawReg.put none,frame (ChosenPreparedStreamTM2.input (bits u R)).stk
    (RectangleRawSimpleTM2.rawInput u R 0 0 0 i j none).stk⟩

theorem halts (A : ℕ) (v : Register) (s : Stacks) :
    TM2.step (machine A) ⟨some .done,v,s⟩=some ⟨none,rawReg.put none,s⟩ := rfl

theorem raw_project (u R i j : ℕ) :
    project rawLayout (input u R i j).stk=(RectangleRawSimpleTM2.rawInput u R 0 0 0 i j none).stk := by
  funext k
  rcases k with (k|(k|k))
  · cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
  · exact List.map_id _
  · exact List.map_id _

theorem raw_frame (u R i j : ℕ) (b : Bank) (h : ∀ k,b≠rawLayout.slot k) : (input u R i j).stk b=[] := by
  rcases b with (b|(b|(b|b)))
  · have hi : b≠ChosenPreparedStreamTM2.inputKey := fun e => h (.inl .rows) (congrArg Sum.inl e)
    change (Function.update (β := fun b => List (ChosenPreparedStreamTM2.Alphabet b))
      (fun _ => []) ChosenPreparedStreamTM2.inputKey (bits u R) b)=[]
    exact Function.update_of_ne hi _ _
  · rfl
  · rfl
  · by_cases hb : b=(.inl .rows : Raw)
    · subst b;rfl
    · exact False.elim (h b (show stub b=rawSlot b by simp [rawSlot_if,hb]))

def maxCalls (A : ℕ) := max (A+1) 14
theorem stack_calls (A : ℕ) (p : Phase) : stackCalls (machine A p)≤maxCalls A := by
  cases p with
  | prepare p =>
    rw [machine,relocate_calls,lift_calls]
    exact ChosenPreparedStreamTM2.stack_calls A p
  | load p =>
    rw [machine,relocate_calls,lift_calls]
    exact (RecipePreparedQueryLoadTM2.stack_calls p).trans (by unfold maxCalls;omega)
  | read p =>
    have H : 4≤maxCalls A := by unfold maxCalls;omega
    cases p <;> first
      | (simp only [machine,relocate_calls,lift_calls];exact (PreparedTensorReadTM2.stack_calls _).trans H)
      | (change 1≤maxCalls A;omega)
  | _ => exact Nat.zero_le _

def price (A u : ℕ) :=
  ChosenPreparedStreamTM2.timeBound A u+RecipePreparedQueryLoadMachine.price u (PreparedReaderPolynomial.paddedWidth A u)+
    PreparedReaderPolynomial.readClock A u+3


private theorem prep_project (p : ChosenPreparedStreamTM2.Stacks) (r : RectangleRawSimpleTM2.Stacks) :
    project prepLayout (frame p r)=p := by
  funext k
  change List.map id _=_
  exact List.map_id _

theorem actual_prepare {A u R : ℕ} (hR : 0<R) (hU : R<2^u) (i j : ℕ) :
    let W := W (lastLevel A R+1) R
    let r := width (recipe A R)
    ∃ k≤ChosenPreparedStreamTM2.timeBound A u, ∃ v s,
      Ticks (TM2.step (machine A)) k (input u R i j)
        ⟨some (.load (.resize true .target)),rawReg.put v,
          frame s (RectangleRawSimpleTM2.rawInput u R 0 0 0 i j none).stk⟩ ∧
      ChosenPreparedStreamTM2.result s=bits (inputLength r) r ∧
      ChosenPreparedStreamTM2.prepared s=TensorStreamMachine.prepared W (recipe A R) ∧
      ChosenPreparedStreamTM2.template s=List.replicate W false := by
  intro W r
  obtain ⟨k,hk,v,s,H,HN,HT,_,_,HW,_⟩ := ChosenPreparedStreamTM2.encoded_prepared (A := A) hR hU
  have Rel : Related prepLayout Phase.prepare (fun _ => .load (.resize true .target))
      (liftCfg rawReg (ChosenPreparedStreamTM2.input (bits u R))) (input u R i j) :=
    ⟨rfl,rfl,prep_project _ _⟩
  obtain ⟨t,T,TP,TF⟩ := halt_to_next prepLayout Phase.prepare (fun _ => .load (.resize true .target))
    (liftStmt rawReg ∘ ChosenPreparedStreamTM2.machine A) (machine A) (fun _ => rfl) (lift_run rawReg _ H) Rel
  have E : t=frame s (RectangleRawSimpleTM2.rawInput u R 0 0 0 i j none).stk := by
    apply StackActiveRelocate.frame_eq prepLayout t _
    · rw [TP,prep_project]
    · intro b hb
      rw [TF b hb]
      cases b with
      | inl b => exact False.elim (hb b rfl)
      | inr b =>
        rcases b with (b|(b|b))
        · rfl
        · rfl
        · rcases b with (b|b)
          · cases b <;> rfl
          · cases b <;> rfl
  rw [E] at T
  exact ⟨k,hk,v,s,T,HN,HT,HW⟩

private theorem load_project (u R i j W : ℕ) (s : ChosenPreparedStreamTM2.Stacks) (t : List TensorStreamMachine.Symbol)
    (ht : ChosenPreparedStreamTM2.prepared s=t) (hW : ChosenPreparedStreamTM2.template s=List.replicate W false) :
    project loadLayout (frame s (RectangleRawSimpleTM2.rawInput u R 0 0 0 i j none).stk)=
      RecipePreparedQueryLoadTM2.owned (List.replicate W false) (bits u i) (bits u j) [] [] t := by
  funext k
  cases k with
  | template => change List.map id _=_;rw [List.map_id];exact hW
  | stream => change List.map id _=_;rw [List.map_id];exact ht
  | _ => exact List.map_id _

theorem actual_load {A u R i j W : ℕ} (hi : i<2^u) (hj : j<2^u)
    (s : ChosenPreparedStreamTM2.Stacks) (t : List TensorStreamMachine.Symbol)
    (ht : ChosenPreparedStreamTM2.prepared s=t) (hW : ChosenPreparedStreamTM2.template s=List.replicate W false)
    (v : Option Bool) :
    let b := frame s (RectangleRawSimpleTM2.rawInput u R 0 0 0 i j none).stk
    ∃ k≤RecipePreparedQueryLoadMachine.price u W+1, ∃ z bs,
      Ticks (TM2.step (machine A)) k ⟨some (.load (.resize true .target)),rawReg.put v,b⟩
        ⟨some .ready,rawReg.put z,bs⟩ ∧
      project loadLayout bs=RecipePreparedQueryLoadTM2.owned (List.replicate W false)
        [] [] (bits W i) (bits W j) t ∧
      (∀ k, (∀ j,k≠loadSlot j) → bs k=b k) := by
  intro b
  obtain ⟨k,hk,z,H⟩ := RecipePreparedQueryLoadTM2.encoded_load t (List.replicate W false)
    (List.length_replicate ..) hi hj v
  have R : Related loadLayout Phase.load (fun _ => .ready)
      (liftCfg rawReg (RecipePreparedQueryLoadTM2.start t (List.replicate W false)
        (bits u i) (bits u j) v)) (⟨some (.load (.resize true .target)),rawReg.put v,b⟩ : Cfg) :=
    ⟨rfl,rfl,load_project u R i j W s t ht hW⟩
  obtain ⟨bs,Hs,Hv,HB⟩ := halt_to_next loadLayout Phase.load (fun _ => .ready)
    (liftStmt rawReg ∘ RecipePreparedQueryLoadTM2.machine) (machine A) (fun _ => rfl) (lift_run rawReg _ H) R
  exact ⟨k,hk,z,bs,Hs,Hv,HB⟩

private theorem query_slot_outside_load (k : Q) (b : L) : queryKey k≠loadSlot b := by
  cases b <;> intro e <;> cases e
private theorem order_outside_load (b : L) : orderKey≠loadSlot b := by cases b <;> decide
private theorem order_outside_query (b : Q) : orderKey≠querySlot b := by
  cases b with
  | factor => intro e;cases e
  | input b =>
    cases b with
    | source => decide
    | radix b => cases b <;> (try cases_type Bool) <;> (intro h;cases h)
    | _ => decide

private theorem query_project (u R i j W : ℕ) (s : ChosenPreparedStreamTM2.Stacks)
    (t : List TensorStreamMachine.Symbol) (bs : Stacks)
    (hp : project loadLayout bs=RecipePreparedQueryLoadTM2.owned (List.replicate W false) [] [] (bits W i) (bits W j) t)
    (hf : ∀ k, (∀ j,k≠loadSlot j) → bs k=frame s (RectangleRawSimpleTM2.rawInput u R 0 0 0 i j none).stk k) :
    project queryLayout bs=(PreparedTensorReadTM2.start t (bits W i) (bits W j)).stk := by
  have Hempty (k : Q) : bs (queryKey k)=[] :=
    hf _ (query_slot_outside_load k)
  have HT : bs tapeKey=t := by
    have h := congrFun hp .stream
    change List.map id (bs tapeKey)=t at h
    rwa [List.map_id] at h
  have HR : bs (loadKey .row)=bits W i := by
    have h := congrFun hp .row
    change List.map id (bs (loadKey .row))=bits W i at h
    rwa [List.map_id] at h
  have HC : bs (loadKey .col)=bits W j := by
    have h := congrFun hp .col
    change List.map id (bs (loadKey .col))=bits W j at h
    rwa [List.map_id] at h
  funext b
  cases b with
  | input b =>
    cases b with
    | source => change List.map id _=_;rw [List.map_id];exact HT
    | radix b =>
      cases b with
      | raw b =>
        cases b
        · change List.map id _=_;rw [List.map_id];exact HC
        · change List.map id _=_;rw [List.map_id];exact HR
      | div c k => cases c <;> cases k <;> (try cases_type ConditionalTM2.Bank) <;> (change List.map id (bs (queryKey _))=[];rw [Hempty];rfl)
      | payload c => cases c <;> (change List.map id (bs (queryKey _))=[];rw [Hempty];rfl)
      | _ => change List.map id (bs (queryKey _))=[];rw [Hempty];rfl
    | _ => change List.map id (bs (queryKey _))=[];rw [Hempty];rfl
  | factor b => change List.map id (bs (queryKey _))=[];rw [Hempty];rfl

private theorem query_code (A : ℕ) (p : PreparedTensorReadTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (liftStmt queryReg (PreparedTensorReadTM2.machine p)) v (project queryLayout s)).l.isSome) :
    machine A (.read p)=relocate queryLayout Phase.read (fun _ => .bad)
      (liftStmt queryReg (PreparedTensorReadTM2.machine p)) := by cases p <;> first | rfl | cases h

def result (s : Stacks) := s orderKey

theorem actual_query {A u R i j W : ℕ} (fs : List Factor) (hi : i<width fs) (hj : j<width fs)
    (hW : 3<2^W) (hF : width fs<2^W) (s : ChosenPreparedStreamTM2.Stacks) (bs : Stacks) (v : Register)
    (hp : project loadLayout bs=RecipePreparedQueryLoadTM2.owned (List.replicate W false)
      [] [] (bits W i) (bits W j) (TensorStreamMachine.prepared W fs))
    (hf : ∀ k, (∀ j,k≠loadSlot j) → bs k=frame s (RectangleRawSimpleTM2.rawInput u R 0 0 0 i j none).stk k) :
    ∃ k≤PreparedTensorReadTM2.readPrice W fs+2, ∃ z os,
      Ticks (TM2.step (machine A)) k ⟨some .ready,v,bs⟩ ⟨some .done,z,os⟩ ∧
      result os=oracle fs i j::ChosenPreparedStreamTM2.result s := by
  let b := oracle fs i j
  have H : Ticks (TM2.step (machine A)) 1 ⟨some .ready,v,bs⟩
      ⟨some (.read readStart),queryReg.put readSeed,bs⟩ := ticks_one rfl
  obtain ⟨k,hk,K⟩ := PreparedTensorReadTM2.encoded_read hW fs hF ⟨i,hi⟩ ⟨j,hj⟩
  have R0 : Related queryLayout Phase.read (fun _ => .bad)
      (liftCfg queryReg (PreparedTensorReadTM2.start (TensorStreamMachine.prepared W fs) (bits W i) (bits W j)))
      (⟨some (.read readStart),queryReg.put readSeed,bs⟩ : Cfg) :=
    ⟨rfl,rfl,query_project u R i j W s _ bs hp hf⟩
  obtain ⟨os,J,_,JF⟩ := StackActiveRelocate.active_to_next queryLayout Phase.read (fun _ => .bad)
    (liftStmt queryReg ∘ PreparedTensorReadTM2.machine) (machine A) (query_code A)
    (lift_run queryReg _ K) R0
  have hOut : os orderKey=ChosenPreparedStreamTM2.result s :=
    (JF _ order_outside_query).trans (hf _ order_outside_load)
  have F : Ticks (TM2.step (machine A)) 1
      ⟨some (.read (.done b)),queryReg.put readSeed,os⟩
      ⟨some .done,queryReg.put readSeed,update os orderKey (b::os orderKey)⟩ := ticks_one rfl
  refine ⟨1+k+1,by omega,_,_,ticks_join (ticks_join H J) F,?_⟩
  unfold result
  rw [update_self,hOut]
  rfl

set_option maxHeartbeats 430000 in
theorem encoded {A u R i j : ℕ} (hR : 0<R) (hU : R<2^u)
    (hi : i<width (recipe A R)) (hj : j<width (recipe A R)) :
    let r := width (recipe A R)
    ∃ k≤price A u, ∃ z os, Ticks (TM2.step (machine A)) k (input u R i j) ⟨some .done,z,os⟩ ∧
      result os=oracle (recipe A R) i j::bits (inputLength r) r := by
  intro r
  let W := W (lastLevel A R+1) R
  have hF : r<2^W := (recipe_fits A R hR).trans_lt (capWidth (lastLevel A R+1) R)
  have hF' : r≤R := recipe_fits A R hR
  have hW : 3<2^W := by
    have e : 2≤W := by unfold W Binary.W;omega
    exact (show 3<2^2 by decide).trans_le (Nat.pow_le_pow_right (by decide) e)
  obtain ⟨n,hn,v,s,N,HN,HT,HW⟩ := actual_prepare (A := A) hR hU i j
  obtain ⟨l,hl,z,bs,L,LP,LF⟩ := actual_load (A := A) (R := R)
    (hi.trans_le (hF'.trans hU.le)) (hj.trans_le (hF'.trans hU.le)) s _ HT HW v
  obtain ⟨k,hk,p,os,K,KO⟩ := actual_query (A := A) (u := u) (R := R) (recipe A R) hi hj hW hF s bs (rawReg.put z) LP LF
  have hLoad := (PreparedReaderPolynomial.width_and_count (A := A) hR hU).1
  have hLoad' : RecipePreparedQueryLoadMachine.price u W≤
      RecipePreparedQueryLoadMachine.price u (PreparedReaderPolynomial.paddedWidth A u) := by
    unfold RecipePreparedQueryLoadMachine.price
    omega
  have hK := hk.trans (Nat.add_le_add_right (PreparedReaderPolynomial.actual_read_price (A := A) hR hU) 2)
  refine ⟨n+l+k,?_,p,os,ticks_join (ticks_join N L) K,?_⟩
  · have hL : l≤RecipePreparedQueryLoadMachine.price u (PreparedReaderPolynomial.paddedWidth A u)+1 :=
      hl.trans (Nat.add_le_add_right hLoad' 1)
    calc
      n+l+k ≤ (ChosenPreparedStreamTM2.timeBound A u+
          (RecipePreparedQueryLoadMachine.price u (PreparedReaderPolynomial.paddedWidth A u)+1))+
          (PreparedReaderPolynomial.readClock A u+2) := Nat.add_le_add (Nat.add_le_add hn hL) hK
      _ = price A u := by unfold price;omega
  · rwa [HN] at KO

theorem output_word (s : Stacks) :
    RectangleSerialCoreTM2.outputWord outBank outSymbols () s=result s := List.map_id _

end Patience.Orders.Query.ChosenEntryCoreTM2
