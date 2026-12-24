module
public import Patience.OrdersChosenOrderFactorsTM2
public import Patience.OrdersTensorRecordTM2

/-! # Packed input to the actual prepared tensor stream

The checked original chosen-order machine emits literal source records.
A real literal-one scan of the paid wide template supplies the original
suffix accumulator. The original standard tensor record loop consumes
the raw source in place and produces actual prepared symbols. -/
@[expose] public section
namespace Patience.Orders.Query.ChosenPreparedStreamTM2
open Turing Patience.Orders.Binary StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler (stackCalls)

abbrev FactorBank := ChosenOrderFactorsTM2.Bank
abbrev Literal := SpanWordTransformTM2.Bank
abbrev Gen := TensorRecordTM2.Bank
abbrev Bank := FactorBank ⊕ (Literal ⊕ Gen)

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (FactorBank ⊕ (Literal ⊕ Gen)))

abbrev Alphabet : Bank → Type
  | .inl k => ChosenOrderFactorsTM2.Alphabet k
  | .inr (.inl k) => SpanWordTransformTM2.Alphabet k
  | .inr (.inr k) => TensorRecordTM2.Alphabet k
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := ChosenOrderFactorsTM2.Register
inductive Phase
  | factors (q : ChosenOrderFactorsTM2.Phase)
  | literal (q : SpanWordTransformTM2.Phase)
  | generate (q : TensorRecordTM2.Phase)
  | done
instance : Inhabited Phase := ⟨.factors default⟩
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

abbrev inputKey : Bank := .inl ChosenOrderFactorsTM2.inputKey
abbrev numericKey : Bank := .inl ChosenOrderFactorsTM2.orderKey
abbrev wideKey : Bank := .inl ChosenOrderFactorsTM2.wideKey
abbrev originalKey : Bank := .inl (.inl ChosenOrderFactorsTM2.tKey)
abbrev sourceKey : Bank := .inl ChosenOrderFactorsTM2.outKey
abbrev preparedKey : Bank := .inr (.inr .output)
abbrev accKey : Bank := .inr (.inr (.number .accumulator))

def factorLayout : Layout ChosenOrderFactorsTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def litSlot : Literal → Bank
  | .src => wideKey
  | .out => accKey
  | k => .inr (.inl k)

def litLayout : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨litSlot,by intro x y h;cases x <;> cases y <;> simp_all [litSlot]⟩,
    fun k => match k with | .src | .save | .rev | .out => Equiv.refl Bool⟩

def genSlot : Gen → Bank
  | .source => sourceKey
  | k => .inr (.inr k)

def genLayout : Layout TensorRecordTM2.Alphabet Alphabet :=
  ⟨⟨genSlot,by intro x y h;cases x <;> cases y <;> simp_all [genSlot]⟩,
    fun k => match k with
      | .source => Equiv.refl TensorStreamGenerator.Symbol
      | .output => Equiv.refl TensorStreamMachine.Symbol
      | .number _ => Equiv.refl Bool⟩

def machine (A : ℕ) : Phase → Stmt
  | .factors q => relocate factorLayout Phase.factors (fun _ => .literal (.take (.literal 1)))
      (ChosenOrderFactorsTM2.machine A q)
  | .literal q => relocate litLayout Phase.literal (fun _ => .generate .begin) (SpanWordTransformTM2.machine q)
  | .generate q => relocate genLayout Phase.generate (fun _ => .done) (TensorRecordTM2.machine q)
  | .done => .halt

def input (bs : List Bool) : Cfg := TM2.init inputKey bs
def result (s : Stacks) : List Bool := s numericKey
def prepared (s : Stacks) : List TensorStreamMachine.Symbol := s preparedKey
def accumulator (s : Stacks) : List Bool := s accKey
def template (s : Stacks) : List Bool := s originalKey
def wideTemplate (s : Stacks) : List Bool := s wideKey

def maxWidth (A u : ℕ) := 96*(u^(A+1))^2+u+13
def recordBound (A u : ℕ) :=
  let w := maxWidth A u
  u*(20*(w+1)^2+23*(w+1)+12+2*(27*u^(A+1)))+u+2
def timeBound (A u : ℕ) :=
  ChosenOrderFactorsTM2.timeBound A u+7*(maxWidth A u+1)+4+recordBound A u+1
def sizeBound (A u : ℕ) := u*(maxWidth A u+1+27*u^(A+1)+3)

theorem stack_calls (A : ℕ) (q : Phase) : stackCalls (machine A q)≤max (A+1) 14 := by
  cases q with
  | factors q => rw [machine,relocate_calls];exact ChosenOrderFactorsTM2.stack_calls A q
  | literal q => rw [machine,relocate_calls];exact (SpanWordTransformTM2.stack_calls q).trans (by omega)
  | generate q => rw [machine,relocate_calls];exact (TensorRecordTM2.stack_calls q).trans (by omega)
  | done => exact Nat.zero_le _

private theorem factorView (s : Stacks) (k : FactorBank) : project factorLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl
private def litRead (s : Stacks) : Literal → List Bool
  | .src => s wideKey
  | .out => s accKey
  | k => s (.inr (.inl k))
private theorem litView (s : Stacks) (k : Literal) : project litLayout s k=litRead s k := by
  cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)
private theorem genSource (s : Stacks) : project genLayout s TensorRecordTM2.Bank.source=s sourceKey := by
  change List.map id _=_
  rw [List.map_id_fun];rfl
private theorem genOther (s : Stacks) (j : Gen) (h : j≠.source) : project genLayout s j=s (.inr (.inr j)) := by
  cases j <;> first | exact False.elim (h rfl) | (change List.map id _=_;rw [List.map_id_fun];rfl)

theorem length_le (w B : ℕ) (fs : List Factor) (h : ∀ f∈fs, (FactorDispatchMachine.degree f).length≤B) :
    (TensorStreamMachine.prepared w fs).length≤fs.length*(w+1+B+3) := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    have a := h f List.mem_cons_self
    have b := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [TensorStreamMachine.prepared,TensorStreamMachine.record,List.length_cons,List.length_append,
      List.length_map,List.length_reverse,bits_length,List.length_nil,Nat.succ_mul]
    omega

theorem encoded_prepared {A u R : ℕ} (hR : 0<R) (hu : R<2^u) :
    let w := W (lastLevel A R+1) R
    let r := width (recipe A R)
    ∃ k≤timeBound A u, ∃ v s,
      Ticks (TM2.step (machine A)) k (input (bits u R)) ⟨none,v,s⟩ ∧
      result s=bits (inputLength r) r ∧
      prepared s=TensorStreamMachine.prepared w (recipe A R) ∧
      (prepared s).length≤sizeBound A u ∧ accumulator s=bits (w+1) r ∧
      template s=List.replicate w false ∧ wideTemplate s=List.replicate (w+1) false := by
  intro w r
  let fs := recipe A R
  let t := List.replicate w false
  let tw := List.replicate (w+1) false
  let src := TensorStreamGenerator.input w fs
  obtain ⟨i,hi,v,f,I,hOut,hSrc,hT,hTw⟩ := ChosenOrderFactorsTM2.encoded_factor_record (A := A) hR hu
  have R0 : Related factorLayout Phase.factors (fun _ => .literal (.take (.literal 1)))
      (ChosenOrderFactorsTM2.input (bits u R)) (input (bits u R)) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [factorView]
    change Function.update (β := fun j => List (Alphabet j)) (fun _ => []) inputKey (bits u R) (.inl k)=
      Function.update (β := fun j => List (ChosenOrderFactorsTM2.Alphabet j)) (fun _ => [])
        ChosenOrderFactorsTM2.inputKey (bits u R) k
    by_cases h : k=ChosenOrderFactorsTM2.inputKey
    · subst k;rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne (fun e => h (Sum.inl_injective e)),Function.update_of_ne h]
  obtain ⟨g,G,GP,GF⟩ := halt_to_next factorLayout Phase.factors (fun _ => .literal (.take (.literal 1)))
    (ChosenOrderFactorsTM2.machine A) (machine A) (fun _ => rfl) I R0
  have gf (k : FactorBank) : g (.inl k)=f k := by have q := congrFun GP k; rwa [factorView] at q
  have fresh (k : Literal ⊕ Gen) : g (.inr k)=[] := GF _ (by intro j h;cases h)
  have gOut : result g=bits (inputLength r) r := (gf _).trans hOut
  have gSrc : g sourceKey=src := (gf _).trans hSrc
  have gT : template g=t := (gf _).trans hT
  have gTw : wideTemplate g=tw := (gf _).trans hTw
  obtain ⟨j,hj,z,J⟩ := SpanWordTransformTM2.encoded_literal 1 tw v
  rw [show tw.length=w+1 from List.length_replicate ..] at hj J
  have R1 : Related litLayout Phase.literal (fun _ => .generate .begin)
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.literal 1) tw) v)
      (⟨some (.literal (.take (.literal 1))),v,g⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [litView]
    cases k with
    | src => exact gTw
    | _ => exact fresh _
  obtain ⟨s,S,SP,SF⟩ := halt_to_next litLayout Phase.literal (fun _ => .generate .begin)
    SpanWordTransformTM2.machine (machine A) (fun _ => rfl) J R1
  have sAcc : s accKey=bits (w+1) 1 := by
    have h := congrFun SP SpanWordTransformTM2.Bank.out
    rwa [litView] at h
  have sTw : wideTemplate s=tw := by
    have h := congrFun SP SpanWordTransformTM2.Bank.src
    rwa [litView] at h
  have sOut : result s=bits (inputLength r) r := (SF _ (by intro k h;cases k <;> cases h)).trans gOut
  have sSrc : s sourceKey=src := (SF _ (by intro k h;cases k <;> cases h)).trans gSrc
  have sT : template s=t := (SF _ (by intro k h;cases k <;> cases h)).trans gT
  have sfresh (k : Gen) (h : k≠.number .accumulator) : s (.inr (.inr k))=[] := by
    refine (SF _ ?_).trans (fresh _)
    intro l eq
    cases l with
    | out => exact h (Sum.inr_injective (Sum.inr_injective eq))
    | _ => cases eq
  have hFit : width fs<2^(w+1) := ((recipe_fits A R hR).trans_lt (capWidth (lastLevel A R+1) R)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  obtain ⟨k,hk,y,K⟩ := TensorRecordTM2.encoded_generate fs hFit z
  have R2 : Related genLayout Phase.generate (fun _ => .done)
      (TensorRecordTM2.initial src [] (bits (w+1) 1) z) (⟨some (.generate .begin),z,s⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | source => rw [genSource]; exact sSrc
    | output => rw [genOther _ _ (by decide)]; exact sfresh _ (by decide)
    | number k =>
      rw [genOther _ _ (by decide +revert)]
      cases k with
      | accumulator => exact sAcc
      | _ => exact sfresh _ (by decide +revert)
  obtain ⟨q,Q,QP,QF⟩ := halt_to_next genLayout Phase.generate (fun _ => .done)
    TensorRecordTM2.machine (machine A) (fun _ => rfl) K R2
  have actual : prepared q=TensorStreamMachine.prepared w fs := by
    have e := congrFun QP TensorRecordTM2.Bank.output
    rwa [genOther _ _ (by decide)] at e
  have acc : accumulator q=bits (w+1) r := by
    have e := congrFun QP (TensorRecordTM2.Bank.number .accumulator)
    rwa [genOther _ _ (by decide)] at e
  have ord : result q=bits (inputLength r) r := (QF _ (by intro k h;cases k <;> cases h)).trans sOut
  have orig : template q=t := (QF _ (by intro k h;cases k <;> cases h)).trans sT
  have wide : wideTemplate q=tw := (QF _ (by intro k h;cases k <;> cases h)).trans sTw
  have hEnd : Ticks (TM2.step (machine A)) 1 ⟨some .done,y,q⟩ ⟨none,y,q⟩ := ticks_one rfl
  obtain ⟨hU,hW⟩ := RectanglePhysicalSuffixBound.width_from_length A R u hR hu
  have hWidth : w≤maxWidth A u := hW
  have hN : fs.length≤u := (recipe_length A R hR).trans (by unfold inputLength at hU;omega)
  have hDegree : ∀ f∈fs, (FactorDispatchMachine.degree f).length≤27*u^(A+1) := by
    intro f hf
    exact (TensorStreamGenerator.selected_input_degree A R hf).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU _))
  have h0 := TensorStreamGenerator.generation_list_cap w (27*u^(A+1)) fs hDegree
  have hm : fs.length*(20*(w+1)^2+23*(w+1)+12+2*(27*u^(A+1)))≤
      u*(20*(maxWidth A u+1)^2+23*(maxWidth A u+1)+12+2*(27*u^(A+1))) := by gcongr
  have hK : k≤recordBound A u := by unfold recordBound;dsimp only;omega
  have hl := length_le w (27*u^(A+1)) fs hDegree
  have hb : fs.length*(w+1+27*u^(A+1)+3)≤sizeBound A u := by unfold sizeBound;gcongr
  have boundLength : (prepared q).length≤sizeBound A u := by rw [actual];exact hl.trans hb
  refine ⟨i+j+k+1,?_,y,q,ticks_join (ticks_join (ticks_join G S) Q) hEnd,ord,actual,boundLength,acc,orig,wide⟩
  unfold timeBound
  omega

end Patience.Orders.Query.ChosenPreparedStreamTM2
