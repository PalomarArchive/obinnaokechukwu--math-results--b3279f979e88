module
public import Patience.OrdersRectangleRawPreparedTM2
public import Patience.OrdersRecipeRawGeometryFinite

/-! # Raw large rectangle to actual prepared factor tape and geometry

Five physical masked copies preserve original raw rows, columns,
quantum and indices while the original geometry routine mutates
its own working copies. The original rank is framed as well. The
fixed-width selected accumulator itself feeds the geometry order
bank; its separately normalized canonical output is preserved. -/
@[expose] public section
namespace Patience.Orders.Query.RectanglePreparedGeometryTM2
open Turing Function Patience.Orders.Binary StackLinker Patience.TourBorder
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler (stackCalls)

abbrev Raw := RectangleRawPreparedTM2.Bank
abbrev Geo := RecipeRawNumberedGeometryTM2.Bank
inductive Scratch | save | rev deriving DecidableEq, Fintype
abbrev Bank := Raw ⊕ (Geo ⊕ Scratch)

set_option synthInstance.maxSize 8192 in
instance : DecidableEq Bank := inferInstanceAs (DecidableEq (Raw ⊕ (Geo ⊕ Scratch)))

abbrev Alphabet : Bank → Type
  | .inl k => RectangleRawPreparedTM2.Alphabet k
  | .inr _ => Bool
abbrev Stacks := ∀ k : Bank,List (Alphabet k)
abbrev Register := RectangleRawPreparedTM2.Register

inductive Lane | rows | columns | quantum | rowIndex | columnIndex
deriving DecidableEq, Fintype

inductive Phase
  | raw (q : RectangleRawPreparedTM2.Phase)
  | copy (i : Lane) (q : SpanWordTransformTM2.Phase)
  | geo (q : RecipeRawNumberedGeometryTM2.Phase)
  | invalid
instance : Inhabited Phase := ⟨.raw default⟩

abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register

def sourceFront : Lane → RectangleFrontTM2.Bank
  | .rows => .rows | .columns => .columns | .quantum => .quantum | .rowIndex => .rowIndex | .columnIndex => .columnIndex
abbrev frontKey (k : RectangleFrontTM2.Bank) : Raw := .raw (.raw (.inl k))
abbrev src (i : Lane) : Bank := .inl (frontKey (sourceFront i))

def destination : Lane → RecipeRawGeometryOperandsTM2.Bank
  | .rows => .m | .columns => .n | .quantum => .q | .rowIndex => .i | .columnIndex => .j
abbrev dest (i : Lane) : Bank := .inr (.inl (.raw (destination i)))
abbrev maskStart : SpanWordTransformTM2.Phase := .take (.mask true)

def next : Lane → Phase
  | .rows => .copy .columns maskStart
  | .columns => .copy .quantum maskStart
  | .quantum => .copy .rowIndex maskStart
  | .rowIndex => .copy .columnIndex maskStart
  | .columnIndex => .geo (.operands (.compare (.left false)))

abbrev prepKey (k : ChosenPreparedStreamTM2.Bank) : Raw := .prep k
abbrev acc : Bank := .inl (prepKey ChosenPreparedStreamTM2.accKey)
abbrev resultKey : Bank := .inl (prepKey ChosenPreparedStreamTM2.numericKey)
abbrev originalKey : Bank := .inl (prepKey ChosenPreparedStreamTM2.originalKey)
abbrev templateKey : Bank := .inl (prepKey ChosenPreparedStreamTM2.wideKey)
abbrev streamKey : Bank := .inl (prepKey ChosenPreparedStreamTM2.preparedKey)

def rawLayout : Layout RectangleRawPreparedTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => Equiv.refl _⟩

def copySlot (i : Lane) : SpanWordTransformTM2.Bank → Bank
  | .src => src i | .out => dest i
  | .save => .inr (.inr .save) | .rev => .inr (.inr .rev)

def copyLayout (i : Lane) : Layout SpanWordTransformTM2.Alphabet Alphabet :=
  ⟨⟨copySlot i,by intro k l h;cases i <;> cases k <;> cases l <;> simp_all [copySlot]⟩,
    fun k => match k with
      | .src => by cases i <;> exact Equiv.refl Bool
      | .out | .save | .rev => Equiv.refl Bool⟩

def geoSlot : Geo → Bank
  | .raw .r => acc
  | k => .inr (.inl k)
def geoLayout : Layout RecipeRawNumberedGeometryTM2.Alphabet Alphabet :=
  ⟨⟨geoSlot,by
      intro k l h
      rcases k with (k|k) <;> rcases l with (l|l) <;>
        cases k <;> cases l <;> simp_all [geoSlot]⟩,
    fun k => match k with
      | .raw b => by cases b <;> exact Equiv.refl Bool
      | .numbered _ => Equiv.refl Bool⟩

def machine (A : ℕ) : Phase → Stmt
  | .raw (.done _) => .goto (fun _ => .copy .rows maskStart)
  | .raw q => relocate rawLayout Phase.raw (fun _ => .invalid) (RectangleRawPreparedTM2.machine A q)
  | .copy i q => relocate (copyLayout i) (Phase.copy i) (fun _ => next i) (SpanWordTransformTM2.machine q)
  | .geo q => relocate geoLayout Phase.geo (fun _ => .invalid) (RecipeRawNumberedGeometryTM2.machine q)
  | .invalid => .halt

def frame (s : RectangleRawPreparedTM2.Stacks) (d : Lane → List Bool) : Stacks
  | .inl k => s k
  | .inr (.inl (.raw .m)) => d .rows
  | .inr (.inl (.raw .n)) => d .columns
  | .inr (.inl (.raw .q)) => d .quantum
  | .inr (.inl (.raw .i)) => d .rowIndex
  | .inr (.inl (.raw .j)) => d .columnIndex
  | .inr _ => []

def input (w m n rank q i j : ℕ) (v : Register) : Cfg :=
  ⟨(RectangleRawPreparedTM2.input w m n rank q i j v).l.map Phase.raw,v,
    frame (RectangleRawPreparedTM2.input w m n rank q i j v).stk (fun _ => [])⟩

def copyPrice (w : ℕ) := 5*(SpanWordTransformMachine.price w+1)
def price (A w : ℕ) :=
  let W := ChosenPreparedStreamTM2.maxWidth A (w+8)
  RectangleRawPreparedTM2.price A w+1+copyPrice w+
    RecipeRawGeometryOperandsMachine.price w (W+1)+RecipeNumberedGeometryMachine.price w+3

def result (s : Stacks) : List Bool := s resultKey
def original (s : Stacks) : List Bool := s originalKey
def template (s : Stacks) : List Bool := s templateKey
def prepared (s : Stacks) : List TensorStreamMachine.Symbol := s streamKey

theorem stack_calls (A : ℕ) (q : Phase) : stackCalls (machine A q)≤max (A+1) 14 := by
  cases q with
  | raw q =>
    cases q <;> first | exact Nat.zero_le _ |
      (simp only [machine,relocate_calls]; exact RectangleRawPreparedTM2.stack_calls A _)
  | copy i q => rw [machine,relocate_calls]; exact (SpanWordTransformTM2.stack_calls q).trans (by omega)
  | geo q => rw [machine,relocate_calls]; exact (RecipeRawNumberedGeometryTM2.stack_calls q).trans (by omega)
  | invalid => exact Nat.zero_le _

private theorem rawView (s : Stacks) (k : Raw) : project rawLayout s k=s (.inl k) := by
  change List.map id _=_
  rw [List.map_id_fun];rfl

def copyRead (s : Stacks) (i : Lane) : SpanWordTransformTM2.Bank → List Bool
  | .src => match i with
    | .rows => s (src .rows)
    | .columns => s (src .columns)
    | .quantum => s (src .quantum)
    | .rowIndex => s (src .rowIndex)
    | .columnIndex => s (src .columnIndex)
  | .out => s (dest i)
  | .save => s (.inr (.inr .save))
  | .rev => s (.inr (.inr .rev))
private theorem copyView (s : Stacks) (i : Lane) (k : SpanWordTransformTM2.Bank) :
    project (copyLayout i) s k=copyRead s i k := by
  cases i <;> cases k <;> (change List.map id _=_;rw [List.map_id_fun];rfl)

private theorem rawFrame_ne (s : RectangleRawPreparedTM2.Stacks) (d : Lane → List Bool)
    (i : Lane) (x : List Bool) (k : Bank) (h : k≠dest i) : frame s (update d i x) k=frame s d k := by
  rcases k with (k|(k|k))
  · rfl
  · cases k with
    | raw k => cases i <;> cases k <;>
        first | rfl | exact False.elim (h rfl)
    | numbered => rfl
  · rfl

theorem copy_round (A : ℕ) (s : RectangleRawPreparedTM2.Stacks) (d : Lane → List Bool)
    (i : Lane) (x : List Bool) (w : ℕ) (hx : x.length=w) (hd : d i=[])
    (hs : copyRead (frame s d) i .src=x) (v : Register) :
    ∃ k≤SpanWordTransformMachine.price w+1, ∃ z,
      Ticks (TM2.step (machine A)) k ⟨some (.copy i maskStart),v,frame s d⟩
        ⟨some (next i),z,frame s (update d i x)⟩ := by
  obtain ⟨k,hk,r,K⟩ := SpanWordTransformTM2.encoded_transform (.mask true) x v
  rw [SpanWordTransformMachine.word_mask_true] at K
  rw [hx] at hk
  have R0 : Related (copyLayout i) (Phase.copy i) (fun _ => next i)
      (SpanWordTransformTM2.active (SpanWordTransformMachine.start (.mask true) x) v)
      (⟨some (.copy i maskStart),v,frame s d⟩ : Cfg) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [copyView]
    cases k with
    | src => exact hs
    | out => cases i <;> exact hd
    | _ => rfl
  obtain ⟨q,Q,QP,QF⟩ := halt_to_next (copyLayout i) (Phase.copy i) (fun _ => next i)
    SpanWordTransformTM2.machine (machine A) (fun _ => rfl) K R0
  have F : q=frame s (update d i x) := by
    apply StackActiveRelocate.frame_eq (copyLayout i) q _
    · rw [QP]
      funext k;rw [copyView]
      cases k with
      | src => cases i <;> exact hs.symm
      | out => cases i <;> simp only [copyRead, dest, destination, frame, SpanWordTransformTM2.bank, update_self]
      | _ => rfl
    · intro k h
      exact (QF k h).trans (rawFrame_ne s d i x k (h .out)).symm
  rw [F] at Q
  exact ⟨k,hk,r,Q⟩

private theorem prepViews (s : RectangleRawPreparedTM2.Stacks) :
    project RectangleRawPreparedTM2.prepLayout s ChosenPreparedStreamTM2.accKey=s (.prep ChosenPreparedStreamTM2.accKey) ∧
    project RectangleRawPreparedTM2.prepLayout s ChosenPreparedStreamTM2.numericKey=s (.prep ChosenPreparedStreamTM2.numericKey) ∧
    project RectangleRawPreparedTM2.prepLayout s ChosenPreparedStreamTM2.preparedKey=s (.prep ChosenPreparedStreamTM2.preparedKey) ∧
    project RectangleRawPreparedTM2.prepLayout s ChosenPreparedStreamTM2.wideKey=s (.prep ChosenPreparedStreamTM2.wideKey) ∧
    project RectangleRawPreparedTM2.prepLayout s ChosenPreparedStreamTM2.originalKey=s (.prep ChosenPreparedStreamTM2.originalKey) := by
  repeat' apply And.intro
  all_goals
    change List.map id _=_
    exact List.map_id _

private theorem raw_code (A : ℕ) (q : RectangleRawPreparedTM2.Phase) (v : Register) (s : Stacks)
    (h : (TM2.stepAux (RectangleRawPreparedTM2.machine A q) v (project rawLayout s)).l.isSome) :
    machine A (.raw q)=relocate rawLayout Phase.raw (fun _ => .invalid) (RectangleRawPreparedTM2.machine A q) := by
  cases q <;> first | rfl | cases h

def inputWords (w m n q i j : ℕ) : Lane → List Bool
  | .rows => bits w m | .columns => bits w n | .quantum => bits w q | .rowIndex => bits w i | .columnIndex => bits w j

theorem copy_five (A w m n rank q i j : ℕ) (s : RectangleRawPreparedTM2.Stacks)
    (h : ∀ k : RectangleFrontTM2.Bank, s (frontKey k)=RectangleFrontTM2.owned
      (bits w m) (bits w n) (bits w rank) (bits w q) (bits w i) (bits w j) k)
    (v : Register) :
    ∃ k≤copyPrice w, ∃ z, Ticks (TM2.step (machine A)) k
      ⟨some (.copy .rows maskStart),v,frame s (fun _ => [])⟩
      ⟨some (.geo (.operands (.compare (.left false)))),z,frame s (inputWords w m n q i j)⟩ := by
  let d0 : Lane → List Bool := fun _ => []
  let d1 := update d0 Lane.rows (bits w m)
  let d2 := update d1 Lane.columns (bits w n)
  let d3 := update d2 Lane.quantum (bits w q)
  let d4 := update d3 Lane.rowIndex (bits w i)
  let d5 := update d4 Lane.columnIndex (bits w j)
  obtain ⟨a,ha,u,A'⟩ := copy_round A s d0 .rows (bits w m) w (bits_length _ _) rfl (h .rows) v
  obtain ⟨b,hb,bv,B'⟩ := copy_round A s d1 .columns (bits w n) w (bits_length _ _) rfl (h .columns) u
  obtain ⟨c,hc,cv,C'⟩ := copy_round A s d2 .quantum (bits w q) w (bits_length _ _) rfl (h .quantum) bv
  obtain ⟨d,hd,dv,D'⟩ := copy_round A s d3 .rowIndex (bits w i) w (bits_length _ _) rfl (h .rowIndex) cv
  obtain ⟨e,he,ev,E'⟩ := copy_round A s d4 .columnIndex (bits w j) w (bits_length _ _) rfl (h .columnIndex) dv
  have eq : d5=inputWords w m n q i j := by funext k;cases k <;> rfl
  rw [show update d4 Lane.columnIndex (bits w j)=d5 from rfl,eq] at E'
  exact ⟨_,by unfold copyPrice;omega,ev,ticks_join (ticks_join (ticks_join (ticks_join A' B') C') D') E'⟩

private theorem geo_prepared (s : RectangleRawPreparedTM2.Stacks) (w m n q i j : ℕ) (r : List Bool)
    (hr : s (prepKey ChosenPreparedStreamTM2.accKey)=r) (v : Register) :
    project geoLayout (frame s (inputWords w m n q i j))=
      (RecipeRawNumberedGeometryTM2.start (bits w m) (bits w n) r (bits w q) (bits w i) (bits w j) v).stk := by
  funext k
  cases k with
  | raw k =>
    cases k <;> first | rfl | (change List.map id _=_;rw [List.map_id_fun];first | exact hr | rfl)
  | numbered => rfl

theorem geometry_price_mono (u : ℕ) {w w' : ℕ} (h : w≤w') :
    RecipeRawGeometryOperandsMachine.price u w≤RecipeRawGeometryOperandsMachine.price u w' := by
  unfold RecipeRawGeometryOperandsMachine.price
  omega

theorem encoded_large_geometry {A w m n rank i j : ℕ} (hm : m<2^w) (hn : n<2^w)
    (hk : rank<2^w) (hp : 0<rank) (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1)
    (q : ℕ) (v : Register) :
    let N := min m n
    let R := Query.cap (N-rank+1)
    let W := W (lastLevel A R+1) R
    let r := width (recipe A R)
    let p := RecipeNumberedGeometryMachine.pads N r
    let hfit : r*r+r+3≤N := (side_fits A (N-rank+1) (by omega)
      (RectangleRawPreparedTM2.cap_positive hL)).trans (by omega)
    ∃ k≤price A w, ∃ z b row col s, Ticks (TM2.step (machine A)) k (input w m n rank q i j v)
      ⟨some (.geo (.number b (.done row col))),z,s⟩ ∧
      result s=bits (inputLength r) r ∧
      prepared s=TensorStreamMachine.prepared W (recipe A R) ∧
      (prepared s).length≤ChosenPreparedStreamTM2.sizeBound A (w+8) ∧ template s=List.replicate (W+1) false ∧
      original s=List.replicate W false ∧
      (project geoLayout s) (.raw .order)=bits w r ∧ (project geoLayout s) (.raw .q)=bits w q ∧
      RecipeRawNumberedGeometryTM2.rowAction b row (project geoLayout s)=RecipeLabelMachine.encode w
        (rawAction ((actionIndex (r-1) p).symm
          ((⟨i,hi⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos _) hfit).symm))) ∧
      RecipeRawNumberedGeometryTM2.colAction b col (project geoLayout s)=RecipeLabelMachine.encode w
        (rawAction ((actionIndex (r-1) p).symm
          ((⟨j,hj⟩ : Fin N).cast (RecipeNumberedGeometryMachine.exact_size (width_pos _) hfit).symm))) ∧
      (∀ k : RectangleFrontTM2.Bank, s (.inl (frontKey k))=RectangleFrontTM2.owned
        (bits w m) (bits w n) (bits w rank) (bits w q) (bits w i) (bits w j) k) := by
  intro N R W r p hfit
  obtain ⟨i',hi',v',g,G,hOrder,hPrepared,hSize,hAcc,hOrig,hTpl,hKeep⟩ :=
    RectangleRawPreparedTM2.encoded_large_prepared (A := A) hm hn hk hi hj hL q v
  have H0 : Related rawLayout Phase.raw (fun _ => .invalid)
      (RectangleRawPreparedTM2.input w m n rank q i j v) (input w m n rank q i j v) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;rw [rawView];rfl
  obtain ⟨s,S,SP,SF⟩ := StackActiveRelocate.active_to_next rawLayout Phase.raw (fun _ => .invalid)
    (RectangleRawPreparedTM2.machine A) (machine A) (raw_code A) G H0
  have hS : s=frame g (fun _ => []) := by
    funext k
    rcases k with (k|k)
    · have e := congrFun SP k
      rwa [rawView] at e
    · rcases k with (k|k)
      · cases k with
        | raw k => cases k <;> exact SF _ (by intro j h; cases h)
        | numbered => exact SF _ (by intro j h;cases h)
      · exact SF _ (by intro j h;cases h)
  rw [hS] at S
  have hRestart : Ticks (TM2.step (machine A)) 1
      ⟨some (.raw (.done (decide (n≤m)))),v',frame g (fun _ => [])⟩
      ⟨some (.copy .rows maskStart),v',frame g (fun _ => [])⟩ := ticks_one rfl
  have hf (k : RectangleFrontTM2.Bank) : g (frontKey k)=RectangleFrontTM2.owned
      (bits w m) (bits w n) (bits w rank) (bits w q) (bits w i) (bits w j) k :=
    hKeep (.inl k) (by intro h;cases h)
  obtain ⟨l,hl,z,C⟩ := copy_five A w m n rank q i j g hf v'
  have hacc : g (prepKey ChosenPreparedStreamTM2.accKey)=bits (W+1) r := by
    rw [←(prepViews g).1]
    exact hAcc
  have hR : 0<R := RectangleRawPreparedTM2.cap_positive hL
  have hW : r<2^(W+1) :=
    ((recipe_fits A R hR).trans_lt (capWidth (lastLevel A R+1) R)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  obtain ⟨k,hk,z',b,row,col,f,F,hOrd,hQ,hMax,hRow,hCol⟩ :=
    RecipeRawNumberedGeometryTM2.encoded_game_input hm hn hW (width_pos _) hfit
      (bits w q) (bits_length _ _) ⟨i,hi⟩ ⟨j,hj⟩ z
  have R1 : Related geoLayout Phase.geo (fun _ => .invalid)
      (RecipeRawNumberedGeometryTM2.start (bits w m) (bits w n) (bits (W+1) r) (bits w q) (bits w i) (bits w j) z)
      (⟨some (.geo (.operands (.compare (.left false)))),z,frame g (inputWords w m n q i j)⟩ : Cfg) :=
    ⟨rfl,rfl,geo_prepared g w m n q i j _ hacc z⟩
  obtain ⟨u,U,UP,UF⟩ := StackActiveRelocate.active_to_next geoLayout Phase.geo (fun _ => .invalid)
    RecipeRawNumberedGeometryTM2.machine (machine A) (fun _ _ _ _ => rfl) F R1
  have Rkeep (j : Raw) (h : j≠prepKey ChosenPreparedStreamTM2.accKey) : u (.inl j)=g j := by
    refine UF _ ?_
    intro k eq
    cases k with
    | raw k => cases k <;> first | exact h (Sum.inl_injective eq) | cases eq
    | numbered => cases eq
  have hOut : result u=bits (inputLength r) r := by
    unfold result
    rw [Rkeep _ (by decide),←(prepViews g).2.1]
    exact hOrder
  have hPrep : prepared u=TensorStreamMachine.prepared W (recipe A R) := by
    unfold prepared
    rw [Rkeep _ (by decide),←(prepViews g).2.2.1]
    exact hPrepared
  have hTemplate : template u=List.replicate (W+1) false := by
    unfold template
    rw [Rkeep _ (by decide),←(prepViews g).2.2.2.1]
    exact hTpl
  have hOriginal : original u=List.replicate W false := by
    unfold original
    rw [Rkeep _ (by decide),←(prepViews g).2.2.2.2]
    exact hOrig
  have hRf : R<2^(w+8) := by
    have hn' : min m n<2^w := (min_le_left ..).trans_lt hm
    have hR' : R≤N-rank+1 := cap_le_size (N-rank+1)
    have hP : 0<2^w := by positivity
    rw [show 2^(w+8)=2^w*256 by rw [pow_add];rfl]
    unfold N at hR'
    omega
  have hW' : W≤ChosenPreparedStreamTM2.maxWidth A (w+8) :=
    (RectanglePhysicalSuffixBound.width_from_length A R (w+8) hR hRf).2
  have hGeo := geometry_price_mono w (Nat.add_le_add_right hW' 1)
  refine ⟨i'+1+l+k,?_,z',b,row,col,u,
    ticks_join (ticks_join (ticks_join S hRestart) C) U,hOut,hPrep,?_,hTemplate,hOriginal,?_,?_,?_,?_,?_⟩
  · unfold price
    dsimp only
    omega
  · unfold prepared
    rw [Rkeep _ (by decide),←(prepViews g).2.2.1]
    exact hSize
  · rwa [UP]
  · rwa [UP]
  · rwa [UP]
  · rwa [UP]
  · intro k
    exact (Rkeep _ (by decide +revert)).trans (hf k)

end Patience.Orders.Query.RectanglePreparedGeometryTM2
