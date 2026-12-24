module
public import Patience.OrdersRectanglePreparedGeometryHandoff

/-! # Complete staged physical inside-large raw rectangle payoff
The actual raw prepared run hands off its retained original owners, physically
finishes geometry, moves both numbered labels and executes the exact prepared
typed game. No shape, arithmetic, address, tape, or answer is supplied as a
precomputation. The small/outside paths use a separate literal driver. -/
@[expose] public section
namespace Patience.Orders.Query.RectangleRawLargePayoff

open Patience.Orders.Binary Patience.TourOracle Patience.TourBorder
abbrev Word := List Bool
abbrev Tape := List TensorStreamMachine.Symbol
abbrev Action := RecipeLabelMachine.Encoded
abbrev Geo := RecipeRawGeometryOperandsMachine.Config
abbrev Number := RecipeNumberedGeometryMachine.Config
abbrev Prior := RectanglePreparedGeometryHandoff.Prior

structure Archive where
  previous : Prior
  otherSize : Word
  quantum : Word

structure GameInput where
  order : Word
  quantum : Word
  left : Action
  right : Action

inductive Stage
  | operands (p : Prior) (t : Tape) (template : Word) (c : Geo)
  | numbering (p : Archive) (t : Tape) (template : Word) (c : Number)
  | game (p : Prior) (other : Word) (shape : RecipeNumberedGeometryMachine.Saved)
      (row column : RecipeLabelMachine.Config) (t : Tape) (template : Word) (input : GameInput)

def step : Stage → Stage
  | .operands p t z (.done o) =>
    .numbering ⟨p,o.other,o.quantum⟩ t z
      (RecipeNumberedGeometryMachine.start o.size o.order o.indices.row o.indices.column)
  | .numbering p t z (.done f row col o) =>
    .game p.previous p.otherSize f row col t z ⟨o.order,p.quantum,o.row,o.col⟩
  | s => s

theorem geometry_values {u N r : ℕ} (hr : 0<r) (hf : r*r+r+3≤N)
    (i j : Fin N) (c : Number)
    (h : RecipeNumberedGeometryMachine.result c=some ⟨bits u r,
      RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) (RecipeNumberedGeometryMachine.pads N r)).symm
        (i.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm))),
      RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) (RecipeNumberedGeometryMachine.pads N r)).symm
        (j.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm)))⟩) :
    let p := RecipeNumberedGeometryMachine.pads N r
    ∃ f row col, c=.done f row col ⟨bits u r,
      RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm
        (i.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm))),
      RecipeLabelMachine.encode u (rawAction ((actionIndex (r-1) p).symm
        (j.cast (RecipeNumberedGeometryMachine.exact_size hr hf).symm)))⟩ := by
  dsimp only
  cases c <;> simp [RecipeNumberedGeometryMachine.result] at h
  subst_vars
  exact ⟨_,_,_,rfl⟩

theorem literal_payoff {A m n rank q : ℕ} (hi : Fin (min m n)) (hj : Fin (min m n))
    (hL : 23≤min m n-rank+1) :
    let N := min m n
    let T := N-rank+1
    let R := cap T
    let r := width (recipe A R)
    let p := padding N r
    let k := r-1
    ∀ i j : Fin (squareSize k p), i.val=hi.val → j.val=hj.val →
      entry (oracle (recipe A R)) q ((actionIndex k p).symm i) ((actionIndex k p).symm j)=
        rectPayoff A m n rank q hi hj := by
  intro N T R r p k i j hI hJ
  have hR : 0<R := (le_cap_iff (r:=1) (by omega)).mpr (by omega)
  have hR' := (numberedPayoff_correct A R q k p hR i j).1
  change (numberedPayoff A R q k p i j).1=
    entry (oracle (recipe A R)) q ((actionIndex k p).symm i) ((actionIndex k p).symm j) at hR'
  rw [←hR']
  have hr : side A T=r := rfl
  have iFit : hi.val<squareSize (side A T-1) (padding N (side A T)) := by
    rw [hr,←hI]
    exact i.isLt
  have jFit : hj.val<squareSize (side A T-1) (padding N (side A T)) := by
    rw [hr,←hJ]
    exact j.isLt
  unfold rectPayoff
  rw [ite_eq_left hi.isLt,ite_eq_left hj.isLt]
  have hi' : hi.val<squareSize k p := iFit
  have hj' : hj.val<squareSize k p := jFit
  change (numberedPayoff A R q k p i j).1=
    (if 23≤T then
      if h₁ : hi.val<squareSize k p then
        if h₂ : hj.val<squareSize k p then (numberedPayoff A R q k p ⟨hi.val,h₁⟩ ⟨hj.val,h₂⟩).1
        else 0
      else 0
    else if hi.val=hj.val then q else 0)
  rw [ite_eq_left (show 23≤T from hL),dite_eq_left hi',dite_eq_left hj']
  rw [show i=⟨hi.val,hi'⟩ from Fin.ext hI,show j=⟨hj.val,hj'⟩ from Fin.ext hJ]

def price (A u W R : ℕ) : ℕ :=
  RectanglePreparedTensorMachine.price A u R+1+RecipeRawGeometryOperandsMachine.price u W+
    1+RecipeNumberedGeometryMachine.price u+1+RecipePreparedTypedGame.price u W (recipe A R)

/-- Staged proof packet, including actual witness and input/output identities
for each boundary; the price counts every selected physical phase. -/
structure Ran (A u m n rank q i j : ℕ) (out : Word) (ticks : ℕ) : Prop where
  chain :
    let N := min m n
    let R := cap (N-rank+1)
    let w := W (lastLevel A R+1) R
    let fs := recipe A R
    let r := width fs
    let p := padding N r
    let k := r-1
    ∃ s c, ∃ prior : Prior, ∃ sh : RecipeNumberedGeometryMachine.Saved,
    ∃ lcol rcol : RecipeLabelMachine.Config, ∃ j₁ j₂ : Fin (squareSize k p), ∃ t0 t1 t2 t3 : ℕ,
      j₁.val=i ∧ j₂.val=j ∧ t0≤RectanglePreparedTensorMachine.price A u R ∧
      RectanglePreparedTensorMachine.run t0 (RectanglePreparedTensorMachine.start
        (List.replicate (A+1) ()) u m n rank q i j)=.prepare s c ∧
      RectanglePreparedGeometryHandoff.step (.waiting (.prepare s c))=
        .loaded prior (TensorStreamMachine.prepared w fs) (List.replicate w false)
          (RecipeRawGeometryOperandsMachine.start (bits u m) (bits u n) (bits w r)
            (bits u q) (bits u i) (bits u j)) ∧
      t1≤RecipeRawGeometryOperandsMachine.price u w ∧
      RecipeRawGeometryOperandsMachine.run t1 (RecipeRawGeometryOperandsMachine.start
        (bits u m) (bits u n) (bits w r) (bits u q) (bits u i) (bits u j))=
        .done ⟨bits u N,bits u (max m n),bits u r,bits u q,⟨bits u i,bits u j⟩⟩ ∧
      step (.operands prior (TensorStreamMachine.prepared w fs) (List.replicate w false)
        (.done ⟨bits u N,bits u (max m n),bits u r,bits u q,⟨bits u i,bits u j⟩⟩))=
        .numbering ⟨prior,bits u (max m n),bits u q⟩ (TensorStreamMachine.prepared w fs) (List.replicate w false)
          (RecipeNumberedGeometryMachine.start (bits u N) (bits u r) (bits u i) (bits u j)) ∧
      t2≤RecipeNumberedGeometryMachine.price u ∧
      let x := (actionIndex k p).symm j₁
      let y := (actionIndex k p).symm j₂
      let X := RecipeLabelMachine.encode u (rawAction x)
      let Y := RecipeLabelMachine.encode u (rawAction y)
      RecipeNumberedGeometryMachine.run t2 (RecipeNumberedGeometryMachine.start
        (bits u N) (bits u r) (bits u i) (bits u j))=.done sh lcol rcol ⟨bits u r,X,Y⟩ ∧
      step (.numbering ⟨prior,bits u (max m n),bits u q⟩ (TensorStreamMachine.prepared w fs) (List.replicate w false)
        (.done sh lcol rcol ⟨bits u r,X,Y⟩))=
        .game prior (bits u (max m n)) sh lcol rcol (TensorStreamMachine.prepared w fs) (List.replicate w false)
          ⟨bits u r,bits u q,X,Y⟩ ∧
      t3≤RecipePreparedTypedGame.price u w fs ∧
      RecipePreparedTypedGame.Executed u w fs (List.replicate w false) r q (rawAction x) (rawAction y) (trace x y) out t3 ∧
      ticks=t0+1+t1+1+t2+1+t3

set_option maxRecDepth 2048 in
set_option maxHeartbeats 750000 in
theorem physical_inside_large {A u m n rank q i j : ℕ}
    (hm : m<2^u) (hn : n<2^u) (hk : rank<2^u) (hkp : 0<rank) (hq : q<2^u)
    (hi : i<min m n) (hj : j<min m n) (hL : 23≤min m n-rank+1) :
    let R := cap (min m n-rank+1)
    let w := W (lastLevel A R+1) R
    ∃ ticks≤price A u w R, Ran A u m n rank q i j (bits u (rectPayoff A m n rank q i j)) ticks := by
  let N := min m n
  let T := N-rank+1
  let R := cap T
  let w := W (lastLevel A R+1) R
  let fs := recipe A R
  let r := width fs
  let p := padding N r
  let k := r-1
  have hN : N<2^u := (min_le_left ..).trans_lt hm
  have hT : T≤N := by unfold T;omega
  have hgeom := squareSide_bound A N T R r u hL hT hN rfl rfl
  obtain ⟨hf,hr4,hR4⟩ := hgeom
  have hrp : 0<r := by omega
  have hrR : 0<R := by omega
  have hrw : r<2^w := (recipe_fits A R hrR).trans_lt (capWidth _ R)
  have hrU : r<2^u := by omega
  have hku : 2≤k := by unfold k;omega
  have hU : 3<2^u := by omega
  have hW : 3<2^w := by omega
  have hp : p≤2^u := (Nat.sub_le ..).trans hN.le
  let z := List.replicate w false
  obtain ⟨t0,ht0,s,e,ht,hCap,hOrder,hframe⟩ :=
    RectanglePreparedGeometryFrame.physical_prepared_preserved (A:=A) (q:=q) hm hn hk hi hj hL
  let c : TensorStreamGenerator.Config := ⟨.done,[],⟨.done,[],[],bits (w+1) r,[],[],MultiplicationMachine.cleanInner⟩,
     TensorStreamMachine.prepared w fs⟩
  let prior : Prior := ⟨RectanglePreparedGeometryHandoff.clear s,{c with out := []}⟩
  have e0 : RectanglePreparedGeometryHandoff.step (.waiting (.prepare s c))=
    .loaded prior (TensorStreamMachine.prepared w fs) z
      (RecipeRawGeometryOperandsMachine.start (bits u m) (bits u n) (bits w r)
        (bits u q) (bits u i) (bits u j)) :=
    RectanglePreparedGeometryHandoff.physical_launch _ s c rfl ht rfl hOrder hframe
  obtain ⟨t1,ht1,e1⟩ := RecipeRawGeometryOperandsMachine.physical_operands hm hn hrw
    (bits u q) (bits_length ..) (bits u i) (bits u j)
  let i₀ : Fin N := ⟨i,hi⟩
  let j₀ : Fin N := ⟨j,hj⟩
  let i₁ := i₀.cast (RecipeNumberedGeometryMachine.exact_size hrp hf).symm
  let j₁ := j₀.cast (RecipeNumberedGeometryMachine.exact_size hrp hf).symm
  let x := (actionIndex k p).symm i₁
  let y := (actionIndex k p).symm j₁
  obtain ⟨g,⟨t2,ht2,eg⟩,hg⟩ := RecipeNumberedGeometryMachine.physical_geometry hrp hN hf i₀ j₀
  obtain ⟨sh,lcol,rcol,hg'⟩ := geometry_values hrp hf i₀ j₀ g hg
  rw [hg'] at eg
  have hkr : k+1=r := by unfold k;omega
  have hz : z.length=w := List.length_replicate ..
  obtain ⟨t3,ht3,he⟩ := RecipePreparedTypedGame.physical_game hU hW hku (by rwa [hkr]) hq hp fs hrw
    (by rw [hkr]) z hz x y
  have hout : entry (oracle fs) q x y=rectPayoff A m n rank q i j := literal_payoff i₀ j₀ hL i₁ j₁ rfl rfl
  rw [hout,hkr] at he
  refine ⟨t0+1+t1+1+t2+1+t3,?_,
    ⟨s,c,prior,sh,lcol,rcol,i₁,j₁,t0,t1,t2,t3,rfl,rfl,ht0,e,e0,ht1,e1,rfl,ht2,eg,rfl,ht3,he,rfl⟩⟩
  change t0+1+t1+1+t2+1+t3≤
    RectanglePreparedTensorMachine.price A u R+1+RecipeRawGeometryOperandsMachine.price u w+
      1+RecipeNumberedGeometryMachine.price u+1+RecipePreparedTypedGame.price u w fs
  have ht0' : t0≤RectanglePreparedTensorMachine.price A u R := ht0
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right ht0' 1) ht1) 1) ht2) 1) ht3

end Patience.Orders.Query.RectangleRawLargePayoff
