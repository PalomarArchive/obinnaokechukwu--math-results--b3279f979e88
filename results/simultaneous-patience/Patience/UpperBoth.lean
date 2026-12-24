module
public import Patience.UpperRank
public import Patience.OptimumMinimax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The vertex bound for both players in a finite integer grid game -/
open Matrix Set
open scoped Matrix BigOperators
namespace Patience.Upper
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The support, common denominator (including the value), and ranked
probability conclusions of the vertex lemma for one strategy. -/
@[expose] public def VertexBounds {α : Type*} [Fintype α] (q : ℝ) (N : ℕ)
    (p : α → ℝ) (v : ℝ) : Prop :=
  (positiveSupport p).card ≤ N ∧
  (∃ d : ℤ, 0 < d ∧ (d : ℝ) ≤ heightBound q N ∧
    (∃ z : ℤ, (d : ℝ)*v = z) ∧ ∀ i, ∃ z : ℤ, (d : ℝ)*p i = z) ∧
  ∀ k : ℕ, k < (positiveSupport p).card →
    let b := (positiveSupport p).card - (k+1)
    rankCost p (k+1) ≤ ((k+1 : ℕ) : ℝ) * (1+(b:ℝ)*minorBound q b)

/-- Every extreme optimal row strategy satisfies all three conclusions. -/
public theorem extreme_row_vertexBounds (G : Matrix ι κ ℤ) (q : ℝ) (hq : 0 ≤ q)
    (hG : ∀ i j, (G i j : ℝ) ∈ Icc 0 q)
    (x : ι → ℝ) (v : ℝ) (hx : IsMixed x)
    (hg : RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) x v)
    (hmax : ∀ y w, IsMixed y → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) y w → w ≤ v)
    (hext : ∀ u w, IsMixed u → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) u v →
      IsMixed w → RowGuarantee (G.map (fun z : ℤ => (z : ℝ))) w v →
      (∀ i, x i = (u i + w i)/2) → u = w) :
    VertexBounds q (min (Fintype.card ι) (Fintype.card κ)) x v := by
  have hd := extreme_row_denominator G q hG x v hx hg hmax hext
  exact ⟨hd.1,hd.2,extreme_row_rank_bound G q hq hG x v hx hg hmax hext⟩

/-- Complement and transpose to turn minimization into maximization on
the same nonnegative integer grid. -/
@[expose] public def complementTranspose (q : ℤ) (G : Matrix ι κ ℤ) : Matrix κ ι ℤ :=
  Matrix.of fun j i => q - G i j

omit [Fintype ι] in
public theorem complementGuarantee_iff (q : ℤ) (G : Matrix ι κ ℤ)
    (y : κ → ℝ) (hy : IsMixed y) (v : ℝ) :
    RowGuarantee ((complementTranspose q G).map (fun z : ℤ => (z : ℝ))) y (q-v) ↔
      ColGuarantee (G.map (fun z : ℤ => (z : ℝ))) y v := by
  have he (i : ι) : (y ᵥ* ((complementTranspose q G).map (fun z : ℤ => (z : ℝ)))) i =
      q - ((G.map (fun z : ℤ => (z : ℝ))) *ᵥ y) i := by
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, map_apply, complementTranspose,
      of_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy.2, one_mul]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simp only [RowGuarantee, ColGuarantee, he, sub_le_sub_iff_left]

/-- Every extreme optimal column strategy satisfies the same three bounds,
including the original value rather than merely its affine transform. -/
public theorem extreme_col_vertexBounds (G : Matrix ι κ ℤ) (q : ℤ) (hq : 0 ≤ q)
    (hG : ∀ i j, (G i j : ℝ) ∈ Icc 0 (q:ℝ))
    (y : κ → ℝ) (v : ℝ) (hy : IsMixed y)
    (hc : ColGuarantee (G.map (fun z : ℤ => (z : ℝ))) y v)
    (hmin : ∀ z w, IsMixed z → ColGuarantee (G.map (fun a : ℤ => (a : ℝ))) z w → v ≤ w)
    (hext : ∀ u w, IsMixed u → ColGuarantee (G.map (fun z : ℤ => (z : ℝ))) u v →
      IsMixed w → ColGuarantee (G.map (fun z : ℤ => (z : ℝ))) w v →
      (∀ j, y j = (u j + w j)/2) → u = w) :
    VertexBounds q (min (Fintype.card ι) (Fintype.card κ)) y v := by
  let C := complementTranspose q G
  have hC (j : κ) (i : ι) : (C j i : ℝ) ∈ Icc 0 (q:ℝ) := by
    simp only [C,complementTranspose,of_apply,Int.cast_sub,mem_Icc]
    exact ⟨sub_nonneg.mpr (hG i j).2,sub_le_self _ (hG i j).1⟩
  have hr := extreme_row_vertexBounds C q (by exact_mod_cast hq) hC y (q-v) hy
    ((complementGuarantee_iff q G y hy v).2 hc) (fun z w hz hr => by
      have h := hmin z (q-w) hz ((complementGuarantee_iff q G z hz (q-w)).1 (by simpa only [sub_sub_cancel] using hr))
      linarith) (fun u w hu hru hw hrw => hext u w hu ((complementGuarantee_iff q G u hu v).1 hru)
        hw ((complementGuarantee_iff q G w hw v).1 hrw))
  rw [min_comm] at hr
  obtain ⟨h1,⟨d,hd,hb,⟨t,ht⟩,hz⟩,hk⟩ := hr
  refine ⟨h1,⟨d,hd,hb,⟨d*q-t,?_⟩,hz⟩,hk⟩
  push_cast; rw [← ht]; ring

/-- There is a single equilibrium pair whose two extreme strategies both
satisfy the vertex lemma, for the same game and common game value. -/
public theorem exists_vertex_saddle [Nonempty ι] [Nonempty κ]
    (G : Matrix ι κ ℤ) (q : ℤ) (hq : 0 ≤ q)
    (hG : ∀ i j, (G i j : ℝ) ∈ Icc 0 (q:ℝ)) :
    ∃ x y v, SaddleAt (G.map (fun z : ℤ => (z : ℝ))) x y v ∧
      VertexBounds q (min (Fintype.card ι) (Fintype.card κ)) x v ∧
      VertexBounds q (min (Fintype.card ι) (Fintype.card κ)) y v := by
  obtain ⟨x,y,v,hs,her,hec⟩ := exists_extreme_saddleAt (G.map (fun z : ℤ => (z : ℝ)))
  exact ⟨x,y,v,hs,extreme_row_vertexBounds G q (by exact_mod_cast hq) hG x v hs.1 hs.2.2.1
    (fun z _ hz hr => guarantee_le hz hs.2.1 hr hs.2.2.2) her,
    extreme_col_vertexBounds G q hq hG y v hs.2.1 hs.2.2.2
    (fun z _ hz hc => guarantee_le hs.1 hz hs.2.2.1 hc) hec⟩

end Patience.Upper
