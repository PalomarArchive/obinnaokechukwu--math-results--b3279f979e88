module
public import Patience.Optimum
import Mathlib.Topology.Sion

/-! # The finite matrix minimax theorem and the two extreme strategies

Sion's theorem applies to the bilinear expected payoff on the two compact
simplices. Testing its saddle inequalities at pure vectors recovers the
pure-reply guarantees used throughout the paper.
-/

open Matrix Set
open scoped Matrix BigOperators
namespace Patience
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem pure_isMixed [DecidableEq ι] (i : ι) : IsMixed (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i <;> simp [hj]
  · simp

private theorem mixed_nonempty [Nonempty ι] : ({z : ι → ℝ | IsMixed z} : Set _).Nonempty := by
  classical exact ⟨_, pure_isMixed (Classical.choice ‹Nonempty ι›)⟩

private theorem mixed_convex : Convex ℝ {z : ι → ℝ | IsMixed z} := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change ∑ i, (a*x i + b*y i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2, mul_one, mul_one, hab]

/-- Every finite nonempty zero-sum game has a simultaneous saddle pair. -/
public theorem exists_saddleAt [Nonempty ι] [Nonempty κ] (G : Matrix ι κ ℝ) :
    ∃ x y v, SaddleAt G x y v := by
  classical
  let R := {x : ι → ℝ | IsMixed x}
  let C := {y : κ → ℝ | IsMixed y}
  let f (y : κ → ℝ) (x : ι → ℝ) := x ⬝ᵥ (G *ᵥ y)
  have contR (y : κ → ℝ) : Continuous (f y) := by
    change Continuous (fun x : ι → ℝ => ∑ i, x i * (G *ᵥ y) i); fun_prop
  have contC (x : ι → ℝ) : Continuous (f · x) := by
    change Continuous (fun y : κ → ℝ => ∑ i, x i * ∑ j, G i j * y j); fun_prop
  have linC (x : ι → ℝ) : ConvexOn ℝ C (f · x) := by
    refine ⟨mixed_convex, fun u hu w hw a b ha hb hab => ?_⟩
    simp only [f, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, le_refl]
  have linR (y : κ → ℝ) : ConcaveOn ℝ R (f y) := by
    refine ⟨mixed_convex, fun u hu w hw a b ha hb hab => ?_⟩
    simp only [f, add_dotProduct, smul_dotProduct, le_refl]
  obtain ⟨y, hy, x, hx, hs⟩ :=
    Sion.exists_isSaddlePointOn (f := f) (X := C) (Y := R) mixed_nonempty mixed_convex
      isCompact_isMixed (fun x _ => (contC x).continuousOn.lowerSemicontinuousOn)
      (fun x _ => (linC x).quasiconvexOn) mixed_convex mixed_nonempty isCompact_isMixed
      (fun y _ => (contR y).continuousOn.upperSemicontinuousOn)
      (fun y _ => (linR y).quasiconcaveOn)
  refine ⟨x, y, f y x, hx, hy, fun j => ?_, fun i => ?_⟩
  · have h := hs (Pi.single j 1) (pure_isMixed j) x hx
    change f y x ≤ x ⬝ᵥ (G *ᵥ Pi.single j 1) at h
    simpa only [dotProduct_mulVec, dotProduct_single_one] using h
  · have h := hs y hy (Pi.single i 1) (pure_isMixed i)
    change Pi.single i 1 ⬝ᵥ (G *ᵥ y) ≤ f y x at h
    simpa using h

omit [Fintype ι] in
/-- Equivalence of a column security bound with a row bound in the
negative transpose game. -/
public theorem colGuarantee_iff_negTranspose (G : Matrix ι κ ℝ) (y : κ → ℝ) (v : ℝ) :
    ColGuarantee G y v ↔ RowGuarantee (-Gᵀ) y (-v) := by
  simp only [ColGuarantee, RowGuarantee, vecMul_neg, vecMul_transpose, Pi.neg_apply, neg_le_neg_iff]

/-- Extreme strategies on both sides attain the very same minimax value. -/
public theorem exists_extreme_saddleAt [Nonempty ι] [Nonempty κ] (G : Matrix ι κ ℝ) :
    ∃ x y v, SaddleAt G x y v ∧
      (∀ u w, IsMixed u → RowGuarantee G u v → IsMixed w → RowGuarantee G w v →
        (∀ i, x i = (u i + w i)/2) → u = w) ∧
      (∀ u w, IsMixed u → ColGuarantee G u v → IsMixed w → ColGuarantee G w v →
        (∀ j, y j = (u j + w j)/2) → u = w) := by
  obtain ⟨a,b,t,ha,hb,har,hbc⟩ := exists_saddleAt G
  obtain ⟨x,v,hx,hxr,hrmax,er⟩ := exists_extreme_row_optimum G
  obtain ⟨y,s,hy,hyr,hcmax,ec⟩ := exists_extreme_row_optimum (-Gᵀ)
  have hvt : v = t := le_antisymm (guarantee_le hx hb hxr hbc) (hrmax a t ha har)
  have hyc : ColGuarantee G y (-s) := (colGuarantee_iff_negTranspose G y (-s)).2 (by simpa using hyr)
  have hst : -s = t := le_antisymm (by linarith only [hcmax b (-t) hb ((colGuarantee_iff_negTranspose G b t).1 hbc)]) (guarantee_le ha hy har hyc)
  refine ⟨x,y,t,⟨hx,hy,hvt ▸ hxr,hst ▸ hyc⟩,hvt ▸ er,?_⟩
  intro u w hu huc hw hwc hm
  have heq : -t = s := by linarith
  exact ec _ _ hu (heq ▸ (colGuarantee_iff_negTranspose G u t).1 huc)
    hw (heq ▸ (colGuarantee_iff_negTranspose G w t).1 hwc) hm

end Patience
