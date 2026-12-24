module
public import Patience.Equalizers
public import Patience.UpperSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided perturbations at an extreme optimum -/
open Matrix
open scoped Matrix BigOperators

namespace Patience.Upper

/-- Finitely many affine slacks remain nonnegative in both directions for a
common strictly positive step, provided every tight slack has zero derivative. -/
public theorem exists_step_slacks {ι : Type*} [Fintype ι] (a d : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, a i = 0 → d i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε * |d i| ≤ a i := by
  classical
  suffices h : ∀ s : Finset ι, ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε * |d i| ≤ a i by
    obtain ⟨e,he,h⟩ := h Finset.univ
    exact ⟨e, he, fun i => h i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert i s _ ih =>
    obtain ⟨e, he, hs⟩ := ih
    by_cases h : a i = 0
    · refine ⟨e, he, fun j hj => ?_⟩
      obtain rfl | hj := Finset.mem_insert.mp hj
      · simp [hz _ h, h]
      · exact hs _ hj
    · have hpos := lt_of_le_of_ne (ha i) (Ne.symm h)
      have hden : 0 < 1 + |d i| := by positivity
      let t := a i / (1 + |d i|)
      have ht : 0 < t := div_pos hpos hden
      refine ⟨min e t, lt_min he ht, fun j hj => ?_⟩
      obtain rfl | hj := Finset.mem_insert.mp hj
      · calc
          _ ≤ t * |d _| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ ≤ t * (1+|d _|) := mul_le_mul_of_nonneg_left (by linarith) ht.le
          _ = _ := div_mul_cancel₀ _ hden.ne'
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hs _ hj)

/-- Every direction preserving the active rows, normalization, and omitted zero
coordinates vanishes at an extreme optimal strategy, including the direction of
the value variable. The extremality assumption here is ordinary midpoint
extremality *within the optimal face*. -/
public theorem active_direction_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι κ ℝ) (x : ι → ℝ) (v : ℝ)
    (hx : IsMixed x) (hg : RowGuarantee G x v)
    (hmax : ∀ y w, IsMixed y → RowGuarantee G y w → w ≤ v)
    (hext : ∀ u w, IsMixed u → RowGuarantee G u v → IsMixed w → RowGuarantee G w v →
      (∀ i, x i = (u i + w i)/2) → u = w)
    (h : ι → ℝ) (t : ℝ) (hsum : ∑ i, h i = 0)
    (hsupp : ∀ i, x i = 0 → h i = 0)
    (htight : ∀ j, (x ᵥ* G) j = v → (h ᵥ* G) j = t) : h = 0 ∧ t = 0 := by
  obtain ⟨e, he, hcoord⟩ := exists_step_slacks x h hx.1 hsupp
  obtain ⟨f, hf, hslack⟩ := exists_step_slacks (fun j => (x ᵥ* G) j - v)
    (fun j => (h ᵥ* G) j - t) (fun j => sub_nonneg.mpr (hg j))
    (fun j hj => sub_eq_zero.mpr (htight j (sub_eq_zero.mp hj)))
  let δ := min e f
  have hδ : 0 < δ := lt_min he hf
  have hc (i : ι) : δ * |h i| ≤ x i :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hcoord i)
  have hp (j : κ) : δ * |(h ᵥ* G) j - t| ≤ (x ᵥ* G) j - v :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (hslack j)
  let u : ι → ℝ := x + δ • h
  let w : ι → ℝ := x - δ • h
  have habs (z : ℝ) : |δ*z| = δ*|z| := by rw [abs_mul, abs_of_pos hδ]
  have hu : IsMixed u := by
    constructor
    · intro i
      change 0 ≤ x i + δ*h i
      have hh := (abs_le.mp ((habs _).le.trans (hc i))).1
      linarith
    · change (∑ i, (x i + δ*h i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hx.2]; ring
  have hw : IsMixed w := by
    constructor
    · intro i
      change 0 ≤ x i - δ*h i
      exact sub_nonneg.mpr ((abs_le.mp ((habs _).le.trans (hc i))).2)
    · change (∑ i, (x i - δ*h i)) = 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hx.2]; ring
  have hgu : RowGuarantee G u (v + δ*t) := by
    intro j
    simp only [u, add_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hh := (abs_le.mp ((habs _).le.trans (hp j))).1
    linarith
  have hgw : RowGuarantee G w (v - δ*t) := by
    intro j
    simp only [w, sub_vecMul, smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hh := (abs_le.mp ((habs _).le.trans (hp j))).2
    linarith
  have ht0 : t = 0 := by
    have ha := hmax u _ hu hgu
    have hb := hmax w _ hw hgw
    have : δ*t = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hδ.ne'
  have eq := hext u w hu (by simpa [ht0] using hgu) hw (by simpa [ht0] using hgw)
    (fun i => by change x i = ((x i + δ*h i) + (x i - δ*h i))/2; ring)
  refine ⟨funext fun i => ?_, ht0⟩
  have hi := congrFun eq i
  change x i + δ*h i = x i - δ*h i at hi
  have zero : δ*h i = 0 := by linarith
  exact (mul_eq_zero.mp zero).resolve_left hδ.ne'

end Patience.Upper
