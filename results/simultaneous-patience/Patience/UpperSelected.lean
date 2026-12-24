module
public import Patience.UpperCramer
public import Patience.UpperDet
import Mathlib.Tactic.Positivity

/-! # Upper bounds for a selected payoff system

The hypotheses in this module concern actual payoff arrays, not bounds on
their determinants. Separate vertex geometry is needed to select these arrays.
-/

open Matrix
open scoped BigOperators Matrix

namespace Patience.Upper

/-- Payoff differences between each succeeding selected row and row zero. -/
@[expose] public def differences {b : ℕ} {ι R : Type*} [Sub R]
    (G : Matrix (Fin (b+1)) ι R) : Matrix (Fin b) ι R :=
  Matrix.of fun i j => G i.succ j - G 0 j

/-- For a selected square system the *same* positive integer clears all
coordinates, including the value variable, and is bounded by H_q(s). -/
public theorem active_common_denominator {s : ℕ} (G : Matrix (Fin s) (Fin s) ℤ)
    (q : ℝ) (hG : ∀ i j, (G i j : ℝ) ∈ Set.Icc 0 q)
    (b : Fin (s+1) → ℤ) (x : Fin (s+1) → ℝ)
    (hx : ((activeMatrix G).map (fun z : ℤ => (z : ℝ))) *ᵥ x = fun i => (b i : ℝ))
    (hdet : (activeMatrix G).det ≠ 0) :
    ∃ d : ℤ, 0 < d ∧ (d : ℝ) ≤ Real.sqrt s * (Real.sqrt (1 + s * q^2/4)) ^ s ∧
      ∀ i, ∃ a : ℤ, (d : ℝ) * x i = a := by
  let A := activeMatrix G
  refine ⟨|A.det|, abs_pos.mpr hdet, ?_, ?_⟩
  · have H := abs_det_active_le q (G.map (fun z : ℤ => (z : ℝ))) hG
    have he : (A.map (fun z : ℤ => (z : ℝ))) = activeMatrix (G.map (fun z : ℤ => (z : ℝ))) := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [A, activeMatrix]
    simpa only [Int.cast_abs, Int.cast_det, he] using H
  · intro i
    have h := integer_common_denominator A b x hx i
    by_cases hd : 0 ≤ A.det
    · exact ⟨_, by simpa [abs_of_nonneg hd] using h⟩
    · exact ⟨-A.cramer b i, by simpa [abs_of_neg (lt_of_not_ge hd)] using congrArg Neg.neg h⟩

/-- Sharp column-replacement estimate applied to arbitrary retained and
omitted grid columns with a shared reference payoff. -/
public theorem retained_grid_bound {b : ℕ} {κ : Type*} [Fintype κ]
    (q : ℝ) (hq : 0 ≤ q)
    (C : Matrix (Fin (b+1)) (Fin b) ℤ) (E : Matrix (Fin (b+1)) κ ℤ)
    (hC : ∀ i j, (C i j : ℝ) ∈ Set.Icc 0 q) (hE : ∀ i j, (E i j : ℝ) ∈ Set.Icc 0 q)
    (hA : (differences C).det ≠ 0)
    (x : Fin b → ℝ) (y : κ → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hx : ((differences C).map (fun z : ℤ => (z : ℝ))) *ᵥ x =
      -(∑ j, y j • (fun i => ((differences E i j : ℤ) : ℝ)))) (i : Fin b) :
    x i ≤ (∑ j, y j) * (Real.sqrt (b+1) * ((q/2) * Real.sqrt (b+1)) ^ b) := by
  apply retained_le_omitted_sum_mul (differences C) x
    (fun j i => ((differences E i j : ℤ) : ℝ)) y hA hy _ hx _ i
  intro i j
  let F : Matrix (Fin (b+1)) (Fin b) ℝ :=
    Matrix.of fun r k => if k = i then (E r j : ℝ) else (C r k : ℝ)
  have hF : ∀ r k, F r k ∈ Set.Icc 0 q := by
    intro r k
    by_cases hk : k = i <;> simp [F, hk, hE, hC]
  have he : ((differences C).map (fun z : ℤ => (z : ℝ))).updateCol i
      (fun r => ((differences E r j : ℤ) : ℝ)) = differences F := by
    ext r k
    by_cases hk : k = i <;> simp [differences, F, hk]
  rw [he]
  exact abs_det_differences_le q hq F hF

end Patience.Upper
