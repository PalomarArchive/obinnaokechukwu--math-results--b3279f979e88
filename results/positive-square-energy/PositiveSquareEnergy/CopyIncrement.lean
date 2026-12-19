module

public import PositiveSquareEnergy.Schur
public import PositiveSquareEnergy.BipartiteResolvent

@[expose] public section

/-!
# Two disjoint copies of a bipartite interior

In `lem:copies`, splitting the incidence column by color and using separate
copies preserves exactly the real part of the original Schur increment.
-/

namespace PositiveSquareEnergy

open Matrix

variable {U J : Type*}

/-- Restrict a column to one color. -/
def splitColumn (c : J → Fin 2) (b : J → ℂ) (k : Fin 2) (j : J) : ℂ :=
  if c j = k then b j else 0

/-- Attach each copy through its own color class. -/
def copyColumn (c : J → Fin 2) (b : J → ℂ) : J ⊕ J → ℂ :=
  Sum.elim (splitColumn c b 0) (splitColumn c b 1)

/-- Two disjoint copies of the same interior. -/
def copyInterior (C : Matrix J J ℂ) : Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  fromBlocks C 0 0 C

/-- Join an arbitrary exterior and interior through a single exterior root. -/
def joinedMatrix [DecidableEq U] (A : Matrix U U ℂ) (r : U) (C : Matrix J J ℂ)
    (b : J → ℂ) : Matrix (U ⊕ J) (U ⊕ J) ℂ :=
  fromBlocks A (rootColumn r b)ᴴ (rootColumn r b) C

theorem copyInterior_hermitian (C : Matrix J J ℂ) (hC : C.IsHermitian) :
    (copyInterior C).IsHermitian := by
  exact hC.fromBlocks (by simp) hC

theorem joinedMatrix_hermitian [DecidableEq U] (A : Matrix U U ℂ) (hA : A.IsHermitian)
    (r : U) (C : Matrix J J ℂ) (hC : C.IsHermitian) (b : J → ℂ) :
    (joinedMatrix A r C b).IsHermitian := by
  exact hA.fromBlocks (by simp) hC

section Split
variable [Fintype J] [DecidableEq J] (C : Matrix J J ℂ) (hC : C.IsHermitian)
  (b : J → ℂ) (c : J → Fin 2) (hc : ∀ i j, C i j ≠ 0 → c i ≠ c j)

include hC in
private theorem re_increment {t : ℝ} (ht : 0 < t) :
    (rootIncrement C b t).re = t * (star b ⬝ᵥ ((resolventDenom C t)⁻¹ *ᵥ b)).re := by
  rw [rootIncrement_eq C hC b ht, Complex.sub_re, Complex.mul_re, Complex.mul_re,
    resolvent_mul_form_im C hC b ht]
  simp

include hC hc

private theorem split_form {t : ℝ} (ht : 0 < t) :
    star (splitColumn c b 0) ⬝ᵥ ((resolventDenom C t)⁻¹ *ᵥ splitColumn c b 0) +
    star (splitColumn c b 1) ⬝ᵥ ((resolventDenom C t)⁻¹ *ᵥ splitColumn c b 1) =
    star b ⬝ᵥ ((resolventDenom C t)⁻¹ *ᵥ b) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : c i = c j
  · have hcases : c j = 0 ∨ c j = 1 := by omega
    rcases hcases with h | h <;> simp [splitColumn, hij, h]
  · simp [resolventInv_apply_eq_zero_of_color_ne C hC c hc ht i j hij]

/-- The two one-color increments sum to a real number, the original real part. -/
theorem rootIncrement_split_sum {t : ℝ} (ht : 0 < t) :
    rootIncrement C (splitColumn c b 0) t + rootIncrement C (splitColumn c b 1) t =
      ((rootIncrement C b t).re : ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, re_increment C hC _ ht,
      re_increment C hC _ ht, re_increment C hC b ht, ← mul_add, ← Complex.add_re,
      split_form C hC b c hc ht]
  · have him (k : Fin 2) : (rootIncrement C (splitColumn c b k) t).im = 0 := by
      apply rootIncrement_im_eq_zero_of_bipartite C hC _ c hc k _ ht
      intro i hi
      by_contra h
      exact hi (by simp [splitColumn, h])
    rw [Complex.add_im, him, him, Complex.ofReal_im, add_zero]

omit hc in
private theorem inv_copy_phaseMatrix {t : ℝ} (ht : 0 < t) :
    (phaseMatrix (copyInterior C) t)⁻¹ =
      copyInterior (phaseMatrix C t)⁻¹ := by
  have hblock : phaseMatrix (copyInterior C) t = copyInterior (phaseMatrix C t) := by
    ext (i | i) (j | j) <;> simp [phaseMatrix, copyInterior, Matrix.one_apply]
  rw [hblock]
  apply Matrix.inv_eq_right_inv
  have hu := isUnit_iff_ne_zero.mpr (det_phaseMatrix_ne_zero C hC ht)
  simp only [copyInterior, fromBlocks_multiply, Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_one]

/-- The copied interior realizes the split sum for every positive parameter. -/
theorem rootIncrement_copy {t : ℝ} (ht : 0 < t) :
    rootIncrement (copyInterior C) (copyColumn c b) t =
      ((rootIncrement C b t).re : ℂ) := by
  rw [← rootIncrement_split_sum C hC b c hc ht]
  unfold rootIncrement
  rw [inv_copy_phaseMatrix C hC ht]
  have hs : star (copyColumn c b) =
      Sum.elim (star (splitColumn c b 0)) (star (splitColumn c b 1)) := by
    funext j
    cases j <;> rfl
  rw [hs, copyInterior, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  rfl

end Split

end PositiveSquareEnergy
