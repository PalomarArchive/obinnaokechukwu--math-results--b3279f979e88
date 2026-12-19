module

public import PositiveSquareEnergy.PhaseDeterminant
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# The quadratic form in `eq:schur`

The Hermitian denominator t²I + C² is positive definite for t > 0. Its inverse
commutes with C, so the two quadratic forms in the resolvent expansion are real.
-/

namespace PositiveSquareEnergy

open Matrix
open Complex (I)
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The positive definite denominator t²I + C² in the resolvent calculation. -/
noncomputable def resolventDenom (C : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  (t : ℂ) ^ 2 • (1 : Matrix V V ℂ) + C ^ 2

/-- The scalar added at the root by eliminating the block C with root column b. -/
noncomputable def rootIncrement (C : Matrix V V ℂ) (b : V → ℂ) (t : ℝ) : ℂ :=
  star b ⬝ᵥ ((phaseMatrix C t)⁻¹ *ᵥ b)

/-- The strictly positive identity term makes the denominator invertible. -/
theorem resolventDenom_posDef (C : Matrix V V ℂ) (hC : C.IsHermitian) {t : ℝ} (ht : 0 < t) :
    (resolventDenom C t).PosDef := by
  have hid : 0 < (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow]
    exact Complex.zero_lt_real.mpr (sq_pos_of_pos ht)
  have hc : (C ^ 2).PosSemidef := by
    simpa only [hC.eq, pow_two] using Matrix.posSemidef_conjTranspose_mul_self C
  exact (Matrix.PosDef.one.smul hid).add_posSemidef hc

/-- C commutes with the inverse of its quadratic polynomial. -/
theorem commute_resolventDenom_inv (C : Matrix V V ℂ) (hC : C.IsHermitian) {t : ℝ} (ht : 0 < t) :
    Commute C (resolventDenom C t)⁻¹ := by
  let D := resolventDenom C t
  have hd : IsUnit D.det := (isUnit_iff_isUnit_det D).mp (resolventDenom_posDef C hC ht).isUnit
  have hc : C * D = D * C := by
    simp only [D, resolventDenom, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, pow_two, Matrix.mul_assoc]
  change C * D⁻¹ = D⁻¹ * C
  calc
    _ = D⁻¹ * (D * (C * D⁻¹)) := (D.nonsing_inv_mul_cancel_left _ hd).symm
    _ = _ := by rw [← Matrix.mul_assoc D C, ← hc, D.mul_nonsing_inv_cancel_right C hd]

/-- Multiply by tI−iC to express the inverse of tI+iC using a positive denominator. -/
theorem inv_phaseMatrix (C : Matrix V V ℂ) (hC : C.IsHermitian) {t : ℝ} (ht : 0 < t) :
    (phaseMatrix C t)⁻¹ =
      (t : ℂ) • (resolventDenom C t)⁻¹ - I • (C * (resolventDenom C t)⁻¹) := by
  let D := resolventDenom C t
  have hd : IsUnit D.det := (isUnit_iff_isUnit_det D).mp (resolventDenom_posDef C hC ht).isUnit
  have hp : phaseMatrix C t * ((t : ℂ) • (1 : Matrix V V ℂ) - I • C) = D := by
    rw [phaseMatrix, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [D, resolventDenom, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.I_mul_I, neg_one_smul,
      pow_two, mul_comm I (t : ℂ)]
    abel
  have hh : (phaseMatrix C t)⁻¹ = ((t : ℂ) • (1 : Matrix V V ℂ) - I • C) * D⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, hp, Matrix.mul_nonsing_inv D hd]
  rw [hh, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

/-- Equation `eq:schur` for a general complex root column. -/
theorem rootIncrement_eq (C : Matrix V V ℂ) (hC : C.IsHermitian) (b : V → ℂ)
    {t : ℝ} (ht : 0 < t) :
    rootIncrement C b t =
      (t : ℂ) * (star b ⬝ᵥ ((resolventDenom C t)⁻¹ *ᵥ b)) -
        I * (star b ⬝ᵥ ((C * (resolventDenom C t)⁻¹) *ᵥ b)) := by
  rw [rootIncrement, inv_phaseMatrix C hC ht]
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- The first quadratic form is real and nonnegative in the complex order. -/
theorem resolvent_form_nonneg (C : Matrix V V ℂ) (hC : C.IsHermitian) (b : V → ℂ)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ star b ⬝ᵥ ((resolventDenom C t)⁻¹ *ᵥ b) :=
  (resolventDenom_posDef C hC ht).inv.posSemidef.dotProduct_mulVec_nonneg b

/-- The second quadratic form is real because the two Hermitian factors commute. -/
theorem resolvent_mul_form_im (C : Matrix V V ℂ) (hC : C.IsHermitian) (b : V → ℂ)
    {t : ℝ} (ht : 0 < t) :
    (star b ⬝ᵥ ((C * (resolventDenom C t)⁻¹) *ᵥ b)).im = 0 := by
  have hD := (resolventDenom_posDef C hC ht).inv.isHermitian
  have hs := (hC.commute_iff hD).mp (commute_resolventDenom_inv C hC ht)
  have he := congrArg Complex.im (hs.star_dotProduct_mulVec_comm b b)
  rw [Complex.star_def, Complex.conj_im] at he
  linarith

/-- Eliminating the interior cannot decrease the real part of the root diagonal. -/
theorem rootIncrement_re_nonneg (C : Matrix V V ℂ) (hC : C.IsHermitian) (b : V → ℂ)
    {t : ℝ} (ht : 0 < t) : 0 ≤ (rootIncrement C b t).re := by
  have hp := (Complex.nonneg_iff.mp (resolvent_form_nonneg C hC b ht)).1
  have hi := resolvent_mul_form_im C hC b ht
  rw [rootIncrement_eq C hC b ht]
  simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, hi, zero_mul, one_mul, sub_zero] using mul_nonneg ht.le hp

end PositiveSquareEnergy
