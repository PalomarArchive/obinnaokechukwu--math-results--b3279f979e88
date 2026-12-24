module
public import Patience.PrimitiveConcentration
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Pointwise Gaussian bound for one Bernoulli Fourier factor -/

namespace Patience.Primitive

private theorem norm_square_affine (z : ℂ) (hz : ‖z‖ = 1) (u : ℝ) :
    ‖1-(u:ℂ)+(u:ℂ)*z‖^2 = 1-2*u*(1-u)*(1-z.re) := by
  have e := congrArg (·^2) hz
  rw [Complex.sq_norm,Complex.normSq_apply] at e
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.add_im,Complex.sub_im,Complex.one_im,
    Complex.mul_im,zero_add,add_zero]
  linear_combination u^2 * e

/-- Gaussian pointwise bound, using the centered integer residue to measure frequency. -/
public theorem bernMagnitude_gaussian {p : ℕ} [NeZero p] (z : ZMod p) (u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    bernMagnitude u z ≤ Real.exp (-4*u*(z.valMinAbs.natAbs/(p:ℝ))^2) := by
  let X : ℝ := (z.valMinAbs : ℝ)/(p:ℝ)
  let D : ℝ := (z.valMinAbs.natAbs : ℝ)/(p:ℝ)
  let θ := Real.pi*X
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hZabs : |(z.valMinAbs:ℝ)| = (z.valMinAbs.natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]; simp
  have hθ : |θ| = Real.pi*D := by
    simp only [θ,X,D,abs_mul,abs_div,abs_of_pos Real.pi_pos,abs_of_pos hp,hZabs]
  have hhalf : D ≤ 1/2 := by
    have hn := ZMod.natAbs_valMinAbs_le z
    have hn' : 2*z.valMinAbs.natAbs ≤ p := by omega
    change _/(p:ℝ) ≤ _
    rw [div_le_iff₀ hp]; exact_mod_cast (show (z.valMinAbs.natAbs:ℝ) ≤ 1/2*(p:ℝ) by
      have : 2*(z.valMinAbs.natAbs:ℝ) ≤ (p:ℝ) := by exact_mod_cast hn'
      linarith)
  have hs : 2*D ≤ |Real.sin θ| := by
    have hangle : |θ| ≤ Real.pi/2 := by
      rw [hθ]; nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hhalf)]
    have hb := Real.mul_abs_le_abs_sin (x := θ) hangle
    rw [hθ,← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at hb; exact hb
  have hchar : (ZMod.stdAddChar z).re = Real.cos (2*θ) := by
    have h := ZMod.stdAddChar_coe (N:=p) z.valMinAbs
    rw [ZMod.coe_valMinAbs] at h
    have he : ZMod.stdAddChar z = Complex.exp ((↑(2*θ):ℂ)*Complex.I) := by
      rw [h]; congr 1; dsimp [θ,X]; push_cast; ring
    rw [he,Complex.exp_re]; simp
  have he := norm_square_affine (ZMod.stdAddChar z)
    (by simp [ZMod.stdAddChar_apply]) u
  rw [hchar,Real.cos_two_mul_eq_one_sub] at he
  change bernMagnitude u z ≤ Real.exp (-4*u*D^2)
  have hs2 : 4*D^2 ≤ (Real.sin θ)^2 := by
    simpa only [mul_pow,sq_abs,show (2:ℝ)^2=4 by norm_num] using
      (pow_le_pow_left₀ (by positivity : 0 ≤ 2*D) hs 2)
  have hfactor : 8*u*D^2 ≤ 4*u*(1-u)*(Real.sin θ)^2 := by
    calc
      _ ≤ (2*u)*(Real.sin θ)^2 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hs2)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [mul_nonneg hu (show 0 ≤ 1/2-u by linarith)]
  have hm : (bernMagnitude u z)^2 ≤ 1-8*u*D^2 := by
    change ‖1-(u:ℂ)+(u:ℂ)*ZMod.stdAddChar z‖^2 ≤ _
    linarith [show 1-2*u*(1-u)*(1-(1-2*(Real.sin θ)^2)) = 1-4*u*(1-u)*(Real.sin θ)^2 by ring]
  have hb : (bernMagnitude u z)^2 ≤ (Real.exp (-4*u*D^2))^2 := by
    rw [← Real.exp_natCast_mul]
    have hx := Real.add_one_le_exp (2*(-4*u*D^2))
    norm_num only [Nat.cast_ofNat] at *
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp hb

end Patience.Primitive
