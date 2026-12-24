module
public import Patience.ButsonMajorPerronKernel
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # Harper's finite twisted Euler product bound

Harper, arXiv:1208.5992, §3.3 p. 16. This is the pointwise algebraic
comparison of the literal twisted product with the principal product.
A lower bound on the prime discrepancy in the exponent is separate.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- The actual finite Euler product L(s,χ;y). -/
def smoothCharacterEuler (y : ℝ) {m : ℕ} (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  ∏ p ∈ saddlePrimes y, (1-χ (p:ZMod m)*smoothPerronGeo p s)⁻¹

private theorem exp_contrast_bound {r u : ℝ} (hr : 0≤r) (hr₁ : r<1)
    (hu : 0≤u) (hu₂ : u≤2) : exp (r*u)*(1-r)≤1-r+r*u := by
  have hru : r*u≤2*r := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hu₂)]
  have hden : 0<2-r*u := by linarith
  have h := exp_le_two_add_div_two_sub (mul_nonneg hr hu) (by linarith : r*u<2)
  calc
    _ ≤ ((2+r*u)/(2-r*u))*(1-r) := mul_le_mul_of_nonneg_right h (by linarith)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hden]
      nlinarith [mul_nonneg (mul_nonneg hr hu) (sub_nonneg.mpr hru)]

private theorem character_euler_factor {r : ℝ} {z : ℂ} (hr : 0≤r) (hr₁ : r<1)
    (hz : ‖z‖≤1) :
    ‖(1-(r:ℂ)*z)⁻¹‖ ≤ (1-r)⁻¹ * exp (-(r*(1-z.re))) := by
  have hzre : |z.re|≤1 := (Complex.abs_re_le_norm z).trans hz
  have h1 : 0≤1-z.re := by linarith [(abs_le.mp hzre).2]
  have h2 : 1-z.re≤2 := by linarith [(abs_le.mp hzre).1]
  have hden : exp (r*(1-z.re))*(1-r)≤‖1-(r:ℂ)*z‖ := by
    refine (exp_contrast_bound hr hr₁ h1 h2).trans ?_
    have h := Complex.re_le_norm (1-(r:ℂ)*z)
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at h
    linarith
  rw [norm_inv,exp_neg,← mul_inv (1-r)]
  exact inv_anti₀ (mul_pos (by linarith) (exp_pos _)) (by rwa [mul_comm] at hden)

private def smoothCharacterPrimePhase (p : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-(t:ℂ)*Complex.I*(Real.log (p:ℝ):ℂ))

private theorem smoothCharacterPrimePhase_norm (p : ℕ) (t : ℝ) :
    ‖smoothCharacterPrimePhase p t‖=1 := by
  simp only [smoothCharacterPrimePhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.neg_re,
    Complex.neg_im,mul_zero,zero_mul,sub_zero,neg_zero,exp_zero]

private theorem smoothPerronGeo_split (p : ℕ) (a t : ℝ) :
    smoothPerronGeo p ((a:ℂ)+(t:ℂ)*Complex.I) =
      (smoothPerronGeo p (a:ℂ))*smoothCharacterPrimePhase p t := by
  unfold smoothPerronGeo smoothCharacterPrimePhase
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem smoothPerronGeo_real_coe {p : ℕ} (hp : p.Prime) (a : ℝ) :
    smoothPerronGeo p (a:ℂ) = (((p:ℝ)^(-a):ℝ):ℂ) := by
  rw [smoothPerronGeo,rpow_def_of_pos (show (0:ℝ)<p by exact_mod_cast hp.pos),Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private def smoothCharacterPrimeLoss {m : ℕ}
    (χ : DirichletCharacter ℂ m) (a t : ℝ) (p : ℕ) : ℝ :=
  if p∣m then 0 else (p:ℝ)^(-a)*(1-(χ (p:ZMod m)*smoothCharacterPrimePhase p t).re)

/-- Harper's actual exponential bound, omitting exactly the primes
dividing the modulus in the discrepancy. No assertion that this discrepancy
is already bounded below by a growing function. -/
theorem smoothCharacterEuler_norm_le_principal_mul_exp {m : ℕ}
    (χ : DirichletCharacter ℂ m) (y : ℝ) {a : ℝ} (ha : 0<a) (t : ℝ) :
    ‖smoothCharacterEuler y χ ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤
      ‖smoothCharacterEuler y (1 : DirichletCharacter ℂ m) (a:ℂ)‖ *
        exp (-(∑ p ∈ saddlePrimes y, if p∣m then 0 else
          (p:ℝ)^(-a)*(1-(χ (p:ZMod m)*Complex.exp (-(t:ℂ)*Complex.I*(Real.log (p:ℝ):ℂ))).re))) := by
  change _ ≤ _ * exp (-(∑ p ∈ saddlePrimes y, smoothCharacterPrimeLoss χ a t p))
  unfold smoothCharacterEuler
  rw [norm_prod,norm_prod,← Finset.sum_neg_distrib,Real.exp_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro p hp
  have hp' := (mem_saddlePrimes.mp hp).1
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp'.pos
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp'.one_lt
  by_cases hd : p∣m
  · have hnu : ¬IsUnit (p:ZMod m) := by
      rw [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp']
      exact not_not.mpr hd
    simp [smoothCharacterPrimeLoss,hd,χ.map_nonunit hnu,
      (1 : DirichletCharacter ℂ m).map_nonunit hnu]
  · have hu : IsUnit (p:ZMod m) := by
      rwa [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp']
    rw [MulChar.one_apply hu,one_mul,smoothPerronGeo_split,
      smoothPerronGeo_real_coe hp',smoothCharacterPrimeLoss,ite_eq_right hd]
    have hlt := rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos ha)
    have hnorm : ‖χ (p:ZMod m)*smoothCharacterPrimePhase p t‖≤1 := by
      rw [norm_mul,smoothCharacterPrimePhase_norm,mul_one]
      exact χ.norm_le_one _
    have hreal : ‖(1-(((p:ℝ)^(-a):ℝ):ℂ))⁻¹‖ = (1-(p:ℝ)^(-a))⁻¹ := by
      rw [norm_inv,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hlt)]
    rw [hreal,mul_left_comm (χ _)]
    exact character_euler_factor (rpow_nonneg hp0.le _) hlt hnorm

end
end Patience.Sharp
