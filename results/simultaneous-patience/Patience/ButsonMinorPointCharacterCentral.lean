module
public import Patience.ButsonMinorPointCharacterOrderTwo

/-! # Source central-frequency comparison for real characters

Soundararajan Lemma 5.2, as used on p. 16 of Harper arXiv:1208.5992v1.
The resulting central prime discrepancy still requires the signed
weighted prime estimate in Harper's p. 17 argument.
-/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

private theorem character_small_cos_nonneg {p : ℕ} (hp : p.Prime) {y t : ℝ}
    (hpy : (p:ℝ)≤y) (ht : |2*t|≤(log y)⁻¹) : 0≤cos (t*log (p:ℝ)) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hL : 0<log y := log_pos (hp1.trans_le hpy)
  have hl : 0≤log (p:ℝ) := log_nonneg hp1.le
  have ht' : |t| * log y≤1/2 := by
    rw [abs_mul, show |(2:ℝ)|=2 by norm_num] at ht
    have h := (le_div_iff₀ hL).mp (show 2*|t|≤1/log y by rwa [one_div])
    linarith
  have harg : |t*log (p:ℝ)|≤1/2 := by
    rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans hp1) hpy)
      (abs_nonneg _)).trans ht'
  obtain ⟨hlo,hhi⟩ := abs_le.mp harg
  exact cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩

private theorem character_phase_re_exp (l t : ℝ) :
    (Complex.exp (-(t:ℂ)*Complex.I*(l:ℂ))).re = cos (t*l) := by
  rw [Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.neg_re,Complex.neg_im,mul_zero,zero_mul,sub_zero,neg_zero,
    add_zero,zero_add,mul_one,exp_zero,one_mul,neg_mul,cos_neg]

/-- Central source comparison, with all primes dividing the actual modulus
excluded on both sides. Neither side is assumed bounded below. -/
theorem smoothCharacterDiscrepancy_zero_le_two_central {m : ℕ}
    (χ : DirichletCharacter ℂ m) (hχ : χ^2=1) (y a t : ℝ)
    (ht : |2*t|≤(log y)⁻¹) :
    smoothCharacterDiscrepancy χ y a 0 ≤ 2*smoothCharacterDiscrepancy χ y a t := by
  unfold smoothCharacterDiscrepancy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro p hp
  let E := Complex.exp (-(t:ℂ)*Complex.I*(Real.log (p:ℝ):ℂ))
  by_cases hd : p∣m
  · simp [hd]
  simp only [ite_eq_right hd,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one]
  obtain ⟨hp',hpy⟩ := mem_saddlePrimes.mp hp
  have hu : IsUnit (p:ZMod m) := by
    rwa [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp']
  have hχp : (χ (p:ZMod m))^2 = (1:ℂ)^2 := by
    rw [← MulChar.pow_apply' χ two_ne_zero,hχ,MulChar.one_apply hu,one_pow]
  have hE : E.re = cos (t*log (p:ℝ)) := character_phase_re_exp _ _
  have hPoint : 1-(χ (p:ZMod m)).re ≤ 2*(1-(χ (p:ZMod m)*E).re) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hχp with hpv | hpv
    · rw [hpv,one_mul,Complex.one_re,hE]
      linarith [cos_le_one (t*log (p:ℝ))]
    · rw [hpv,neg_mul,one_mul,Complex.neg_re,Complex.neg_re,Complex.one_re,hE]
      linarith [character_small_cos_nonneg hp' hpy ht]
  calc
    _ ≤ (p:ℝ)^(-a)*(2*(1-(χ (p:ZMod m)*E).re)) :=
      mul_le_mul_of_nonneg_left hPoint (by positivity)
    _ = _ := by unfold E; ring

/-- The exact positive weighted prime expression used at the central
frequencies of the exceptional branch. -/
def smoothCharacterPrimeLogDifference {m : ℕ}
    (χ : DirichletCharacter ℂ m) (y a : ℝ) : ℝ :=
  ∑ p ∈ saddlePrimes y, if p∣m ∨ (p:ℝ)<√y then 0 else
    (1-(χ (p:ZMod m)).re)*log (p:ℝ)*(p:ℝ)^(-a)

/-- A lower bound for the central discrepancy using the actual prime
log difference from the published explicit-formula argument. -/
theorem smoothCharacterDiscrepancy_central_ge_logDifference {m : ℕ}
    (χ : DirichletCharacter ℂ m) (hχ : χ^2=1) {y a t : ℝ} (hy : 1<y)
    (ht : |2*t|≤(log y)⁻¹) :
    smoothCharacterPrimeLogDifference χ y a ≤
      2*log y*smoothCharacterDiscrepancy χ y a t := by
  have hLog : 0<log y := log_pos hy
  have hOrigin : smoothCharacterPrimeLogDifference χ y a ≤
      log y*smoothCharacterDiscrepancy χ y a 0 := by
    unfold smoothCharacterPrimeLogDifference smoothCharacterDiscrepancy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro p hp
    obtain ⟨hp',hpy⟩ := mem_saddlePrimes.mp hp
    have hN : 0≤1-(χ (p:ZMod m)).re :=
      sub_nonneg.mpr ((Complex.re_le_norm _).trans (χ.norm_le_one _))
    by_cases hd : p∣m
    · simp [hd]
    simp only [show (p∣m ∨ (p:ℝ)<√y) ↔ (p:ℝ)<√y by simp [hd],ite_eq_right hd,
      Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one]
    by_cases hs : (p:ℝ)<√y
    · rw [ite_eq_left hs]
      positivity
    · rw [ite_eq_right hs]
      have hLogp := log_le_log (show (0:ℝ)<p by exact_mod_cast hp'.pos) hpy
      calc
        _ = ((1-(χ (p:ZMod m)).re)*(p:ℝ)^(-a))*log (p:ℝ) := by ring
        _ ≤ ((1-(χ (p:ZMod m)).re)*(p:ℝ)^(-a))*log y :=
          mul_le_mul_of_nonneg_left hLogp (by positivity)
        _ = _ := by ring
  refine hOrigin.trans ((mul_le_mul_of_nonneg_left
    (smoothCharacterDiscrepancy_zero_le_two_central χ hχ y a t ht) hLog.le).trans_eq ?_)
  ring

end
end Patience.Sharp
