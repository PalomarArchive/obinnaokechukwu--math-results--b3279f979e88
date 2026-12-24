module
public import Patience.ButsonMajorPerronMellinLogBound

/-! # The derivative of the actual complex logarithmic amplitude -/

@[expose] public section
namespace Patience.Sharp
open Real Set
noncomputable section

/-- The actual amplitude before multiplication by the circle phase. -/
def smoothMellinAmplitude (j : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  weightedPower t (z-1)*(log t:ℂ)^j

/-- Exact expression for the derivative on the positive real axis,
including j=0, when the second summand vanishes. -/
def smoothMellinAmplitudeDeriv (j : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  (z-1)*weightedPower t (z-2)*(log t:ℂ)^j +
    weightedPower t (z-1)*((j:ℂ)*(log t:ℂ)^(j-1)*(t⁻¹:ℝ))

private theorem weightedPow_deriv {t : ℝ} (ht : 0<t) (s : ℂ) :
    HasDerivAt (fun r => weightedPower r s) (s*weightedPower t (s-1)) t := by
  have h1 : HasDerivAt (fun r : ℝ => (log r:ℂ)) (t⁻¹:ℝ) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_log ht.ne')
    simpa [Function.comp_def,Complex.ofRealCLM_apply,one_mul] using h
  convert (h1.const_mul s).cexp using 1
  · rfl
  unfold weightedPower
  rw [show (s-1)*(log t:ℂ)=s*(log t:ℂ)-(log t:ℂ) by ring,Complex.exp_sub,
    ← Complex.ofReal_exp,exp_log ht,Complex.ofReal_inv]
  ring

/-- Classical derivative of the actual amplitude at every positive t. -/
theorem hasDerivAt_smoothMellinAmplitude {t : ℝ} (ht : 0<t) (j : ℕ) (z : ℂ) :
    HasDerivAt (smoothMellinAmplitude j z) (smoothMellinAmplitudeDeriv j z t) t := by
  have hLog : HasDerivAt (fun r : ℝ => (log r:ℂ)) (t⁻¹:ℝ) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_log ht.ne')
    simpa [Function.comp_def,Complex.ofRealCLM_apply,one_mul] using h
  convert (weightedPow_deriv ht (z-1)).mul (hLog.pow j) using 1
  · rfl
  · unfold smoothMellinAmplitudeDeriv
    rw [show z-1-1=z-2 by ring]
    simp only [Pi.pow_apply]

/-- True amplitude norm after a selectable small power loss. -/
theorem norm_smoothMellinAmplitude_le {ε t : ℝ} (hε : 0<ε) (ht : 0<t) (ht₁ : t≤1)
    (j : ℕ) (z : ℂ) :
    ‖smoothMellinAmplitude j z t‖≤((j.factorial:ℝ)/ε^j)*t^(z.re-ε-1) := by
  unfold smoothMellinAmplitude
  rw [norm_mul,weightedPower_norm ht,Complex.sub_re,Complex.one_re,norm_pow,
    Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (smoothMellin_logPow_le_rpow hε ht ht₁ j)
    (rpow_nonneg ht.le _)).trans_eq ?_
  rw [mul_left_comm,← rpow_add ht]
  congr 2
  ring

/-- True derivative norm with explicit constants for the far interval. -/
theorem norm_smoothMellinAmplitudeDeriv_le {ε t B : ℝ} (hε : 0<ε) (ht : 0<t)
    (ht₁ : t≤1) (j : ℕ) {z : ℂ} (hB : ‖z-1‖≤B) :
    ‖smoothMellinAmplitudeDeriv j z t‖ ≤
      (B*((j.factorial:ℝ)/ε^j)+j*(((j-1).factorial:ℝ)/ε^(j-1)))*t^(z.re-ε-2) := by
  let C (k : ℕ) := (k.factorial:ℝ)/ε^k
  let R := t^(z.re-ε-2)
  have hR : 0≤R := rpow_nonneg ht.le _
  have hC (k : ℕ) : 0≤C k := by unfold C; positivity
  have hP₁ : ‖(z-1)*weightedPower t (z-2)*(log t:ℂ)^j‖≤B*C j*R := by
    have he : weightedPower t (z-2)*(log t:ℂ)^j=smoothMellinAmplitude j (z-1) t := by
      unfold smoothMellinAmplitude
      rw [show z-1-1=z-2 by ring]
    rw [mul_assoc,he,norm_mul]
    calc
      _ ≤ B*(C j*t^((z-1).re-ε-1)) :=
        mul_le_mul hB (norm_smoothMellinAmplitude_le hε ht ht₁ j _)
          (norm_nonneg _) ((norm_nonneg _).trans hB)
      _ = _ := by
        unfold R
        rw [Complex.sub_re,Complex.one_re,show z.re-1-ε-1=z.re-ε-2 by ring]
        ring
  have hP₂ : ‖weightedPower t (z-1)*((j:ℂ)*(log t:ℂ)^(j-1)*(t⁻¹:ℝ))‖≤j*C (j-1)*R := by
    have he : weightedPower t (z-1)*((j:ℂ)*(log t:ℂ)^(j-1)*(t⁻¹:ℝ)) =
        (j:ℂ)*smoothMellinAmplitude (j-1) z t*(t⁻¹:ℝ) := by unfold smoothMellinAmplitude; ring
    rw [he,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.le)]
    have hs := mul_le_mul_of_nonneg_left (norm_smoothMellinAmplitude_le hε ht ht₁ (j-1) z)
      (Nat.cast_nonneg j : (0:ℝ)≤j)
    calc
      _ ≤ (j*C (j-1)*t^(z.re-ε-1))*t⁻¹ := by
        rw [mul_assoc (j:ℝ) (C (j-1))]
        exact mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr ht.le)
      _ = _ := by
        unfold R
        rw [mul_assoc (j*C (j-1)),← rpow_neg_one,← rpow_add ht,show z.re-ε-1 + -1=z.re-ε-2 by ring]
  unfold smoothMellinAmplitudeDeriv
  exact (norm_add_le _ _).trans ((add_le_add hP₁ hP₂).trans_eq (by unfold C R; ring))

end
end Patience.Sharp
