module
public import Patience.ButsonMinorMomentDiscrepancyGcd
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact reduced phase geometry following Harper's gcd reindex. -/

@[expose] public section
namespace Patience.Sharp

/-- In a gcd fiber h, the harmonic j'=k, j=k·h has reduced
denominator q/h and the literally multiplied phase error. -/
theorem momentHarmonic_reduced_phase {q a h k J : ℕ} (hq : 0<q) (hh : h∣q)
    (ha : a.Coprime q) (hk : k.Coprime (q/h)) (hkJ : k≤J/h) (η : ℝ) :
    (a*k).Coprime (q/h) ∧
      ((k*h:ℕ):ℝ)*((a:ℝ)/q+η) = ((a*k:ℕ):ℝ)/(q/h:ℕ) + ((k*h:ℕ):ℝ)*η ∧
      |((k*h:ℕ):ℝ)*η| ≤ (J:ℝ)*|η| := by
  have hp : 0<h := Nat.pos_of_dvd_of_pos hh hq
  have hd : 0<q/h := Nat.div_pos (Nat.le_of_dvd hq hh) hp
  have hdvd : q/h∣q := Nat.div_dvd_of_dvd hh
  have hN : k*h≤J := (Nat.le_div_iff_mul_le hp).mp hkJ
  refine ⟨Nat.coprime_mul_iff_left.mpr ⟨ha.of_dvd_right hdvd,hk⟩,?_,?_⟩
  · have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have hd' : (0:ℝ)<(q/h:ℕ) := by exact_mod_cast hd
    have hh' : (0:ℝ)<h := by exact_mod_cast hp
    have he : ((q/h:ℕ):ℝ)*h = q := by exact_mod_cast Nat.div_mul_cancel hh
    push_cast
    rw [←he]
    field_simp
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (abs_nonneg _)

end Patience.Sharp
