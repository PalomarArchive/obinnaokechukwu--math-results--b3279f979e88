module
public import Patience.ButsonMinorMomentHarperLocalHeight
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! Exact reciprocal harmonic weights preserve the source
denominator after gcd reduction. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real
noncomputable section

/-- Dividing the reduced height by the gcd does not lose a gcd factor
in the actual reciprocal harmonic weight, for exponents in [-1,0]. -/
theorem harperLocalHarmonic_weight_le {q d k : ℕ} (hq : 0<q) (hd : d∣q)
    (hk : 0<k) {u e : ℝ} (hu : 0≤u) (he : -1≤e) (he0 : e≤0) :
    (((q/d:ℕ):ℝ)*(1+((k*d:ℕ):ℝ)*u))^e/(π*((k*d:ℕ):ℝ)) ≤
      ((q:ℝ)*(1+u))^e/(π*(k:ℝ)) := by
  have hdNat := Nat.pos_of_dvd_of_pos hd hq
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hdNat
  have hd0 : (0:ℝ)<d := by linarith
  have hk0 : (0:ℝ)<k := by exact_mod_cast hk
  have hkd1 : (1:ℝ)≤(k*d:ℕ) := by exact_mod_cast Nat.mul_pos hk hdNat
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  let B := (q:ℝ)*(1+u)
  let D := ((q/d:ℕ):ℝ)*(1+((k*d:ℕ):ℝ)*u)
  have hB : 0<B := by dsimp [B]; positivity
  have hqD : ((q/d:ℕ):ℝ)*(d:ℝ)=q := by exact_mod_cast Nat.div_mul_cancel hd
  have hF : B/(d:ℝ)≤D := by
    apply (div_le_iff₀ hd0).2
    have hh := mul_le_mul_of_nonneg_right hkd1 hu
    have hh' : 1+u≤1+((k*d:ℕ):ℝ)*u := by linarith
    calc
      B ≤ (q:ℝ)*(1+((k*d:ℕ):ℝ)*u) := mul_le_mul_of_nonneg_left hh' hq0.le
      _ = D*d := by
        dsimp [D]
        rw [←hqD]
        ring
  have hD : D^e≤B^e*(d:ℝ) := by
    refine (rpow_le_rpow_of_nonpos (div_pos hB hd0) hF he0).trans ?_
    rw [div_rpow hB.le hd0.le,div_eq_mul_inv,←rpow_neg hd0.le]
    exact mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le hd1 (by linarith)).trans_eq (rpow_one _))
      (rpow_nonneg hB.le _)
  change D^e/(π*((k*d:ℕ):ℝ))≤B^e/(π*(k:ℝ))
  refine (div_le_div_of_nonneg_right hD (by positivity)).trans_eq ?_
  push_cast
  field_simp [hd0.ne',hk0.ne',Real.pi_pos.ne']

/-- At the actual range J≤X the reciprocal harmonics cost at most
2 log X once log X≥1; the normalizing π is retained. -/
theorem harperLocalHarmonic_log_le {J X : ℕ} (hJ : J≤X)
    (hlog : 1≤log (X:ℝ)) :
    (∑ k∈Icc 1 J, 1/(π*(k:ℝ)))≤(2/π)*log (X:ℝ) := by
  have hsub : Icc 1 J ⊆ Icc 1 X := fun k hk =>
    mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans hJ⟩
  have hh : (∑ k∈Icc 1 X, (1:ℝ)/k)≤1+log (X:ℝ) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
      harmonic_le_one_add_log X
  calc
    _ ≤ ∑ k∈Icc 1 X, 1/(π*(k:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1/π)*(∑ k∈Icc 1 X, 1/(k:ℝ)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ (1/π)*(1+log (X:ℝ)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by
      rw [show (2:ℝ)/π*log (X:ℝ)=1/π*(2*log (X:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end Patience.Sharp
