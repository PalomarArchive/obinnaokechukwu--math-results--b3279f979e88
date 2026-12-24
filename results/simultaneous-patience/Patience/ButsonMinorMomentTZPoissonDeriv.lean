module
public import Patience.ButsonMinorMomentTZPoisson

/-! Exact Poisson-weight derivative used in the source partial summation. -/

@[expose] public section
namespace Patience.Sharp
open Real
noncomputable section

theorem source_tz_poisson_continuous (j : ℕ) : Continuous (sourceTZPoissonWeight j) := by
  unfold sourceTZPoissonWeight
  fun_prop

theorem source_tz_poisson_hasDerivAt (j : ℕ) (u : ℝ) :
    HasDerivAt (sourceTZPoissonWeight (j+1))
      (sourceTZPoissonWeight j u - sourceTZPoissonWeight (j+1) u) u := by
  unfold sourceTZPoissonWeight
  have hx := hasDerivAt_id u
  have h := ((hx.neg.exp).mul (hx.pow (j+1))).div_const (((j+1).factorial:ℝ))
  convert h using 1
  · rfl
  · simp only [id_eq,Pi.neg_apply,Pi.pow_apply,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    have hJ : (j.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hJ' : (j:ℝ)+1≠0 := by positivity
    field_simp
    ring

theorem source_tz_poisson_hasDerivAt_scale (j : ℕ) (η x : ℝ) :
    HasDerivAt (fun y => sourceTZPoissonWeight (j+1) (η*y))
      (η*(sourceTZPoissonWeight j (η*x)-sourceTZPoissonWeight (j+1) (η*x))) x := by
  convert (source_tz_poisson_hasDerivAt j (η*x)).comp x ((hasDerivAt_id x).const_mul η) using 1
  all_goals first | rfl | simp [mul_comm]

theorem source_tz_poisson_deriv_scale_bound (j : ℕ) {η x : ℝ}
    (hη : 0≤η) (hx : 0≤x) :
    |η*(sourceTZPoissonWeight j (η*x)-sourceTZPoissonWeight (j+1) (η*x))|≤η := by
  rw [abs_mul,abs_of_nonneg hη]
  have h := mul_nonneg hη hx
  refine (mul_le_mul_of_nonneg_left ?_ hη).trans_eq (mul_one η)
  exact abs_le.mpr ⟨by linarith [source_tz_poisson_nonneg j h,source_tz_poisson_le_one (j+1) h],
    by linarith [source_tz_poisson_le_one j h,source_tz_poisson_nonneg (j+1) h]⟩

end
end Patience.Sharp
end
