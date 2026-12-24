module
public import Patience.OrdersOracleSquare

/-! # Near-optimality of the returned order
The logarithmic density bound holds for the specific integer returned by the
executable factor selection, not only for an existential available order. -/
@[expose] public section
namespace Patience.Orders.Query

theorem recipe_gap (A R : ℕ) (hR : fitThreshold A≤R) :
    (R:ℝ)-width (recipe A R) ≤ 3*R/(Real.log R)^(A+1) := by
  have hlarge : 1 < R := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by decide) : 1 < fitThreshold A) hR
  have hpos : 0<R := by omega
  let n := lastLevel A R
  let r := width (recipe A R)
  obtain ⟨hr,hh⟩ := recipe_full A R hR
  have hr' : (r:ℝ) ≤ R := by exact_mod_cast hr
  have hgap : (R:ℝ)-r < R*increment n := by
    change (R:ℝ)<(r:ℝ)*(1+increment n) at hh
    have hn : 0 ≤ increment n := by unfold increment; positivity
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hr') hn]
  have hcut : ((inputLength R:ℕ):ℝ)^(A+1)<(9:ℝ)^n*9 := by
    have hh' := Nat.lt_pow_succ_log_self (by decide : 1<9) ((inputLength R)^(A+1))
    rw [pow_succ] at hh'; exact_mod_cast hh'
  have hlog : 0<Real.log R := Real.log_pos (by exact_mod_cast hlarge)
  have hpow : (Real.log R)^(A+1) ≤ (inputLength R:ℝ)^(A+1) :=
    pow_le_pow_left₀ hlog.le (real_log_le_length hpos) _
  have hs : increment n≤3/(Real.log R)^(A+1) := by
    unfold increment
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hcut,hpow,pow_pos (by norm_num : (0:ℝ)<9) n]
  calc
    _ ≤ (R:ℝ)*(3/(Real.log R)^(A+1)) := hgap.le.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
    _ = _ := by ring

end Patience.Orders.Query
