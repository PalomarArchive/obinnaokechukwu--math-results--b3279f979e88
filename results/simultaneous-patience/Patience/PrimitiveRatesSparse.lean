module
public import Patience.PrimitiveRatesParameters
/-! # Scalar sparse-column error bounds before and after the support test -/
@[expose] public section
namespace Patience.Primitive.Rates
open Filter Real
open scoped Topology
noncomputable section

private theorem exp_twenty {h : ℕ} (hp : 0<(h:ℝ)) :
    exp (-20*log (h:ℝ))=((h:ℝ)⁻¹)^20 := by
  rw [show (-20:ℝ)*log (h:ℝ) = -((20:ℕ)*(log (h:ℝ))) by norm_num,
    exp_neg,exp_natCast_mul,exp_log hp,inv_pow]

theorem early_sparse {h : ℕ} (hh : Room h) {u : ℝ} (hu : 0≤u) (hu' : u≤1/2)
    (hK : (2:ℝ)^44*log h ≤ u*h) :
    (1-u)^(h/2) ≤ ((h:ℝ)⁻¹)^20 := by
  have hp : (0:ℝ)<h := by exact_mod_cast (by have := hh.large; omega : 0<h)
  have hthird : (h:ℝ)≤3*((h/2:ℕ):ℝ) := by exact_mod_cast (by have := hh.large; omega : h≤3*(h/2))
  have h1 := pow_le_pow_left₀ (by linarith : 0≤1-u) (one_sub_le_exp_neg u) (h/2)
  rw [← exp_natCast_mul] at h1
  rw [← exp_twenty hp]
  refine h1.trans (exp_le_exp.mpr ?_)
  have hb := mul_le_mul_of_nonneg_left hthird hu
  have hl := hh.logOne
  linarith

private theorem sparse_moment {h : ℕ} (hh : Room h) {u : ℝ} (hu : 0≤u)
    (hK : (2:ℝ)^44*log h ≤ u*h) :
    exp 1/sqrt (u*bases h (turns h)) ≤ 1/10 := by
  have hl := hh.logOne
  have hb := hh.lower
  have ht : 0<turns h := by exact_mod_cast (by linarith : 0<(turns h:ℝ))
  have hm := (bases_lower hh ht le_rfl).2
  have hreal : (h:ℝ) ≤ 131072*(turns h:ℝ)*(bases h (turns h):ℝ) := by exact_mod_cast hm
  have hbig : 900≤u*(bases h (turns h):ℝ) := by
    by_contra! hn
    have H := mul_lt_mul_of_pos_left hn (by positivity : 0<131072*(turns h:ℝ))
    have E := mul_le_mul_of_nonneg_left hreal hu
    have F := hh.upper
    nlinarith only [hK,H,E,F,hl]
  have hr : (30:ℝ)≤sqrt (u*bases h (turns h)) := le_sqrt_of_sq_le (by linarith)
  exact (div_le_iff₀ (by linarith : 0<sqrt (u*bases h (turns h)))).2 (by linarith [exp_one_lt_three])

theorem late_sparse {h p : ℕ} (hh : Room h) (hp : 2≤p) {u : ℝ} (hu : 0≤u)
    (hK : (2:ℝ)^44*log h ≤ u*h) :
    (1/(p:ℝ)+exp 1/sqrt (u*bases h (turns h)))^(turns h) ≤ ((h:ℝ)⁻¹)^20 := by
  have hh' : (0:ℝ)<h := by exact_mod_cast (by have := hh.large; omega : 0<h)
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp
  have hi : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp'
  have hs := sparse_moment hh hu hK
  have hbase : 1/(p:ℝ)+exp 1/sqrt (u*bases h (turns h)) ≤ exp (-(2/5:ℝ)) :=
    (show _ ≤ 1-(2/5:ℝ) by linarith).trans (one_sub_le_exp_neg _)
  have hw := pow_le_pow_left₀ (by positivity) hbase (turns h)
  rw [← exp_natCast_mul] at hw
  rw [← exp_twenty hh']
  refine hw.trans (exp_le_exp.mpr ?_)
  linarith [hh.lower,hh.logOne]

end
end Patience.Primitive.Rates
end
