module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Quantitative parameters for the sparse, binary, and wide matrix columns -/
@[expose] public section
namespace Patience.Primitive.Rates
open Filter Real
open scoped Topology
noncomputable section

def trial (K : ℝ) (h : ℕ) : ℝ := K*log h/h
def turns (h : ℕ) : ℕ := ⌈100*log (h:ℝ)⌉₊
def gap (h : ℕ) : ℕ := h/65536+1
def bases (h d : ℕ) : ℕ := gap h/d
def quarter (h : ℕ) : ℝ := sqrt (sqrt h)

/-- Uniform estimates used beyond a single absolute threshold. -/
structure Room (h : ℕ) : Prop where
  large : 42 ≤ h
  logOne : 1 ≤ log (h:ℝ)
  lower : 100*log (h:ℝ) ≤ turns h
  upper : (turns h:ℝ) ≤ 101*log h
  space : 2^30*(turns h:ℝ) ≤ sqrt (h:ℝ)
  fourth : (2:ℝ)^65 ≤ quarter h

theorem quarter_eq (h : ℕ) : quarter h = (h:ℝ)^(1/(4:ℝ)) := by
  unfold quarter
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul (Nat.cast_nonneg h)]
  norm_num

theorem eventually_room : ∀ᶠ h : ℕ in atTop, Room h := by
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have H := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/(101*2^30))
  filter_upwards [eventually_ge_atTop 42, (tendsto_log_atTop.comp hnat).eventually_ge_atTop 1,
    hnat.eventually H,(tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp hnat)).eventually_ge_atTop ((2:ℝ)^65)]
    with h hh hl hemp hfour
  change 1 ≤ log (h:ℝ) at hl
  have hl0 : 0 ≤ log (h:ℝ) := by linarith
  have ht : (turns h:ℝ) ≤ 101*log h := by
    have e := (Nat.ceil_lt_add_one (show 0≤100*log (h:ℝ) by positivity)).le
    dsimp [turns]; linarith
  change ‖log (h:ℝ)‖ ≤ _*‖(h:ℝ)^(1/(2:ℝ))‖ at hemp
  rw [← sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl0, abs_of_nonneg (sqrt_nonneg _)] at hemp
  exact ⟨hh,hl,Nat.le_ceil _,ht,by linarith, hfour⟩

theorem eventually_trial (K : ℝ) (hk : (2:ℝ)^44 ≤ K) :
    ∀ᶠ h : ℕ in atTop, 0<trial K h ∧ trial K h≤1/2 ∧ K*log h=trial K h*h := by
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlim := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hnat).const_mul K
  have hv : Tendsto (fun h : ℕ => trial K h) atTop (𝓝 0) := by
    simpa [trial,Function.comp_def,mul_div_assoc] using hlim
  filter_upwards [eventually_room,hv.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with h hh hu
  have hp : (0:ℝ)<h := by exact_mod_cast (by have := hh.large; omega : 0<h)
  have hk' : 0<K := lt_of_lt_of_le (by norm_num) hk
  have hl : 0<log (h:ℝ) := zero_lt_one.trans_le hh.logOne
  exact ⟨by unfold trial; positivity,hu,by unfold trial; rw [div_mul_cancel₀ _ hp.ne']⟩

theorem bases_budget {h d : ℕ} (hd : 0<d) {j : ℕ} (hj : j<bases h d) : j*d<gap h := by
  exact (Nat.mul_lt_mul_of_pos_right hj hd).trans_le (by simpa [bases,Nat.mul_comm] using Nat.mul_div_le (gap h) d)

private theorem sqrt_le_nat {h : ℕ} (hh : Room h) : sqrt h ≤ (h:ℝ) := by
  have hH : (1:ℝ) ≤ h := by exact_mod_cast (by have := hh.large; omega : 1≤h)
  exact Real.sqrt_le_sqrt (by nlinarith : (h:ℝ)≤(h:ℝ)^2) |>.trans (by rw [Real.sqrt_sq (Nat.cast_nonneg h)])

theorem bases_lower {h d : ℕ} (hh : Room h) (hd : 0<d) (hT : d≤turns h) :
    0<bases h d ∧ h≤131072*d*bases h d := by
  have hd' : (d:ℝ) ≤ turns h := by exact_mod_cast hT
  have hbound := hh.space.trans (sqrt_le_nat hh)
  have hsize : 65536*d ≤ h := by exact_mod_cast (by linarith : 65536*(d:ℝ)≤h)
  have hgd : d ≤ gap h := by unfold gap; omega
  have hl : 0<bases h d := Nat.div_pos hgd hd
  have hdiv := Nat.div_add_mod (gap h) d
  have hmod := Nat.mod_lt (gap h) hd
  have hsmall : d ≤ d*bases h d := by simpa using Nat.mul_le_mul_left d hl
  have hf : h≤65536*gap h := by unfold gap; omega
  unfold bases at hl hsmall ⊢
  constructor
  · exact hl
  · calc h ≤ 65536*(gap h) := hf
         _ ≤ 65536*(2*(d*(gap h/d))) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring

end
end Patience.Primitive.Rates
end
