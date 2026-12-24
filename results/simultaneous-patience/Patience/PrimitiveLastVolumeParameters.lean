module
public import Patience.PrimitiveRatesParameters

/-! # Logarithmic sparse perturbation budget -/
open Filter Real
open scoped Topology
namespace Patience.Primitive
open Rates

/-- One row/column budget works for all grid sizes, including q=1. -/
public theorem last_eventually_budget (K : ℝ) (hk : (2:ℝ)^44≤K) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ h : ℕ in atTop, ∃ r : ℕ,
      (r:ℝ)≤A*log (2*(h:ℝ)) ∧ 16*(r:ℝ)^2≤h ∧
      2*trial K h*h+4*log h≤((r+1:ℕ):ℝ)*log 2 := by
  have hk0 : 0<K := lt_of_lt_of_le (by norm_num) hk
  have hl2 : 0<log 2 := log_pos (by norm_num)
  let a := (2*K+4)/log 2
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : 0<a+1 := by positivity
  refine ⟨a+1,ha1.le,?_⟩
  let c := 1/(4*(a+1))
  have hc : 0<c := by dsimp [c]; positivity
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have H := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound hc
  filter_upwards [eventually_room,eventually_trial K hk,hnat.eventually H] with h hr hu he
  have hp : 0<(h:ℝ) := by exact_mod_cast (by have := hr.large; omega : 0<h)
  have hl : 0≤log (h:ℝ) := by linarith [hr.logOne]
  have hl' : log (h:ℝ) ≤ log (2*(h:ℝ)) := log_le_log hp (by linarith)
  change ‖log (h:ℝ)‖ ≤ c*‖(h:ℝ)^(1/(2:ℝ))‖ at he
  rw [←sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg (sqrt_nonneg _)] at he
  have hs := mul_le_mul_of_nonneg_left he (show 0≤4*(a+1) by positivity)
  have hsc : 4*(a+1)*(c*√h)=√h := by dsimp [c]; field_simp
  rw [hsc] at hs
  let r := ⌈a*log (h:ℝ)⌉₊
  have hrlo : a*log (h:ℝ) ≤ (r:ℝ) := Nat.le_ceil _
  have hrhi : (r:ℝ) ≤ (a+1)*log (h:ℝ) := by
    have hi := (Nat.ceil_lt_add_one (mul_nonneg ha.le hl)).le
    dsimp [r]; linarith [hr.logOne]
  refine ⟨r,hrhi.trans (mul_le_mul_of_nonneg_left hl' ha1.le),?_,?_⟩
  · have h4 : 4*(r:ℝ)≤√h := by linarith
    have hsq := pow_le_pow_left₀ (show 0≤4*(r:ℝ) by positivity) h4 2
    rw [Real.sq_sqrt hp.le] at hsq
    nlinarith
  · have hmul := mul_le_mul_of_nonneg_right hrlo hl2.le
    have hh : a*log (h:ℝ)*log 2=(2*K+4)*log (h:ℝ) := by dsimp [a]; field_simp
    rw [hh] at hmul
    push_cast
    nlinarith only [hmul,hu.2.2,hl2]

end Patience.Primitive
