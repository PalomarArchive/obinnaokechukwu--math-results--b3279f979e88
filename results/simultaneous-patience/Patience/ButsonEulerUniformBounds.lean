module
public import Patience.ButsonLocalTail
public import Patience.ButsonLocalEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform local factors in the degree-one case of Proposition 8.4

Fix a lower endpoint a > 2/3 of the saddle parameter. The geometric
prime-power majorant is summable over primes with exponent 1 − 3a.
The source's comparison with uniform counting gives the lower bound
for the finitely many primes where the majorant is not small. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
open scoped Topology
noncomputable section

/-- Uniform majorant for `|βₚ−1|`, extended to a real cutoff argument. -/
def localUniformDeviation (a x : ℝ) : ℝ :=
  (8/(1-(2:ℝ)^(1-3*a))) * x^(1-3*a)

private theorem uniformDen_pos {a : ℝ} (ha : 2/3<a) :
    0 < 1-(2:ℝ)^(1-3*a) :=
  sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem localUniformDeviation_nonneg {a x : ℝ} (ha : 2/3<a) (hx : 0≤x) :
    0≤localUniformDeviation a x :=
  mul_nonneg (div_nonneg (by norm_num) (uniformDen_pos ha).le) (rpow_nonneg hx _)

theorem localUniformDeviation_antitone {a x z : ℝ} (ha : 2/3<a) (hx : 0<x) (hxz : x≤z) :
    localUniformDeviation a z ≤ localUniformDeviation a x :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx hxz (by linarith))
    (div_nonneg (by norm_num) (uniformDen_pos ha).le)

theorem localUniformDeviation_tendsto_zero {a : ℝ} (ha : 2/3<a) :
    Tendsto (localUniformDeviation a) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := 3*a-1) (by linarith)).const_mul
    (8/(1-(2:ℝ)^(1-3*a)))
  unfold localUniformDeviation
  simpa only [neg_sub, mul_zero] using h

theorem localUniformDeviation_summable {a : ℝ} (ha : 2/3<a) :
    Summable (fun p : LocalPrime => localUniformDeviation a p.val) := by
  exact ((summable_nat_rpow.mpr (show 1-3*a < -1 by linarith)).mul_left _).comp_injective
    Subtype.val_injective

/-- The bound holds for every target and cutoff, uniformly over the
compact interval of saddle parameters. -/
theorem localConductorLimit_uniform_deviation {p : ℕ} (hp : p.Prime) (N : ℕ)
    {a α : ℝ} (ha : 2/3<a) (haα : a≤α) (hα : α≤1) (y : ℝ) :
    |localConductorLimit p N hp α y - 1| ≤ localUniformDeviation a p := by
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hr : (p:ℝ)^(1-3*α) ≤ (p:ℝ)^(1-3*a) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have ht : (p:ℝ)^(1-3*a) ≤ (2:ℝ)^(1-3*a) :=
    rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  have hd := uniformDen_pos ha
  have hd' : 1-(2:ℝ)^(1-3*a) ≤ 1-(p:ℝ)^(1-3*α) := by linarith only [hr,ht]
  refine (localConductorLimit_abs_sub_one_le hp N (by linarith) hα y).trans ?_
  calc
    _ ≤ (8*(p:ℝ)^(1-3*a))/(1-(2:ℝ)^(1-3*a)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr (by norm_num)) hd hd'
    _ = _ := by unfold localUniformDeviation; ring

theorem localUniformRatio_mono {p : ℕ} (hp : p.Prime) {a α : ℝ} (h : a≤α) :
    localUniformRatio p a ≤ localUniformRatio p α := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  unfold localUniformRatio
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hp1).le)
  have := rpow_le_rpow_of_exponent_le hp1.le (show -α≤ -a by linarith)
  linarith

/-- The source's small-prime lower bound for actual limiting factors. -/
theorem localConductorLimit_ge_ratio_cube {p : ℕ} (hp : p.Prime) (N : ℕ) {a α y : ℝ}
    (ha : 2/3<a) (haα : a≤α) (hα : α≤1) (hpy : (p:ℝ)≤y) :
    (localUniformRatio p a)^3 ≤ localConductorLimit p N hp α y := by
  apply (pow_le_pow_left₀ (localUniformRatio_pos hp (by linarith)).le
    (localUniformRatio_mono hp haα) 3).trans
  exact ge_of_tendsto (localSmoothDensity_tendsto_conductor_limit hp N (by linarith) hα y)
    ((eventually_gt_atTop (0:ℕ)).mono fun m hm =>
      localSmoothDensity_ge_ratio_cube N hp hm (by linarith) hα hpy)

end
end Patience.Sharp
