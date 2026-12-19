module

public import UniqueSums.CornerCounts
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-! # Normalizing the two integer scales
In addition to positive deficit this works when the deficit approaches zero: the
square-root padding is negligible divided by N, yet makes the smaller scale diverge. -/
namespace UniqueSums.Extremal
open Filter Topology

theorem quarter_norm : Tendsto (fun n : ℕ=>((n/4:ℕ):ℝ)/n) atTop (𝓝 (1/4:ℝ)) := by
  have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have H : Tendsto (fun n : ℕ => 1/4-1/(n:ℝ)) atTop (𝓝 (1/4:ℝ)) := by
    simpa using ((tendsto_const_nhds (x:=(1/4:ℝ)) (f:=atTop)).sub h0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have hu : (n:ℝ)≤4*((n/4:ℕ):ℝ)+4 := by exact_mod_cast (show n≤4*(n/4)+4 by omega)
    apply (le_div_iff₀ hn').mpr
    field_simp; linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply (div_le_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))).mpr
    have hu : 4*((n/4:ℕ):ℝ)≤n := by exact_mod_cast (show 4*(n/4)≤n by omega)
    linarith

noncomputable abbrev padding (n : ℕ) := ⌈Real.sqrt (n:ℝ)⌉₊

theorem padding_norm : Tendsto (fun n : ℕ => (padding n:ℝ)/n) atTop (𝓝 0) := by
  have H := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop 1
  have H' : Tendsto (fun n : ℕ=>1/Real.sqrt n+1/(n:ℝ)) atTop (𝓝 0) := by
    simpa using H.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H'
    (Eventually.of_forall (fun n=>by positivity)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [←Real.sqrt_div_self',←add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le (Nat.cast_nonneg _)

theorem padding_grows : Tendsto padding atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply tendsto_atTop_mono (f:=fun n : ℕ=>Real.sqrt n) ?_ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  intro n; exact Nat.le_ceil _

end UniqueSums.Extremal
