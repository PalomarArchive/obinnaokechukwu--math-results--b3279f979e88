module
public import Patience.UpperFairLaw

/-! # Matching root asymptotics for fair patience and fair roundedness -/
open Filter Real
open scoped ENNReal Topology
namespace Patience.Fair

private theorem root_factor {N q : ℕ} {Z : ℝ} (hn : 0<N) (hq : 0<q) (hZ : 0<Z) :
    Z^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ)) =
      Real.sqrt q * Real.exp ((Real.log Z - fairMain q N)/(N:ℝ)) := by
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  rw [Real.rpow_def_of_pos hZ,Real.rpow_def_of_pos hn',←Real.exp_sub,
    Real.sqrt_eq_rpow,Real.rpow_def_of_pos hq',←Real.exp_add]
  congr 1
  unfold fairMain
  rw [Real.log_mul hq'.ne' (Real.sqrt_pos.mpr hn').ne',Real.log_sqrt hn'.le]
  field_simp; ring

/-- Both fixed-grid normalized Nth roots exist, not merely upper and lower
subsequence estimates. In particular q=1 gives the deterministic scale. -/
public theorem fair_root_limit {q : ℕ} (hq : 0<q) :
    Tendsto (fun N : ℕ => (F q N).toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ))) atTop (𝓝 (Real.sqrt q)) ∧
    Tendsto (fun N : ℕ => (R q N).toReal^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ))) atTop (𝓝 (Real.sqrt q)) := by
  obtain ⟨K,_,hK⟩ := fair_logarithmic_law 1 (by norm_num : (0:ℝ)<1)
  have ht := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hlim : Tendsto (fun n : ℕ => K/(Real.log (2*(n:ℝ)))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Function.comp_def] using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ht).const_mul K
  have hall : ∀ᶠ N : ℕ in atTop,
      (0<(F q N).toReal ∧ |Real.log (F q N).toReal-fairMain q N|≤K*N/Real.log (2*N)) ∧
      (0<(R q N).toReal ∧ |Real.log (R q N).toReal-fairMain q N|≤K*N/Real.log (2*N)) := by
    filter_upwards [eventually_ge_atTop (max q 19),hK] with N hn h
    have hN : 19≤N := (le_max_right ..).trans hn
    have hqN : q≤N := (le_max_left ..).trans hn
    let _ : NeZero N := ⟨by omega⟩
    obtain ⟨hf,hr⟩ := fair_split_lower (r:=4) (by norm_num) (Orders.available_pow Orders.available_two 2) hq (by omega : 4^2+3≤N)
    have hpos : (0:ℝ)<((q:ℝ)*4)^(4*(4-1)/2-1 : ℕ) := by positivity
    have hh := h q hq (by simpa using (show (q:ℝ)≤N by exact_mod_cast hqN))
    simp only [pow_one] at hh
    exact ⟨⟨hpos.trans_le (by exact_mod_cast hf),hh.1⟩,⟨hpos.trans_le (by exact_mod_cast hr),hh.2⟩⟩
  have go (z : ℕ→ℝ) (hz : ∀ᶠ N : ℕ in atTop, 0<z N ∧ |Real.log (z N)-fairMain q N|≤K*N/Real.log (2*N)) :
      Tendsto (fun N : ℕ => (z N)^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ))) atTop (𝓝 (Real.sqrt q)) := by
    let e (N : ℕ) := (Real.log (z N)-fairMain q N)/(N:ℝ)
    have herr : Tendsto e atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ hlim
      filter_upwards [hz,eventually_ge_atTop (1:ℕ)] with n h hn
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      rw [Real.norm_eq_abs,show e n=_ from rfl,abs_div,abs_of_nonneg hn'.le,div_le_iff₀ hn']
      exact h.2.trans_eq (by ring)
    have hE := (Real.continuous_exp.tendsto 0 |>.comp herr).const_mul (Real.sqrt q)
    simp only [Real.exp_zero,mul_one] at hE
    refine hE.congr' ?_
    filter_upwards [hz,eventually_ge_atTop (1:ℕ)] with n h hn
    exact (root_factor hn hq h.1).symm
  exact ⟨go _ (hall.mono fun _ h => h.1),go _ (hall.mono fun _ h => h.2)⟩
end Patience.Fair
