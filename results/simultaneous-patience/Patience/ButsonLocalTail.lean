module
public import Patience.ButsonLocalWaveBound
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Geometric prime-power tail in the proof of Proposition 8.4

The phase has modulus one, and there are at most p^j primitive
frequencies at conductor p^j. The actual cubic conductor series has
the source's geometric majorant with exponent 1 − 3α; in degree one
this prime-power estimate does not need the ε used for composite moduli. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

theorem localConductorTerm_norm_le {p : ℕ} (hp : p.Prime) (m N : ℕ) {α : ℝ}
    (hα : 0<α) (hα' : α≤1) (y : ℝ) :
    ‖localConductorTerm p (m+1) N hp α y‖ ≤ 8 * (p:ℝ)^((1-3*α)*((m+1:ℕ):ℝ)) := by
  classical
  let _ : NeZero (p^(m+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let S := (Finset.univ : Finset (ZMod (p^(m+1)))).filter (fun a => ¬p ∣ a.val)
  let B := 2*(p:ℝ)^(-α*((m+1:ℕ):ℝ))
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hB : 0≤B := mul_nonneg (by norm_num) (rpow_nonneg hp0.le _)
  have hcard : S.card ≤ p^(m+1) := by
    simpa only [Finset.card_univ,ZMod.card] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (ZMod (p^(m+1)))))
        (p := fun a => ¬p ∣ a.val))
  rw [localConductorTerm, ite_eq_right (Nat.succ_ne_zero m)]
  change ‖∑ a ∈ S, localFrequencyTerm p (m+1) N hp α y a‖ ≤ _
  calc
    _ ≤ ∑ a ∈ S, ‖localFrequencyTerm p (m+1) N hp α y a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ S, B^3 := by
      apply Finset.sum_le_sum
      intro a ha
      have hpa : ¬p∣a.val := (Finset.mem_filter.mp ha).2
      simp only [localFrequencyTerm,norm_mul,norm_pow,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (localSmoothWave_primitive_norm_le hp m hα hα' y a hpa) _
    _ ≤ (p:ℝ)^(m+1)*B^3 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB _)
      exact_mod_cast hcard
    _ = _ := by
      dsimp [B]
      rw [mul_pow,← rpow_natCast (p:ℝ) (m+1),
        ← rpow_natCast ((p:ℝ)^(-α*((m+1:ℕ):ℝ))) 3,← rpow_mul hp0.le]
      rw [← mul_assoc, mul_comm ((p:ℝ)^((m+1:ℕ):ℝ)), mul_assoc, ← rpow_add hp0]
      norm_num
      congr 2
      ring

private theorem geometric_factor (p : ℕ) (hp : p.Prime) {α : ℝ} (hα : 1/3<α) :
    0 ≤ (p:ℝ)^(1-3*α) ∧ (p:ℝ)^(1-3*α)<1 := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)≤p := by positivity
  exact ⟨rpow_nonneg hp0 _,rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)⟩

private theorem localConductorTerm_norm_le_geom {p : ℕ} (hp : p.Prime) (m N : ℕ) {α : ℝ}
    (hα : 1/3<α) (hα' : α≤1) (y : ℝ) :
    ‖localConductorTerm p (m+1) N hp α y‖ ≤ 8 * ((p:ℝ)^(1-3*α))^(m+1) := by
  rw [← rpow_natCast ((p:ℝ)^(1-3*α)), ← rpow_mul (by positivity : (0:ℝ)≤p)]
  exact localConductorTerm_norm_le hp m N (by linarith) hα' y

/-- Absolute convergence of the actual positive-conductor tail. -/
theorem localConductorTail_abs_summable {p : ℕ} (hp : p.Prime) (N : ℕ) {α : ℝ}
    (hα : 1/3<α) (hα' : α≤1) (y : ℝ) :
    Summable (fun m : ℕ => ‖localConductorTerm p (m+1) N hp α y‖) := by
  obtain ⟨hr,hr'⟩ := geometric_factor p hp hα
  let r := (p:ℝ)^(1-3*α)
  have h : Summable (fun m : ℕ => 8*r*r^m) := (summable_geometric_of_lt_one hr hr').mul_left _
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
  rw [mul_assoc,← pow_succ']
  exact localConductorTerm_norm_le_geom hp m N hα hα' y

/-- The explicit geometric majorant for the absolute sum of the tail
starting at conductor p^(m+1). -/
theorem localConductorTail_tsum_norm_le {p : ℕ} (hp : p.Prime) (m N : ℕ) {α : ℝ}
    (hα : 1/3<α) (hα' : α≤1) (y : ℝ) :
    (∑' j : ℕ, ‖localConductorTerm p (m+1+j) N hp α y‖) ≤
      8 * ((p:ℝ)^(1-3*α))^(m+1)/(1-(p:ℝ)^(1-3*α)) := by
  obtain ⟨hr,hr'⟩ := geometric_factor p hp hα
  let r := (p:ℝ)^(1-3*α)
  have h : Summable (fun j : ℕ => 8*r^(m+1)*r^j) :=
    (summable_geometric_of_lt_one hr hr').mul_left _
  have hle (j : ℕ) : ‖localConductorTerm p (m+1+j) N hp α y‖ ≤ 8*r^(m+1)*r^j := by
    rw [mul_assoc,← pow_add,show m+1+j=m+j+1 by omega]
    exact localConductorTerm_norm_le_geom hp (m+j) N hα hα' y
  have hs := h.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    _ ≤ ∑' j : ℕ, 8*r^(m+1)*r^j := hs.tsum_le_tsum hle h
    _ = _ := by rw [(summable_geometric_of_lt_one hr hr').tsum_mul_left,tsum_geometric_of_lt_one hr hr',div_eq_mul_inv]

/-- The actual conductor series including the modulus-one term. -/
theorem localConductorSeries_summable {p : ℕ} (hp : p.Prime) (N : ℕ) {α : ℝ}
    (hα : 1/3<α) (hα' : α≤1) (y : ℝ) :
    Summable (fun m : ℕ => localConductorTerm p m N hp α y) := by
  have hs := (localConductorTail_abs_summable hp N hα hα' y).of_norm
  exact (summable_nat_add_iff 1).1 (by simpa only [Nat.add_comm 1] using hs)

/-- The actual prime-power limit equals the actual conductor series
in equation (A.1), in the complex Fourier normalization. -/
theorem localSmoothDensity_tendsto_conductor_series {p : ℕ} (hp : p.Prime) (N : ℕ) {α : ℝ}
    (hα : 1/3<α) (hα' : α≤1) (y : ℝ) :
    Tendsto (fun m : ℕ => (localSmoothDensity p m N hp α y : ℂ)) atTop
      (𝓝 (∑' m : ℕ, localConductorTerm p m N hp α y)) := by
  simp_rw [localSmoothDensity_conductor_sum hp]
  exact (localConductorSeries_summable hp N hα hα' y).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

/-- Real-valued local factor attached to the exact complex conductor series. -/
def localConductorLimit (p N : ℕ) (hp : p.Prime) (α y : ℝ) : ℝ :=
  (∑' m : ℕ, localConductorTerm p m N hp α y).re

theorem localSmoothDensity_tendsto_conductor_limit {p : ℕ} (hp : p.Prime) (N : ℕ) {α : ℝ}
    (hα : 1/3<α) (hα' : α≤1) (y : ℝ) :
    Tendsto (fun m : ℕ => localSmoothDensity p m N hp α y) atTop
      (𝓝 (localConductorLimit p N hp α y)) := by
  simpa only [Function.comp_def,Complex.ofReal_re,localConductorLimit] using
    Complex.continuous_re.continuousAt.tendsto.comp
      (localSmoothDensity_tendsto_conductor_series hp N hα hα' y)

/-- The explicit primewise deviation from one, using the whole positive
conductor tail and no composite-modulus estimate. -/
theorem localConductorLimit_abs_sub_one_le {p : ℕ} (hp : p.Prime) (N : ℕ) {α : ℝ}
    (hα : 1/3<α) (hα' : α≤1) (y : ℝ) :
    |localConductorLimit p N hp α y - 1| ≤
      8 * (p:ℝ)^(1-3*α)/(1-(p:ℝ)^(1-3*α)) := by
  have hfull := localConductorSeries_summable hp N hα hα' y
  have htail := localConductorTail_abs_summable hp N hα hα' y
  rw [localConductorLimit,hfull.tsum_eq_zero_add]
  have hz : localConductorTerm p 0 N hp α y = 1 := by simp [localConductorTerm]
  rw [hz,Complex.add_re,Complex.one_re,add_sub_cancel_left]
  calc
    _ ≤ ‖∑' m : ℕ, localConductorTerm p (m+1) N hp α y‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' m : ℕ, ‖localConductorTerm p (m+1) N hp α y‖ := norm_tsum_le_tsum_norm htail
    _ ≤ _ := by simpa only [zero_add,add_comm 1,pow_one] using
      (localConductorTail_tsum_norm_le hp 0 N hα hα' y)

end
end Patience.Sharp
