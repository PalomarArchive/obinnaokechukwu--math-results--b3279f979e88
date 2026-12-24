module
public import Patience.ButsonMajorHarperNormalGeneralRectangle

/-! # Scale comparison for the Harper zero-free wedge

At the H=2001 major/moment profile, the full contour height is
2(log N)^16012 and the actual modulus is at most (log N)^2001.
The wedge denominator is at most 18015 log log N. This is geometry,
not a proof of nonvanishing or of an effective zero-free constant. -/

@[expose] public section
namespace Patience.Sharp
open Real Set Filter
open scoped Topology
noncomputable section

theorem smoothHarper_cutoff2001_wedge_width {L c ρ : ℝ} {κ m : ℕ}
    (hL : 2≤L) (hc : 0<c) (hκ : 0<κ) (hm : 0<m)
    (hMod : (m:ℝ)≤L^2001) (hRate : 5*c*18015≤4*(κ:ℝ)*ρ) :
    (5*c/(4*log (L^κ)))*log ((m:ℝ)*(2+2*L^16012))≤ρ := by
  have hL₀ : 0<L := by linarith
  have hL₁ : 1≤L := by linarith
  have hlog : 0<log L := log_pos (by linarith)
  have hkm : (0:ℝ)<κ := by exact_mod_cast hκ
  have hm₀ : (0:ℝ)<m := by exact_mod_cast hm
  have hP : 1≤L^16012 := one_le_pow₀ hL₁
  have hT : 2+2*L^16012≤L^16014 := by
    have hh : 4≤L^2 := by nlinarith
    calc
      _ ≤ 4*L^16012 := by linarith
      _ ≤ L^2*L^16012 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [← pow_add]
  have hBig : (m:ℝ)*(2+2*L^16012)≤L^18015 := by
    refine (mul_le_mul hMod hT (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_add]
  have hM := log_le_log (show (0:ℝ)<(m:ℝ)*(2+2*L^16012) by positivity) hBig
  rw [log_pow] at hM
  norm_num at hM
  have hD : 0<4*log (L^κ) := by rw [log_pow]; positivity
  calc
    _ ≤ (5*c/(4*log (L^κ)))*(18015*log L) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = 5*c*18015/(4*(κ:ℝ)) := by
      rw [log_pow]
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- The explicit constant 8 log(2+Cκ), which arises when the saddle gap
is taken to be 1/(2κ), is small enough compared with κ for any positive
region constant. This does not assert that the region is zero free. -/
theorem smoothHarper_logwidth_eventually {C ρ : ℝ} (hC : 0<C) (hρ : 0<ρ) :
    ∀ᶠ κ : ℕ in atTop,
      5*(8*log (2+C*(κ:ℝ)))*18015≤4*(κ:ℝ)*ρ := by
  let A : ℝ := 5*8*18015
  have hA : 0<A := by unfold A; norm_num
  have ht : Tendsto (fun κ : ℕ => 2+C*(κ:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop hC)
  have h := isLittleO_log_id_atTop.bound
    (c:=4*ρ/(A*(2+C))) (show 0<4*ρ/(A*(2+C)) by positivity)
  filter_upwards [ht.eventually h,eventually_ge_atTop (1:ℕ)] with k h hk
  have hk₀ : 0≤(k:ℝ) := by positivity
  have hk₁ : (1:ℝ)≤k := by exact_mod_cast hk
  have harg : (1:ℝ)≤2+C*(k:ℝ) := by nlinarith
  simp only [id_eq] at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg harg),
    abs_of_nonneg (zero_le_one.trans harg)] at h
  have hu : 2+C*(k:ℝ)≤(2+C)*(k:ℝ) := by linarith
  have hE := h.trans (mul_le_mul_of_nonneg_left hu
    (show 0≤4*ρ/(A*(2+C)) by positivity))
  have hP : 4*ρ/(A*(2+C))*((2+C)*(k:ℝ))=4*(k:ℝ)*ρ/A := by
    field_simp
  rw [hP] at hE
  have he := (le_div_iff₀ hA).mp hE
  unfold A at he
  nlinarith only [he]

end
end Patience.Sharp
