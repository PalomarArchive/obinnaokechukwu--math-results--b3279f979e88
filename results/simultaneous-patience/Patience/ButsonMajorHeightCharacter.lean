module
public import Patience.ButsonMajorHeightSource
public import Patience.ButsonMinorPointCharacterMajorCombined

/-! # Exact completed major-arc consumer at the chosen polylog cutoff -/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set
open scoped Topology
noncomputable section

/-- Completed cutoff (log N)^32 uses H=33 and κ≥536 in the
actual source character correction. The only analytic premise is
the literal local nonprincipal χ-contour estimate at the exact
height and exponent used by the checked source wave theorem. -/
theorem smoothMajorWaveApprox_cutoff32_of_character_contour {κ : ℕ} (hκ : 536≤κ)
    {ε K : ℝ} (hε : 0<ε) (hε₁ : ε<1/2) (hK : 0≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      let L := log (N:ℝ)
      let y := saddleCutoff κ N
      let α := smoothSaddle N y
      let T := L^268
      (∀ (x : ℝ), (N:ℝ)^((1:ℝ)/2)≤x → x≤N →
        ∀ (m : ℕ), 0<m → (m:ℝ)≤L^33 →
        ∀ χ : DirichletCharacter ℂ m, χ≠1 →
          ‖smoothCharacterContour x y (smoothSaddle x y) T χ‖ ≤
            K*friableCountReal x y/L^133) →
      SmoothMajorWaveApprox N (saddleCutoff 32 N) α y (threeSmoothErrorScale κ N) C ε := by
  obtain ⟨C,hC,hW⟩ := smoothCircleWave_major_polylog_of_character_contour
    (H:=33) (show 4*(4*33+2)≤κ by omega) hε hε₁ hK
  obtain ⟨b,hb,hA⟩ := smoothSaddle_polylog_window (show 8≤κ by omega) (show (0:ℝ)<1/2 by norm_num)
  refine ⟨C,hC,?_⟩
  have hL : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hW,hA,smoothMajorHeight_polylog_reduced (A:=32),
    hL.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ),
    threeSmoothErrorScale_polylog_eq (show 0<κ by omega)]
    with N hW hA hHeight hL₁ hN hErrScale
  dsimp only
  intro hContour
  let y := saddleCutoff κ N
  let α := smoothSaddle N y
  let U := threeSmoothErrorScale κ N
  intro q a iq hq δ hδ
  have hL₀ : 0≤log (N:ℝ) := zero_le_one.trans hL₁
  have hN₀ : 0<N := by omega
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hx : (N:ℝ)^((1:ℝ)/2)≤N :=
    (rpow_le_rpow_of_exponent_le hN₁ (by norm_num)).trans_eq (rpow_one _)
  have hal : α≤1 := (hA N hx le_rfl).2.trans hb.le
  have hU : 0≤U := by
    change 0≤threeSmoothErrorScale κ N
    rw [hErrScale]
    exact div_nonneg (log_nonneg (one_le_pow₀ hL₁)) hL₀
  obtain ⟨hq₀,_,_,ha⟩ := (mem_smoothMajorReducedCenters (pow_nonneg hL₀ 32) q a).mp hq
  obtain ⟨hQ₁,hQ₂⟩ := hHeight q a δ hq hδ
  have hQ : (q:ℝ)*(1+|δ| * (N:ℝ))≤(log (N:ℝ))^33 := by
    unfold smoothMajorHeight at hQ₂
    simpa only [saddleCutoff,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using hQ₂
  have hSource := hW (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hContour) q a δ hq₀ ha hQ
  rw [← show smoothMajorHeight N q δ=(q:ℝ)*(1+|δ| * (N:ℝ)) by
    unfold smoothMajorHeight; rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]] at hSource
  let F := friableCountReal N y
  have hF : 0<F := by
    unfold F friableCountReal
    rw [Nat.floor_natCast]
    exact_mod_cast friable_count_pos hN₀ y
  have hFc : (F:ℂ)≠0 := by exact_mod_cast hF.ne'
  let w := smoothCircleWave N y ((a:ℝ)/q+δ)
  let M := smoothMajorModel q α y (δ*N) (a:ZMod q)
  let Q := smoothMajorHeight N q δ
  change ‖smoothMajorNormalizedWave N y ((a:ℝ)/q+δ)-M‖≤C*U*Q^(1-2*α+ε)
  have hn₂ : smoothMajorNormalizedWave N y ((a:ℝ)/q+δ)=w/(F:ℂ) := by
    unfold smoothMajorNormalizedWave w F friableCountReal
    rw [Nat.floor_natCast]
    norm_cast
  have hd : w/(F:ℂ)-M=(w-(F:ℂ)*M)/(F:ℂ) := by
    field_simp
  rw [hn₂,hd,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hF]
  have hFirst : ‖w-(F:ℂ)*M‖/F≤C*U*Q^(ε-α) := by
    apply (div_le_iff₀ hF).mpr
    exact hSource.trans_eq (by change _ = C*U*Q^(ε-α)*F; ring)
  exact hFirst.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hQ₁ (by linarith)) (mul_nonneg hC.le hU))

end
end Patience.Sharp
