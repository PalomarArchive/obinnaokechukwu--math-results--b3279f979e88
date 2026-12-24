module
public import Patience.ButsonMajorEstimate
public import Patience.ButsonAnalyticSaddle

/-! # Total signed height in the completed major-arc convention -/

@[expose] public section
namespace Patience.Sharp
open Real Set Filter
open scoped Topology
noncomputable section

/-- From the source center denominator and symmetric offset cutoffs,
the genuine total height lies between 1 and twice the arc cutoff. -/
theorem smoothMajorHeight_on_reduced_arc {N q a : ℕ} (hN : 0<N) {Q δ : ℝ} (hQ : 0≤Q)
    (hq : (q,a)∈smoothMajorReducedCenters Q)
    (hδ : δ∈Icc (-Q/((q:ℝ)*N)) (Q/((q:ℝ)*N))) :
    1≤smoothMajorHeight N q δ ∧ smoothMajorHeight N q δ≤2*Q := by
  obtain ⟨hq₀,hqQ,_,_⟩ := (mem_smoothMajorReducedCenters hQ q a).mp hq
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast hq₀
  have hqR : (0:ℝ)<q := by exact_mod_cast hq₀
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hδ₁ : |δ|≤Q/((q:ℝ)*N) := abs_le.mpr ⟨by simpa only [neg_div] using hδ.1,hδ.2⟩
  have hδQ : (q:ℝ)*|δ| *(N:ℝ)≤Q := by
    have h := (le_div_iff₀ (mul_pos hqR hNR)).mp hδ₁
    nlinarith only [h]
  unfold smoothMajorHeight
  rw [abs_mul,abs_of_pos hNR]
  constructor
  · exact hq₁.trans (le_mul_of_one_le_right hqR.le (le_add_of_nonneg_right (by positivity)))
  · nlinarith only [hδQ,hqQ]

/-- A completed cutoff (log N)^A requires only total pointwise
height exponent A+1, including the negative zero-centered side. -/
theorem smoothMajorHeight_polylog_reduced {A : ℕ} :
    ∀ᶠ N : ℕ in atTop, ∀ (q a : ℕ) (δ : ℝ),
      (q,a)∈smoothMajorReducedCenters (saddleCutoff A N) →
      δ∈Icc (-(saddleCutoff A N)/((q:ℝ)*N)) ((saddleCutoff A N)/((q:ℝ)*N)) →
      1≤smoothMajorHeight N q δ ∧ smoothMajorHeight N q δ≤saddleCutoff (A+1) N := by
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)]
    with N hL hN q a δ hq hδ
  have hL₀ : 0≤log (N:ℝ) := (by norm_num : (0:ℝ)≤2).trans hL
  have H := smoothMajorHeight_on_reduced_arc hN (pow_nonneg hL₀ A) hq hδ
  refine ⟨H.1,H.2.trans ?_⟩
  unfold saddleCutoff
  rw [pow_succ,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hL (pow_nonneg hL₀ _)

/-- The restricted degree-one pointwise bound Q^(ε−α) is strong
enough for the exact normalized major-arc sum, which uses the
published exponent 1−2α+ε. This endpoint is a pure consumer and
does not assume the resulting integral estimate. -/
theorem smoothMajorWaveApprox_polylog_of_source_bound {κ A : ℕ} {K : ℝ} (hK : 0≤K)
    (α : ℕ→ℝ) (ε : ℝ)
    (ha : ∀ᶠ N : ℕ in atTop, α N≤1)
    (h : ∀ᶠ N : ℕ in atTop, ∀ (q a : ℕ) [NeZero q], a.Coprime q →
      ∀ δ : ℝ, 1≤smoothMajorHeight N q δ → smoothMajorHeight N q δ≤saddleCutoff (A+1) N →
        ‖smoothMajorNormalizedWave N (saddleCutoff κ N) ((a:ℝ)/q+δ) -
          smoothMajorModel q (α N) (saddleCutoff κ N) (δ*N) (a:ZMod q)‖ ≤
          K*threeSmoothErrorScale κ N*smoothMajorHeight N q δ^(ε-α N)) :
    ∀ᶠ N : ℕ in atTop,
      SmoothMajorWaveApprox N (saddleCutoff A N) (α N) (saddleCutoff κ N)
        (threeSmoothErrorScale κ N) K ε := by
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [smoothMajorHeight_polylog_reduced (A:=A),ha,h,hL.eventually_ge_atTop 1]
    with N hH ha h hL
  intro q a _ hq δ hδ
  have hL₀ : 0≤log (N:ℝ) := zero_le_one.trans hL
  have hcop := ((mem_smoothMajorReducedCenters (pow_nonneg hL₀ A) q a).mp hq).2.2.2
  obtain ⟨hH₁,hH₂⟩ := hH q a δ hq hδ
  refine (h q a hcop δ hH₁ hH₂).trans ?_
  apply mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hH₁ (by linarith))
  apply mul_nonneg hK
  unfold threeSmoothErrorScale
  apply le_min
  · exact div_nonneg zero_le_one (div_nonneg hL₀ (log_nonneg (one_le_pow₀ hL)))
  · exact div_nonneg
      (log_nonneg (le_add_of_nonneg_right (div_nonneg hL₀ (log_nonneg (one_le_pow₀ hL)))))
      (log_nonneg (one_le_pow₀ hL))

end
end Patience.Sharp
