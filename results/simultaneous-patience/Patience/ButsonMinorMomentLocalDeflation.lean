module
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Convex.Topology

/-! Extract all zeros with their actual divisor multiplicities before
applying the finite Blaschke step of Montgomery–Vaughan Lemma 6.3. -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Function Metric Set
open scoped Topology
noncomputable section

/-- The analytic zero-free cofactor is an exact pointwise factorization
on the closed disk, not merely a codiscrete identity. -/
theorem source_local_deflation {f : ℂ → ℂ} {R : ℝ} (hR : 0<R)
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) R)) (h0 : f 0≠0) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (closedBall (0:ℂ) R) ∧
      (∀ z∈closedBall (0:ℂ) R, g z≠0) ∧
      EqOn f (fun z => factorizedRational (MeromorphicOn.divisor f (closedBall (0:ℂ) R)) z*g z)
        (closedBall (0:ℂ) R) := by
  let U := closedBall (0:ℂ) R
  let d := MeromorphicOn.divisor f U
  have hU : IsPreconnected U := (convex_closedBall (0:ℂ) R).isPreconnected
  have hU0 : (0:ℂ)∈U := mem_closedBall_self hR.le
  have hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) R)
  have hAt (z : ℂ) (hz : z∈U) : analyticOrderAt f z≠⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected hU hU0 hz
      (by simp [(hf 0 hU0).analyticOrderAt_eq_zero.mpr h0])
  have hOrd (u : U) : meromorphicOrderAt f u≠⊤ := by
    rw [(hf u u.property).meromorphicOrderAt_eq]
    simpa using hAt u u.property
  obtain ⟨g,hg,hg0,he⟩ := hf.meromorphicOn.extract_zeros_poles hOrd hFin
  have hd (w : ℂ) : 0≤d w := (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf) w
  have hdPoly : factorizedRational d = fun z => ∏ w∈hFin.toFinset, (z-w)^(d w).toNat := by
    rw [Function.FactorizedRational.finprod_eq_fun hFin]
    funext z
    rw [finprod_eq_prod_of_mulSupport_subset _ (s:=hFin.toFinset)]
    · apply Finset.prod_congr rfl
      intro w _
      rw [← zpow_natCast,Int.toNat_of_nonneg (hd w)]
    · intro w hw
      apply hFin.mem_toFinset.mpr
      change d w≠0
      intro hew
      exact hw (by simp [hew])
  have hc : Continuous (factorizedRational d) := by
    rw [hdPoly]
    exact continuous_finsetProd _ (fun _ _ => (continuous_id.sub continuous_const).pow _)
  refine ⟨g,hg,fun z hz => hg0 ⟨z,hz⟩,?_⟩
  have hh : ContinuousOn (fun z => factorizedRational d z*g z) U :=
    hc.continuousOn.mul hg.continuousOn
  have hBall : EqOn f (fun z => factorizedRational d z*g z) (ball (0:ℂ) R) := by
    intro z hz
    have hzU : z∈U := ball_subset_closedBall hz
    have hN : U∈𝓝 z := Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have hpunct := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp he z hzU
    have he' : f =ᶠ[𝓝[≠]z] fun w => factorizedRational d w*g w := by
      filter_upwards [hpunct,mem_nhdsWithin_of_mem_nhds hN] with w hw hwU
      simpa only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply] using hw hwU
    exact tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousOn.continuousAt hN).continuousWithinAt
      (hh.continuousAt hN).continuousWithinAt he'
  exact hBall.of_subset_closure hf.continuousOn hh ball_subset_closedBall
    (by rw [closure_ball _ hR.ne'])

end
end Patience.Sharp
end
