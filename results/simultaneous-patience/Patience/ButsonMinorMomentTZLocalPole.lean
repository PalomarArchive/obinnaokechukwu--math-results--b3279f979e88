module
public import Patience.ButsonMinorMomentLocalRemainder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Tactic.Linarith

/-! Actual fixed-disk analytic pole decomposition for the
high-derivative step of the Thorner–Zaman zero detector.
Analytic deflation yields the genuine local zero list and a
holomorphic remainder, including at the removed zeros. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Filter Function Metric Set
open scoped Topology
noncomputable section

theorem source_local_logDeriv_regular {f : ℂ → ℂ} {M : ℝ} (hM : 1≤M)
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) 1)) (hf0 : f 0≠0)
    (hfM : ∀ z∈closedBall (0:ℂ) 1, ‖f z‖≤M)
    (hB : 0<Real.log (M/‖f 0‖)) :
    let U := closedBall (0:ℂ) (5/6)
    let d := MeromorphicOn.divisor f U
    let S := (d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))).toFinset
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧
      (∀ z∈ball (0:ℂ) (2/3), ‖G z‖≤
        (216+6/Real.log (6/5))*Real.log (M/‖f 0‖)) ∧
      ∀ z∈ball (0:ℂ) (5/6), f z≠0 →
        logDeriv f z = (∑ w∈S, (d w:ℂ)*(z-w)⁻¹)+G z := by
  classical
  let R : ℝ := 5/6
  let U := closedBall (0:ℂ) R
  let d := MeromorphicOn.divisor f U
  let hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) R)
  let S := hFin.toFinset
  let m (w : ℂ) := (d w).toNat
  let P (w : ℂ) := ∏ ρ∈S, (w-ρ)^m ρ
  let K := (216+6/Real.log (6/5))*Real.log (M/‖f 0‖)
  have hR : 0<R := by norm_num [R]
  have hU : U⊆closedBall (0:ℂ) 1 := closedBall_subset_closedBall (by norm_num [R])
  have hfU := hf.mono hU
  obtain ⟨g,hg,hg0,hE⟩ := source_local_deflation hR hfU hf0
  let G := logDeriv g
  have hG : AnalyticOnNhd ℂ G U := fun w hw => (hg w hw).deriv.div (hg w hw) (hg0 w hw)
  have hd (w : ℂ) : 0≤d w := (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfU) w
  have hm (w : ℂ) : (m w:ℤ)=d w := Int.toNat_of_nonneg (hd w)
  have hdPoly : factorizedRational d=P := by
    rw [Function.FactorizedRational.finprod_eq_fun hFin]
    funext w
    rw [finprod_eq_prod_of_mulSupport_subset _ (s:=S)]
    · apply Finset.prod_congr rfl
      intro v _
      rw [← zpow_natCast,hm]
    · intro v hv
      apply hFin.mem_toFinset.mpr
      change d v≠0
      intro h
      exact hv (by simp [h])
  rw [hdPoly] at hE
  have hSplit (z : ℂ) (hzR : z∈ball (0:ℂ) R) (hfz : f z≠0) :
      logDeriv f z = (∑ w∈S, (d w:ℂ)*(z-w)⁻¹)+G z := by
    have hzU := ball_subset_closedBall hzR
    have hPz : P z≠0 := by
      intro H
      exact hfz ((hE hzU).trans (by simp [H]))
    have hhW (w : ℂ) (hw : w∈S) : z-w≠0 := by
      intro hzw
      have hm0 : m w≠0 := fun h => (hFin.mem_toFinset.mp hw) (by rw [← hm,h]; rfl)
      apply hPz
      unfold P
      exact Finset.prod_eq_zero hw (by simp [hzw,hm0])
    have hNear : f =ᶠ[𝓝 z] fun w => P w*g w :=
      (show ∀ᶠ w in 𝓝 z, w∈ball (0:ℂ) R from isOpen_ball.mem_nhds hzR).mono
        (fun w hw => hE (ball_subset_closedBall hw))
    rw [(logDeriv_congr_nhds hNear).eq_of_nhds,logDeriv_fun_mul _ hPz (hg0 z hzU)
      (by unfold P; fun_prop) (hg z hzU).differentiableAt]
    congr 1
    unfold P
    rw [logDeriv_fun_prod (s:=S) (f:=fun w (v:ℂ) => (v-w)^m w) (x:=z)
      (fun w hw => pow_ne_zero _ (hhW w hw)) (by intro w hw; fun_prop)]
    apply Finset.sum_congr rfl
    intro w _
    rw [logDeriv_fun_pow (f:=fun v : ℂ => v-w) (by fun_prop)]
    have hD : HasDerivAt (fun v : ℂ => v-w) 1 z := (hasDerivAt_id z).sub_const w
    rw [logDeriv_apply,hD.deriv,one_div,← hm,Int.cast_natCast]
  refine ⟨G,hG,?_,hSplit⟩
  intro z hz
  have hzR : z∈ball (0:ℂ) R := ball_subset_ball (by norm_num [R]) hz
  have hzU := ball_subset_closedBall hzR
  have hNZ : ∀ᶠ w in 𝓝[≠] z, f w≠0 := by
    have hn : analyticOrderAt f z≠⊤ := hfU.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall _ _).isPreconnected (mem_closedBall_self hR.le) hzU
      (by rw [(hfU 0 (mem_closedBall_self hR.le)).analyticOrderAt_eq_zero.mpr hf0]; simp)
    exact (hfU z hzU).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => hn (analyticOrderAt_eq_top.mpr h))
  have hOpen : ∀ᶠ w in 𝓝[≠] z, w∈ball (0:ℂ) (2/3) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)
  refine le_of_tendsto (x:=𝓝[≠] z) ((hG z hzU).continuousAt.norm.continuousWithinAt) ?_
  filter_upwards [hNZ,hOpen] with w hw0 hw
  have hwR : w∈ball (0:ℂ) R := ball_subset_ball (by norm_num [R]) hw
  have hL := source_local_logDeriv_remainder hM hf hf0 hfM hB
    (mem_ball_zero_iff.mp hw).le hw0
  change ‖logDeriv f w-(∑ v∈S, (d v:ℂ)*(w-v)⁻¹)‖≤K at hL
  rwa [hSplit w hwR hw0,add_sub_cancel_left] at hL

/-- Exact high-order partial fractions with a Cauchy-bounded
remainder from the *same* local analytic deflation. The bound is
uniform in the derivative order and uses no unproved zero count. -/
theorem source_local_logDeriv_iterated_remainder {f : ℂ → ℂ} {M : ℝ} (hM : 1≤M)
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) 1)) (hf0 : f 0≠0)
    (hfM : ∀ z∈closedBall (0:ℂ) 1, ‖f z‖≤M)
    (hB : 0<Real.log (M/‖f 0‖)) {z : ℂ} (hz : ‖z‖≤1/2) (hfz : f z≠0) (k : ℕ) :
    let U := closedBall (0:ℂ) (5/6)
    let d := MeromorphicOn.divisor f U
    let S := (d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))).toFinset
    ‖iteratedDeriv k (logDeriv f) z -
        ∑ w∈S, (d w:ℂ)*((-1:ℂ)^k*(k.factorial:ℂ)*(z-w)^(-1-(k:ℤ)))‖ ≤
      (k.factorial:ℝ)*((216+6/Real.log (6/5))*Real.log (M/‖f 0‖))/(1/12:ℝ)^k := by
  classical
  let U := closedBall (0:ℂ) (5/6)
  let d := MeromorphicOn.divisor f U
  let hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))
  let S := hFin.toFinset
  let K := (216+6/Real.log (6/5))*Real.log (M/‖f 0‖)
  obtain ⟨G,hG,hBound,hSplit⟩ := source_local_logDeriv_regular hM hf hf0 hfM hB
  change ∀ z∈ball (0:ℂ) (5/6), f z≠0 →
    logDeriv f z = (∑ w∈S, (d w:ℂ)*(z-w)⁻¹)+G z at hSplit
  let P (v : ℂ) := ∑ w∈S, (d w:ℂ)*(v-w)⁻¹
  have hzB : z∈ball (0:ℂ) (5/6) := mem_ball_zero_iff.mpr (by linarith)
  have hz1 : z∈closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr (by linarith)
  have hzG : z∈U := ball_subset_closedBall hzB
  have hNZ : ∀ᶠ v in 𝓝 z, f v≠0 :=
    ((hf z hz1).continuousAt.tendsto.eventually
      (isOpen_ne.mem_nhds hfz))
  have hPf : logDeriv f =ᶠ[𝓝 z] fun v => P v+G v := by
    filter_upwards [hNZ,(show ∀ᶠ v in 𝓝 z, v∈ball (0:ℂ) (5/6) from
      isOpen_ball.mem_nhds hzB)] with v hv0 hv
    exact hSplit v hv hv0
  have hPole (w : ℂ) (hw : w∈S) : z-w≠0 := by
    intro hh
    have he : z=w := sub_eq_zero.mp hh
    have hzS : z∈S := he ▸ hw
    have hzD : z∈d.support := hFin.mem_toFinset.mp hzS
    apply hzD
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono
      (closedBall_subset_closedBall (by norm_num))) hzG,
      (hf z hz1).analyticOrderAt_eq_zero.mpr hfz]
    rfl
  have hPA (w : ℂ) (hw : w∈S) : AnalyticAt ℂ (fun v => (d w:ℂ)*(v-w)⁻¹) z :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (hPole w hw))
  have hPD : ContDiffAt ℂ k P z :=
    ContDiffAt.sum (fun w hw => (hPA w hw).contDiffAt)
  have hD := hPf.iteratedDeriv_eq k
  rw [iteratedDeriv_fun_add hPD (hG z hzG).contDiffAt] at hD
  have hDeriv :
      iteratedDeriv k P z =
        ∑ w∈S, (d w:ℂ)*((-1:ℂ)^k*(k.factorial:ℂ)*(z-w)^(-1-(k:ℤ))) := by
    unfold P
    rw [iteratedDeriv_fun_sum (fun w hw => (hPA w hw).contDiffAt)]
    apply sum_congr rfl
    intro w _
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_sub_const (f:=Inv.inv),
      iteratedDeriv_eq_iterate]
    simp only [iter_deriv_inv]
  have hSmall (w : ℂ) (hw : w∈closedBall z (1/12)) : w∈ball (0:ℂ) (2/3) := by
    have h := mem_closedBall.mp hw
    apply mem_ball_zero_iff.mpr
    have hh : ‖w‖≤dist w z+‖z‖ := by simpa only [dist_zero_right] using dist_triangle w z (0:ℂ)
    linarith
  have hSub : closedBall z (1/12) ⊆ U :=
    fun w hw => ball_subset_closedBall (ball_subset_ball (by norm_num : (2:ℝ)/3≤5/6) (hSmall w hw))
  have hGC : DiffContOnCl ℂ G (ball z (1/12)) :=
    ⟨hG.differentiableOn.mono (ball_subset_closedBall.trans hSub),
      hG.continuousOn.mono (closure_ball_subset_closedBall.trans hSub)⟩
  have hC := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (show (0:ℝ)<1/12 by norm_num) hGC
    (fun w hw => hBound w (hSmall w (sphere_subset_closedBall hw)))
  change ‖iteratedDeriv k (logDeriv f) z -
        ∑ w∈S, (d w:ℂ)*((-1:ℂ)^k*(k.factorial:ℂ)*(z-w)^(-1-(k:ℤ)))‖ ≤
      (k.factorial:ℝ)*K/(1/12:ℝ)^k
  rw [hD,hDeriv,add_sub_cancel_left]
  exact hC

end
end Patience.Sharp
end
