module
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic.Linarith

/-! # The zero-free normalized logarithm step of Montgomery–Vaughan Lemma 6.3

This is the quantitative bound for the analytically deflated factor.
The actual finite Blaschke deflation and the Dirichlet L-function
growth bound are not premises hidden in its definition. -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Metric Set
open scoped Topology
noncomputable section

/-- The normalized analytic logarithm on a zero-free disk, including
the literal logarithmic derivative and its real part. -/
theorem source_logBranch_disk {g : ℂ → ℂ} {R : ℝ} (hR : 0<R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hn : ∀ z∈ball 0 R, g z≠0) :
    ∃ H : ℂ → ℂ, H 0=0 ∧
      ∀ z∈ball 0 R, HasDerivAt H (logDeriv g z) z ∧
        (H z).re=Real.log ‖g z‖-Real.log ‖g 0‖ := by
  let U : Set ℂ := ball 0 R
  let _ : ContractibleSpace U := contractibleSpace_ball hR
  have hs : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  have hz0 : (0:ℂ)∈U := mem_ball_self hR
  obtain ⟨L,hL,hE⟩ := exists_continuousOn_eqOn_exp_comp hs isOpen_ball hg.continuousOn
    (show 0∉g '' U from fun ⟨z,hz,he⟩ => hn z hz he)
  refine ⟨fun z => L z-L 0, sub_self _,?_⟩
  intro z hz
  have ho : U∈𝓝 z := isOpen_ball.mem_nhds hz
  have hloc : exp ∘ L =ᶠ[𝓝 z] g :=
    (show ∀ᶠ w in 𝓝 z, w∈U from ho).mono (fun _ hw => hE hw)
  have hDz := ((Complex.hasDerivAt_exp (L z)).of_comp_left
    (hL.continuousAt ho) (hg.differentiableAt ho).hasDerivAt
    (exp_ne_zero _) hloc).sub_const (L 0)
  constructor
  · simpa only [logDeriv_apply,(show exp (L z)=g z from hE hz)] using hDz
  · have hRe (w : ℂ) (hw : w∈U) : (L w).re=Real.log ‖g w‖ := by
      rw [← (show exp (L w)=g w from hE hw),norm_exp,Real.log_exp]
    rw [sub_re,hRe z hz,hRe 0 hz0]

/-- The Borel–Carathéodory and Cauchy step, with absolute constant,
on the exact radius pair used in Lemma 11.1. -/
theorem source_logDeriv_disk_deflated {g : ℂ → ℂ} {B : ℝ} (hB : 0<B)
    (hg : DifferentiableOn ℂ g (ball 0 (5/6)))
    (hn : ∀ z∈ball 0 (5/6), g z≠0)
    (hM : ∀ z∈ball 0 (5/6), Real.log ‖g z‖-Real.log ‖g 0‖≤B)
    {z : ℂ} (hz : ‖z‖≤2/3) :
    ‖logDeriv g z‖≤216*B := by
  obtain ⟨H,hH0,hH⟩ := source_logBranch_disk (by norm_num : (0:ℝ)<5/6) hg hn
  have hd : DifferentiableOn ℂ H (ball 0 (5/6)) :=
    fun w hw => (hH w hw).1.differentiableAt.differentiableWithinAt
  have hRe : MapsTo H (ball 0 (5/6)) {w | w.re≤B} :=
    fun w hw => (hH w hw).2.le.trans (hM w hw)
  have hBound (w : ℂ) (hw : ‖w‖≤3/4) : ‖H w‖≤18*B := by
    have hwR : w∈ball (0:ℂ) (5/6) := mem_ball_zero_iff.mpr (by linarith)
    have h := borelCaratheodory_zero hB hd hRe (by norm_num) hwR hH0
    apply h.trans
    apply (div_le_iff₀ (show 0<5/6-‖w‖ by linarith)).2
    nlinarith [mul_nonneg hB.le (show 0≤3/4-‖w‖ by linarith)]
  have hSmall (w : ℂ) (hw : w∈closedBall z (1/12)) : ‖w‖≤3/4 := by
    calc
      ‖w‖ ≤ dist w z+‖z‖ := by
        simpa only [dist_zero_right] using dist_triangle w z (0:ℂ)
      _ ≤ 3/4 := by linarith [mem_closedBall.mp hw]
  have hSub : closedBall z (1/12) ⊆ ball 0 (5/6) :=
    fun w hw => mem_ball_zero_iff.mpr (by linarith [hSmall w hw])
  have hD : DiffContOnCl ℂ H (ball z (1/12)) := by
    refine ⟨hd.mono (ball_subset_closedBall.trans hSub),?_⟩
    exact hd.continuousOn.mono (closure_ball_subset_closedBall.trans hSub)
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/12) hD
    (fun w hw => hBound w (hSmall w (sphere_subset_closedBall hw)))
  have hzR : z∈ball (0:ℂ) (5/6) := mem_ball_zero_iff.mpr (by linarith)
  rw [← (hH z hzR).1.deriv]
  exact hC.trans_eq (by ring)

end
end Patience.Sharp
end
