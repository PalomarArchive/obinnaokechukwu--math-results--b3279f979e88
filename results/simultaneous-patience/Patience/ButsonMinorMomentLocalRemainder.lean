module
public import Patience.ButsonMinorMomentLocalDeflation
public import Patience.ButsonMinorMomentBlaschkeProduct
public import Patience.ButsonMinorMomentLocalLog
public import Mathlib.Tactic.Linarith

/-! Montgomery–Vaughan Lemma 6.3 at the radius pair of Lemma 11.1.
The actual zeros in the closed disk, with their divisor multiplicities,
are used in the local logarithmic-derivative approximation. -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter Function Metric Set
open scoped Topology
noncomputable section

theorem source_local_logDeriv_remainder {f : ℂ → ℂ} {M : ℝ} (hM : 1≤M)
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) 1)) (hf0 : f 0≠0)
    (hfM : ∀ z∈closedBall (0:ℂ) 1, ‖f z‖≤M)
    (hB : 0<Real.log (M/‖f 0‖)) {z : ℂ} (hz : ‖z‖≤2/3) (hfz : f z≠0) :
    let U := closedBall (0:ℂ) (5/6)
    let d := MeromorphicOn.divisor f U
    let S := (d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))).toFinset
    ‖logDeriv f z - ∑ w∈S, (d w:ℂ)*(z-w)⁻¹‖ ≤
      (216 + 6/Real.log (6/5))*Real.log (M/‖f 0‖) := by
  classical
  let R : ℝ := 5/6
  let U := closedBall (0:ℂ) R
  let d := MeromorphicOn.divisor f U
  let hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) R)
  let S := hFin.toFinset
  let m (w : ℂ) := (d w).toNat
  let B := Real.log (M/‖f 0‖)
  let P (w : ℂ) := ∏ ρ∈S, (w-ρ)^m ρ
  let N := sourceBlaschkeProduct R S m
  have hR : 0<R := by norm_num [R]
  have hU0 : (0:ℂ)∈U := mem_closedBall_self hR.le
  have hU : U⊆closedBall (0:ℂ) 1 := closedBall_subset_closedBall (by norm_num [R])
  have hfU := hf.mono hU
  obtain ⟨g,hg,hg0,hE⟩ := source_local_deflation hR hfU hf0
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
  have hd0 : d 0=0 := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfU hU0,
      (hfU 0 hU0).analyticOrderAt_eq_zero.mpr hf0]
    rfl
  have hS (w : ℂ) (hw : w∈S) : w≠0 ∧ ‖w‖≤R := by
    have hds : w∈d.support := hFin.mem_toFinset.mp hw
    refine ⟨fun he => hds (he ▸ hd0),?_⟩
    exact mem_closedBall_zero_iff.mp (d.supportWithinDomain hds)
  have hzR : z∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (by norm_num [R]; linarith)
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
  let G (w : ℂ) := N w*g w
  have hNd := sourceBlaschkeProduct_differentiable R S m
  have hGd : DifferentiableOn ℂ G U := hNd.differentiableOn.mul hg.differentiableOn
  have hNonzero (w : ℂ) (hw : w∈ball (0:ℂ) R) : G w≠0 :=
    mul_ne_zero (sourceBlaschkeProduct_ne_zero hR m (fun v hv => (hS v hv).2)
      (mem_ball_zero_iff.mp hw)) (hg0 w (ball_subset_closedBall hw))
  have hGM (w : ℂ) (hw : w∈U) : ‖G w‖≤M := by
    have hDC : DiffContOnCl ℂ G (ball 0 R) :=
      ⟨hGd.mono ball_subset_closedBall,hGd.continuousOn.mono closure_ball_subset_closedBall⟩
    have hCenter : w∈closure (ball (0:ℂ) R) := by rwa [closure_ball _ hR.ne']
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hDC ?_ hCenter
    intro v hv
    have hvS := frontier_ball_subset_sphere hv
    have hvU : v∈U := sphere_subset_closedBall hvS
    have hvR := mem_sphere_zero_iff_norm.mp hvS
    rw [show G v=N v*g v from rfl,norm_mul,sourceBlaschkeProduct_boundary hR S m hvR,← norm_mul]
    change ‖P v*g v‖≤M
    rw [← (show f v=P v*g v from hE hvU)]
    exact hfM v (hU hvU)
  have hG0 : ‖f 0‖≤‖G 0‖ := by
    rw [hE hU0,show G 0=N 0*g 0 from rfl,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (sourceBlaschkeProduct_center_norm hR m (fun w hw => (hS w hw).2)) (norm_nonneg _)
  have hlog (w : ℂ) (hw : w∈ball (0:ℂ) R) : Real.log ‖G w‖-Real.log ‖G 0‖≤B := by
    unfold B
    rw [Real.log_div (by linarith : M≠0) (norm_ne_zero_iff.mpr hf0)]
    exact sub_le_sub (Real.log_le_log (norm_pos_iff.mpr (hNonzero w hw))
      (hGM w (ball_subset_closedBall hw))) (Real.log_le_log (norm_pos_iff.mpr hf0) hG0)
  have hgB := source_logDeriv_disk_deflated hB (hGd.mono ball_subset_closedBall) hNonzero hlog hz
  have hPF : logDeriv f z = (∑ w∈S, (m w:ℂ)*(z-w)⁻¹)+logDeriv g z := by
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
    intro w hw
    rw [logDeriv_fun_pow (f:=fun v : ℂ => v-w) (by fun_prop)]
    have hD : HasDerivAt (fun v : ℂ => v-w) 1 z := (hasDerivAt_id z).sub_const w
    rw [logDeriv_apply,hD.deriv,one_div]
  let T := ∑ w∈S, (m w:ℂ)*(z-(R:ℂ)^2/(star w))⁻¹
  have hGN : logDeriv G z = T+logDeriv g z := by
    change logDeriv (fun w => N w*g w) z = _
    rw [logDeriv_fun_mul _ (sourceBlaschkeProduct_ne_zero hR m (fun w hw => (hS w hw).2)
      (mem_ball_zero_iff.mp hzR)) (hg0 z hzU) hNd.differentiableAt (hg z hzU).differentiableAt,
      sourceBlaschkeProduct_logDeriv hR m hS (mem_ball_zero_iff.mp hzR)]
  have hJ : (∑ w∈S, (m w:ℝ))≤B/Real.log (6/5) := by
    have hfa : AnalyticOnNhd ℂ f (closedBall (0:ℂ) |(1:ℝ)|) := by simpa only [abs_one] using hf
    have h := hfa.sum_divisor_le (r:=R) (R:=1) (by norm_num [R]) (by norm_num [R]) hM hf0
      (by intro w hw; exact hfM w (sphere_subset_closedBall (by simpa using hw)))
    rw [abs_of_pos hR] at h
    have h' : (∑ᶠ w, (d w:ℤ)) ≤ B/Real.log (6/5) := by
      simpa only [R,B,show (1:ℝ)/(5/6)=6/5 by norm_num] using h
    rw [finsum_eq_sum_of_support_subset _ (s:=S) (fun w hw => hFin.mem_toFinset.mpr hw)] at h'
    simpa only [Int.cast_sum,← hm,Int.cast_natCast] using h'
  have hT : ‖T‖≤6*(B/Real.log (6/5)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ w∈S, (m w:ℝ)*6 := by
        apply Finset.sum_le_sum
        intro w hw
        rw [norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          ((source_blaschke_reflection_inv_norm_le hR.le
            (show (2:ℝ)/3<R by norm_num [R]) hz (hS w hw).1 (hS w hw).2).trans_eq
            (by norm_num [R])) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul, mul_comm _ 6]; gcongr
  change ‖logDeriv f z - (∑ w∈S, (d w:ℂ)*(z-w)⁻¹)‖≤(216+6/Real.log (6/5))*B
  simp_rw [← hm,Int.cast_natCast]
  rw [hPF,add_sub_cancel_left,← show logDeriv G z-T=logDeriv g z by rw [hGN]; ring]
  exact (norm_sub_le _ _).trans ((add_le_add hgB hT).trans_eq (by ring))

end
end Patience.Sharp
end
