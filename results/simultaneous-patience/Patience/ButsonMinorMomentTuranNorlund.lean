module
public import Patience.ButsonMinorMomentTuranDividedDifference
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Finite-radius form of Nörlund's source circle formula, Sós–Turán (1955), (8.3). -/

@[expose] public section
namespace Patience.Sharp
open Complex Polynomial Set Finset Metric
noncomputable section

variable {ι : Type*} [DecidableEq ι]

private theorem analyticAt_inv_node {a z : ℂ} (h : z ≠ a) :
    AnalyticAt ℂ (fun w : ℂ => (w-a)⁻¹) z :=
  (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)

private theorem norm_of_mem_sphere_zero {w : ℂ} {a : ℝ} (h : w ∈ sphere 0 a) :
    ‖w‖ = a := by simpa [mem_sphere, dist_zero_right] using h

/-- Exactly the sum of the exterior nodes' residues between the
inner and outer circles. Only analyticity on the actual annulus is required. -/
theorem source_divided_difference_circle_gap {S : Finset ι} {v : ι → ℂ}
    (hS : S.Nonempty) (hInj : Set.InjOn v S) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hn : ∀ i∈S, r < ‖v i‖ ∧ ‖v i‖ < R)
    (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (closedBall 0 R \ ball 0 r)) :
    (∮ w in C(0,R), F w/(∏ i∈S, (w-v i))) -
    (∮ w in C(0,r), F w/(∏ i∈S, (w-v i))) =
      (2*↑Real.pi*I:ℂ)*(∑ i∈S, Lagrange.nodalWeight S v i * F (v i)) := by
  let g : ℂ → ℂ := fun w => ∑ i∈S, Lagrange.nodalWeight S v i*dslope F (v i) w
  let p : ι → ℂ → ℂ := fun i w => (Lagrange.nodalWeight S v i * F (v i))*(w-v i)⁻¹
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R \ ball 0 r) :=
    source_divided_difference_regular hF
  have hgs : (∮ w in C(0,R), g w) = ∮ w in C(0,r), g w := by
    apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR
      (s := ∅) Set.countable_empty hg.continuousOn
    intro z hz
    exact (hg z ⟨ball_subset_closedBall hz.1.1,
      fun hz' => hz.1.2 (ball_subset_closedBall hz')⟩).differentiableAt
  have hexpand (a : ℝ) (ha : 0 ≤ a) (hab : r ≤ a ∧ a ≤ R)
      (hna : ∀ i ∈ S, ‖v i‖ ≠ a) :
      (∮ w in C(0,a), F w/(∏ i∈S, (w-v i))) =
        (∑ i∈S, ∮ w in C(0,a), p i w) + ∮ w in C(0,a), g w := by
    have hs (w : ℂ) (hw : w ∈ sphere 0 a) (i : ι) (hi : i ∈ S) : w ≠ v i := by
      intro eq
      exact hna i hi (eq ▸ norm_of_mem_sphere_zero hw)
    have hp' (i : ι) (hi : i ∈ S) : ContinuousOn (p i) (sphere 0 a) := by
      intro w hw
      exact ((analyticAt_const (v := Lagrange.nodalWeight S v i*F (v i))).mul
        (analyticAt_inv_node (hs w hw i hi))).continuousAt.continuousWithinAt
    have hp (i : ι) (hi : i ∈ S) : CircleIntegrable (p i) 0 a :=
      (hp' i hi).circleIntegrable ha
    have hgc : ContinuousOn g (sphere 0 a) := hg.continuousOn.mono (by
      intro w hw
      rw [mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, norm_of_mem_sphere_zero hw]
      exact ⟨hab.2, not_lt.mpr hab.1⟩)
    rw [circleIntegral.integral_congr ha (g := fun w => (∑ i∈S, p i w) + g w)
           (fun w hw => source_divided_difference_pole_split hS hInj F (hs w hw))]
    rw [circleIntegral.integral_add _ (hgc.circleIntegrable ha),
        circleIntegral.integral_fun_sum hp]
    have hh := CircleIntegrable.sum S hp
    change CircleIntegrable (∑ i ∈ S, p i) 0 a at hh
    rw [show (fun z => ∑ i ∈ S, p i z) = (∑ i ∈ S, p i) from
      funext (fun z => (Finset.sum_apply z S p).symm)]
    exact hh
  have hsmall (i : ι) (hi : i ∈ S) : (∮ w in C(0,r), p i w) = 0 := by
    have hh : AnalyticOnNhd ℂ (p i) (closedBall 0 r) := by
      intro w hw
      have hne : w ≠ v i := by
        intro eq
        have hw' : ‖w‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw
        rw [eq] at hw'
        exact (not_le.mpr (hn i hi).1) hw'
      exact (analyticAt_const (v := Lagrange.nodalWeight S v i*F (v i))).mul
        (analyticAt_inv_node hne)
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      (s := ∅) Set.countable_empty hh.continuousOn
    intro z hz
    exact (hh z (ball_subset_closedBall hz.1)).differentiableAt
  have hlarge (i : ι) (hi : i ∈ S) : (∮ w in C(0,R), p i w) =
      (Lagrange.nodalWeight S v i*F (v i))*(2*↑Real.pi*I:ℂ) := by
    simp only [p, circleIntegral.integral_const_mul]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (by
      simpa [mem_ball, dist_zero_right] using (hn i hi).2)]
  rw [hexpand R (hr.le.trans hrR) ⟨hrR, le_rfl⟩ (fun i hi => ne_of_lt (hn i hi).2),
      hexpand r hr.le ⟨le_rfl, hrR⟩ (fun i hi => ne_of_gt (hn i hi).1),
      sum_congr rfl (fun i hi => hlarge i hi),
      sum_congr rfl (fun i hi => hsmall i hi), sum_const_zero, zero_add, hgs,
      add_sub_cancel_right, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Nörlund's circle representation. For the source rational function
the explicit decay premise is proved below, not postulated. -/
private theorem source_divided_difference_circle_limit {S : Finset ι} {v : ι → ℂ}
    (hS : S.Nonempty) (hInj : Set.InjOn v S) {r : ℝ}
    (hr : 0 < r) (hn : ∀ i∈S, r < ‖v i‖ ∧ ‖v i‖ ≤ 1)
    (F : ℂ → ℂ) (hF : AnalyticOnNhd ℂ F {w | r ≤ ‖w‖})
    {B : ℝ} (hB : ∀ R ≥ 2, ∀ w ∈ sphere 0 R,
      ‖F w/(∏ i∈S, (w-v i))‖ ≤ B/R^2) :
    (∮ w in C(0,r), F w/(∏ i∈S, (w-v i))) =
      -(2*↑Real.pi*I:ℂ)*(∑ i∈S, Lagrange.nodalWeight S v i * F (v i)) := by
  let J (R : ℝ) : ℂ := ∮ w in C(0,R), F w/(∏ i∈S, (w-v i))
  let c : ℂ := (2*↑Real.pi*I:ℂ)*(∑ i∈S, Lagrange.nodalWeight S v i * F (v i))
  have hr2 : r ≤ 2 := by
    obtain ⟨i,hi⟩ := hS
    linarith [(hn i hi).1, (hn i hi).2]
  have heq : ∀ᶠ R in Filter.atTop, J R = J r + c :=
    (Filter.eventually_ge_atTop (2:ℝ)).mono (fun R hR => by
      have h := source_divided_difference_circle_gap hS hInj hr (hr2.trans hR)
        (fun i hi => ⟨(hn i hi).1, lt_of_le_of_lt (hn i hi).2 (by linarith)⟩)
        F (hF.mono (by
          intro z hz
          have hh : ¬ ‖z‖ < r := by simpa [mem_ball, dist_zero_right] using hz.2
          exact not_lt.mp hh))
      change J R - J r = c at h
      exact sub_eq_iff_eq_add'.mp h)
  have hlim : Filter.Tendsto J Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun R : ℝ => 2*Real.pi*B/R)
    · refine (Filter.eventually_ge_atTop (2:ℝ)).mono fun R hR => ?_
      have h0 : 0 < R := by linarith
      calc
        ‖J R‖ ≤ 2*Real.pi*R*(B/R^2) :=
          circleIntegral.norm_integral_le_of_norm_le_const h0.le (hB R hR)
        _ = 2*Real.pi*B/R := by field_simp
    · exact tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hzero : J r + c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)) hlim
  have h : J r = -c := eq_neg_of_add_eq_zero_left hzero
  simpa [J,c,neg_mul] using h

/-- Actual exterior rational interpolation function from (8.2).
No zeros of its denominator lie on or outside the separating circle. -/
def sourceTuranExterior {κ : Type*} (A : Finset κ) (u : κ → ℂ) (m : ℕ)
    (w : ℂ) : ℂ := (w^(m+1)*(∏ j∈A, (w-u j)))⁻¹

theorem source_turan_norlund {S : Finset ι} {v : ι → ℂ}
    (hS : S.Nonempty) (hInj : Set.InjOn v S) {r : ℝ}
    (hr : 0 < r) (hn : ∀ i∈S, r < ‖v i‖ ∧ ‖v i‖ ≤ 1)
    {κ : Type*} [DecidableEq κ] (A : Finset κ) (u : κ → ℂ)
    (hu : ∀ j∈A, ‖u j‖ < r) (m : ℕ) :
    (∮ w in C(0,r), sourceTuranExterior A u m w/(∏ i∈S, (w-v i))) =
      -(2*↑Real.pi*I:ℂ)*(∑ i∈S, Lagrange.nodalWeight S v i *
        sourceTuranExterior A u m (v i)) := by
  have hr1 : r ≤ 1 := by obtain ⟨i,hi⟩ := hS; exact (hn i hi).1.le.trans (hn i hi).2
  refine source_divided_difference_circle_limit hS hInj hr hn (sourceTuranExterior A u m) ?_ (B := 2) ?_
  · intro w hw
    have hw' : r ≤ ‖w‖ := hw
    have h0 : w ≠ 0 := norm_pos_iff.mp (hr.trans_le hw')
    have hne (j : κ) (hj : j ∈ A) : w ≠ u j :=
      fun hh => (not_le.mpr ((hu j hj).trans_le hw')) (congrArg norm hh ▸ le_rfl)
    have hfin (T : Finset κ) (hT : T ⊆ A) :
        AnalyticAt ℂ (fun z : ℂ => ∏ j∈T, (z-u j)) w := by
      induction T using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (analyticAt_const (v := (1:ℂ)) (x := w))
      | insert j T hj ih =>
        simp only [prod_insert hj]
        exact (analyticAt_id.sub analyticAt_const).mul (ih ((Finset.subset_insert j T).trans hT))
    exact ((analyticAt_id.pow _).mul (hfin A Finset.Subset.rfl)).inv
      (mul_ne_zero (pow_ne_zero _ h0) (Finset.prod_ne_zero_iff.mpr
        (fun j hj => sub_ne_zero.mpr (hne j hj))))
  · intro R hR w hw
    have hw' : ‖w‖ = R := norm_of_mem_sphere_zero hw
    have hd (z : ℂ) (hz : ‖z‖ ≤ 1) : R/2 ≤ ‖w-z‖ := by
      have ht := norm_sub_norm_le w z
      linarith
    have hA : 1 ≤ ∏ j∈A, ‖w-u j‖ := by
      rw [← Finset.prod_const_one]
      apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
      intro j hj
      have hh := hd (u j) ((hu j hj).le.trans hr1)
      linarith
    obtain ⟨i,hi⟩ := hS
    have hT : 1 ≤ ∏ j∈S.erase i, ‖w-v j‖ := by
      rw [← Finset.prod_const_one]
      apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
      intro j hj
      have hh := hd (v j) (hn j (Finset.mem_of_mem_erase hj)).2
      linarith
    have hSprod : R/2 ≤ ∏ j∈S, ‖w-v j‖ := by
      rw [← Finset.prod_erase_mul _ _ hi]
      exact (hd (v i) (hn i hi).2).trans
        (le_mul_of_one_le_left (norm_nonneg _) hT)
    have hpow : R ≤ R^(m+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by linarith : 0≤R) (one_le_pow₀ (by linarith))
    have hprod : R^2/2 ≤ (R^(m+1)*(∏ j∈A, ‖w-u j‖))*(∏ i∈S, ‖w-v i‖) := by
      have hr0 : 0 ≤ R := by linarith
      have hp0 : 0 ≤ R^(m+1) := pow_nonneg hr0 _
      have hleft := hpow.trans (le_mul_of_one_le_right hp0 hA)
      calc
        R^2/2 = R*(R/2) := by ring
        _ ≤ _ := mul_le_mul hleft hSprod (by linarith) (hr0.trans hleft)
    simp only [sourceTuranExterior, norm_div, norm_inv, norm_mul, norm_pow, norm_prod, hw']
    rw [div_eq_mul_inv, ← one_div, ← one_div, one_div_mul_one_div, one_div]
    have hh := inv_anti₀ (by positivity : 0 < R^2/2) hprod
    have hh' : (R^2/2)⁻¹ = 2/R^2 := by field_simp
    simpa only [hh'] using hh

end
end Patience.Sharp
end
