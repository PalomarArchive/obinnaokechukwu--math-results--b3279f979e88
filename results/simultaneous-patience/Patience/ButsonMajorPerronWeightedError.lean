module
public import Patience.ButsonMajorPerronWeighted
public import Patience.ButsonMajorPerronCommonContour

/-! # Actual degree-one wave versus the retained weighted contour

Propagation of the fixed-anchor error through the exact Abel
identity, with its genuine finite interval length and both boundary
terms. This is the approximation entering the weighted evaluation
in Drappeau–Shao, Proposition 4.5.
-/

@[expose] public section
namespace Patience.Sharp
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

/-- Exact quantitative Abel propagation, no cancellation premise. -/
theorem smoothPerronWeightedContour_wave_error {r x y a H δ E : ℝ}
    (hr : 0<r) (hrx : r≤x) (ha : 0<a) (hH : 0≤H)
    (hpoint : ∀ t ∈ Icc r x,
      ‖smoothPerronContour t y a H-(friableCountReal t y:ℂ)‖≤E) :
    ‖smoothCircleWave ⌊x⌋₊ y δ-smoothCircleWave ⌊r⌋₊ y δ-
      smoothPerronWeightedContour r x y a H δ‖ ≤ (2+2*π*|δ| *(x-r))*E := by
  classical
  let w (t : ℝ) := smoothCircleChar (δ*t)
  let w' (t : ℝ) := (2*(π:ℂ)*Complex.I*(δ:ℂ))*w t
  let P (t : ℝ) := (friableCountReal t y:ℂ)
  let G (t : ℝ) := smoothPerronContour t y a H
  let F (t : ℝ) := P t-G t
  have hw : Continuous w := by unfold w smoothCircleChar; fun_prop
  have hw' : Continuous w' := continuous_const.mul hw
  have hwN (t : ℝ) : ‖w t‖=1 := by
    simp [w,smoothCircleChar,Complex.norm_exp,Complex.mul_re]
  have hw'N (t : ℝ) : ‖w' t‖=2*π*|δ| := by
    unfold w'
    simp only [norm_mul,hwN,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos pi_pos,show ‖(2:ℂ)‖=2 by norm_num]
  have hP : IntervalIntegrable (fun t => w' t*P t) volume r x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hrx]
    have hPrefix : ∀ t : ℝ, P t =
        ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, if 0<n ∧ ∀ p : ℕ, p.Prime → p∣n → (p:ℝ)≤y then (1:ℂ) else 0 := by
      intro t
      unfold P friableCountReal
      rw [← Finset.sum_filter]
      have hEq : (Finset.Icc 0 ⌊t⌋₊).filter
          (fun n => 0<n ∧ ∀ p : ℕ, p.Prime → p∣n → (p:ℝ)≤y) = friables ⌊t⌋₊ y := by
        ext n
        simp only [Finset.mem_filter,Finset.mem_Icc,zero_le,true_and,mem_friables_iff]
      rw [hEq]
      simp
    simp_rw [hPrefix]
    exact integrableOn_mul_sum_Icc _ hr.le hw'.continuousOn.integrableOn_Icc
  have hG : IntervalIntegrable (fun t => w' t*G t) volume r x :=
    smoothPerronContour_intervalIntegrable_mul hr hrx ha hw'
  have hF (t : ℝ) (ht : t∈Icc r x) : ‖F t‖≤E := by
    simpa only [F,P,G,norm_sub_rev] using hpoint t ht
  have hEdge (t : ℝ) (ht : t∈Icc r x) : ‖w t*F t‖≤E := by
    rw [norm_mul,hwN,one_mul]
    exact hF t ht
  have hInteg : ‖∫ t in r..x, w' t*F t‖≤(2*π*|δ| *E)*(x-r) := by
    have hB (t : ℝ) (ht : t∈uIoc r x) : ‖w' t*F t‖≤2*π*|δ| *E := by
      rw [norm_mul,hw'N]
      rw [uIoc_of_le hrx] at ht
      exact mul_le_mul_of_nonneg_left (hF t (Ioc_subset_Icc_self ht)) (by positivity)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hrx)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hB
  have hA := smoothCircleWave_sub_abel (y:=y) (δ:=δ) hr.le hrx
  have hB := smoothPerronWeightedContour_eq_abel (y:=y) (δ:=δ) hr hrx ha hH
  rw [hA,hB]
  change ‖(w x*P x-w r*P r-∫ t in r..x,w' t*P t)-
    (w x*G x-w r*G r-∫ t in r..x,w' t*G t)‖≤_
  have hI : (∫ t in r..x,w' t*F t)=(∫ t in r..x,w' t*P t)-(∫ t in r..x,w' t*G t) := by
    simp_rw [F,mul_sub]
    exact intervalIntegral.integral_sub hP hG
  have he : (w x*P x-w r*P r-∫ t in r..x,w' t*P t)-
      (w x*G x-w r*G r-∫ t in r..x,w' t*G t) =
        w x*F x-w r*F r-∫ t in r..x,w' t*F t := by
    rw [hI]
    unfold F
    ring
  rw [he]
  calc
    _ ≤ ‖w x*F x-w r*F r‖+‖∫ t in r..x,w' t*F t‖ := norm_sub_le _ _
    _ ≤ (‖w x*F x‖+‖w r*F r‖)+(2*π*|δ| *E)*(x-r) :=
      add_le_add (norm_sub_le _ _) hInteg
    _ ≤ (E+E)+(2*π*|δ| *E)*(x-r) :=
      add_le_add_left (add_le_add (hEdge x ⟨hrx,le_rfl⟩) (hEdge r ⟨le_rfl,hrx⟩)) _
    _ = _ := by ring

/-- Actual degree-one friable wave difference versus the weighted
contour, with arbitrary fixed power saving before multiplication by
the genuine frequency factor. -/
theorem smoothPerronWeightedContour_polylog_wave_error {κ A : ℕ}
    (hκ : 4*(A+1)≤κ) (hκ₈ : 8≤κ) {δ₀ : ℝ} (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r x δ : ℝ, (N:ℝ)^δ₀≤r → r≤x → x≤N →
        let y := saddleCutoff κ N
        let a := smoothSaddle x y
        ‖smoothCircleWave ⌊x⌋₊ y δ-smoothCircleWave ⌊r⌋₊ y δ-
          smoothPerronWeightedContour r x y a (log y)⁻¹ δ‖ ≤
          (2+2*π*|δ| *(x-r))*(C*friableCountReal x y/(log (N:ℝ))^A) := by
  obtain ⟨C,hC,hE⟩ := smoothPerronContour_polylog_common hκ hκ₈ hδ₀ hδ₁
  refine ⟨C,hC,?_⟩
  filter_upwards [hE,saddleCutoff_admissible (by omega : 0<κ),eventually_ge_atTop (2:ℕ)]
    with N hN hy hN₂ r x δ hr₁ hr₂ hx
  have hN₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hr : 1<r := (one_lt_rpow hN₁ hδ₀).trans_le hr₁
  let y := saddleCutoff κ N
  let a := smoothSaddle x y
  have ha : 0<a := (smoothSaddle_spec (hr.trans_le hr₂) hy.1).1
  have hlog : 0<log (N:ℝ) := log_pos hN₁
  have hΨ : 0≤friableCountReal x y := by unfold friableCountReal; positivity
  apply smoothPerronWeightedContour_wave_error (zero_lt_one.trans hr) hr₂ ha
    (inv_nonneg.mpr (log_nonneg (by linarith [hy.1])))
  intro t ht
  have ht₀ : 0<t := (zero_lt_one.trans hr).trans_le ht.1
  have hx₀ : 0<x := ht₀.trans_le ht.2
  have hratio : (t/x)^a≤1 := rpow_le_one (div_nonneg ht₀.le hx₀.le)
    ((div_le_one (zero_lt_one.trans (hr.trans_le hr₂))).mpr ht.2) ha.le
  refine (hN x t (hr₁.trans ht.1) ht.2 hx).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC.le hratio) hΨ) (by positivity)

end
end Patience.Sharp
