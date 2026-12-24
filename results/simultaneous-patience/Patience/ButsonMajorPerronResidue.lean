module
public import Patience.ButsonMajorPerronScalarRight
public import Mathlib.Analysis.Calculus.DSlope

/-! # The actual Perron residue on a symmetric rectangle -/

@[expose] public section
namespace Patience.Sharp
open Real Set MeasureTheory
open scoped Interval
noncomputable section

/-- Counterclockwise contour on the box with corners ±a±iT. -/
def smoothPerronBoxIntegral (a T : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in -a..a, f (smoothPerronLine x (-T))) -
  (∫ x in -a..a, f (smoothPerronLine x T)) +
  Complex.I * (∫ t in -T..T, f (smoothPerronLine a t)) -
  Complex.I * (∫ t in -T..T, f (smoothPerronLine (-a) t))

private theorem line_re (a t : ℝ) : (smoothPerronLine a t).re=a := by
  simp [smoothPerronLine,Complex.add_re,Complex.mul_re]

private theorem line_im (a t : ℝ) : (smoothPerronLine a t).im=t := by
  simp [smoothPerronLine,Complex.add_im,Complex.mul_im]

private theorem line_ne_0_re {a : ℝ} (ha : a≠0) (t : ℝ) : smoothPerronLine a t≠0 := by
  intro hh
  exact ha (by simpa only [line_re,Complex.zero_re] using congrArg Complex.re hh)

private theorem line_ne_0_im (a : ℝ) {t : ℝ} (ht : t≠0) : smoothPerronLine a t≠0 := by
  intro hh
  exact ht (by simpa only [line_im,Complex.zero_im] using congrArg Complex.im hh)

private theorem recip_horizontal_diff (x : ℝ) {T : ℝ} (hT : 0<T) :
    (smoothPerronLine x (-T))⁻¹ - (smoothPerronLine x T)⁻¹ =
      (2*Complex.I)*(↑(T/(T^2+x^2)):ℂ) := by
  have h₁ := line_ne_0_im x hT.ne'
  have h₂ := line_ne_0_im x (neg_ne_zero.mpr hT.ne')
  have h₃ : (0:ℂ)≠(T:ℂ)^2+(x:ℂ)^2 := by
    exact_mod_cast (show (0:ℝ)≠T^2+x^2 by positivity)
  unfold smoothPerronLine at *
  push_cast at *
  simp only [neg_mul, ← sub_eq_add_neg] at h₂ ⊢
  field_simp [h₁,h₂,Ne.symm h₃]
  ring_nf
  have hI3 : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  rw [hI3]
  ring

private theorem recip_vertical_diff (t : ℝ) {a : ℝ} (ha : 0<a) :
    (smoothPerronLine a t)⁻¹ - (smoothPerronLine (-a) t)⁻¹ =
      (2:ℂ)*(↑(a/(a^2+t^2)):ℂ) := by
  have h₁ := line_ne_0_re ha.ne' t
  have h₂ := line_ne_0_re (neg_ne_zero.mpr ha.ne') t
  have h₃ : (0:ℂ)≠(a:ℂ)^2+(t:ℂ)^2 := by
    exact_mod_cast (show (0:ℝ)≠a^2+t^2 by positivity)
  unfold smoothPerronLine at *
  push_cast at *
  field_simp [h₁,h₂,Ne.symm h₃]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem inverse_perronBoxIntegral {a T : ℝ} (ha : 0<a) (hT : 0<T) :
    smoothPerronBoxIntegral a T (fun s => s⁻¹) = 2*(π:ℂ)*Complex.I := by
  have hH (b : ℝ) (hb : b≠0) : Continuous (fun x : ℝ => (smoothPerronLine x b)⁻¹) :=
    (by unfold smoothPerronLine; fun_prop : Continuous (fun x : ℝ => smoothPerronLine x b)).inv₀
      (fun x => line_ne_0_im x hb)
  have hV (b : ℝ) (hb : b≠0) : Continuous (fun t : ℝ => (smoothPerronLine b t)⁻¹) :=
    (by unfold smoothPerronLine; fun_prop : Continuous (smoothPerronLine b)).inv₀
      (line_ne_0_re hb)
  have HH : (∫ x in -a..a, (smoothPerronLine x (-T))⁻¹) -
      (∫ x in -a..a, (smoothPerronLine x T)⁻¹) =
      (2*Complex.I)*((2*arctan (a/T):ℝ):ℂ) := by
    rw [← intervalIntegral.integral_sub
      ((hH (-T) (neg_ne_zero.mpr hT.ne')).intervalIntegrable _ _)
      ((hH T hT.ne').intervalIntegrable _ _)]
    simp_rw [fun x => recip_horizontal_diff x hT]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,integral_div_sq_add_sq,
      neg_div,arctan_neg,sub_neg_eq_add,← two_mul]
  have HV : (∫ t in -T..T, (smoothPerronLine a t)⁻¹) -
      (∫ t in -T..T, (smoothPerronLine (-a) t)⁻¹) =
      (2:ℂ)*((2*arctan (T/a):ℝ):ℂ) := by
    rw [← intervalIntegral.integral_sub
      ((hV a ha.ne').intervalIntegrable _ _)
      ((hV (-a) (neg_ne_zero.mpr ha.ne')).intervalIntegrable _ _)]
    simp_rw [fun t => recip_vertical_diff t ha]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,integral_div_sq_add_sq,
      neg_div,arctan_neg,sub_neg_eq_add,← two_mul]
  have Hangle : arctan (T/a) + arctan (a/T)=π/2 := by
    have h := arctan_inv_of_pos (div_pos ha hT)
    rw [inv_div] at h
    linarith
  unfold smoothPerronBoxIntegral
  calc
    _ = ((∫ x in -a..a, (smoothPerronLine x (-T))⁻¹) -
      (∫ x in -a..a, (smoothPerronLine x T)⁻¹)) + Complex.I *
      ((∫ t in -T..T, (smoothPerronLine a t)⁻¹) - (∫ t in -T..T, (smoothPerronLine (-a) t)⁻¹)) := by ring
    _ = _ := by
      rw [HH,HV]
      have h : ((arctan (T/a):ℝ):ℂ) + ((arctan (a/T):ℝ):ℂ) = (π:ℂ)/2 := by exact_mod_cast Hangle
      push_cast
      linear_combination 4*Complex.I*h

/-- Exactly one residue at zero for the actual source scalar integrand,
proved by a literal removable singularity and the rectangular integral. -/
theorem smoothPerronBoxIntegral_exp_div {a T : ℝ} (ha : 0<a) (hT : 0<T) (u : ℝ) :
    smoothPerronBoxIntegral a T (fun s => Complex.exp (s*(u:ℂ))/s) =
      2*(π:ℂ)*Complex.I := by
  let g (s : ℂ) := Complex.exp (s*(u:ℂ))
  let A := dslope g 0
  have hA : Differentiable ℂ A := by
    intro s
    have hg : AnalyticAt ℂ g s := by unfold g; fun_prop
    exact (hg.dslope 0).differentiableAt
  have hsplit (s : ℂ) (hs : s≠0) : g s/s = A s+s⁻¹ := by
    unfold A
    rw [dslope_of_ne _ hs,slope,sub_zero]
    simp only [smul_eq_mul, vsub_eq_sub, g,zero_mul,Complex.exp_zero]
    ring
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    A (smoothPerronLine (-a) (-T)) (smoothPerronLine a T) hA.differentiableOn
  simp only [line_re,line_im] at hzero
  have hzero' : smoothPerronBoxIntegral a T A = 0 := by
    simpa only [smoothPerronBoxIntegral,smoothPerronLine,line_re,line_im,smul_eq_mul] using hzero
  have hH (b : ℝ) (hb : b≠0) : Continuous (fun x : ℝ => (smoothPerronLine x b)⁻¹) :=
    (by unfold smoothPerronLine; fun_prop : Continuous (fun x : ℝ => smoothPerronLine x b)).inv₀
      (fun x => line_ne_0_im x hb)
  have hV (b : ℝ) (hb : b≠0) : Continuous (fun t : ℝ => (smoothPerronLine b t)⁻¹) :=
    (by unfold smoothPerronLine; fun_prop : Continuous (smoothPerronLine b)).inv₀
      (line_ne_0_re hb)
  have HH (b : ℝ) (hb : b≠0) :
      (∫ x in -a..a, g (smoothPerronLine x b)/smoothPerronLine x b) =
        (∫ x in -a..a, A (smoothPerronLine x b)) + ∫ x in -a..a, (smoothPerronLine x b)⁻¹ := by
    simp_rw [fun x => hsplit (smoothPerronLine x b) (line_ne_0_im x hb)]
    have hc : Continuous (fun x => A (smoothPerronLine x b)) :=
      hA.continuous.comp (by unfold smoothPerronLine; fun_prop)
    exact intervalIntegral.integral_add (hc.intervalIntegrable _ _) ((hH b hb).intervalIntegrable _ _)
  have HV (b : ℝ) (hb : b≠0) :
      (∫ t in -T..T, g (smoothPerronLine b t)/smoothPerronLine b t) =
        (∫ t in -T..T, A (smoothPerronLine b t)) + ∫ t in -T..T, (smoothPerronLine b t)⁻¹ := by
    simp_rw [fun t => hsplit (smoothPerronLine b t) (line_ne_0_re hb t)]
    have hc : Continuous (fun t => A (smoothPerronLine b t)) :=
      hA.continuous.comp (by unfold smoothPerronLine; fun_prop)
    exact intervalIntegral.integral_add (hc.intervalIntegrable _ _) ((hV b hb).intervalIntegrable _ _)
  change smoothPerronBoxIntegral a T (fun s => g s/s) = _
  unfold smoothPerronBoxIntegral at *
  rw [HH _ hT.ne',HH _ (neg_ne_zero.mpr hT.ne'),HV _ ha.ne',HV _ (neg_ne_zero.mpr ha.ne')]
  have hi := inverse_perronBoxIntegral ha hT
  unfold smoothPerronBoxIntegral at hi
  linear_combination hzero' + hi

end
end Patience.Sharp
