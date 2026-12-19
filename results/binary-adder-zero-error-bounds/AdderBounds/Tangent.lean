module

public import AdderBounds.Boundary

@[expose] public section
/-! # All interior supporting lines for the sharp binary score -/
noncomputable section
open Real Set
namespace AdderBounds.Spin
variable {d u v x : ℝ}

theorem L_pos (hu : u ∈ Ioo 0 1) : 0 < L u := hu.1.trans_le (le_L hu.1.le hu.2)

private theorem R_ge (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : 1 ≤ R d u := by
  have h := D_pos (abs_small hd) (abs_small hu) 0
  have e : D d u 0 ≤ 1 := by
    have hh := D_alt (abs_small hd) (abs_small hu) 0
    have hg := gap (abs_small hu)
    nlinarith only [h,hh,mul_nonneg (sq_nonneg d) hg.le]
  rw [R,le_div_iff₀ (by positivity)]
  linarith

private theorem gap_deriv (hd : d ∈ Ioo 0 1) (hx : |x| < 1) (m : ℝ) :
    HasDerivAt (fun t => W d t - m * L t) ((R d x-m)*(1/(1-x^2))) x := by
  refine ((W_deriv hd hx).fun_sub ((L_deriv hx).const_mul m)).congr_deriv ?_
  ring

private theorem W_lower (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) :
    R d u * L u ≤ W d u := by
  have hh (x : ℝ) (hx : x ∈ Icc 0 u) : |x| < 1 := by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans_lt hu.2
  have h : W d 0 - R d u * L 0 ≤ W d u - R d u * L u := by
    refine increasing (f:=fun x => W d x - R d u * L x) hu.1.le
      (fun x hx => (gap_deriv hd (hh x hx) _).continuousAt.continuousWithinAt) ?_
    intro x h₁ h₂
    have hx := hh x ⟨h₁.le,h₂.le⟩
    exact ⟨_,gap_deriv hd hx _,mul_nonneg (sub_nonneg.mpr (R_anti hd h₁.le h₂.le hu.2))
      (div_pos one_pos (gap hx)).le⟩
  have hz : W d 0 = 0 := by simp [W]
  rw [hz,L_zero,mul_zero,sub_zero,sub_nonneg] at h
  exact h

theorem line_nonneg (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : 0 ≤ line d u := by
  rw [line,sub_nonneg,le_div_iff₀ (L_pos hu)]
  exact (mul_le_mul_of_nonneg_right (R_ge hd hu) (L_pos hu).le).trans (W_lower hd hu)

theorem line_anti (hd : d ∈ Ioo 0 1) (hu : 0 < u) (h : u ≤ v) (hv : v < 1) :
    line d v ≤ line d u := by
  have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu,h.trans_lt hv⟩
  have hh (x : ℝ) (hx : x ∈ Icc u v) : |x| < 1 :=
    abs_small ⟨hu.trans_le hx.1,hx.2.trans_lt hv⟩
  let m := W d u / L u
  have hm : R d u ≤ m := (le_div_iff₀ (L_pos hu')).mpr (W_lower hd hu')
  have h₀ : W d v - m * L v ≤ W d u - m * L u := by
    refine decreasing (f:=fun x => W d x - m * L x) h
      (fun x hx => (gap_deriv hd (hh x hx) _).continuousAt.continuousWithinAt) ?_
    intro x h₁ h₂
    have hx := hh x ⟨h₁.le,h₂.le⟩
    exact ⟨_,gap_deriv hd hx _,mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((R_anti hd hu.le h₁.le (h₂.trans hv)).trans hm))
      (div_pos one_pos (gap hx)).le⟩
  have he : m * L u = W d u := div_mul_cancel₀ _ (L_pos hu').ne'
  rw [he,sub_self,sub_nonpos] at h₀
  exact sub_le_sub_right ((div_le_iff₀ (L_pos ⟨hu.trans_le h,hv⟩)).mpr h₀) _

@[fun_prop] theorem boundary_cont (d : ℝ) : Continuous (fun x => gain d x 0) := by
  simp_rw [boundary]
  unfold c D
  fun_prop (disch:=intro x; positivity)

private theorem gap_slope (hd : d ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (a : ℝ) :
    HasDerivAt (fun t => gain d t 0 - a * E t) ((a-line d x)*L x) x := by
  refine ((boundary_deriv hd (abs_small hx)).fun_sub
    ((E_deriv (abs_small hx)).const_mul a)).congr_deriv ?_
  have h := L_pos hx
  unfold line
  field_simp
  ring

theorem boundary_tangent (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) (hv : v ∈ Icc 0 1) :
    gain d u 0 + line d u * (E v - E u) ≤ gain d v 0 := by
  let f (x : ℝ) := gain d x 0 - line d u * E x
  have hc : Continuous f := (boundary_cont d).sub (continuous_const.mul E_cont)
  have h : f u ≤ f v := by
    rcases le_total u v with he|he
    · refine increasing he hc.continuousOn ?_
      intro x ha hb
      have hx : x ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans ha,hb.trans_le hv.2⟩
      exact ⟨_,gap_slope hd hx _,mul_nonneg
        (sub_nonneg.mpr (line_anti hd hu.1 ha.le hx.2)) (L_pos hx).le⟩
    · refine decreasing he hc.continuousOn ?_
      intro x ha hb
      have hx : x ∈ Ioo (0:ℝ) 1 := ⟨hv.1.trans_lt ha,hb.trans hu.2⟩
      exact ⟨_,gap_slope hd hx _,mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (line_anti hd hx.1 hb.le hu.2)) (L_pos hx).le⟩
  unfold f at h
  linarith only [h]

theorem combine_mem {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : combine x y ∈ Icc (0:ℝ) 1 :=
  ⟨sqrt_nonneg _,by nlinarith only [preserve hx hy,mul_nonneg (closed_gap hx) (closed_gap hy)]⟩

theorem supporting (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    gain d u 0 + line d u * (E x + E y - log 2 - E u) ≤ gain d x y := by
  refine le_trans ?_ ((boundary_tangent hd hu (combine_mem hx hy)).trans
    (gain_compare ⟨hd.1.le,hd.2⟩ hx hy))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by linarith only [entropy_compare hx hy]) (line_nonneg hd hu))

end AdderBounds.Spin
