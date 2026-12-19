module

public import AdderBounds.Equilibrium

@[expose] public section
/-! # The symmetric gain falls when the spin variance product is preserved
and one marginal is made fair. -/
noncomputable section
open Real Set
namespace AdderBounds.Spin
variable {u v d : ℝ}

private theorem d_cell (u v k : ℝ) : HasDerivAt (cell u v) (1/4) k :=
  ((hasDerivAt_id' k).const_add (1+u+v)).div_const 4

private theorem entropy_rise (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1) :
    HasDerivAt (H u v) (-L d / 2) (c d u v) := by
  let k := c d u v
  obtain ⟨ha,hb,hc,he⟩ := cells (show good u v k from interior hd hu hv)
  have d₁ := (hasDerivAt_negMulLog ha.ne').comp k (d_cell u v k)
  have d₂ := ((hasDerivAt_negMulLog hb.ne').comp (-k) (d_cell u (-v) (-k))).comp k
    (hasDerivAt_id' k).neg
  have d₃ := ((hasDerivAt_negMulLog hc.ne').comp (-k) (d_cell (-u) v (-k))).comp k
    (hasDerivAt_id' k).neg
  have d₄ := (hasDerivAt_negMulLog he.ne').comp k (d_cell (-u) (-v) k)
  refine (((d₁.fun_add d₂).fun_add d₃).fun_add d₄).congr_deriv ?_
  unfold k
  linarith only [stationary_log hd hu hv]

theorem opt_deriv (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1) :
    HasDerivAt (fun x => opt x u v) (c d u v / (2*(1-d^2))) d := by
  have hc : DifferentiableAt ℝ (fun x => c x u v) d := by
    have h₀ := (rad_pos hd hu v).ne'
    have h₁ := (add_pos one_pos (D_pos hd hu v)).ne'
    unfold D at h₁
    unfold c D
    fun_prop (disch:=assumption)
  have hf := hc.hasDerivAt
  refine (((entropy_rise hd hu hv).comp d hf).fun_add
    (((L_deriv hd).div_const 2).fun_mul hf)).congr_deriv ?_
  rw [div_mul_eq_div_div]
  ring

theorem gain_deriv (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1) :
    HasDerivAt (fun x => gain x u v) ((c d u v-c (-d) u v)/(4*(1-d^2))) d := by
  have h₁ := opt_deriv hd hu hv
  have h₂ := (opt_deriv (d:=-d) (by simpa) hu hv).comp d (hasDerivAt_id' d).neg
  refine (((((h₁.fun_add h₂).div_const 2).sub_const (E u)).sub_const (E v))).congr_deriv ?_
  simp only [neg_sq,div_mul_eq_div_div]
  ring

private theorem radical_pair {a b k p q r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : a+b = 2) (hk : 0 ≤ k)
    (hp : p^2 = a^2-k) (hq : q^2 = b^2-k) (hr : r^2 = 1-k) (hr₀ : 0 ≤ r) :
    p+q ≤ r+r := by
  have h₀ : 0 ≤ a*b-k := by
    rcases le_total a b with h|h
    · nlinarith only [hp,sq_nonneg p,mul_le_mul_of_nonneg_left h ha.le]
    · nlinarith only [hq,sq_nonneg q,mul_le_mul_of_nonneg_right h hb.le]
  have h₁ : (p*q)^2 ≤ (a*b-k)^2 := by
    rw [mul_pow,hp,hq]
    linarith only [mul_nonneg hk (sq_nonneg (a-b))]
  have h₂ : p*q ≤ a*b-k := by nlinarith only [h₁,h₀]
  have h₃ : (p+q)^2 ≤ (r+r)^2 := by
    linarith only [hp,hq,hr,h₂,congrArg (fun z => z^2) hs]
  nlinarith only [h₃,hr₀]

theorem rad_sum (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1) :
    D d u v + D (-d) u v ≤ D d (combine u v) 0 + D (-d) (combine u v) 0 := by
  have he : D (-d) (combine u v) 0 = D d (combine u v) 0 := by simp [D]
  rw [he]
  have ht : |d*u*v| < 1 := uv_small (uv_small hd hu) hv
  refine radical_pair (a:=1-d*u*v) (b:=1+d*u*v) (k:=d^2*(1-u^2)*(1-v^2))
    (by linarith [(abs_lt.mp ht).2]) (by linarith [(abs_lt.mp ht).1]) (by ring)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (gap hu).le) (gap hv).le)
    (D_alt hd hu v) ?_ ?_ (sqrt_nonneg _)
  · rw [D_alt (d:=-d) (by simpa) hu]
    ring
  · rw [D_alt hd (combine_small hu hv),preserve hu.le hv.le]
    ring

private theorem compare_open (hd : d ∈ Ico 0 1) (hu : |u| < 1) (hv : |v| < 1) :
    gain d (combine u v) 0 ≤ gain d u v := by
  let w := combine u v
  have hw : |w| < 1 := combine_small hu hv
  have hd' (x : ℝ) (hx : x ∈ Icc 0 d) : |x| < 1 := by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans_lt hd.2
  let f (x : ℝ) := gain x u v - gain x w 0
  have der (x : ℝ) (hx : x ∈ Icc 0 d) :=
    (gain_deriv (hd' x hx) hu hv).fun_sub (gain_deriv (hd' x hx) hw (v:=0) (by norm_num))
  have h : f 0 ≤ f d := by
    refine increasing hd.1 (fun x hx => (der x hx).continuousAt.continuousWithinAt) ?_
    intro x ha hb
    refine ⟨_,der x ⟨ha.le,hb.le⟩,?_⟩
    have hx := hd' x ⟨ha.le,hb.le⟩
    have hneg : |-x| < 1 := by simpa
    have hz : |(0:ℝ)| < 1 := by norm_num
    rw [sub_nonneg]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (gap hx).le)
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith only [root hx hu v,root hx hw 0,root hneg hu v,root hneg hw 0,rad_sum hx hu hv]
  dsimp only [f] at h
  rw [gain_zero,gain_zero,sub_self] at h
  exact sub_nonneg.mp h

theorem gain_compare (hd : d ∈ Ico 0 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    gain d (combine u v) 0 ≤ gain d u v := by
  by_cases h : |u| = 1 ∨ |v| = 1
  · have hd' : |d| < 1 := (abs_of_nonneg hd.1).trans_lt hd.2
    have hw : combine u v = 1 := by
      rw [combine,←sq_abs u,←sq_abs v]
      rcases h with h|h <;> simp [h]
    rw [hw,gain_endpoint hd' hu hv h,gain_endpoint hd' (by norm_num) (by norm_num)
      (by norm_num)]
  push Not at h
  exact compare_open hd (lt_of_le_of_ne hu h.1) (lt_of_le_of_ne hv h.2)

end AdderBounds.Spin
