module

public import AdderBounds.Variance

@[expose] public section

/-! # Gain and derivative on the one-fair-bit curve -/

noncomputable section
open Real Set Filter Topology
namespace AdderBounds.Spin
def W (d u : ℝ) := (L (u+c d u 0)+L (u-c d u 0))/2
def R (d u : ℝ) := (1+D d u 0)/(2*D d u 0)
def line (d u : ℝ) := W d u / L u - 1
variable {d u v : ℝ}
theorem abs_small (hd : d ∈ Ioo 0 1) : |d| < 1 := by
  rw [abs_of_pos hd.1]; exact hd.2

private theorem half (u : ℝ) :
    negMulLog ((1+u)/4) + negMulLog ((1-u)/4) = (log 2 + E u)/2 := by
  rw [E,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show (1+u)/4=1/2*(1-(1-u)/2) by ring,show (1-u)/4=1/2*((1-u)/2) by ring,
    negMulLog_mul,negMulLog_mul]
  have e : negMulLog (1/2) = log 2/2 := by
    unfold negMulLog; rw [log_div one_ne_zero (by norm_num),log_one]
    ring
  rw [e]
  ring

private theorem fair_H (u k : ℝ) :
    H u 0 k = log 2 + (E (u+k)+E (u-k))/2 := by
  rw [H,neg_zero,
    show cell u 0 k = (1+(u+k))/4 by unfold cell;ring,
    show cell u 0 (-k) = (1+(u-k))/4 by unfold cell;ring,
    show cell (-u) 0 (-k) = (1-(u+k))/4 by unfold cell;ring,
    show cell (-u) 0 k = (1-(u-k))/4 by unfold cell;ring]
  linarith only [half (u+k),half (u-k)]

theorem boundary (d u : ℝ) : gain d u 0 =
    (E (u+c d u 0)+E (u-c d u 0))/2 - E u + L d * c d u 0/2 := by
  have e : c (-d) u 0 = -c d u 0 := by simpa only [neg_zero] using reflect d u 0
  rw [gain,opt,opt,energy,energy,e,L_neg,E_zero,fair_H,fair_H,sub_neg_eq_add,←sub_eq_add_neg]
  ring

theorem conditional (hd : d ∈ Ioo 0 1) (hu : |u| < 1) :
    |u+c d u 0| < 1 ∧ |u-c d u 0| < 1 := by
  obtain ⟨h,h'⟩ := interior (abs_small hd) hu (v:=0) (by norm_num)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h'
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem slope_gap (hd : d ∈ Ioo 0 1) (hu : |u| < 1) :
    L (u+c d u 0)-L (u-c d u 0) = L d := by
  let k := c d u 0
  have e : (1-d)*(1+(u+k))*(1-(u-k)) = (1+d)*(1-(u+k))*(1+(u-k)) := by
    unfold k
    linarith only [ratio (abs_small hd) hu 0]
  obtain ⟨ha,hb⟩ := abs_lt.mp (conditional hd hu).1
  obtain ⟨hc,he⟩ := abs_lt.mp (conditional hd hu).2
  have h₁ : 0 < 1-d := sub_pos.mpr hd.2
  have h₂ := add_pos one_pos hd.1
  have h₃ : 0 < 1+(u+k) := by unfold k; linarith
  have h₄ : 0 < 1-(u+k) := sub_pos.mpr hb
  have h₅ : 0 < 1+(u-k) := by unfold k; linarith
  have h₆ : 0 < 1-(u-k) := sub_pos.mpr he
  have hl := congrArg log e
  rw [log_mul (mul_pos h₁ h₃).ne' h₆.ne',log_mul h₁.ne' h₃.ne',
    log_mul (mul_pos h₂ h₄).ne' h₅.ne',log_mul h₂.ne' h₄.ne'] at hl
  unfold L
  linarith only [hl]

private theorem c_deriv (hd : d ∈ Ioo 0 1) (hu : |u| < 1) :
    HasDerivAt (fun x => c d x 0) (-d*u/D d u 0) u := by
  have hp := rad_pos (abs_small hd) hu 0
  have he : HasDerivAt (fun x => D d x 0) (d^2*u/D d u 0) u := by
    have h := ((((hasDerivAt_id' u).pow 2).const_mul (d^2)).const_add (1-d^2)).sqrt
      (by dsimp; simp at hp; nlinarith)
    simp only [D,zero_pow (by decide : 2≠0),add_zero,mul_zero,sub_zero]
    refine h.congr_deriv ?_
    simp only [div_mul_eq_div_div,Pi.pow_apply]
    ring
  have e : (fun x => c d x 0) =ᶠ[𝓝 u] (fun x => (1-D d x 0)/d) := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hu] with x hx
    exact (eq_div_iff hd.1.ne').mpr ((mul_comm _ _).trans (root (abs_small hd) hx 0))
  apply HasDerivAt.congr_of_eventuallyEq _ e
  refine ((he.const_sub 1).div_const d).congr_deriv ?_
  have h := hd.1
  field_simp

theorem boundary_deriv (hd : d ∈ Ioo 0 1) (hu : |u| < 1) :
    HasDerivAt (fun x => gain d x 0) (L u-W d u) u := by
  have dc := c_deriv hd hu
  have dh := (E_deriv (conditional hd hu).1).comp u ((hasDerivAt_id' u).fun_add dc)
  have dl := (E_deriv (conditional hd hu).2).comp u ((hasDerivAt_id' u).fun_sub dc)
  simp_rw [boundary]
  refine ((((dh.fun_add dl).div_const 2).fun_sub (E_deriv hu)).fun_add
    ((dc.const_mul (L d)).div_const 2)).congr_deriv ?_
  unfold W
  rw [← slope_gap hd hu]
  ring

private theorem factors (hd : d ∈ Ioo 0 1) (hu : |u| < 1) :
    (1+D d u 0)*(1-(u+c d u 0)^2)=2*(1-u^2)*(D d u 0-d*u) ∧
    (1+D d u 0)*(1-(u-c d u 0)^2)=2*(1-u^2)*(D d u 0+d*u) := by
  have hp := D_pos (abs_small hd) hu 0
  have hc : c d u 0*(1+D d u 0) = d*(1-u^2) := by
    rw [c,div_mul_cancel₀ _ (by positivity)]
    ring
  have e : (c d u 0)^2*(1+D d u 0) = (1-u^2)*(1-D d u 0) := by
    rw [← root (abs_small hd) hu 0,sq,mul_assoc,hc];ring
  constructor <;> linarith only [e,congrArg (fun z => z*u) hc]

theorem W_deriv (hd : d ∈ Ioo 0 1) (hu : |u| < 1) :
    HasDerivAt (W d) (R d u*(1/(1-u^2))) u := by
  have dc := c_deriv hd hu
  have hp := D_pos (abs_small hd) hu 0
  have hv := gap hu
  have h₁ : HasDerivAt (fun x => L (x+c d x 0)) (R d u*(1/(1-u^2))) u := by
    refine ((L_deriv (conditional hd hu).1).comp u ((hasDerivAt_id' u).fun_add dc)).congr_deriv ?_
    have h := gap (conditional hd hu).1
    unfold R
    field_simp
    linarith only [(factors hd hu).1]
  have h₂ : HasDerivAt (fun x => L (x-c d x 0)) (R d u*(1/(1-u^2))) u := by
    refine ((L_deriv (conditional hd hu).2).comp u ((hasDerivAt_id' u).fun_sub dc)).congr_deriv ?_
    have h := gap (conditional hd hu).2
    unfold R
    field_simp
    linarith only [(factors hd hu).2]
  refine ((h₁.fun_add h₂).div_const 2).congr_deriv ?_
  ring

theorem R_anti (hd : d ∈ Ioo 0 1) (hu : 0 ≤ u) (h : u ≤ v) (hv : v < 1) :
    R d v ≤ R d u := by
  have ha := D_pos (abs_small hd) (u:=u) (by rw [abs_of_nonneg hu];exact h.trans_lt hv) 0
  have hb := D_pos (abs_small hd) (u:=v) (by rw [abs_of_nonneg (hu.trans h)];exact hv) 0
  have e : D d u 0 ≤ D d v 0 := by
    unfold D
    apply Real.sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left (show u^2 ≤ v^2 by nlinarith) (sq_nonneg d)]
  rw [R,R,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [e]

end AdderBounds.Spin
