module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! # Entropy comparison at fixed product of variances -/

noncomputable section
open Real Set
namespace AdderBounds.Spin
def E (u : ℝ) := binEntropy ((1-u)/2)
def L (u : ℝ) := (log (1+u)-log (1-u))/2
def combine (u v : ℝ) := √(1-(1-u^2)*(1-v^2))
variable {u v : ℝ}

theorem increasing {f : ℝ → ℝ} (h : u ≤ v) (hc : ContinuousOn f (Icc u v))
    (hd : ∀ x, u < x → x < v → ∃ r, HasDerivAt f r x ∧ 0 ≤ r) : f u ≤ f v := by
  have hx (x : ℝ) (h : x ∈ interior (Icc u v)) :
      ∃ r, HasDerivAt f r x ∧ 0 ≤ r := by
    rw [interior_Icc] at h
    exact hd x h.1 h.2
  refine monotoneOn_of_deriv_nonneg (convex_Icc u v) hc ?_ ?_
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · intro x h
    obtain ⟨_,hr,_⟩ := hx x h
    exact hr.differentiableAt.differentiableWithinAt
  · intro x h
    obtain ⟨_,hr,hr'⟩ := hx x h
    rwa [hr.deriv]

theorem decreasing {f : ℝ → ℝ} (h : u ≤ v) (hc : ContinuousOn f (Icc u v))
    (hd : ∀ x, u < x → x < v → ∃ r, HasDerivAt f r x ∧ r ≤ 0) : f v ≤ f u := by
  apply neg_le_neg_iff.mp
  refine increasing (f:=fun x => -f x) h hc.neg ?_
  intro x ha hb
  obtain ⟨r,hr,hr'⟩ := hd x ha hb
  exact ⟨_,hr.neg,neg_nonneg.mpr hr'⟩

theorem gap (hu : |u| < 1) : 0 < 1-u^2 := by nlinarith [sq_abs u,abs_nonneg u]
theorem closed_gap (hu : |u| ≤ 1) : 0 ≤ 1-u^2 := by nlinarith [sq_abs u, abs_nonneg u]

@[simp] theorem E_zero : E 0 = log 2 := by simp [E,one_div]
@[simp] theorem E_one : E 1 = 0 := by simp [E]
@[simp] theorem E_neg (u : ℝ) : E (-u) = E u := by
  rw [E,E,show (1 - -u)/2 = 1-(1-u)/2 by ring,binEntropy_one_sub]
@[simp] theorem E_abs (u : ℝ) : E |u| = E u := by
  rcases abs_choice u with h|h <;> simp [h]
@[fun_prop] theorem E_cont : Continuous E := by unfold E; fun_prop
@[simp] theorem L_zero : L 0 = 0 := by simp [L]
@[simp] theorem L_neg (u : ℝ) : L (-u) = -L u := by unfold L; rw [sub_neg_eq_add,←sub_eq_add_neg];ring

theorem L_deriv (hu : |u| < 1) : HasDerivAt L (1/(1-u^2)) u := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hu
  have h₁ : 0 < 1+u := by linarith
  have h₂ : 0 < 1-u := by linarith
  have h := (((hasDerivAt_id' u).const_add 1).log h₁.ne').sub
    (((hasDerivAt_id' u).const_sub 1).log h₂.ne')
  refine (h.div_const 2).congr_deriv ?_
  have := gap hu
  field_simp
  ring

theorem E_deriv (hu : |u| < 1) : HasDerivAt E (-L u) u := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hu
  have hp : 0 < (1-u)/2 := by linarith
  have hq : (1-u)/2 < 1 := by linarith
  have h := (hasDerivAt_binEntropy hp.ne' hq.ne).comp u
    (((hasDerivAt_id' u).const_sub 1).div_const 2)
  refine h.congr_deriv ?_
  rw [show 1-(1-u)/2=(1+u)/2 by ring,log_div (by linarith) (by norm_num),
    log_div (by linarith) (by norm_num),L]
  ring

theorem le_L (ha : 0 ≤ u) (hb : u < 1) : u ≤ L u := by
  have h : (fun x => L x - x) 0 ≤ (fun x => L x - x) u := by
    have hl (x : ℝ) (h : x ∈ Icc 0 u) := L_deriv (u:=x)
      (by rw [abs_of_nonneg h.1];exact h.2.trans_lt hb)
    refine increasing ha (fun x hx => ((hl x hx).sub (hasDerivAt_id' x)).continuousAt.continuousWithinAt) ?_
    intro x hx hy
    refine ⟨_,(hl x ⟨hx.le,hy.le⟩).sub (hasDerivAt_id' x),?_⟩
    have hp : 0 < 1-x^2 := gap (by rw [abs_of_pos hx]; exact hy.trans hb)
    rw [sub_nonneg,le_div_iff₀ hp]
    nlinarith
  simpa [sub_nonneg] using h

theorem ratio_anti (hu : 0 < u) (h : u ≤ v) (hv : v < 1) :
    (1-v^2)*L v/v ≤ (1-u^2)*L u/u := by
  let f (x : ℝ) := (1-x^2)*L x/x
  have df (x : ℝ) (ha : 0 < x) (hb : x < 1) :
      HasDerivAt f ((x-(1+x^2)*L x)/x^2) x := by
    have hx : |x| < 1 := by rwa [abs_of_pos ha]
    have hp := gap hx
    refine (((((hasDerivAt_id' x).pow 2).const_sub 1).mul (L_deriv hx)).div
      (hasDerivAt_id' x) ha.ne').congr_deriv ?_
    dsimp
    field_simp
    ring
  refine decreasing (f:=f) h (fun x hx =>
    (df x (hu.trans_le hx.1) (hx.2.trans_lt hv)).continuousAt.continuousWithinAt) ?_
  intro x ha hb
  have hx := hu.trans ha
  have hl := le_L hx.le (hb.trans hv)
  refine ⟨_,df x hx (hb.trans hv), div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
  nlinarith [mul_nonneg (sq_nonneg x) (hx.le.trans hl)]

theorem preserve (_hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    1-(combine u v)^2 = (1-u^2)*(1-v^2) := by
  have h : 0 ≤ 1-(1-u^2)*(1-v^2) := by
    nlinarith [mul_nonneg (sq_nonneg u) (closed_gap hv),sq_nonneg v]
  rw [combine,sq_sqrt h];ring

theorem combine_small (hu : |u| < 1) (hv : |v| < 1) : |combine u v| < 1 :=
  by nlinarith [sq_abs (combine u v), abs_nonneg (combine u v),preserve hu.le hv.le,mul_pos (gap hu) (gap hv)]

theorem combine_ge (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u| ≤ combine u v := by
  have h : 0 ≤ combine u v := sqrt_nonneg _
  nlinarith [sq_abs u, abs_nonneg u, preserve hu hv,mul_nonneg (closed_gap hu) (sq_nonneg v)]

private theorem entropy_pos_compare (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : |v| < 1) :
    E u + E v ≤ E (combine u v) + log 2 := by
  let f (x : ℝ) := E (combine x v) - E x
  have h : f 0 ≤ f u := by
    refine increasing hu (by unfold f combine;fun_prop) ?_
    intro x hx hx'
    have h₀ : |x| < 1 := (abs_of_pos hx).trans_lt (hx'.trans_le hu')
    have hw := combine_small h₀ hv
    have h₁ := combine_ge h₀.le hv.le
    rw [abs_of_pos hx] at h₁
    have hp := hx.trans_le h₁
    have hs : 0 < 1-(1-x^2)*(1-v^2) := by nlinarith [preserve h₀.le hv.le]
    have dc : HasDerivAt (fun y => combine y v) (x*(1-v^2)/combine x v) x := by
      refine ((((((hasDerivAt_id' x).pow 2).const_sub 1).mul_const (1-v^2)).const_sub 1).sqrt
        hs.ne').congr_deriv ?_
      dsimp [combine]
      ring
    have hcomp := HasDerivAt.comp x (E_deriv (u:=combine x v) hw) dc
    have hf := hcomp.sub (E_deriv h₀)
    refine ⟨_,hf,?_⟩
    have e := ratio_anti hx h₁ (lt_of_abs_lt hw)
    rw [preserve h₀.le hv.le] at e
    have hxg := gap h₀
    rw [div_le_div_iff₀ hp hx] at e
    field_simp
    apply (mul_le_mul_iff_right₀ hxg).mp
    linarith only [e]
  have h₀ : combine 0 v = |v| := by simp [combine,Real.sqrt_sq_eq_abs]
  dsimp [f] at h
  rw [h₀,E_abs,E_zero] at h
  linarith

theorem entropy_compare (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    E u + E v ≤ E (combine u v) + log 2 := by
  rcases hv.lt_or_eq with hv|hv
  · have h := entropy_pos_compare (abs_nonneg _) hu hv
    simpa [combine] using h
  · have hv' : v^2 = 1 := by rw [←sq_abs,hv];norm_num
    have hv₀ : E v = 0 := by rw [← E_abs,hv,E_one]
    have h : E u ≤ log 2 := binEntropy_le_log_two
    simpa [combine,hv',hv₀,E_one] using h

end AdderBounds.Spin
