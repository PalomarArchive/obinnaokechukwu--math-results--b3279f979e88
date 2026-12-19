module

public import AdderBounds.Spin

@[expose] public section

/-! # Radical, correlations and interior optimizers -/

noncomputable section
open Real Set
namespace AdderBounds.Spin
variable {u v : ℝ}
def D (d u v : ℝ) := √(1-d^2+d^2*(u^2+v^2)-2*d*u*v)
def c (d u v : ℝ) := (2*u*v+d*(1-u^2-v^2))/(1+D d u v)
def good (u v k : ℝ) := |u+v| < 1+k ∧ |u-v| < 1-k
variable {d : ℝ}

theorem rad_pos (hd : |d| < 1) (hu : |u| < 1) (v : ℝ) :
    0 < 1-d^2+d^2*(u^2+v^2)-2*d*u*v := by
  linarith only [mul_pos (gap hd) (gap hu),sq_nonneg (u-d*v)]

theorem D_pos (hd : |d| < 1) (hu : |u| < 1) (v : ℝ) : 0 < D d u v :=
  Real.sqrt_pos.2 (rad_pos hd hu v)

theorem D_sq (hd : |d| < 1) (hu : |u| < 1) (v : ℝ) :
    (D d u v)^2 = 1-d^2+d^2*(u^2+v^2)-2*d*u*v := sq_sqrt (rad_pos hd hu v).le

theorem D_alt (hd : |d| < 1) (hu : |u| < 1) (v : ℝ) :
    (D d u v)^2 = (1-d*u*v)^2-d^2*(1-u^2)*(1-v^2) := by
  rw [D_sq hd hu];ring

theorem root (hd : |d| < 1) (hu : |u| < 1) (v : ℝ) : d*c d u v = 1-D d u v := by
  have hp := D_pos hd hu v
  rw [c,← mul_div_assoc, div_eq_iff (by positivity)]
  linarith only [D_sq hd hu v]

@[simp] theorem c_zero (u v : ℝ) : c 0 u v = u*v := by
  simp [c,D];ring

theorem station (hd : |d| < 1) (hu : |u| < 1) (v : ℝ) :
    d*(1+(c d u v)^2-u^2-v^2) = 2*(c d u v-u*v) := by
  by_cases h : d=0
  · simp [h]
  apply mul_left_cancel₀ h
  have e := D_sq hd hu v
  rw [show D d u v=1-d*c d u v from by linarith only [root hd hu v]] at e
  linarith only [e]

theorem ratio (hd : |d| < 1) (hu : |u| < 1) (v : ℝ) :
    (1-d)*((1+c d u v)^2-(u+v)^2) = (1+d)*((1-c d u v)^2-(u-v)^2) := by
  linarith only [station hd hu v]

theorem uv_small (hu : |u| < 1) (hv : |v| < 1) : |u*v| < 1 := by
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg u) hv.le) hu

private theorem root_pos (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1)
    (h : 0 < d) : u*v ≤ c d u v ∧ c d u v < 1 := by
  have hd' := lt_of_abs_lt hd
  have huv := lt_of_abs_lt (uv_small hu hv)
  have hh := D_pos hd hu v
  have h₁ : 0 < 1-d*u*v := by nlinarith [mul_pos h (sub_pos.mpr huv)]
  have h₂ : D d u v ≤ 1-d*u*v := by
    nlinarith [D_alt hd hu v, mul_nonneg (sq_nonneg d) (mul_pos (gap hu) (gap hv)).le]
  have h₃ : 1-d < D d u v := by
    have h₄ : (1-d)^2 < (D d u v)^2 := by
      rw [D_sq hd hu]
      linarith only [sq_nonneg (d*(u-v)),mul_pos (mul_pos h (sub_pos.mpr hd')) (sub_pos.mpr huv)]
    nlinarith
  constructor
  · apply (mul_le_mul_iff_right₀ h).mp
    linarith only [h₂, root hd hu v]
  · apply (mul_lt_mul_iff_right₀ h).mp
    linarith only [h₃,root hd hu v]

private theorem good_pos (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1)
    (hd' : 0 ≤ d) : good u v (c d u v) := by
  obtain ⟨h₁,h₂⟩ : u*v ≤ c d u v ∧ c d u v < 1 := by
    rcases hd'.eq_or_lt with he|he
    · rw [← he,c_zero];exact ⟨le_rfl,lt_of_abs_lt (uv_small hu hv)⟩
    · exact root_pos hd hu hv he
  have hp : |u+v| < 1 + c d u v := by
    obtain ⟨hu₁,hu₂⟩ := abs_lt.mp hu
    obtain ⟨hv₁,hv₂⟩ := abs_lt.mp hv
    rw [abs_lt]
    constructor
    · linarith [mul_pos (show 0 < 1+u by linarith) (show 0 < 1+v by linarith)]
    · linarith [mul_pos (sub_pos.mpr hu₂) (sub_pos.mpr hv₂)]
  refine ⟨hp,?_⟩
  have hq : 0 < (1+c d u v)^2-(u+v)^2 :=
    by nlinarith [sq_abs (u+v),abs_nonneg (u+v)]
  have hq' := mul_pos (sub_pos.mpr (lt_of_abs_lt hd)) hq
  rw [ratio hd hu] at hq'
  have hr := pos_of_mul_pos_right hq' (by linarith [(abs_lt.mp hd).1])
  nlinarith [sq_abs (u-v),abs_nonneg (u-v)]

theorem reflect (d u v : ℝ) : c (-d) u (-v) = -c d u v := by
  have e : D (-d) u (-v) = D d u v := by unfold D;congr 1;ring
  rw [c,c,e]
  ring

theorem interior (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1) :
    good u v (c d u v) := by
  rcases le_total 0 d with h|h
  · exact good_pos hd hu hv h
  have gg := good_pos (d:=-d) (u:=u) (v:=-v) (by simpa) hu (by simpa) (neg_nonneg.mpr h)
  rw [reflect,good,sub_neg_eq_add,sub_neg_eq_add,←sub_eq_add_neg,←sub_eq_add_neg] at gg
  exact gg.symm

end AdderBounds.Spin
