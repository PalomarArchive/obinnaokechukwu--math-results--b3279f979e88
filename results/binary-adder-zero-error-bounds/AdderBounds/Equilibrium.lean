module

public import AdderBounds.Stationary

@[expose] public section

/-! # Extremum of the four-cell score, including endpoints -/

noncomputable section
open Real Set
namespace AdderBounds.Spin
def cell (u v k : ℝ) := (1 + u + v + k)/4
def valid (u v k : ℝ) := |u+v| ≤ 1+k ∧ |u-v| ≤ 1-k
def H (u v k : ℝ) := negMulLog (cell u v k) + negMulLog (cell u (-v) (-k)) +
  negMulLog (cell (-u) v (-k)) + negMulLog (cell (-u) (-v) k)
def energy (d u v k : ℝ) := H u v k + L d / 2 * k
def opt (d u v : ℝ) := energy d u v (c d u v)
def gain (d u v : ℝ) := (opt d u v + opt (-d) u v)/2 - E u - E v
variable {u v k d : ℝ}

theorem cells (hg : good u v k) :
    0 < cell u v k ∧ 0 < cell u (-v) (-k) ∧ 0 < cell (-u) v (-k) ∧
    0 < cell (-u) (-v) k := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hg.1
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hg.2
  unfold cell
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem closed_cells (hg : valid u v k) :
    0 ≤ cell u v k ∧ 0 ≤ cell u (-v) (-k) ∧ 0 ≤ cell (-u) v (-k) ∧
    0 ≤ cell (-u) (-v) k := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hg.1
  obtain ⟨h₃,h₄⟩ := abs_le.mp hg.2
  unfold cell
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem stationary_log (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1) :
    let k := c d u v
    log (cell u v k) + log (cell (-u) (-v) k) -
    log (cell u (-v) (-k)) - log (cell (-u) v (-k)) = 2*L d := by
  let k := c d u v
  have e : (1-d) * cell u v k * cell (-u) (-v) k =
      (1+d) * cell u (-v) (-k) * cell (-u) v (-k) := by
    unfold cell k
    linarith only [ratio hd hu v]
  have h := congrArg log e
  obtain ⟨ha,hb,hc,he⟩ := cells (show good u v k from interior hd hu hv)
  have h₁ : 0 < 1-d := sub_pos.mpr (lt_of_abs_lt hd)
  have h₂ : 0 < 1+d := by linarith [(abs_lt.mp hd).1]
  rw [log_mul (mul_pos h₁ ha).ne' he.ne',log_mul h₁.ne' ha.ne',
    log_mul (mul_pos h₂ hb).ne' hc.ne',log_mul h₂.ne' hb.ne'] at h
  unfold L
  linarith only [h]

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    negMulLog y ≤ negMulLog x - (log x + 1) * (y-x) := by
  rcases hy.eq_or_lt with h|h
  · rw [←h,negMulLog_zero,negMulLog_def]
    nlinarith
  have e := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (div_pos h hx).le) hx.le
  rw [log_div h.ne' hx.ne',mul_sub x,mul_div_cancel₀ _ hx.ne',← mul_assoc,
    mul_div_cancel₀ _ hx.ne'] at e
  unfold negMulLog
  linarith only [e]

private theorem maximum (hd : |d| < 1) (hu : |u| < 1) (hv : |v| < 1)
    (hk : valid u v k) : energy d u v k ≤ opt d u v := by
  obtain ⟨ha,hb,hc,he⟩ := cells (interior hd hu hv)
  obtain ⟨ha',hb',hc',he'⟩ := closed_cells hk
  have hm := congrArg (fun z => z * (k - c d u v)) (stationary_log hd hu hv)
  have h₁ := tangent ha ha'
  have h₂ := tangent hb hb'
  have h₃ := tangent hc hc'
  have h₄ := tangent he he'
  unfold opt energy H
  unfold cell at *
  linarith only [h₁,h₂,h₃,h₄,hm]

private theorem root_endpoint (hd : |d| < 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h : |u| = 1 ∨ |v| = 1) : c d u v = u*v := by
  have hk : (1-u^2)*(1-v^2) = 0 := by
    rw [←sq_abs u,←sq_abs v]
    rcases h with h|h <;> simp [h]
  have hp : 0 < 1-d*u*v := by
    have h₁ : |u*v| ≤ 1 := by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
    have h₂ : |d*(u*v)| < 1 := by
      rw [abs_mul];exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h₁) hd
    rw [mul_assoc];exact sub_pos.mpr (lt_of_abs_lt h₂)
  have he : D d u v = 1-d*u*v := by
    apply Eq.trans _ (sqrt_sq hp.le)
    unfold D
    congr 1
    linarith only [congrArg (fun z => d^2 * z) hk]
  rw [c,he]
  apply (div_eq_iff (by linarith)).mpr
  linarith only [congrArg (fun z => d * z) hk]

theorem independent_valid (hu : |u| ≤ 1) (hv : |v| ≤ 1) : valid u v (u*v) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  rw [valid,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith

private theorem forced (hk : valid u v k) (h : |u| = 1 ∨ |v| = 1) : k=u*v := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hk.1
  obtain ⟨h₃,h₄⟩ := abs_le.mp hk.2
  rcases h with h|h
  · have e : u = 1 ∨ u = -1 := by rcases abs_choice u with h'|h' <;> [left;right] <;> linarith
    rcases e with rfl|rfl <;> linarith
  · have e : v = 1 ∨ v = -1 := by rcases abs_choice v with h'|h' <;> [left;right] <;> linarith
    rcases e with rfl|rfl <;> linarith

theorem best (hd : |d| < 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    valid u v (c d u v) ∧ ∀ k, valid u v k → energy d u v k ≤ opt d u v := by
  by_cases h : |u| = 1 ∨ |v| = 1
  · rw [opt,root_endpoint hd hu hv h]
    exact ⟨independent_valid hu hv,fun k hk => (forced hk h) ▸ le_rfl⟩
  push Not at h
  have hu' := lt_of_le_of_ne hu h.1
  have hv' := lt_of_le_of_ne hv h.2
  have hg := interior hd hu' hv'
  exact ⟨⟨hg.1.le,hg.2.le⟩,fun _ hk => maximum hd hu' hv' hk⟩

theorem independent (u v : ℝ) : H u v (u*v) = E u + E v := by
  let p := (1-u)/2
  let q := (1-v)/2
  rw [H,E,E,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show cell u v (u*v) = (1-p)*(1-q) by unfold cell p q; ring,
    show cell u (-v) (-(u*v)) = (1-p)*q by unfold cell p q; ring,
    show cell (-u) v (-(u*v)) = p*(1-q) by unfold cell p q; ring,
    show cell (-u) (-v) (u*v) = p*q by unfold cell p q; ring]
  simp only [negMulLog_mul,p,q]
  ring

theorem gain_zero (u v : ℝ) : gain 0 u v = 0 := by
  simp only [gain,opt,energy,neg_zero,c_zero,independent,L_zero]
  ring

theorem gain_endpoint (hd : |d| < 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h : |u| = 1 ∨ |v| = 1) : gain d u v = 0 := by
  rw [gain,opt,opt,energy,energy,root_endpoint hd hu hv h,
    root_endpoint (d:=-d) (by simpa) hu hv h,independent,L_neg]
  ring

end AdderBounds.Spin
