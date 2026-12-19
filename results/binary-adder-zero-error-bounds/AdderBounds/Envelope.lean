module

public import AdderBounds.Tangent

@[expose] public section

/-! # Attainment on each fixed entropy slice and convexity -/

noncomputable section
open Real Set
namespace AdderBounds.Spin
def feasible (d s : ℝ) := {w | ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ E x + E y = s ∧ gain d x y = w}
def envelope (d s : ℝ) := sInf (feasible d s)
variable {d s u : ℝ}
theorem gain_nonneg (hd : |d| < 1) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ gain d x y := by
  have ha := (best hd hx hy).2 (x*y) (independent_valid hx hy)
  have hb := (best (d:=-d) (by simpa) hx hy).2 (x*y) (independent_valid hx hy)
  rw [energy,independent] at ha hb
  rw [L_neg] at hb
  rw [gain]
  linarith only [ha,hb]

theorem realize (hs : s ∈ Icc 0 (log 2)) : ∃ x ∈ Icc (0:ℝ) 1, E x = s :=
  intermediate_value_Icc' zero_le_one E_cont.continuousOn (by simpa using hs)

theorem E_range (hu : |u| ≤ 1) : E u ∈ Icc (0:ℝ) (log 2) := by
  obtain ⟨ha,hb⟩ := abs_le.mp hu
  exact ⟨binEntropy_nonneg (by linarith) (by linarith),binEntropy_le_log_two⟩

theorem E_full (he : E u = log 2) : u = 0 := by
  rw [E,binEntropy_eq_log_two,←one_div] at he
  linarith

theorem low (hd : d ∈ Ioo 0 1) (hs : s ∈ Icc 0 (log 2)) :
    IsLeast (feasible d s) 0 := by
  obtain ⟨x,hx,he⟩ := realize hs
  have hx' : |x| ≤ 1 := by rw [abs_of_nonneg hx.1];exact hx.2
  constructor
  · exact ⟨x,1,hx',by simp,by rw [E_one,add_zero,he],
      gain_endpoint (abs_small hd) hx' (by simp) (Or.inr (by simp))⟩
  · rintro _ ⟨x,y,hx,hy,_,rfl⟩
    exact gain_nonneg (abs_small hd) hx hy

theorem high (hd : d ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    IsLeast (feasible d (E u+log 2)) (gain d u 0) := by
  have hu' : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
  constructor
  · exact ⟨u,0,hu',by simp,by rw [E_zero],rfl⟩
  rintro _ ⟨x,y,hx,hy,he,rfl⟩
  rcases hu.2.lt_or_eq with hv|hv
  · rcases hu.1.lt_or_eq with hw|hw
    · have h := supporting hd ⟨hw,hv⟩ hx hy
      rw [he,add_sub_cancel_right,sub_self,mul_zero,add_zero] at h
      exact h
    · subst u
      rw [E_zero] at he
      have hx' : E x = log 2 := by linarith only [he,(E_range hx).2,(E_range hy).2]
      have hy' : E y = log 2 := by linarith only [he,hx']
      rw [E_full hx',E_full hy']
  · subst u
    rw [gain_endpoint (abs_small hd) hu' (by simp) (Or.inl (by simp))]
    exact gain_nonneg (abs_small hd) hx hy

theorem minimum (hd : d ∈ Ioo 0 1) (hs : s ∈ Icc 0 (2*log 2)) :
    IsLeast (feasible d s) (envelope d s) := by
  unfold envelope
  by_cases h : s ≤ log 2
  · have he := low hd ⟨hs.1,h⟩
    rw [he.csInf_eq]
    exact he
  obtain ⟨x,hx,he⟩ := realize (s:=s-log 2) ⟨by linarith,by linarith only [hs.2]⟩
  have hh := high hd hx
  rw [he,sub_add_cancel] at hh
  rw [hh.csInf_eq]
  exact hh

theorem envelope_lower (hd : d ∈ Ioo 0 1) (hs : s ∈ Icc 0 (2*log 2)) :
    0 ≤ envelope d s := by
  obtain ⟨x,y,hx,hy,_,he⟩ := (minimum hd hs).1
  exact he ▸ gain_nonneg (abs_small hd) hx hy

theorem envelope_tangent (hd : d ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (hs : s ∈ Icc 0 (2*log 2)) :
    gain d u 0 + line d u * (s-log 2-E u) ≤ envelope d s := by
  obtain ⟨x,y,hx,hy,he,hg⟩ := (minimum hd hs).1
  rw [← hg,← he]
  exact supporting hd hu hx hy

theorem convex_envelope (hd : d ∈ Ioo 0 1) :
    ConvexOn ℝ (Icc 0 (2*log 2)) (envelope d) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hs := (convex_Icc (𝕜:=ℝ) _ _) hx hy ha hb hab
  simp only [smul_eq_mul] at hs ⊢
  rcases ha.eq_or_lt with ha|ha
  · subst a
    rw [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with hb|hb
  · subst b
    rw [add_zero] at hab
    simp [hab]
  by_cases hl : a*x+b*y ≤ log 2
  · rw [envelope,(low hd ⟨hs.1,hl⟩).csInf_eq]
    exact add_nonneg (mul_nonneg ha.le (envelope_lower hd hx)) (mul_nonneg hb.le (envelope_lower hd hy))
  rcases hs.2.lt_or_eq with hr|hr
  · obtain ⟨v,hv,he⟩ := realize (s:=a*x+b*y-log 2) ⟨by linarith only [hl],by linarith only [hr]⟩
    have hv' : v ∈ Ioo (0:ℝ) 1 := by
      constructor
      · apply lt_of_le_of_ne hv.1
        intro heq
        subst v
        rw [E_zero] at he
        linarith only [he,hr]
      · apply lt_of_le_of_ne hv.2
        intro heq
        subst v
        rw [E_one] at he
        linarith only [he,hl]
    have h := (high hd hv).csInf_eq
    rw [he,sub_add_cancel] at h
    rw [envelope,h]
    have hf := add_le_add (mul_le_mul_of_nonneg_left (envelope_tangent hd hv' hx) ha.le)
      (mul_le_mul_of_nonneg_left (envelope_tangent hd hv' hy) hb.le)
    refine le_trans (le_of_eq ?_) hf
    rw [he,show b=1-a by linarith only [hab]]
    ring
  · have h : a*(2*log 2-x)+b*(2*log 2-y) = 0 := by
      linarith only [hr,congrArg (fun t => t*(2*log 2)) hab]
    have hx' : x = 2*log 2 := by
      apply le_antisymm hx.2
      by_contra! hx'
      linarith only [h,mul_pos ha (sub_pos.mpr hx'),mul_nonneg hb.le (sub_nonneg.mpr hy.2)]
    have hy' : y = 2*log 2 := by
      apply le_antisymm hy.2
      by_contra! hy'
      linarith only [h,mul_pos hb (sub_pos.mpr hy'),mul_nonneg ha.le (sub_nonneg.mpr hx.2)]
    rw [hr,hx',hy',← add_mul,hab,one_mul]

end AdderBounds.Spin
