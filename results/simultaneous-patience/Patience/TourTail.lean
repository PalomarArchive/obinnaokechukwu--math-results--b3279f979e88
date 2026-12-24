module

public import Patience.TourForward

/-! # A reverse-resolvent first-term dominance inequality

For nonnegative inputs and b ≥ 2, the leading reverse coefficient dominates
the *whole* subsequent tail by at least its own input. In particular no
integrality argument is needed for the signed unit margin. -/
@[expose] public section
namespace Patience.Tour
open Matrix Finset
noncomputable section
variable {s : ℕ}

def nextValue (c : Fin s → ℝ) (t : Fin s) : ℝ :=
  if h : (t:ℕ)+1 < s then c ⟨(t:ℕ)+1,h⟩ else 0

def afterSum (c : Fin s → ℝ) (t : Fin s) := ∑ i, if t < i then c i else 0

theorem afterSum_last (c : Fin s → ℝ) {t : Fin s} (h : ¬ (t:ℕ)+1 < s) :
    afterSum c t = 0 := by
  apply sum_eq_zero
  intro i _
  exact ite_eq_right (by intro hi; have := i.isLt; change (t:ℕ) < i at hi; omega)

theorem afterSum_succ (c : Fin s → ℝ) {t u : Fin s} (hu : (u:ℕ)=(t:ℕ)+1) :
    afterSum c t = c u + afterSum c u := by
  have he : c u = ∑ i, if i=u then c i else 0 := by simp
  rw [afterSum,he,afterSum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ht : t < i ↔ (t:ℕ) < i := Iff.rfl
  have hr : u < i ↔ (u:ℕ) < i := Iff.rfl
  simp only [ht,hr]
  by_cases hi : i=u
  · subst i; simp [show (t:ℕ) < u by omega]
  · have hi' : (i:ℕ)≠u := fun h => hi (Fin.ext h)
    have heq : (t:ℕ) < i ↔ (u:ℕ) < i := by omega
    simp [hi,heq]

/-- A terminal recurrence with a doubling factor pays for its entire tail. -/
theorem doubling_pays_tail {b : ℝ} (hb : 2 ≤ b) (d c : Fin s → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ t, c t = d t + b * nextValue c t) (t : Fin s) :
    d t + afterSum c t ≤ c t := by
  by_cases hn : (t:ℕ)+1 < s
  · let u : Fin s := ⟨(t:ℕ)+1,hn⟩
    have hu : (u:ℕ)=(t:ℕ)+1 := rfl
    have ih := doubling_pays_tail hb d c hd hc he u
    have hnext : nextValue c t = c u := dite_eq_left hn
    rw [he t,hnext,afterSum_succ c hu]
    nlinarith [hd u, mul_nonneg (sub_nonneg.mpr hb) (hc u)]
  · simp [he t,afterSum_last c hn,nextValue,hn]
termination_by s-t.val
decreasing_by have : u.val = t.val+1 := rfl; omega

/-- Reverse shift reads the one succeeding coefficient, or zero at the end. -/
theorem transpose_band_vec (b : ℝ) (c : Fin s → ℝ) (t : Fin s) :
    ((band s b 1)ᵀ *ᵥ c) t = b * nextValue c t := by
  change (∑ i : Fin s, band s b 1 i t * c i) = _
  by_cases hn : (t:ℕ)+1 < s
  · let u : Fin s := ⟨(t:ℕ)+1,hn⟩
    rw [sum_eq_single u]
    · simp [nextValue,u,hn]
    · intro i _ h
      have hh : (i:ℕ) ≠ (t:ℕ)+1 := fun h' => h (Fin.ext h')
      simp [hh]
    · simp
  · rw [show nextValue c t = 0 from dite_eq_right hn,mul_zero]
    apply sum_eq_zero
    intro i _
    have hi : (i:ℕ) ≠ (t:ℕ)+1 := by have := i.isLt; omega
    simp [hi]

def reverseCoeff (b : ℝ) (d : Fin s → ℝ) := (resolvent s b)ᵀ *ᵥ d

theorem reverse_recurrence (b : ℝ) (d : Fin s → ℝ) (t : Fin s) :
    reverseCoeff b d t = d t + b * nextValue (reverseCoeff b d) t := by
  let c := reverseCoeff b d
  have hr := congrArg Matrix.transpose (shift_resolvent_twoSided s b).2
  simp only [transpose_mul,transpose_one] at hr
  have h : (1-band s b 1)ᵀ *ᵥ c = d := by
    change (1-band s b 1)ᵀ *ᵥ (resolvent s b)ᵀ *ᵥ d = d
    rw [mulVec_mulVec,hr,one_mulVec]
  rw [transpose_sub,transpose_one,sub_mulVec,one_mulVec] at h
  have he := congrFun h t
  change c t - ((band s b 1)ᵀ *ᵥ c) t = d t at he
  rw [transpose_band_vec] at he
  change c t = d t + b * nextValue c t
  linarith

theorem reverse_nonneg {b : ℝ} (hb : 0 ≤ b) (d : Fin s → ℝ) (hd : ∀ i, 0 ≤ d i) (t : Fin s) :
    0 ≤ reverseCoeff b d t := by
  change 0 ≤ ∑ i, resolvent s b i t * d i
  exact sum_nonneg fun i _ => mul_nonneg (by rw [resolvent_apply]; split <;> positivity) (hd i)

theorem reverse_dominates {b : ℝ} (hb : 2 ≤ b) (d : Fin s → ℝ) (hd : ∀ i, 0 ≤ d i) (t : Fin s) :
    d t + afterSum (reverseCoeff b d) t ≤ reverseCoeff b d t :=
  doubling_pays_tail hb d _ hd (reverse_nonneg (by linarith) _ hd) (reverse_recurrence b d) t

end
end Patience.Tour
