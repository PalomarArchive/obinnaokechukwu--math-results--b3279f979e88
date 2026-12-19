module

public import AdderBounds.Rank

@[expose] public section

/-! # Both row and column swaps, exact tie loss and strict gain -/

noncomputable section
open Finset Real
namespace AdderBounds.Rank
variable {A B : Type} [LinearOrder A] [LinearOrder B]
def Curved (c : ℝ) (w : A × B → ℝ) :=
  ∀ a a' b b', a<a' → b<b' → c ≤ w (a,b') + w (a',b) - w (a,b) - w (a',b')
def off (x y : A) : ℝ := if x = y then 0 else 1
def quad (f : A × B → A × B → ℝ) (a a' : A) (b b' : B) :=
  f (a,b) (a',b') + f (a,b') (a',b) + f (a',b) (a,b') + f (a',b') (a,b)

variable {c : ℝ} {w : A × B → ℝ}

private theorem ascending (hc : 0 ≤ c) (hw : Curved c w) {a a' : A} {b b' : B}
    (ha : a < a') (hb : b < b') :
    4 * gain c ≤ quad (Plan.change (kernel c) w) a a' b b' := by
  have h := mul_le_mul_of_nonneg_left (hw a a' b b' ha hb) (bias_nonneg c hc)
  simp only [quad,Plan.change,kernel,dir,ha,hb,ha.not_gt,hb.not_gt,↓reduceIte,
    mul_one,mul_neg,neg_neg,sub_neg_eq_add,(logs c).1,(logs c).2]
  linarith only [h]

private theorem ordered (hc : 0 ≤ c) (hw : Curved c w) {a a' : A} {b b' : B}
    (ha : a < a') (hb : b ≠ b') :
    4 * gain c ≤ quad (Plan.change (kernel c) w) a a' b b' := by
  rcases hb.lt_or_gt with h|h
  · exact ascending hc hw ha h
  · refine (ascending hc hw ha h).trans_eq ?_
    unfold quad
    ac_rfl

theorem quad_gain (hc : 0 ≤ c) (hw : Curved c w) (a a' : A) (b b' : B) :
    4 * gain c * off a a' * off b b' ≤ quad (Plan.change (kernel c) w) a a' b b' := by
  by_cases ha : a=a'
  · subst a'
    simp [off,quad,Plan.change,kernel,dir]
  by_cases hb : b=b'
  · subst b'
    simp [off,quad,Plan.change,kernel,dir]
  rw [off,off,ite_eq_right ha,ite_eq_right hb,mul_one,mul_one]
  rcases lt_or_gt_of_ne ha with h|h
  · exact ordered hc hw h hb
  · refine (ordered hc hw h hb).trans_eq ?_
    unfold quad
    ac_rfl

variable [Fintype A] [Fintype B] (P : Law A) (Q : Law B)
omit [LinearOrder A] in
def tau := 1 - ∑ a, (P.p a)^2

theorem off_mean : P.mean (fun a => P.mean (off a)) = tau P := by
  have h (a : A) : P.mean (off a) = 1 - P.p a := by
    have hh : off a = fun x => 1 - if a=x then 1 else 0 := by
      ext x
      by_cases h : a=x <;> simp [off,h]
    rw [hh,P.sub,P.const]
    simp [Law.mean]
  simp_rw [h,P.sub,P.const]
  simp [Law.mean,tau,sq]

omit [LinearOrder A] [LinearOrder B] in
theorem quad_mean (f : A × B → A × B → ℝ) :
    P.mean (fun a => P.mean (fun a' => Q.mean (fun b => Q.mean (quad f a a' b)))) =
      4 * (P.prod Q).mean (fun x => (P.prod Q).mean (f x)) := by
  let F (a a' : A) (b b' : B) := f (a,b) (a',b')
  let R (a a' : A) := Q.mean (fun b => Q.mean (F a a' b))
  have h (a a' : A) : Q.mean (fun b => Q.mean (quad f a a' b)) =
      R a a' + R a a' + R a' a + R a' a := by
    unfold R
    unfold quad
    simp only [F,Law.add]
    rw [← Q.commute Q (F a a'),← Q.commute Q (F a' a)]
  have e : (P.prod Q).mean (fun x => (P.prod Q).mean (f x)) =
      P.mean (fun a => P.mean (R a)) := by
    simp_rw [Law.prod_mean]
    apply Law.congr
    intro a _
    exact Q.commute P (fun b a' => Q.mean (F a a' b))
  rw [e]
  simp_rw [h,Law.add]
  rw [← P.commute P R]
  ring

theorem rank_gain (hc : 0 ≤ c) (hw : Curved c w) :
    ∃ T : Plan P Q,
      P.entropy + Q.entropy + (P.prod Q).mean w + gain c * tau P * tau Q ≤ T.reward w := by
  obtain ⟨T,he⟩ := coupling c P Q
  refine ⟨T,le_trans ?_ (T.tilted _ w (pos c) he)⟩
  apply add_le_add_right
  have h := P.le fun a => P.le fun a' => Q.le fun b => Q.le fun b' => quad_gain hc hw a a' b b'
  rw [quad_mean] at h
  simp only [Law.smul,Law.mul,off_mean] at h
  linarith only [h]

end AdderBounds.Rank
