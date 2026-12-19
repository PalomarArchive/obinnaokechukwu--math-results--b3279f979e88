module

public import AdderBounds.Expectation

@[expose] public section

/-! # Reward comparison under a mean-one tilt with fixed marginals -/

noncomputable section
open Finset
namespace AdderBounds
variable {A B : Type} [Fintype A] [Fintype B]
structure Plan (P : Law A) (Q : Law B) where
  law : Law (A × B)
  row : ∀ a, ∑ b, law.p (a,b) = P.p a
  col : ∀ b, ∑ a, law.p (a,b) = Q.p b
namespace Plan
variable {P : Law A} {Q : Law B} (T : Plan P Q)
def reward (w : A × B → ℝ) := T.law.entropy + T.law.mean w

def change {Z : Type} (k : Z → Z → ℝ) (w : Z → ℝ) (x y : Z) :=
  (k x y - 1) * w x - k x y * Real.logb 2 (k x y)

theorem mean_fst (f : A → ℝ) : T.law.mean (fun x => f x.1) = P.mean f := by
  unfold Law.mean
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_mul,T.row]

theorem mean_snd (f : B → ℝ) : T.law.mean (fun x => f x.2) = Q.mean f := by
  unfold Law.mean
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [← sum_mul,T.col]

theorem reward_sum (w : A × B → ℝ) :
    T.reward w = ∑ a, ∑ b, T.law.p (a,b) * (-Real.logb 2 (T.law.p (a,b)) + w (a,b)) := by
  simp only [reward,Law.entropy,Law.mean,Fintype.sum_prod_type,mul_add,sum_add_distrib]

theorem left_pos {x : A × B} (hp : T.law.p x ≠ 0) : 0 < P.p x.1 := by
  rw [← T.row]
  exact lt_of_lt_of_le (lt_of_le_of_ne (T.law.nonneg x) hp.symm)
    (single_le_sum (f:=fun b => T.law.p (x.1,b)) (fun _ _ => T.law.nonneg _) (mem_univ x.2))

theorem right_pos {x : A × B} (hp : T.law.p x ≠ 0) : 0 < Q.p x.2 := by
  rw [← T.col]
  exact lt_of_lt_of_le (lt_of_le_of_ne (T.law.nonneg x) hp.symm)
    (single_le_sum (f:=fun a => T.law.p (a,x.2)) (fun _ _ => T.law.nonneg _) (mem_univ x.1))

theorem relative (w r : A × B → ℝ) (hr : ∀ x, 0 < r x)
    (he : ∀ x, T.law.p x = (P.prod Q).p x * r x) :
    T.reward w = P.entropy + Q.entropy +
      (P.prod Q).mean (fun x => r x * (w x - Real.logb 2 (r x))) := by
  have h (f : A × B → ℝ) : T.law.mean f = (P.prod Q).mean (fun x => r x * f x) := by
    unfold Law.mean
    simp only [he,mul_assoc]
  rw [← h, Law.entropy, Law.entropy, ← T.mean_fst, ← T.mean_snd, ← Law.add, ← Law.add,
    reward,Law.entropy, ←Law.add]
  apply Law.congr
  intro x hx
  have h₁ := T.left_pos hx
  have h₂ := T.right_pos hx
  have eq : T.law.p x = P.p x.1 * Q.p x.2 * r x := he x
  rw [eq,Real.logb_mul (mul_pos h₁ h₂).ne' (hr x).ne',Real.logb_mul h₁.ne' h₂.ne']
  ring

theorem tilted (k : A × B → A × B → ℝ) (w : A × B → ℝ)
    (hk : ∀ x y, 0 < k x y) (he : ∀ x, T.law.p x = (P.prod Q).p x * (P.prod Q).mean (k x)) :
    P.entropy + Q.entropy + (P.prod Q).mean w +
      (P.prod Q).mean (fun x => (P.prod Q).mean (change k w x)) ≤ T.reward w := by
  rw [T.relative w _ (fun x => (P.prod Q).pos (hk x)) he,add_assoc]
  apply add_le_add_right
  rw [← Law.add]
  apply Law.le
  intro x
  unfold change
  rw [Law.sub,Law.mul,Law.sub,Law.const]
  linarith only [(P.prod Q).log_mean (hk x)]

def independent (P : Law A) (Q : Law B) : Plan P Q where
  law := P.prod Q
  row a := by simp only [Law.prod,← mul_sum,Q.total,mul_one]
  col b := by simp only [Law.prod,← sum_mul,P.total,one_mul]

end Plan
end AdderBounds
