module

public import AdderBounds.Curvature
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Finite pushforwards, entropy, uniform laws and strict cross entropy -/

noncomputable section
open Finset Real
namespace AdderBounds.Law
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  p _ := 1 / Fintype.card A
  nonneg _ := by positivity
  total := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    have h := Fintype.card_pos (α:=A)
    field_simp
variable (P : Law A) (Q : Law B)
open Classical in
def push (f : A → B) : Law B where
  p b := ∑ a, if f a = b then P.p a else 0
  nonneg _ := sum_nonneg fun _ _ => ite_nonneg (P.nonneg _) le_rfl
  total := by rw [sum_comm]; simp [P.total]

@[ext] theorem ext {P Q : Law A} (h : ∀ a, P.p a = Q.p a) : P = Q := by
  cases P; cases Q; congr; exact funext h

theorem push_mean (f : A → B) (g : B → ℝ) :
    (P.push f).mean g = P.mean (fun a => g (f a)) := by
  simp only [push,mean,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem push_pos (f : A → B) {b : B} (h : (P.push f).p b ≠ 0) :
    ∃ a, f a = b := by
  by_contra! hn
  exact h (by simp [push,hn])

theorem push_entropy (f : A → B) : (P.push f).entropy ≤ P.entropy := by
  rw [entropy,push_mean,entropy,mean,mean]
  refine sum_le_sum fun a _ => ?_
  by_cases h : P.p a = 0
  · simp [h]
  have hp := lt_of_le_of_ne (P.nonneg a) (Ne.symm h)
  have h' : P.p a ≤ (P.push f).p (f a) := by
    classical
    unfold push
    dsimp
    simpa using single_le_sum (s:=univ) (f:=fun x => if f x=f a then P.p x else 0)
      (fun x _ => ite_nonneg (P.nonneg _) le_rfl) (mem_univ a)
  exact mul_le_mul_of_nonneg_left (neg_le_neg (logb_le_logb_of_le (by norm_num) hp h')) hp.le

theorem inj_entropy {f : A → B} (h : Function.Injective f) :
    (P.push f).entropy = P.entropy := by
  rw [entropy,push_mean,entropy]
  apply P.congr
  intro a _
  unfold push
  dsimp
  rw [sum_eq_single a]
  · simp
  · intro b _ hb; simp [show f b ≠ f a from h.ne hb]
  · simp

theorem strict_cross {f : A → B} (hi : Function.Injective f) (hs : ¬Function.Surjective f)
    (hp : ∀ a, 0 < P.p a) (hq : ∀ b, 0 < Q.p b) :
    P.entropy < P.mean (fun a => -logb 2 (Q.p (f a))) := by
  classical
  have hsum : ∑ a, Q.p (f a) < 1 := by
    rw [← sum_image hi.injOn, ← Q.total]
    unfold Function.Surjective at hs
    push Not at hs
    obtain ⟨b,hb⟩ := hs
    exact sum_lt_sum_of_subset (subset_univ _) (mem_univ b) (by simp [hb])
      (hq b) (fun x _ _ => Q.nonneg x)
  apply sub_neg.mp
  rw [entropy,← sub]
  refine lt_of_le_of_lt (b:=∑ a, (Q.p (f a)-P.p a) / log 2) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    dsimp
    rw [sub_neg_eq_add,neg_add_eq_sub,logb,logb,← sub_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (log_pos (by norm_num)).le
    have hl := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hq (f a)) (hp a))) (hp a).le
    rwa [log_div (hq _).ne' (hp _).ne',mul_sub (P.p a) (Q.p (f a)/P.p a),
      mul_div_cancel₀ _ (hp a).ne',mul_one] at hl
  · rw [← sum_div,sum_sub_distrib,P.total]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hsum) (log_pos (by norm_num))

theorem entropy_uniform [Nonempty A] :
    (uniform A).entropy = logb 2 (Fintype.card A) := by
  have hp := Fintype.card_pos (α:=A)
  have e : (uniform A).entropy = -logb 2 (1/(Fintype.card A:ℝ)) :=
    (uniform A).const (-logb 2 (1/(Fintype.card A:ℝ)))
  rw [e,logb_div one_ne_zero (by positivity),logb_one]
  ring

theorem uniform_prod [Nonempty A] [Nonempty B] :
    (uniform A).prod (uniform B) = uniform (A × B) := by
  ext x
  simp [prod,uniform,Fintype.card_prod,one_div,mul_comm]

theorem uniform_equiv [Nonempty A] [Nonempty B] (e : A ≃ B) (f : B → ℝ) :
    (uniform A).mean (fun a => f (e a)) = (uniform B).mean f := by
  simp only [mean,uniform,Fintype.card_congr e]
  exact Equiv.sum_comp e (fun b => (1/(Fintype.card B:ℝ))*f b)

end AdderBounds.Law
