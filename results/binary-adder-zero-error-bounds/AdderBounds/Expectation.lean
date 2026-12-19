module

public import AdderBounds.Score
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
/-! # Finite expectations and entropy in bits
The weights may vanish. Only log_mean requires the tested function
to be strictly positive, as it is for the rank tilt. -/
noncomputable section
open Finset
namespace AdderBounds
structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
namespace Law
variable {A B : Type} [Fintype A] [Fintype B] (P : Law A) (Q : Law B)
def mean (f : A → ℝ) := ∑ x, P.p x * f x
def entropy := P.mean (fun x => -Real.logb 2 (P.p x))
def prod : Law (A × B) where
  p x := P.p x.1 * Q.p x.2
  nonneg x := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,Q.total,mul_one,P.total]

lemma const (c : ℝ) : P.mean (fun _ => c) = c := by rw [mean,←sum_mul,P.total,one_mul]

lemma add (f g : A → ℝ) : P.mean (fun a => f a + g a) = P.mean f + P.mean g := by
  simp [mean,mul_add,sum_add_distrib]

lemma sub (f g : A → ℝ) : P.mean (fun a => f a - g a) = P.mean f - P.mean g := by
  simp [mean,mul_sub,sum_sub_distrib]

lemma smul (c : ℝ) (f : A → ℝ) : P.mean (fun a => c * f a) = c * P.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma mul (f : A → ℝ) (c : ℝ) : P.mean (fun a => f a * c) = P.mean f * c := by
  simp only [mean, ← mul_assoc, sum_mul]

lemma div (f : A → ℝ) (c : ℝ) : P.mean (fun a => f a / c) = P.mean f / c := by
  simp only [mean, ← mul_div_assoc,sum_div]

lemma neg (f : A → ℝ) : P.mean (fun a => -f a) = -P.mean f := by
  simp [mean]

theorem mean_sum {I : Type} [Fintype I] (f : A → I → ℝ) :
    P.mean (fun a => ∑ i, f a i) = ∑ i, P.mean (fun a => f a i) := by
  simp_rw [mean,mul_sum]
  exact sum_comm

lemma congr {f g : A → ℝ} (h : ∀ a, P.p a ≠ 0 → f a = g a) : P.mean f = P.mean g := by
  refine sum_congr rfl (fun a _ => ?_)
  by_cases he : P.p a = 0
  · rw [he,zero_mul,zero_mul]
  · rw [h a he]

lemma le {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : P.mean f ≤ P.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg _)

lemma pos {f : A → ℝ} (h : ∀ a, 0 < f a) : 0 < P.mean f := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (P.total.symm ▸ one_ne_zero : ∑ a, P.p a ≠ 0)
  have h₁ := lt_of_le_of_ne (P.nonneg a) ha.symm
  exact lt_of_lt_of_le (mul_pos h₁ (h _)) (single_le_sum (f:=fun x => P.p x * f x)
    (fun x _ => mul_nonneg (P.nonneg _) (h x).le) (mem_univ _))

theorem commute (f : A → B → ℝ) :
    P.mean (fun a => Q.mean (f a)) = Q.mean (fun b => P.mean (fun a => f a b)) := by
  simp_rw [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem prod_mean (f : A × B → ℝ) :
    (P.prod Q).mean f = P.mean (fun a => Q.mean (fun b => f (a,b))) := by
  simp only [mean,prod,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem prod_split (f : A → ℝ) (g : B → ℝ) :
    (P.prod Q).mean (fun x => f x.1 * g x.2) = P.mean f * Q.mean g := by
  rw [prod_mean]
  simp only [smul,mul]

theorem entropy_prod : (P.prod Q).entropy = P.entropy + Q.entropy := by
  calc
    _ = (P.prod Q).mean (fun x => -Real.logb 2 (P.p x.1) + -Real.logb 2 (Q.p x.2)) := by
      apply congr
      intro x h
      change P.p x.1 * Q.p x.2 ≠ 0 at h
      rw [prod,Real.logb_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
      ring
    _ = _ := by
      rw [prod_mean]
      simp only [add,const,entropy]

theorem log_mean {f : A → ℝ} (hf : ∀ a, 0 < f a) :
    P.mean f * Real.logb 2 (P.mean f) ≤ P.mean (fun a => f a * Real.logb 2 (f a)) := by
  have hm := P.pos hf
  have hx (a : A) : f a * Real.logb 2 (P.mean f) - f a * Real.logb 2 (f a)
      ≤ (P.mean f - f a) / Real.log 2 := by
    rw [← mul_sub, Real.logb, Real.logb, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hm (hf a))) (hf a).le
    rwa [Real.log_div hm.ne' (hf a).ne',mul_sub (f a) (P.mean f/f a),
      mul_div_cancel₀ _ (hf a).ne',mul_one] at h
  have hl := P.le hx
  rw [sub,mul,div,sub,const,sub_self,zero_div] at hl
  exact sub_nonpos.mp hl

end Law
end AdderBounds
