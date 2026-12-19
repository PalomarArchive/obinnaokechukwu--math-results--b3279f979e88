module

public import AdderBounds.Tilt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! # Positive two-sample tilt, bias logs and actual pair coupling -/

noncomputable section
open Finset Real
namespace AdderBounds.Rank
variable {A B : Type} [LinearOrder A] [LinearOrder B] (c : ℝ)
def scale := c * log 2 / 4
def bias := tanh (scale c)
def gain := logb 2 (cosh (scale c))
def dir (a a' : A) : ℝ := if a<a' then 1 else if a'<a then -1 else 0
def kernel (x y : A × B) := 1 - bias c * dir x.1 y.1 * dir x.2 y.2

theorem factors :
    1+bias c = exp (scale c) / cosh (scale c) ∧
    1-bias c = exp (-scale c) / cosh (scale c) := by
  unfold bias
  rw [tanh_eq_sinh_div_cosh,← cosh_add_sinh,← cosh_sub_sinh,add_div,sub_div,
    div_self (cosh_pos _).ne']
  exact ⟨rfl,rfl⟩

theorem logs : logb 2 (1+bias c) = c/4 - gain c ∧
    logb 2 (1-bias c) = -(c/4) - gain c := by
  have h := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [(factors c).1,(factors c).2,logb_div (exp_pos _).ne' (cosh_pos _).ne',
    logb_div (exp_pos _).ne' (cosh_pos _).ne']
  simp only [gain,logb,log_exp,scale]
  constructor <;> field_simp

theorem bias_nonneg (hc : 0 ≤ c) : 0 ≤ bias c := by
  rw [bias,tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr (div_nonneg
    (mul_nonneg hc (log_pos (by norm_num)).le) (by norm_num))) (cosh_pos _).le

theorem gain_pos (hc : 0 < c) : 0 < gain c := by
  have h : 0 < scale c := div_pos (mul_pos hc (log_pos (by norm_num))) (by norm_num)
  exact logb_pos (by norm_num) (one_lt_cosh.mpr h.ne')

theorem pos (x y : A × B) : 0 < kernel c x y := by
  have h₁ : 0 < 1+bias c := by rw [(factors c).1]; exact div_pos (exp_pos _) (cosh_pos _)
  have h₂ : 0 < 1-bias c := by rw [(factors c).2]; exact div_pos (exp_pos _) (cosh_pos _)
  unfold kernel dir
  split_ifs <;> simp <;> linarith

lemma reverse (a b : A) : dir a b = -dir b a := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp [dir,h,h.not_gt]
  · simp [dir]
  · simp [dir,h,h.not_gt]

variable [Fintype A] [Fintype B] (P : Law A) (Q : Law B)

def skew (a : A) := P.mean (dir a)

theorem balance : P.mean (skew P) = 0 := by
  have h := P.commute P dir
  have h' (b : A) : P.mean (fun a => dir a b) = -P.mean (dir b) := by
    simp only [show (fun a => dir a b) = (fun a => -dir b a) from funext (fun a => reverse a b),
      Law.neg]
  simp_rw [h',Law.neg] at h
  unfold skew
  linarith

theorem projected (a : A) (b : B) :
    (P.prod Q).mean (kernel c (a,b)) = 1 - bias c * skew P a * skew Q b := by
  rw [Law.prod_mean]
  simp only [kernel,Law.sub,Law.const,Law.smul,Law.mul,skew]

theorem coupling : ∃ T : Plan P Q, ∀ x, T.law.p x =
    (P.prod Q).p x * (P.prod Q).mean (kernel c x) := by
  let p (x : A × B) := (P.prod Q).p x * (P.prod Q).mean (kernel c x)
  have row (a : A) : ∑ b, p (a,b) = P.p a := by
    simp only [p,projected c P Q]
    change (∑ b, P.p a * Q.p b * _) = _
    rw [show (∑ b, P.p a * Q.p b * (1 - bias c * skew P a * skew Q b)) =
        P.p a * Q.mean (fun b => 1 - bias c * skew P a * skew Q b) by
      simp only [Law.mean,mul_sum,mul_assoc]]
    rw [Law.sub,Law.const,Law.smul,balance]
    ring
  have col (b : B) : ∑ a, p (a,b) = Q.p b := by
    calc
      _ = P.mean (fun a => 1 - bias c * skew P a * skew Q b) * Q.p b := by
        rw [Law.mean,sum_mul]
        refine sum_congr rfl ?_
        intro a _
        unfold p
        rw [projected c P Q]
        change P.p a * Q.p b * _ = _
        ring
      _ = _ := by rw [Law.sub,Law.const,Law.mul,Law.smul,balance];ring
  have nonneg (x : A × B) := mul_nonneg ((P.prod Q).nonneg x) ((P.prod Q).pos (pos c x)).le
  have total : ∑ x, p x = 1 := by rw [Fintype.sum_prod_type];simp_rw [row,P.total]
  exact ⟨⟨⟨p,nonneg,total⟩,row,col⟩,fun _ => rfl⟩

end AdderBounds.Rank
