module

public import AdderBounds.Opposite
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
/-! # Cross-entropy and the score inequality (3) -/
noncomputable section
namespace AdderBounds
variable {n : ℕ} {α β σ : Type} [Fintype α] [Fintype β]
def letterMap (f : α → β → σ) (z : Word n α × Word n β) : Word n σ :=
  fun i => f (z.1 i) (z.2 i)
def Supports (D : Sources n α β) : Set (Word n α × Word n β) :=
  {z | D.xMass z.1 ≠ 0 ∧ D.yMass z.2 ≠ 0}

open Finset
variable [Fintype σ]

private lemma log_gain {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * (-Real.logb 2 p + Real.logb 2 q) ≤ (q - p) / Real.log 2 := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [Real.log_div hq.ne' hp.ne', mul_sub p (q/p), mul_div_cancel₀ q hp.ne', mul_one] at h
  rw [neg_add_eq_sub, Real.logb, Real.logb, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Real.log_pos (by norm_num)).le

/-- Gibbs' bound after an injection. No condition is put on the image of
zero-mass points, and the codomain need not be the image. -/
theorem cross_entropy (p : α → ℝ) (q : σ → ℝ) (f : α → σ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 < q y) (hp1 : ∑ x, p x = 1)
    (hq1 : ∑ y, q y = 1) (hi : Set.InjOn f {x | p x ≠ 0}) :
    ∑ x, p x * (-Real.logb 2 (p x) + Real.logb 2 (q (f x))) ≤ 0 := by
  classical
  let I := univ.filter (fun x => p x ≠ 0)
  have hi' : Set.InjOn f (↑I : Set α) := by simpa [I] using hi
  have hp' : ∑ x ∈ I, p x = 1 := by rwa [show I = _ from rfl, sum_filter_ne_zero]
  have hq' : ∑ x ∈ I, q (f x) ≤ 1 := by
    rw [← sum_image hi', ← hq1]
    exact sum_le_univ_sum_of_nonneg fun x => (hq x).le
  rw [← sum_filter_of_ne (p:=fun x => p x ≠ 0)
    (fun x _ hx h => hx (by simp [h]))]
  calc
    _ ≤ ∑ x ∈ I, (q (f x) - p x) / Real.log 2 := by
      refine sum_le_sum (fun x hx => log_gain ?_ (hq _))
      exact lt_of_le_of_ne (hp x) (Ne.symm (mem_filter.mp hx).2)
    _ ≤ 0 := by
      rw [← sum_div, sum_sub_distrib, hp']
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq')
        (Real.log_pos (by norm_num)).le

variable [Nonempty σ]

/-- The finite partition-function bound on arbitrary injectively encoded messages. -/
theorem partition_bound (p : α → ℝ) (f : α → Word n σ) (w : σ → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hi : Set.InjOn f {x | p x ≠ 0}) :
    ∑ x, p x * (-Real.logb 2 (p x) + ∑ i, w (f x i)) ≤
      n * Real.logb 2 (∑ s, (2:ℝ) ^ w s) := by
  let V (s : σ) := (2:ℝ) ^ w s
  let Z := ∑ s, V s
  have hv (s : σ) : 0 < V s := Real.rpow_pos_of_pos (by norm_num) _
  have hz : 0 < Z := sum_pos (fun s _ => hv s) univ_nonempty
  let q (z : Word n σ) := (∏ i, V (z i)) / Z ^ n
  have hq (z : Word n σ) : 0 < q z :=
    div_pos (prod_pos (fun i _ => hv _)) (pow_pos hz n)
  have hq1 : ∑ z, q z = 1 := by
    unfold q
    rw [← sum_div, ← Fintype.prod_sum (κ:=fun _ : Fin n => σ) (fun _ s => V s)]
    simp only [prod_const, card_univ, Fintype.card_fin]
    exact div_self (pow_pos hz n).ne'
  have hlog (z : Word n σ) : Real.logb 2 (q z) = (∑ i, w (z i)) - n * Real.logb 2 Z := by
    have hh : 0 < ∏ i, V (z i) := prod_pos fun _ _ => hv _
    rw [show q z = _ from rfl, Real.logb_div hh.ne' (pow_pos hz n).ne',
      Real.logb_pow, Real.logb_prod _ _ (prod_ne_zero_iff.mp hh.ne')]
    simp only [V, Real.logb_rpow (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)]
  have h := cross_entropy p q f hp hq hp1 hq1 hi
  simp_rw [hlog, ← add_sub_assoc, mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul] at h
  exact sub_nonpos.mp h
variable [Nonempty α] [Nonempty β] {D : Sources n α β}

theorem Coupling.support (C : Coupling D) (x : Word n α) (y : Word n β)
    (h : C.joint x y ≠ 0) : (x,y) ∈ Supports D := by
  have pos : 0 < C.joint x y := lt_of_le_of_ne (C.joint_nonneg x y) (Ne.symm h)
  constructor
  · change D.xMass x ≠ 0
    rw [← C.row_mass]
    exact (lt_of_lt_of_le pos (single_le_sum (fun b _ => C.joint_nonneg x b) (mem_univ y))).ne'
  · change D.yMass y ≠ 0
    rw [← C.col_mass]
    exact (lt_of_lt_of_le pos (single_le_sum (fun a _ => C.joint_nonneg a y) (mem_univ x))).ne'

/-- Lemma 5, equation (3). Injection is required on the full Cartesian
product of the original supports, not on all words of the alphabets. -/
theorem Coupling.score (C : Coupling D) (f : α → β → σ) (w : σ → ℝ)
    (hi : Set.InjOn (letterMap (n:=n) f) (Supports D)) :
    ∑ i, ∑ x, ∑ y, D.xMass x * D.yMass y *
      (∑ a, ∑ b, C.g i x y a b * (-Real.logb 2 (C.g i x y a b) + w (f a b))) ≤
    n * Real.logb 2 (∑ s, (2:ℝ) ^ w s) := by
  let p := fun z : Word n α × Word n β => C.joint z.1 z.2
  have hp1 : ∑ z, p z = 1 := by rw [Fintype.sum_prod_type]; exact C.total_mass
  have hi' : Set.InjOn (letterMap f) {z | p z ≠ 0} := by
    exact hi.mono (fun z hz => C.support z.1 z.2 hz)
  have h := partition_bound p (letterMap f) w (fun z => C.joint_nonneg z.1 z.2) hp1 hi'
  let test := fun (i : Fin n) (x : Word n α) (y : Word n β) => w (f (x i) (y i))
  have hf (i : Fin n) : AtCut i (test i) := by
    constructor
    · intro x y j a h
      simp only [test, Function.update_of_ne h.ne]
    · intro x y j b h
      simp only [test, Function.update_of_ne h.ne']
  have hw := C.cut_sum test hf
  simp only [test, meanAt, Function.update_self] at hw
  rw [Fintype.sum_prod_type] at h
  simp only [p, letterMap, mul_add, sum_add_distrib] at h ⊢
  rw [C.entropy_identity, hw] at h
  exact h

end AdderBounds
