module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Exact table averages in Section 4. Each coordinate has its own row,
even when the same outer letter is repeated. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace GraphSpectrum.Sampling

variable {V : Type} [Fintype V] {m n t : ℕ}
abbrev Tags (V : Type) (m n t : ℕ) := Fin n → Fin t × V → Fin m
abbrev Word (V : Type) (m n t : ℕ) := Fin t × (Fin n → V × Fin m)

def keep (x : Word V m n t) (T : Tags V m n t) : ℝ :=
  if ∀ i, T i (x.1, (x.2 i).1) = (x.2 i).2 then 1 else 0

def changes (x y : Word V m n t) : ℕ :=
  (univ.filter (fun i => (x.2 i).1 ≠ (y.2 i).1)).card

def compatible (x y : Word V m n t) : Prop :=
  x.1 = y.1 ∧ ∀ i, (x.2 i).1 = (y.2 i).1 → (x.2 i).2 = (y.2 i).2

private theorem expect_table {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (f : I → A → ℝ) :
    (𝔼 z : I → A, ∏ i, f i (z i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    prod_div_distrib, prod_const, card_univ]
  rw [Fintype.prod_sum f]

private theorem read_factor {I : Type} [Fintype I] [DecidableEq I] (i : I)
    (a : Fin m) (z : I → Fin m) :
    (if z i = a then (1 : ℝ) else 0) =
      ∏ k, if i = k then (if z k = a then 1 else 0) else 1 :=
  (Fintype.prod_ite_eq i (fun k => if z k = a then (1 : ℝ) else 0)).symm

private theorem expect_read {I : Type} [Fintype I] [DecidableEq I] (i : I) (a : Fin m) :
    (𝔼 z : I → Fin m, if z i = a then (1 : ℝ) else 0) = (m : ℝ)⁻¹ := by
  have : Nonempty (Fin m) := ⟨a⟩
  simp_rw [read_factor i a]
  rw [expect_table (fun k c => if i = k then (if c = a then 1 else 0) else 1)]
  trans ∏ k, if i = k then (m : ℝ)⁻¹ else 1
  · refine prod_congr rfl fun k _ => ?_
    by_cases hk : i = k <;> simp [hk]
  exact Fintype.prod_ite_eq i (fun _ => (m : ℝ)⁻¹)

private theorem expect_read_pair {I : Type} [Fintype I] [DecidableEq I] (i j : I)
    (a b : Fin m) (h : i = j → a = b) :
    (𝔼 z : I → Fin m, (if z i = a then (1 : ℝ) else 0) * (if z j = b then 1 else 0)) =
      (m : ℝ)⁻¹ * (if i ≠ j then (m : ℝ)⁻¹ else 1) := by
  have : Nonempty (Fin m) := ⟨a⟩
  by_cases hij : i = j
  · have hab := h hij
    subst j b
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_one]
    refine Eq.trans (expect_congr rfl fun z _ => ?_) (expect_read i a)
    split <;> simp
  simp_rw [read_factor i a, read_factor j b, ← prod_mul_distrib]
  rw [expect_table (fun k c => (if i = k then (if c = a then 1 else 0) else 1) *
      (if j = k then (if c = b then 1 else 0) else 1))]
  trans ∏ k, (if i = k then (m : ℝ)⁻¹ else 1) * (if j = k then (m : ℝ)⁻¹ else 1)
  · refine prod_congr rfl fun k _ => ?_
    by_cases hik : i = k
    · subst k
      simp [Ne.symm hij]
    by_cases hjk : j = k <;> simp [hik, hjk]
  rw [prod_mul_distrib, Fintype.prod_ite_eq i (fun _ => (m : ℝ)⁻¹),
    Fintype.prod_ite_eq j (fun _ => (m : ℝ)⁻¹), ite_eq_left hij]

omit [Fintype V] in
private theorem keep_product (x : Word V m n t) (T : Tags V m n t) :
    keep x T = ∏ i, (if T i (x.1, (x.2 i).1) = (x.2 i).2 then (1 : ℝ) else 0) := by
  simp only [keep, Fintype.prod_boole]
  split <;> simp [*]

/-- Each of the n rows prescribes one tag. -/
theorem keep_mean (x : Word V m n t) : (𝔼 T, keep x T) = (m : ℝ)⁻¹ ^ n := by
  simp_rw [keep_product]
  rw [expect_table (fun i (z : Fin t × V → Fin m) =>
    if z (x.1, (x.2 i).1) = (x.2 i).2 then 1 else 0)]
  simp [expect_read]

/-- Coincident images are allowed: when there are no changes this equals the
one-word marginal, not its square. -/
theorem keep_joint (x y : Word V m n t) (h : compatible x y) :
    (𝔼 T, keep x T * keep y T) = (m : ℝ)⁻¹ ^ n * (m : ℝ)⁻¹ ^ changes x y := by
  simp_rw [keep_product, ← prod_mul_distrib]
  rw [expect_table (fun i (z : Fin t × V → Fin m) =>
    (if z (x.1, (x.2 i).1) = (x.2 i).2 then 1 else 0) *
    (if z (y.1, (y.2 i).1) = (y.2 i).2 then 1 else 0))]
  trans ∏ i, (m : ℝ)⁻¹ * (if (x.2 i).1 ≠ (y.2 i).1 then (m : ℝ)⁻¹ else 1)
  · refine prod_congr rfl fun i _ => ?_
    rw [expect_read_pair _ _ _ _ (fun he => h.2 i (congrArg Prod.snd he))]
    simp [h.1]
  rw [prod_mul_distrib, ← prod_filter (fun i => (x.2 i).1 ≠ (y.2 i).1) (fun _ => (m : ℝ)⁻¹)]
  simp [changes]

/-- Equation (conditional), with the positive first marginal divided out. -/
theorem keep_conditional (hm : 0 < m) (x y : Word V m n t) (h : compatible x y) :
    (𝔼 T, keep x T * keep y T) / (𝔼 T, keep x T) = (m : ℝ)⁻¹ ^ changes x y := by
  rw [keep_joint x y h, keep_mean]
  exact mul_div_cancel_left₀ _ (by positivity)

end GraphSpectrum.Sampling
