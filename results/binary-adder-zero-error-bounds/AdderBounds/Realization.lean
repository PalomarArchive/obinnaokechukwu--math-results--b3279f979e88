module

public import AdderBounds.Opposite
import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Conditional kernels realizing arbitrary laws
Apply with the usual order for X and the order dual for Y. -/
noncomputable section
open Function Finset
namespace AdderBounds
variable {J α : Type} [Fintype J] [LinearOrder J] [Fintype α]

structure WordLaw (J α : Type) [Fintype J] [LinearOrder J] [Fintype α] where
  mass : (J → α) → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace WordLaw
variable (P : WordLaw J α)
def before (i : J) := univ.filter (fun j => j < i)

open scoped Classical in
def cylinder (S : Finset J) (x : J → α) :=
  ∑ z, if ∀ j ∈ S, z j = x j then P.mass z else 0

/-- A null history uses an arbitrary normalized fallback at that history. -/
structure Fallback (J α : Type) [LinearOrder J] [Fintype α] where
  r : J → (J → α) → α → ℝ
  nonneg : ∀ i x a, 0 ≤ r i x a
  total : ∀ i x, ∑ a, r i x a = 1
  past : ∀ i x j a, i ≤ j → r i (update x j a) = r i x

variable (R : Fallback J α)

def cond (i : J) (x : J → α) (a : α) :=
  if P.cylinder (before i) x = 0 then R.r i x a
  else P.cylinder (insert i (before i)) (update x i a) / P.cylinder (before i) x

theorem cylinder_nonneg (S : Finset J) (x : J → α) : 0 ≤ P.cylinder S x := by
  unfold cylinder
  refine sum_nonneg ?_
  intro z _
  split
  · exact P.nonneg z
  · exact le_rfl

private lemma split_letters (i : J) (x : J → α) :
    (∑ a, P.cylinder (insert i (before i)) (update x i a)) = P.cylinder (before i) x := by
  classical
  unfold cylinder
  rw [sum_comm]
  refine Fintype.sum_congr _ _ ?_
  intro z
  have iff (a : α) :
      (∀ j ∈ insert i (before i), z j = update x i a j) ↔
        z i = a ∧ ∀ j ∈ before i, z j = x j := by
    rw [forall_mem_insert, update_self]
    refine and_congr_right fun _ => ?_
    exact forall_congr' fun j => forall_congr' fun hj =>
      by rw [update_of_ne (ne_of_lt (mem_filter.mp hj).2)]
  calc
    _ = ∑ a : α, if z i = a then (if ∀ j ∈ before i, z j = x j then P.mass z else 0) else 0 := by
      refine Fintype.sum_congr _ _ ?_
      intro a
      rw [← ite_and]
      exact if_congr (iff a) rfl rfl
    _ = _ := Fintype.sum_ite_eq (z i) (fun _ =>
      if ∀ j ∈ before i, z j = x j then P.mass z else 0)

theorem cond_nonneg (i : J) (x : J → α) (a : α) : 0 ≤ P.cond R i x a := by
  unfold cond
  split
  · exact R.nonneg i x a
  · exact div_nonneg (P.cylinder_nonneg _ _) (P.cylinder_nonneg _ _)

theorem cond_sum (i : J) (x : J → α) : ∑ a, P.cond R i x a = 1 := by
  by_cases h : P.cylinder (before i) x = 0
  · simp only [cond, h, ite_true, R.total]
  · simp only [cond, ite_eq_right h, ← sum_div, split_letters, div_self h]

private lemma cylinder_agree {S : Finset J} {x y : J → α}
    (he : ∀ j ∈ S, x j = y j) : P.cylinder S x = P.cylinder S y := by
  classical
  unfold cylinder
  refine Fintype.sum_congr _ _ ?_
  intro z
  have h : (∀ j ∈ S, z j = x j) ↔ ∀ j ∈ S, z j = y j :=
    forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]
  exact if_congr h rfl rfl

theorem cond_past (i : J) (x : J → α) (j : J) (a : α) (h : i ≤ j) :
    P.cond R i (update x j a) = P.cond R i x := by
  have eq (k : J) (hk : k ∈ before i) : update x j a k = x k :=
    update_of_ne (ne_of_lt (lt_of_lt_of_le (mem_filter.mp hk).2 h)) _ _
  funext b
  have he : P.cylinder (insert i (before i)) (update (update x j a) i b) =
      P.cylinder (insert i (before i)) (update x i b) := by
    apply cylinder_agree
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simp
    · have ne : k ≠ i := ne_of_lt (mem_filter.mp hk).2
      rw [update_of_ne ne, update_of_ne ne, eq _ hk]
  unfold cond
  rw [P.cylinder_agree eq, he, R.past i x j a h]

private lemma extend (i : J) (x : J → α) :
    P.cond R i x (x i) * P.cylinder (before i) x = P.cylinder (insert i (before i)) x := by
  by_cases h : P.cylinder (before i) x = 0
  · have hv := (sum_eq_zero_iff_of_nonneg
      (fun a _ => P.cylinder_nonneg (insert i (before i)) (update x i a))).mp
      ((P.split_letters i x).trans h) (x i) (mem_univ _)
    rw [update_eq_self] at hv
    rw [h, mul_zero, hv]
  · simp only [cond, ite_eq_right h, update_eq_self, div_mul_cancel₀ _ h]

/-- Every initial segment carries its original cylinder mass. -/
theorem on_segment (x : J → α) (S : Finset J)
    (down : ∀ i ∈ S, ∀ j : J, j < i → j ∈ S) :
    ∏ i ∈ S, P.cond R i x (x i) = P.cylinder S x := by
  induction S using Finset.induction_on_max with
  | empty => simp [cylinder, P.total]
  | insert i S hi ih =>
    have ne : i ∉ S := fun h => lt_irrefl _ (hi i h)
    have prev : S = before i := by
      ext j
      simp only [before, mem_filter, mem_univ, true_and]
      refine ⟨hi j, fun h => ?_⟩
      exact (mem_insert.mp (down i (mem_insert_self i S) j h)).resolve_left h.ne
    have down' : ∀ a ∈ S, ∀ b : J, b < a → b ∈ S := by
      intro a ha b hb
      rw [prev]
      exact mem_filter.mpr ⟨mem_univ _, lt_trans hb (hi _ ha)⟩
    rw [prod_insert ne, ih down', prev]
    exact P.extend R i x

theorem mass_product (x : J → α) : ∏ i, P.cond R i x (x i) = P.mass x := by
  classical
  rw [P.on_segment R x univ (by simp)]
  unfold cylinder
  simp only [mem_univ, forall_const, ← funext_iff]
  exact Fintype.sum_ite_eq' _ _

end WordLaw

variable {n : ℕ} {β : Type} [Fintype β]

/-- Forward and reverse conditionals of the two given laws. -/
def oppositeSources (P : WordLaw (Fin n) α) (Q : WordLaw (Fin n)ᵒᵈ β)
    (R : WordLaw.Fallback (Fin n) α) (S : WordLaw.Fallback (Fin n)ᵒᵈ β) :
    Sources n α β where
  p := P.cond R
  q := Q.cond S
  p_nonneg := P.cond_nonneg R
  q_nonneg := Q.cond_nonneg S
  sum_p := P.cond_sum R
  sum_q := Q.cond_sum S
  past := P.cond_past R
  future i y j b h := Q.cond_past S i y j b h

theorem realizes (P : WordLaw (Fin n) α) (Q : WordLaw (Fin n)ᵒᵈ β)
    (R : WordLaw.Fallback (Fin n) α) (S : WordLaw.Fallback (Fin n)ᵒᵈ β) :
    (oppositeSources P Q R S).xMass = P.mass ∧
    (oppositeSources P Q R S).yMass = Q.mass :=
  ⟨funext (P.mass_product R), funext (Q.mass_product S)⟩
end AdderBounds
