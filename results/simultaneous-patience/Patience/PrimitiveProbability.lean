module
public import Patience.PrimitiveExperiment
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Cylinder events and tails for independent finite coordinates -/

namespace Patience.Primitive.FiniteLaw

@[simp] public theorem prob_true {a : Type} [Fintype a] (μ : FiniteLaw a) :
    μ.prob (fun _ => True) = 1 := by simp [prob, μ.total]

public theorem prob_congr {a : Type} [Fintype a] (μ : FiniteLaw a) {E F : a → Prop}
    (h : ∀ x, E x ↔ F x) : μ.prob E = μ.prob F := by
  classical
  simp only [prob]; exact Finset.sum_congr rfl fun x _ => by rw [h x]

/-- Product-cylinder law; normalization for unconstrained coordinates is automatic. -/
public theorem independent_rectangle {i : Type} [Fintype i] [DecidableEq i] {a : i → Type}
    [∀ j, Fintype (a j)] (μ : ∀ j, FiniteLaw (a j)) (E : ∀ j, a j → Prop) :
    (independent μ).prob (fun x => ∀ j, E j (x j)) = ∏ j, (μ j).prob (E j) := by
  classical
  unfold prob
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : ∀ j, E j (x j)
  · simp [hx, independent_weight]
  · obtain ⟨j,hj⟩ := not_forall.mp hx
    rw [ite_eq_right hx, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]

public theorem independent_cylinder {i : Type} [Fintype i] [DecidableEq i] {a : i → Type}
    [∀ j, Fintype (a j)] (μ : ∀ j, FiniteLaw (a j)) (s : Finset i)
    (E : ∀ j, a j → Prop) :
    (independent μ).prob (fun x => ∀ j ∈ s, E j (x j)) = ∏ j ∈ s, (μ j).prob (E j) := by
  classical
  rw [independent_rectangle (E := fun j y => j ∈ s → E j y)]
  calc
    _ = ∏ j, if j ∈ s then (μ j).prob (E j) else 1 := by
      apply Finset.prod_congr rfl; intro j _
      by_cases hj : j ∈ s <;> simp [hj]
    _ = _ := by simp

public theorem union_bound {a i : Type} [Fintype a] (μ : FiniteLaw a)
    (s : Finset i) (E : i → a → Prop) (F : a → Prop)
    (hcover : ∀ x, F x → ∃ j ∈ s, E j x) : μ.prob F ≤ ∑ j ∈ s, μ.prob (E j) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro x _
  by_cases hx : F x
  · obtain ⟨j,hj,he⟩ := hcover x hx
    rw [ite_eq_left hx]
    exact le_trans (by rw [ite_eq_left he]) (Finset.single_le_sum
      (f := fun i => if E i x then μ.weight x else 0) (fun i _ => by split <;> simp [μ.nonneg]) hj)
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg (fun _ _ => by split <;> simp [μ.nonneg])

/-- Any a specified bits are true with probability u^a, so a count of at least a
successes costs at most choose(n,a) u^a. The covered event can live in a larger
probability space provided its cylinder probabilities have been checked. -/
public theorem count_tail {a i : Type} [Fintype a] [Fintype i] [DecidableEq i]
    (μ : FiniteLaw a) (success : a → i → Bool) (u : ℝ) (r : ℕ)
    (hcyl : ∀ s : Finset i, μ.prob (fun x => ∀ j ∈ s, success x j = true) = u^s.card) :
    μ.prob (fun x => r ≤ (Finset.univ.filter (fun j => success x j = true)).card) ≤
      ((Fintype.card i).choose r : ℝ)*u^r := by
  classical
  let S := Finset.univ.powersetCard r (α := i)
  have hc : ∀ s ∈ S, μ.prob (fun x => ∀ j ∈ s, success x j = true) = u^r := by
    intro s hs; rw [hcyl, (Finset.mem_powersetCard.mp hs).2]
  apply le_trans (union_bound μ S (fun s x => ∀ j ∈ s, success x j = true) _ ?_)
  · rw [Finset.sum_congr rfl hc]
    simp [S, Finset.card_powersetCard]
  · intro x hx
    obtain ⟨s,hsub,he⟩ := Finset.exists_subset_card_eq hx
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s,he⟩,
      fun j hj => (Finset.mem_filter.mp (hsub hj)).2⟩

end Patience.Primitive.FiniteLaw
