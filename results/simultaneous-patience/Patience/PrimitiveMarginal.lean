module
public import Patience.PrimitiveProbability

/-! # Exact marginals of the independent sparse-column experiment -/

namespace Patience.Primitive.FiniteLaw

@[simp] public theorem prob_single {a : Type} [Fintype a] (μ : FiniteLaw a) (x : a) :
    μ.prob (fun y => y=x) = μ.weight x := by classical simp [prob]

/-- Equality of every point mass is sufficient for the probability of an arbitrary
pulled-back event. All spaces and sums here are finite. -/
public theorem pullback_of_atoms {a b : Type} [Fintype a] [Fintype b]
    (μ : FiniteLaw a) (ν : FiniteLaw b) (f : a → b)
    (h : ∀ y, μ.prob (fun x => f x = y) = ν.weight y) (E : b → Prop) :
    μ.prob (fun x => E (f x)) = ν.prob E := by
  classical
  unfold prob
  simp_rw [← h,prob]
  calc
    _ = ∑ x, ∑ y, if f x = y ∧ E y then μ.weight x else 0 := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single (f x)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl
      intro y _; by_cases he : E y <;> simp [he]

/-- The product of the entry laws on a selected subset of rows is unchanged after
marginalizing all unselected row entries. No independence of overlapping row sets
is asserted. -/
public theorem iid_selected_rows {a i j : Type} [Fintype a] [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] (μ : FiniteLaw a) (e : i ↪ j)
    (E : (i → a) → Prop) :
    (independent (fun _ : j => μ)).prob (fun x => E (x ∘ e)) =
    (independent (fun _ : i => μ)).prob E := by
  classical
  apply pullback_of_atoms _ _ (fun x => x ∘ e) _ E
  intro y
  let P := fun (z : j) (x : a) => ∀ w, e w = z → x = y w
  have hs : ∀ x : j → a, x ∘ e = y ↔ ∀ z, P z (x z) := by
    intro x; constructor
    · intro H z w hz
      simpa [← hz] using congrFun H w
    · intro H; exact funext (fun w => H (e w) w rfl)
  rw [prob_congr _ hs,independent_rectangle,independent_weight]
  symm
  apply Fintype.prod_of_injective e e.injective
  · intro z hz
    apply (prob_congr _ (F := fun _ => True) _).trans (prob_true _)
    intro q; constructor
    · intro _; trivial
    · intro _ w hw; exact (hz ⟨w, hw⟩).elim
  · intro w
    symm
    apply (prob_congr _ (F := fun x => x = y w) _).trans (prob_single _ _)
    intro q; constructor
    · intro h; exact h w rfl
    · intro h v hv; rw [e.injective hv]; exact h

/-- Projection of each independently sampled column can also be done jointly:
the entire restricted array has the product of its column marginals. -/
public theorem independent_marginal {i a b : Type} [Fintype i] [DecidableEq i]
    [Fintype a] [Fintype b] (μ : i → FiniteLaw a) (ν : i → FiniteLaw b)
    (f : i → a → b) (hf : ∀ j y, (μ j).prob (fun x => f j x = y) = (ν j).weight y)
    (E : (i → b) → Prop) :
    (independent μ).prob (fun x => E (fun j => f j (x j))) = (independent ν).prob E := by
  apply pullback_of_atoms (independent μ) (independent ν) (fun x j => f j (x j)) _ E
  intro y
  rw [prob_congr (independent μ) (E := fun x => (fun j => f j (x j)) = y)
    (F := fun x => ∀ j, f j (x j) = y j) (fun _ => funext_iff),
    independent_rectangle μ (fun j x => f j x = y j),independent_weight]
  exact Finset.prod_congr rfl fun j _ => hf j (y j)

end Patience.Primitive.FiniteLaw
