module
public import Patience.PrimitivePivot

/-! # Conditioning a finite iid sample after a coordinate permutation -/

namespace Patience.Primitive.FiniteLaw

/-- If the nonpivot variables are held fixed and at most one pivot assignment can
be accepted, d pivot coordinates each of point mass ≤p cost at most p^d. The
conclusion is for the original product law, not a separately randomized model. -/
public theorem iid_pivot_fiber {i j m a : Type} [Fintype i] [DecidableEq i]
    [Fintype j] [DecidableEq j] [Fintype m] [DecidableEq m] [Fintype a]
    (μ : FiniteLaw a) (e : (i ⊕ j) ≃ m) (p : ℝ) (hp : 0 ≤ p) (ha : ∀ x, μ.weight x ≤ p)
    (E : (m → a) → Prop)
    (unique : ∀ (y : j → a) (x z : i → a), E ((Sum.elim x y) ∘ e.symm) →
      E ((Sum.elim z y) ∘ e.symm) → x = z) :
    (independent (fun _ : m => μ)).prob E ≤ p^Fintype.card i := by
  classical
  let R := independent fun _ : i => μ
  let S := independent fun _ : j => μ
  let g : ((j → a) × (i → a)) ≃ (m → a) :=
    (Equiv.prodComm _ _).trans ((Equiv.sumArrowEquivProdArrow i j a).symm.trans (e.arrowCongr (Equiv.refl _)))
  have he : (independent (fun _ : m => μ)).prob E =
      (pair S R).prob (fun xy => E (g xy)) := by
    unfold prob
    rw [← g.sum_comp]
    apply Finset.sum_congr rfl; rintro ⟨y,x⟩ _
    by_cases hx : E (g (y,x))
    · simp only [hx,ite_true,independent_weight,pair,R,S]
      rw [← e.prod_comp (fun k => μ.weight (g (y,x) k))]
      simp [g, Fintype.prod_sum_type,mul_comm]
    · simp [hx]
  rw [he]
  apply fiber_bound S R _ unique _ (pow_nonneg hp _)
  intro x
  rw [show R.weight x = ∏ k, μ.weight (x k) from independent_weight _ _]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun k : i => μ.weight (x k))
    (g := fun _ => p) (fun k _ => μ.nonneg _) (fun k _ => ha _)

end Patience.Primitive.FiniteLaw
