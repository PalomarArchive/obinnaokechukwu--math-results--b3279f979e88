module

public import GraphSpectrum.Parameters
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Labels for Fritz's fractional construction

In §6.3, joining copies of a target repeats a labeling at the same ratio.
The complement of an independent blow-up adds a complete inner factor, so
two successive label indices can be packed into one.
-/

namespace GraphSpectrum.Fritz

universe u

/-- Map the join of m copies of the j-th target to the (m * j)-th target. -/
private theorem join_copies (F : Family.{u}) (m j : ℕ) :
    ∃ a : Fin m → F.V j → F.V (m * j), ∀ p q x y,
      p ≠ q ∨ (F.T j).Adj x y → (F.T (m * j)).Adj (a p x) (a q y) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun p => Fin.elim0 p⟩
  | succ m ih =>
    rw [Nat.succ_mul]
    obtain ⟨a, ha⟩ := ih
    obtain ⟨l, r, hl, hr, cross⟩ := F.join (m * j) j
    refine ⟨Fin.cases (motive := fun _ => F.V j → F.V (m * j + j)) r
      (fun p x => l (a p x)), ?_⟩
    intro p q x y h
    cases p using Fin.cases <;> cases q using Fin.cases
    · exact hr x y (h.resolve_left (not_not.mpr rfl))
    · exact (cross _ _).symm
    · exact cross _ _
    · exact hl _ _ (ha _ _ x y (h.imp_left fun hpq heq => hpq (congrArg Fin.succ heq)))

/-- Give each vertex a distinct copy of a fixed vertex of the first target. -/
theorem labels_one (F : Family.{u}) (X : Graph) (hX : Nonempty X.V) :
    ∃ j : ℕ, 0 < j ∧ Labels F X j 1 := by
  obtain ⟨a, ha⟩ := join_copies F (Fintype.card X.V) 1
  obtain ⟨v⟩ := F.one
  refine ⟨Fintype.card X.V * 1, Nat.mul_pos (Fintype.card_pos_iff.mpr hX) Nat.one_pos,
    fun x _ => a (Fintype.equivFin X.V x) v, ?_⟩
  rintro x y i k (h | ⟨_, h⟩)
  · exact ha _ _ _ _ (.inl ((Fintype.equivFin X.V).injective.ne h.ne))
  · exact (h (Subsingleton.elim i k)).elim

private theorem compl_blowup_adj (X : Graph) {m : ℕ} (x y : X.V) (p q : Fin m) :
    (X.blowup m).graphᶜ.Adj (x, p) (y, q) ↔
      X.graphᶜ.Adj x y ∨ (x = y ∧ p ≠ q) := by
  have compl (Y : Graph) (a b : Y.V) : Y.graphᶜ.Adj a b ↔ ¬ Y.conf a b := by
    simp only [Graph.conf, SimpleGraph.compl_adj, not_or]
  refine (compl (X.blowup m) (x, p) (y, q)).trans ?_
  refine (not_congr (Graph.conf_blowup (G := X) (x, p) (y, q))).trans ?_
  rw [SimpleGraph.compl_adj]
  by_cases hxy : x = y
  · subst y
    simp
  · simp [hxy]

private theorem packed_adj (X : Graph) {m e : ℕ} (x y : X.V) (p q : Fin m) (i k : Fin e) :
    ((X.blowup m).graphᶜ.Adj (x, p) (y, q) ∨ ((x, p) = (y, q) ∧ i ≠ k)) ↔
      X.graphᶜ.Adj x y ∨ (x = y ∧ finProdFinEquiv (p, i) ≠ finProdFinEquiv (q, k)) := by
  rw [compl_blowup_adj]
  simp only [ne_eq, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  tauto

/-- Packing the two complete factors into one preserves labelability in both directions. -/
theorem labels_blowup_iff (F : Family.{u}) (X : Graph) (m j e : ℕ) :
    Labels F (X.blowup m) j e ↔ Labels F X j (m * e) := by
  let pack : Fin m × Fin e ≃ Fin (m * e) := finProdFinEquiv
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun x z => a (x, (pack.symm z).1) (pack.symm z).2, ?_⟩
    intro x y z w
    obtain ⟨⟨p, i⟩, rfl⟩ := pack.surjective z
    obtain ⟨⟨q, k⟩, rfl⟩ := pack.surjective w
    intro h
    simpa only [Equiv.symm_apply_apply] using
      ha (x, p) (y, q) i k ((packed_adj X x y p q i k).mpr h)
  · rintro ⟨a, ha⟩
    refine ⟨fun v i => a v.1 (pack (v.2, i)), ?_⟩
    rintro ⟨x, p⟩ ⟨y, q⟩ i k h
    exact ha x y _ _ ((packed_adj X x y p q i k).mp h)

/-- Use one copy of the original target per group of labels. -/
theorem labels_repeat (F : Family.{u}) (X : Graph) (m : ℕ) {j e : ℕ}
    (h : Labels F X j e) : Labels F X (m * j) (m * e) := by
  apply (labels_blowup_iff F X m (m * j) e).mp
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := join_copies F m j
  refine ⟨fun v i => b v.2 (a v.1 i), ?_⟩
  rintro ⟨x, p⟩ ⟨y, q⟩ i k (h | ⟨h, hi⟩)
  · rcases (compl_blowup_adj X x y p q).mp h with hxy | ⟨_, hpq⟩
    · exact hb p q _ _ (.inr (ha x y i k (.inl hxy)))
    · exact hb p q _ _ (.inl hpq)
  · exact hb p q _ _ (.inr (ha x y i k (.inr ⟨congrArg Prod.fst h, hi⟩)))

end GraphSpectrum.Fritz
