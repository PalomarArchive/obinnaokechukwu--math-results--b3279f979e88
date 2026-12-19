module

public import PositiveSquareEnergy.Minimal

@[expose] public section

/-!
# Cycle rank on induced subgraphs

Starting from a nonempty set inside a connected induced graph, add one
adjacent vertex at a time. Each step supplies a new edge. This proves the
rank comparison used to choose a side of a cut in `lem:nocut`.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The expression m+1−n for the induced graph, its cycle rank when connected. -/
def inducedRank (A : Finset V) : ℕ :=
  (G.induce (A : Set V)).edgeFinset.card + 1 - A.card

theorem card_le_induce_edges_add_one {A : Finset V} (hc : (G.induce (A : Set V)).Connected) :
    A.card ≤ (G.induce (A : Set V)).edgeFinset.card + 1 := by
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  exact (Fintype.card_coe A).symm.trans_le h

omit [DecidableRel G.Adj] in
private theorem exists_crossing_edge {A B : Finset V} (ha : A.Nonempty) (hab : A ⊂ B)
    (hc : (G.induce (B : Set V)).Connected) :
    ∃ x ∈ A, ∃ y ∈ B, y ∉ A ∧ G.Adj x y := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy, hy'⟩ := exists_of_ssubset hab
  by_contra! h
  have hwalk {v w : (B : Set V)} (p : (G.induce (B : Set V)).Walk v w) :
      v.val ∈ A → w.val ∈ A := by
    induction p with
    | nil => exact id
    | @cons v w z hvw _ ih =>
      intro hv
      apply ih
      by_contra hw
      exact h v.val hv w.val w.property hw hvw
  obtain ⟨p⟩ := hc ⟨x, hab.1 hx⟩ ⟨y, hy⟩
  exact hy' (hwalk p hx)

variable [Fintype V] [DecidableEq V]

private theorem card_induce_edges_lt_insert {A : Finset V} {x y : V}
    (hx : x ∈ A) (hy : y ∉ A) (hxy : G.Adj x y) :
    (G.induce (A : Set V)).edgeFinset.card <
      (G.induce (↑(insert y A) : Set V)).edgeFinset.card := by
  rw [← card_filter_edgeFinset_toFinset_subset, ← card_filter_edgeFinset_toFinset_subset]
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨hedge, hsub⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hedge, hsub.trans (subset_insert _ _)⟩
  · intro h
    have he : s(x, y) ∈ G.edgeFinset.filter (fun e => e.toFinset ⊆ insert y A) := by
      simp [Sym2.toFinset_mk_eq, hxy, insert_subset_iff, singleton_subset_iff, hx]
    have hsub := (mem_filter.mp (h he)).2
    exact hy (hsub (by simp [Sym2.toFinset_mk_eq]))

/-- Inside a connected induced supergraph the edge gain dominates the vertex gain. -/
theorem induce_edges_add_card_le {A B : Finset V} (ha : A.Nonempty) (hab : A ⊆ B)
    (hc : (G.induce (B : Set V)).Connected) :
    (G.induce (A : Set V)).edgeFinset.card + B.card ≤
      (G.induce (B : Set V)).edgeFinset.card + A.card := by
  induction hn : B.card - A.card using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases he : A = B
    · subst A
      exact le_rfl
    have hsub := Finset.ssubset_iff_subset_ne.mpr ⟨hab, he⟩
    obtain ⟨x, hx, y, hy, hy', hxy⟩ := exists_crossing_edge G ha hsub hc
    have hi := card_induce_edges_lt_insert G hx hy' hxy
    have hlt : B.card - (insert y A).card < n := by
      rw [card_insert_of_notMem hy']
      have := card_lt_card hsub
      omega
    have he' := ih _ hlt (insert_nonempty y A) (insert_subset hy hab) rfl
    rw [card_insert_of_notMem hy'] at he'
    omega

/-- Monotonicity of induced rank used for the smaller side of a cut. -/
theorem inducedRank_mono {A B : Finset V} (ha : A.Nonempty) (hab : A ⊆ B)
    (hc : (G.induce (B : Set V)).Connected) :
    inducedRank G A ≤ inducedRank G B := by
  have he := induce_edges_add_card_le G ha hab hc
  unfold inducedRank
  omega

end PositiveSquareEnergy
