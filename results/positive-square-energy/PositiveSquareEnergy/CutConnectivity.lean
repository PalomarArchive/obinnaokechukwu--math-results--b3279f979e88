module

public import PositiveSquareEnergy.CutSide
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Connectivity and smaller sides of a cut

The two sides of a connected graph are connected through the common vertex.
A disconnected induced subgraph contains a nonempty part disjoint from any
specified connected subset. This yields the two smaller sides in `lem:nocut`.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V} {U : Finset V}

/-- The side containing U is connected through the common vertex. -/
theorem CutSide.connected_insert (h : CutSide G u U) (hc : G.Connected) :
    (G.induce (↑(insert u U) : Set V)).Connected := by
  let S := insert u U
  have hu : u ∈ S := mem_insert_self _ _
  have walk {x y : V} (p : G.Walk x y) (hx : x ∈ S) (hy : y = u) :
      (G.induce (S : Set V)).Reachable ⟨x, hx⟩ ⟨u, hu⟩ := by
    induction p with
    | nil => subst_vars; exact .refl _
    | @cons x y z hxy _ ih =>
      rcases mem_insert.mp hx with he | hmem
      · subst x
        exact .refl _
      · have hnext : y ∈ S := mem_insert.mpr (h.closed x hmem y hxy).symm
        have hadj : (G.induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hnext⟩ := hxy
        exact hadj.reachable.trans (ih hnext hy)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, hu⟩, ?_⟩
  intro v
  obtain ⟨p⟩ := hc v.val u
  exact (walk p v.property rfl).symm

omit [DecidableEq V] in
private theorem connected_singleton (G : SimpleGraph V) (x : V) :
    (G.induce (↑({x} : Finset V) : Set V)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, mem_singleton_self _⟩, ?_⟩
  rintro ⟨y, hy⟩
  have he : y = x := mem_singleton.mp hy
  subst y
  exact .refl _

omit [DecidableEq V] in
private theorem exists_closed_part {S T : Finset V} (hs : (G.induce (S : Set V)).Connected)
    (hst : S ⊆ T) (hn : ¬(G.induce (T : Set V)).Connected) :
    ∃ W : Finset V, W.Nonempty ∧ W ⊆ T ∧ Disjoint W S ∧
      ∀ v ∈ W, ∀ w ∈ T, G.Adj v w → w ∈ W := by
  classical
  obtain ⟨x⟩ := hs.nonempty
  let t : (T : Set V) := ⟨x.val, hst x.property⟩
  let W := T.filter fun v => ∃ hv : v ∈ T, ¬(G.induce (T : Set V)).Reachable t ⟨v, hv⟩
  refine ⟨W, ?_, filter_subset _ _, ?_, ?_⟩
  · by_contra h
    apply hn
    refine (connected_iff_exists_forall_reachable _).mpr ⟨t, ?_⟩
    rintro ⟨v, hv⟩
    by_contra hnr
    exact h ⟨v, mem_filter.mpr ⟨hv, hv, hnr⟩⟩
  · refine disjoint_left.mpr ?_
    intro v hv hvs
    obtain ⟨hvt, hnr⟩ := (mem_filter.mp hv).2
    have hi : (S : Set V) ⊆ T := hst
    exact hnr ((hs x ⟨v, hvs⟩).map (G.induceHomOfLE hi).toHom)
  · intro v hv w hw hvw
    obtain ⟨hvt, hnr⟩ := (mem_filter.mp hv).2
    have hadj : (G.induce (T : Set V)).Adj ⟨w, hw⟩ ⟨v, hvt⟩ := hvw.symm
    exact mem_filter.mpr ⟨hw, hw, fun hr => hnr (hr.trans hadj.reachable)⟩

omit [DecidableEq V] in
/-- A disconnected interior admits a proper smaller side at the same vertex. -/
theorem CutSide.exists_smaller_of_not_connected (h : CutSide G u U) (hne : U.Nonempty)
    (hn : ¬(G.induce (U : Set V)).Connected) :
    ∃ W : Finset V, CutSide G u W ∧ W.Nonempty ∧ W ⊂ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨W, hw, hsub, hdis, hclosed⟩ := exists_closed_part (connected_singleton G x)
    (singleton_subset_iff.mpr hx) hn
  refine ⟨W, ⟨fun hu => h.notMem (hsub hu), ?_⟩, hw, ?_⟩
  · intro v hv w hvw
    exact (h.closed v (hsub hv) w hvw).imp_left fun hm => hclosed v hv w hm hvw
  · exact (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨x, hx, fun hx' => disjoint_left.mp hdis hx' (mem_singleton_self _)⟩

variable [Fintype V]

/-- The retained side remains connected even when it is a singleton. -/
theorem CutSide.connected_exterior (h : CutSide G u U) (hc : G.Connected) :
    (G.induce (↑(univ \ U) : Set V)).Connected := by
  rw [← h.insert_opposite]
  exact h.opposite.connected_insert hc

private theorem exists_cutSide_avoiding {S : Finset V} (hs : (G.induce (S : Set V)).Connected)
    (hu : u ∉ S) (hd : ¬(G.induce (↑(univ.erase u) : Set V)).Connected) :
    ∃ U : Finset V, CutSide G u U ∧ U.Nonempty ∧ Disjoint U S := by
  have hsub : S ⊆ univ.erase u := fun v hv =>
    mem_erase.mpr ⟨fun he => hu (he ▸ hv), mem_univ _⟩
  obtain ⟨W, hw, hW, hdis, hclosed⟩ := exists_closed_part hs hsub hd
  refine ⟨W, ⟨fun h => notMem_erase _ _ (hW h), ?_⟩, hw, hdis⟩
  intro v hv w hvw
  by_cases he : w = u
  · exact Or.inr he
  · exact Or.inl (hclosed v hv w (mem_erase.mpr ⟨he, mem_univ _⟩) hvw)

/-- A disconnected deletion yields two nonempty separated interiors. -/
theorem exists_cutSide_of_not_connected_erase (G : SimpleGraph V) (u : V) (hn : 2 ≤ Fintype.card V)
    (hd : ¬(G.induce (↑(univ.erase u) : Set V)).Connected) :
    ∃ U : Finset V, CutSide G u U ∧ U.Nonempty ∧ (univ \ insert u U).Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x, hx⟩ := exists_ne u
  obtain ⟨U, h, hne, hdis⟩ := exists_cutSide_avoiding (connected_singleton G x)
    (by simp [Ne.symm hx]) hd
  have hnx : x ∉ U := fun hm => disjoint_left.mp hdis hm (mem_singleton_self _)
  exact ⟨U, h, hne, x, mem_sdiff.mpr ⟨mem_univ _, by simp [hx, hnx]⟩⟩

/-- The exterior stays connected when deleting v in U, so another side misses it. -/
theorem CutSide.exists_nested_of_not_connected_erase (h : CutSide G u U) (hc : G.Connected)
    {v : V} (hv : v ∈ U) (hd : ¬(G.induce (↑(univ.erase v) : Set V)).Connected) :
    ∃ W : Finset V, CutSide G v W ∧ W.Nonempty ∧ W ⊆ U.erase v := by
  have hv' : v ∉ univ \ U := by simp [hv]
  obtain ⟨W, hw, hne, hdis⟩ := exists_cutSide_avoiding (h.connected_exterior hc) hv' hd
  refine ⟨W, hw, hne, ?_⟩
  intro x hx
  refine mem_erase.mpr ⟨fun he => hw.notMem (he ▸ hx), ?_⟩
  by_contra hnx
  exact disjoint_left.mp hdis hx (mem_sdiff.mpr ⟨mem_univ _, hnx⟩)

/-- A walk in the erased graph cannot leave a separated interior. -/
theorem CutSide.not_connected_erase (h : CutSide G u U) (hne : U.Nonempty)
    (ho : (univ \ insert u U).Nonempty) :
    ¬(G.induce (↑(univ.erase u) : Set V)).Connected := by
  intro hc
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := ho
  have walk {v w : (↑(univ.erase u) : Set V)}
      (p : (G.induce (↑(univ.erase u) : Set V)).Walk v w) : v.val ∈ U → w.val ∈ U := by
    induction p with
    | nil => exact id
    | @cons v w z hvw _ ih =>
      exact fun hv => ih ((h.closed v.val hv w.val hvw).resolve_right (mem_erase.mp w.property).1)
  have hxu : x ≠ u := fun e => h.notMem (e ▸ hx)
  have hyu : y ≠ u := fun e => (mem_sdiff.mp hy).2 (mem_insert.mpr (.inl e))
  obtain ⟨p⟩ := hc ⟨x, mem_erase.mpr ⟨hxu, mem_univ _⟩⟩ ⟨y, mem_erase.mpr ⟨hyu, mem_univ _⟩⟩
  exact (mem_sdiff.mp hy).2 (mem_insert.mpr (.inr (walk p hx)))

end PositiveSquareEnergy
