module

public import PositiveSquareEnergy.Minimal
public import PositiveSquareEnergy.Phase
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# Leaf absorption down to a chosen cycle

A copy of a cycle survives every leaf deletion. If no leaves remain,
handshaking and connectedness make the copy an isomorphism. The resulting
realization has the original matrix, with all surviving roots identified.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem degree_cycleGraph {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) :
    (cycleGraph ℓ).degree i = 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  exact cycleGraph_degree_three_le

omit [DecidableEq V] in
private theorem regular_of_no_leaf (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V)
    (hn : ∀ v, G.degree v ≠ 1) [Nontrivial V] (v : V) : G.degree v = 2 := by
  have hlow (u : V) : 2 ≤ G.degree u := by
    have hp := hc.preconnected.degree_pos_of_nontrivial u
    have hne := hn u
    omega
  apply le_antisymm _ (hlow v)
  by_contra! h
  have hh : ∑ _ : V, 2 < ∑ u : V, G.degree u :=
    sum_lt_sum (fun i _ => hlow i) ⟨v, mem_univ _, h⟩
  rw [sum_const, card_univ, smul_eq_mul, G.sum_degrees_eq_twice_card_edges, hm,
    Nat.mul_comm] at hh
  exact lt_irrefl _ hh

omit [DecidableEq V] in
/-- A given cycle copy in a connected leaf-free unicyclic graph covers it isomorphically. -/
theorem exists_cycle_iso_of_no_leaf (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V)
    (hn : ∀ v, G.degree v ≠ 1) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (c : Copy (cycleGraph ℓ) G) :
    ∃ e : cycleGraph ℓ ≃g G, ∀ i, e i = c i := by
  have : Nontrivial V := by
    have hcard := Fintype.card_le_of_injective _ c.injective
    rw [Fintype.card_fin] at hcard
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmap (i : Fin ℓ) : Function.Surjective (c.mapNeighborSet i) := by
    apply (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨(c.mapNeighborSet i).injective, ?_⟩).2
    rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree,
      degree_cycleGraph hℓ, regular_of_no_leaf hc hm hn]
  have along {u v : V} (p : G.Walk u v) : (∃ i, c i = u) → ∃ i, c i = v := by
    induction p with
    | nil => exact id
    | @cons u v w huv p ih =>
      rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmap i ⟨v, huv⟩
      exact ih ⟨j.val, congrArg Subtype.val hj⟩
  have hin : Function.Surjective c := by
    intro v
    let i : Fin ℓ := ⟨0, by omega⟩
    obtain ⟨p⟩ := hc (c i) v
    exact along p ⟨i, rfl⟩
  refine ⟨⟨Equiv.ofBijective c ⟨c.injective, hin⟩, ?_⟩, fun i => rfl⟩
  intro i j
  change G.Adj (c i) (c j) ↔ (cycleGraph ℓ).Adj i j
  refine ⟨fun h => ?_, c.toHom.map_adj⟩
  obtain ⟨k, hk⟩ := hmap i ⟨c j, h⟩
  have hkj : k.val = j := c.injective (congrArg Subtype.val hk)
  exact hkj ▸ k.property

private theorem copy_erase {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (c : Copy (cycleGraph ℓ) G)
    (v : V) (hv : G.degree v = 1) :
    cycleGraph ℓ ⊑ G.induce (↑(univ.erase v) : Set V) := by
  have hne (i : Fin ℓ) : c i ≠ v := by
    intro he
    have h := c.degree_le i
    rw [degree_cycleGraph hℓ, he, hv] at h
    omega
  exact ⟨⟨⟨fun i => ⟨c i, mem_erase.mpr ⟨hne i, mem_univ _⟩⟩,
    fun h => c.toHom.map_adj h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

/-- Reduce any realization to the length of a chosen simple cycle as in `cor:unicyclic`.
The full matrix and surviving roots agree under the displayed maps, the phase and
signed loss are unchanged, and each removed vertex costs at least one unit. -/
theorem Realization.exists_cycle_reduction (R : Realization G)
    (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V)
    {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (_ : DecidableRel H.Adj) (_ : cycleGraph p.length ≃g H) (S : Realization H)
      (f : H ↪g G) (e : S.Index ≃ R.Index),
      Fintype.card W = p.length ∧ H.edgeFinset.card = p.length ∧
      S.matrix = R.matrix.submatrix e e ∧ (∀ v, e (S.root v) = R.root (f v)) ∧
      phase S.matrix S.hermitian = phase R.matrix R.hermitian ∧
      S.baseWeight - S.cost = R.baseWeight - R.cost ∧
      S.cost + ((Fintype.card V : ℝ) - p.length) ≤ R.cost := by
  have hℓ := hp.three_le_length
  obtain ⟨c⟩ : cycleGraph p.length ⊑ G :=
    (cycleGraph_isContained_iff hℓ).mpr ⟨x, p, hp, rfl⟩
  generalize p.length = ℓ at hℓ c ⊢
  clear hp p x
  induction hV : Fintype.card V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases h : ∃ v, G.degree v = 1
    · obtain ⟨v, hv⟩ := h
      obtain ⟨w, hvw, honly⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      obtain ⟨c'⟩ := copy_erase hℓ c v hv
      have hv' := card_vertices_erase_add_one v
      have hm' := card_edges_erase_add_degree G v
      have hc' := connected_erase_of_degree_eq_one G hc v hv
      obtain ⟨W, fw, dw, H, da, iso, S, f, e, hcard, hedge, hmatrix, hroot, hphase, hloss, hcost⟩ :=
        ih (Fintype.card (↑(univ.erase v) : Set V)) (by omega) (R.absorbLeaf v w hvw honly)
          hc' (by omega) c' rfl
      refine ⟨W, fw, dw, H, da, iso, S, (SimpleGraph.Embedding.induce _).comp f, e,
        hcard, hedge, hmatrix, hroot, hphase, ?_, ?_⟩
      · rw [R.absorbLeaf_baseWeight v w hvw honly, R.absorbLeaf_cost v w hvw honly,
          add_sub_add_right_eq_sub]
        exact hloss
      · rw [R.absorbLeaf_cost v w hvw honly, ← hV, ← hv', Nat.cast_add, Nat.cast_one]
        have hunit : 1 ≤ ‖R.base v w‖ ^ 2 := one_le_pow₀ (R.edgeBound v w hvw)
        linarith only [hcost, hunit]
    · push Not at h
      obtain ⟨e, _⟩ := exists_cycle_iso_of_no_leaf hc hm h hℓ c
      have he : Fintype.card V = ℓ := (Fintype.card_congr e.toEquiv).symm.trans (Fintype.card_fin _)
      refine ⟨V, inferInstance, inferInstance, G, inferInstance, e, R, .refl, Equiv.refl _,
        he, hm.trans he, rfl, fun _ => rfl, rfl, rfl, ?_⟩
      rw [← hV, he, sub_self, add_zero]

end PositiveSquareEnergy
