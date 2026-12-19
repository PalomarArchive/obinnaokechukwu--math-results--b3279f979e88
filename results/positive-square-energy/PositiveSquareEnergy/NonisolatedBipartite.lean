module

public import PositiveSquareEnergy.Interface
public import PositiveSquareEnergy.Randic
public import PositiveSquareEnergy.Spectral

@[expose] public section

/-!
# Complete bipartite graphs with isolated vertices

The equality case of `prop:trianglefree` concerns only the subgraph
on nonisolated vertices. Edge counts, endpoint degrees, the Randić index
and the positive square energy below all refer to the original graph.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V)

section Complete

variable {r s : ℕ}
  (e : G.induce {v | ¬G.IsIsolated v} ≃g completeBipartiteGraph (Fin r) (Fin s))
include e

theorem bipartite_of_completeBipartiteSupport_iso : G.IsBipartite := by
  classical
  obtain ⟨c⟩ := IsBipartite.completeBipartiteGraph (Fin r) (Fin s)
  refine ⟨⟨fun x => if h : ¬G.IsIsolated x then c (e ⟨x, h⟩) else 0, ?_⟩⟩
  intro x y h
  rw [dite_eq_left h.not_isIsolated_left, dite_eq_left h.not_isIsolated_right]
  exact c.valid (e.map_rel_iff.mpr h)

variable [Fintype V] [DecidableRel G.Adj]

theorem card_edges_of_completeBipartiteSupport_iso : G.edgeFinset.card = r * s := by
  classical
  have hsub : G.support ⊆ {v | ¬G.IsIsolated v} :=
    fun _ h => G.mem_support_iff_not_isIsolated.mp h
  rw [← G.card_edgeFinset_induce_of_support_subset hsub, e.card_edgeFinset_eq]
  have hc := encard_edgeSet_completeBipartiteGraph (W₁ := Fin r) (W₂ := Fin s)
  rw [Set.encard_eq_coe_toFinset_card] at hc
  simpa [SimpleGraph.edgeFinset] using congrArg ENat.toNat hc

theorem degree_mul_of_completeBipartiteSupport_iso {u v : V} (h : G.Adj u v) :
    G.degree u * G.degree v = r * s := by
  classical
  let H := completeBipartiteGraph (Fin r) (Fin s)
  let a : {v | ¬G.IsIsolated v} := ⟨u, h.not_isIsolated_left⟩
  let b : {v | ¬G.IsIsolated v} := ⟨v, h.not_isIsolated_right⟩
  have hsub : G.support ⊆ {v | ¬G.IsIsolated v} :=
    fun _ ha => G.mem_support_iff_not_isIsolated.mp ha
  have he (i : {v | ¬G.IsIsolated v}) : H.degree (e i) = G.degree i.val :=
    (e.degree_eq i).trans (G.degree_induce_of_support_subset hsub i)
  have ha : H.Adj (e a) (e b) := e.map_rel_iff.mpr h
  have hl (i : Fin r) : H.degree (.inl i) = s := by
    have hd := H.degree_eq_sum_if_adj (R := ℕ) (.inl i)
    rw [Fintype.sum_sum_type] at hd
    simpa [H] using hd
  have hr (i : Fin s) : H.degree (.inr i) = r := by
    have hd := H.degree_eq_sum_if_adj (R := ℕ) (.inr i)
    rw [Fintype.sum_sum_type] at hd
    simpa [H] using hd
  change G.degree a.val * G.degree b.val = _
  rw [← he, ← he]
  generalize e a = i, e b = j at ha ⊢
  cases i <;> cases j <;> simp [H] at ha
  · rw [hl, hr, Nat.mul_comm]
  · rw [hr, hl]

theorem randicIndex_of_completeBipartiteSupport_iso (hr : 0 < r) (hs : 0 < s) :
    randicIndex G = Real.sqrt ((r : ℝ) * s) := by
  have hp : 0 < (r : ℝ) * s := by positivity
  calc
    _ = ∑ _e ∈ G.edgeFinset, 1 / Real.sqrt ((r : ℝ) * s) := by
      refine sum_congr rfl fun edge he => ?_
      obtain ⟨x, y⟩ := edge
      have h : G.Adj x y := mem_edgeFinset.mp he
      have hd : (G.degree x : ℝ) * G.degree y = (r : ℝ) * s := by
        exact_mod_cast degree_mul_of_completeBipartiteSupport_iso G e h
      rw [edgeDegreeRoot_mk, hd]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_edges_of_completeBipartiteSupport_iso G e,
        Nat.cast_mul, mul_one_div, div_eq_iff (Real.sqrt_pos_of_pos hp).ne']
      exact (Real.mul_self_sqrt hp.le).symm

theorem graphPositiveEnergy_of_completeBipartiteSupport_iso [DecidableEq V] :
    graphPositiveEnergy G = (r : ℝ) * s := by
  rw [graphPositiveEnergy_of_isBipartite G (bipartite_of_completeBipartiteSupport_iso G e),
    card_edges_of_completeBipartiteSupport_iso G e, Nat.cast_mul]

end Complete

end PositiveSquareEnergy
