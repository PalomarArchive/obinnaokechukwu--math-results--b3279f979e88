module

public import PositiveSquareEnergy.RankOne
public import PositiveSquareEnergy.Gap

@[expose] public section

/-!
# Ordinary connected graphs

The five rows of `tab:rank` give the equality characterization and
the strict triangle bound in `cor:ordinary`. In rank one the conclusions
apply to every traversal of a simple cycle.
-/

namespace PositiveSquareEnergy

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All rows of the ordinary rank table, with the unicyclic length read from a simple cycle. -/
theorem ordinary_rank_table (hc : G.Connected) :
    (G.edgeFinset.card + 1 - Fintype.card V = 0 →
      G.IsTree ∧ graphPositiveEnergy G = (Fintype.card V : ℝ) - 1) ∧
    (G.edgeFinset.card + 1 - Fintype.card V = 1 →
      (∃ (x : V) (p : G.Walk x x), p.IsCycle) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle →
        (p.length % 4 = 1 → (Fintype.card V : ℝ) - pentagonDeficit ≤ graphPositiveEnergy G ∧
          graphPositiveEnergy G < (Fintype.card V : ℝ)) ∧
        (Even p.length → graphPositiveEnergy G = (Fintype.card V : ℝ)) ∧
        (p.length % 4 = 3 → graphPositiveEnergy G > (Fintype.card V : ℝ))) ∧
    (2 ≤ G.edgeFinset.card + 1 - Fintype.card V →
      graphPositiveEnergy G > (Fintype.card V : ℝ) + 1 / 16) := by
  refine ⟨graphPositiveEnergy_of_rank_zero hc, ?_, ?_⟩
  · intro hr
    have hm : G.edgeFinset.card = Fintype.card V := by omega
    exact ⟨exists_cycle_of_unicyclic hc hm, fun _ p hp => graphPositiveEnergy_of_unicyclic hc hm p hp⟩
  · intro hr
    exact ordinaryGap V G hc (by omega)

theorem graphPositiveEnergy_eq_card_iff (hc : G.Connected) :
    graphPositiveEnergy G = (Fintype.card V : ℝ) ↔
      G.IsBipartite ∧ G.edgeFinset.card = Fintype.card V := by
  refine ⟨fun he => ?_, fun h => graphPositiveEnergy_eq_card_of_isBipartite h.1 h.2⟩
  obtain ⟨ht, hu, hg⟩ := ordinary_rank_table hc
  have hm : G.edgeFinset.card = Fintype.card V := by
    rcases lt_trichotomy G.edgeFinset.card (Fintype.card V) with hl | hl | hl
    · have := (ht (by omega)).2
      linarith
    · exact hl
    · have := hg (by omega)
      linarith
  obtain ⟨⟨x, p, hp⟩, hs⟩ := hu (by omega)
  have hev : Even p.length := by
    have h1 : p.length % 4 ≠ 1 := fun h => ((hs x p hp).1 h).2.ne he
    have h3 : p.length % 4 ≠ 3 := fun h => ((hs x p hp).2.2 h).ne' he
    exact Nat.even_iff.mpr (by omega)
  exact ⟨isBipartite_of_unicyclic_even hc hm p hp hev, hm⟩

theorem graphPositiveEnergy_gt_card_of_triangle (hc : G.Connected)
    (ht : ∃ T : Finset V, G.IsNClique 3 T) :
    graphPositiveEnergy G > (Fintype.card V : ℝ) := by
  obtain ⟨x, p, hp, hl⟩ := is3Clique_iff_exists_cycle_length_three.mp ht
  obtain ⟨htree, hu, hg⟩ := ordinary_rank_table hc
  rcases lt_trichotomy G.edgeFinset.card (Fintype.card V) with hm | hm | hm
  · exact ((htree (by omega)).1.isAcyclic p hp).elim
  · exact ((hu (by omega)).2 x p hp).2.2 (by omega)
  · have := hg (by omega)
    linarith

end PositiveSquareEnergy
