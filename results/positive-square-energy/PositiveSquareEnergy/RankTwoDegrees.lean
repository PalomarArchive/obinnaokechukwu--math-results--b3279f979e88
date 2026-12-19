module

public import PositiveSquareEnergy.LargeRank

@[expose] public section

/-!
# Vertex degrees and deletion errors at cycle rank two

The two cubic vertices give tree deletions. Every other deletion is unicyclic,
and the exceptional set counts exactly those that leave a long odd cycle.
-/

namespace PositiveSquareEnergy

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices whose rank-one deletion contains an odd cycle of length at least five. -/
noncomputable def longOddDeletions : Finset V := by
  classical
  exact univ.filter fun v => deletionRank G v = 1 ∧
    HasLongOddCycle (G.induce (↑(univ.erase v) : Set V))

theorem mem_longOddDeletions (v : V) :
    v ∈ longOddDeletions G ↔ deletionRank G v = 1 ∧
      HasLongOddCycle (G.induce (↑(univ.erase v) : Set V)) := by
  classical
  simp [longOddDeletions]

namespace MinimalCounterexample

variable {G}

/-- The additive rank identity forces exactly two possible degree and rank pairs. -/
theorem rank_two_degree_cases (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hk : G.edgeFinset.card + 1 - Fintype.card V = 2) (v : V) :
    (G.degree v = 3 ∧ deletionRank G v = 0) ∨
      (G.degree v = 2 ∧ deletionRank G v = 1) := by
  have he := deletionRank_add_degree G h.connected hd v
  have hm := h.two_le_degree v
  omega

/-- Exactly two vertices have degree three and all others have degree two. -/
theorem rank_two_degree_counts (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hk : G.edgeFinset.card + 1 - Fintype.card V = 2) :
    degreeCount G 3 = 2 ∧ degreeCount G 2 + 2 = Fintype.card V := by
  have hsum := h.sum_degree_sub_two hk
  have he (v : V) : G.degree v - 2 = if G.degree v = 3 then 1 else 0 := by
    rcases h.rank_two_degree_cases hd hk v with ⟨hv, _⟩ | ⟨hv, _⟩ <;> simp [hv]
  have hthree : degreeCount G 3 = 2 := by
    rw [sum_congr rfl (fun v _ => he v), ← sum_filter, sum_const, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hrest := card_filter_add_card_filter_not (s := univ) (fun v => G.degree v = 3)
  have hfilter : (univ.filter fun v => ¬G.degree v = 3) = univ.filter fun v => G.degree v = 2 := by
    ext v
    have hc := h.rank_two_degree_cases hd hk v
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [hfilter, card_univ] at hrest
  change degreeCount G 3 + degreeCount G 2 = _ at hrest
  exact ⟨hthree, by omega⟩

/-- Choose the two cubic vertices as in `lem:two`. -/
theorem rank_two_vertices (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hk : G.edgeFinset.card + 1 - Fintype.card V = 2) :
    ∃ u w : V, u ≠ w ∧ G.degree u = 3 ∧ G.degree w = 3 ∧
      ∀ v : V, v ≠ u → v ≠ w → G.degree v = 2 := by
  obtain ⟨u, w, huw, hs⟩ := card_eq_two.mp (h.rank_two_degree_counts hd hk).1
  have he (v : V) : G.degree v = 3 ↔ v = u ∨ v = w := by
    have hm := Finset.ext_iff.mp hs v
    simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] using hm
  refine ⟨u, w, huw, (he _).mpr (.inl rfl), (he _).mpr (.inr rfl), ?_⟩
  intro v hvu hvw
  rcases h.rank_two_degree_cases hd hk v with ⟨hv, _⟩ | ⟨hv, _⟩
  · exact ((he v).mp hv).elim (fun h => (hvu h).elim) (fun h => (hvw h).elim)
  · exact hv

/-- The two cubic vertices cannot receive a long odd cycle error. -/
theorem card_longOddDeletions_le (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hk : G.edgeFinset.card + 1 - Fintype.card V = 2) :
    (longOddDeletions G).card + 2 ≤ Fintype.card V := by
  have hsub : longOddDeletions G ⊆ univ.filter fun v => G.degree v = 2 := by
    intro v hv
    have hr := ((mem_longOddDeletions G v).mp hv).1
    have hc := h.rank_two_degree_cases hd hk v
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hc := (h.rank_two_degree_counts hd hk).2
  exact (Nat.add_le_add_right (card_le_card hsub) 2).trans_eq hc

/-- The precise error sum before applying the two counting bounds in `eq:upperloss`. -/
theorem rank_two_deletion_error_sum (h : MinimalCounterexample G) (hd : DeletionsConnected G)
    (hk : G.edgeFinset.card + 1 - Fintype.card V = 2) :
    (∑ v, deletionError G v) =
      (Fintype.card V : ℝ) / 16 + 2 + pentagonDeficit * (longOddDeletions G).card := by
  classical
  have he (v : V) : deletionError G v =
      1 / 16 + (if G.degree v = 3 then (1 : ℝ) else 0) +
        (if v ∈ longOddDeletions G then pentagonDeficit else 0) := by
    rcases h.rank_two_degree_cases hd hk v with ⟨hv, hr⟩ | ⟨hv, hr⟩
    · simp [deletionError, mem_longOddDeletions, hv, hr, add_comm]
    · simp [deletionError, mem_longOddDeletions, hv, hr]
      split <;> simp
  have hs := sum_congr (s₁ := univ) rfl fun v _ => he v
  rw [hs, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    sum_const, sum_const, sum_const, card_univ, filter_mem_eq_inter, univ_inter]
  have hc := (h.rank_two_degree_counts hd hk).1
  unfold degreeCount at hc
  rw [hc]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

end MinimalCounterexample

end PositiveSquareEnergy
