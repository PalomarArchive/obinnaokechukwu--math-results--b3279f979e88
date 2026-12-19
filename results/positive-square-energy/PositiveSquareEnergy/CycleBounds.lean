module

public import PositiveSquareEnergy.Interface
public import PositiveSquareEnergy.Bipartite

@[expose] public section

/-!
# The pentagon deficit and the rank-one lower bounds

The analytic estimates on attachment infima in `cor:unicyclic` are collected in
`UnicyclicBounds`. The final implication makes explicit the case split used in
the deletion argument.
-/

namespace PositiveSquareEnergy

universe u

/-- The lower comparison used in the rank-two calculation. -/
theorem one_fifth_lt_pentagonDeficit : 1 / 5 < pentagonDeficit := by
  unfold pentagonDeficit
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith [Real.sqrt_nonneg (5 : ℝ)]

/-- The upper comparison used for both rank cases. -/
theorem pentagonDeficit_lt_nineteen_div_eighty : pentagonDeficit < 19 / 80 := by
  unfold pentagonDeficit
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith [Real.sqrt_nonneg (5 : ℝ)]

/-- Existence of an odd simple cycle of length at least five. -/
def HasLongOddCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ Odd p.length ∧ 5 ≤ p.length

/-- The two attachment-infimum assertions of `cor:unicyclic`. -/
def UnicyclicBounds : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.edgeFinset.card = Fintype.card V →
      (Fintype.card V : ℝ) - pentagonDeficit ≤ attachmentInf G ∧
        ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even p.length ∨ p.length = 3 →
          (Fintype.card V : ℝ) ≤ attachmentInf G

/-- In rank one, absence of long odd cycles gives the stronger of the two bounds. -/
theorem UnicyclicBounds.of_not_hasLongOddCycle (h : UnicyclicBounds.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V) (ho : ¬ HasLongOddCycle G) :
    (Fintype.card V : ℝ) ≤ attachmentInf G := by
  have hn : ¬ G.IsAcyclic := by
    intro ha
    have ht : G.IsTree := ⟨hc, ha⟩
    have he := ht.card_edgeFinset
    omega
  unfold SimpleGraph.IsAcyclic at hn
  push Not at hn
  obtain ⟨x, p, hp⟩ := hn
  apply (h V G hc hm).2 x p hp
  by_contra! he
  have h3 := hp.three_le_length
  have hodd := Nat.not_even_iff_odd.mp he.1
  refine ho ⟨x, p, hp, hodd, ?_⟩
  obtain ⟨k, hk⟩ := hodd
  omega

end PositiveSquareEnergy
