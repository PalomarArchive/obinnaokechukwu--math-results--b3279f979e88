module

public import PositiveSquareEnergy.CycleReduction
public import PositiveSquareEnergy.Triangle
public import PositiveSquareEnergy.CycleBounds
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

@[expose] public section

/-!
# Unicyclic comparisons and the ordinary sign

Leaf absorption reduces the infimum and sign assertions of `cor:unicyclic`
to pure cycles. The even and triangle estimates are unconditional. The
longer odd cycle estimates are explicit inputs to the two general implications.
-/

namespace PositiveSquareEnergy

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The cost estimate still needed for an odd cycle of length at least five. -/
def LongOddCycleCost : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ),
    Odd ℓ → 5 ≤ ℓ → (cycleGraph ℓ ≃g G) → ∀ R : Realization G,
      (ℓ : ℝ) - pentagonDeficit ≤ R.cost

/-- The pointwise phase sign still needed on longer odd cycles with ordinary base entries. -/
def LongOddCycleSign : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ),
    Odd ℓ → 5 ≤ ℓ → (cycleGraph ℓ ≃g G) → ∀ R : Realization G,
      (∀ u v, G.Adj u v → R.base u v = 1) →
        ∀ t, 0 < t → Real.sign (phase R.matrix R.hermitian t) = (-1 : ℝ) ^ ((ℓ - 1) / 2)

/-- The stronger bound in `cor:unicyclic` holds for any chosen even cycle or triangle. -/
theorem attachmentInf_unicyclic_of_even_or_triangle (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (he : Even p.length ∨ p.length = 3) :
    (Fintype.card V : ℝ) ≤ attachmentInf G := by
  have : Nonempty (Realization G) := realization_nonempty G
  refine le_ciInf fun R : Realization G => ?_
  obtain ⟨W, fw, dw, H, da, iso, S, _, _, hcW, heH, _, _, _, _, hcost⟩ :=
    R.exists_cycle_reduction hc hm p hp
  have hb : S.baseWeight ≤ S.cost := by
    rcases he with heven | hthree
    · have hb : H.IsBipartite :=
        Colorable.of_hom iso.symm.toHom (IsBipartite.cycleGraph_of_even heven)
      exact (S.cost_of_isBipartite hb).symm.le
    · exact S.baseWeight_le_cost_of_three (hcW.trans hthree)
  have hmS := S.card_edgeFinset_le_baseWeight
  rw [heH] at hmS
  linarith only [hcost, hb, hmS]

private theorem five_le_of_odd_of_ne_three {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) (he : n ≠ 3) :
    5 ≤ n := by
  obtain ⟨k, hk⟩ := ho
  omega

/-- The long odd cycle cost estimate suffices for both infimum bounds in `cor:unicyclic`. -/
theorem unicyclicBounds_of_longOddCycleCost (h : LongOddCycleCost.{u}) :
    UnicyclicBounds.{u} := by
  intro V fv dv G da hc hm
  refine ⟨?_, fun _ p hp he => attachmentInf_unicyclic_of_even_or_triangle hc hm p hp he⟩
  have hcycle : ¬G.IsAcyclic := by
    intro ha
    have ht : G.IsTree := ⟨hc, ha⟩
    have he := ht.card_edgeFinset
    omega
  unfold SimpleGraph.IsAcyclic at hcycle
  push Not at hcycle
  obtain ⟨x, p, hp⟩ := hcycle
  by_cases he : Even p.length ∨ p.length = 3
  · have hb := attachmentInf_unicyclic_of_even_or_triangle hc hm p hp he
    linarith only [hb, one_fifth_lt_pentagonDeficit]
  · have ho : Odd p.length := Nat.not_even_iff_odd.mp (fun h => he (.inl h))
    have hl := five_le_of_odd_of_ne_three hp.three_le_length ho (fun e => he (.inr e))
    have : Nonempty (Realization G) := realization_nonempty G
    refine le_ciInf fun R : Realization G => ?_
    obtain ⟨W, fw, dw, H, da, iso, S, _, _, _, _, _, _, _, _, hcost⟩ :=
      R.exists_cycle_reduction hc hm p hp
    have hs := h W H p.length ho hl iso S
    linarith only [hs, hcost]

private theorem ordinary_sign_of_cycle_phase (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (s : ℝ) (hs : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      (_ : cycleGraph p.length ≃g H) (S : Realization H),
      (∀ u v, H.Adj u v → S.base u v = 1) →
      ∀ t, 0 < t → Real.sign (phase S.matrix S.hermitian t) = s) :
    Real.sign ((Fintype.card V : ℝ) - graphPositiveEnergy G) = s := by
  let R := Realization.trivial (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)
    (G.isAdjMatrix_adjMatrix ℂ).apply_diag (hasSupport_adjMatrix G) (edgeBound_adjMatrix G)
    (triangleCondition_adjMatrix G)
  have hcost : R.cost = graphPositiveEnergy G := Realization.trivial_cost _ _ _ _ _ _
  have hmass : R.baseWeight = Fintype.card V := by
    have hs := graph_energy_sum G
    rw [hm, graphPositiveEnergy, graphNegativeEnergy, energy_sum_eq_sum_norm_sq] at hs
    change (∑ i, ∑ j, ‖G.adjMatrix ℂ i j‖ ^ 2) / 2 = _
    linarith only [hs]
  obtain ⟨W, fw, dw, H, da, iso, S, f, e, _, _, hmatrix, hroot, hphase, _, _⟩ :=
    R.exists_cycle_reduction hc hm p hp
  have hu : ∀ u v, H.Adj u v → S.base u v = 1 := by
    intro u v huv
    change S.matrix (S.root u) (S.root v) = 1
    rw [hmatrix, Matrix.submatrix_apply, hroot, hroot]
    change G.adjMatrix ℂ (f u) (f v) = 1
    exact (G.adjMatrix_apply _ _).trans (ite_eq_left (f.map_adj_iff.mpr huv))
  rw [← hmass, ← hcost]
  apply R.sign_baseWeight_sub_cost_of_phase
  rw [← hphase]
  exact hs W H iso S hu

/-- An ordinary unicyclic graph with a triangle has positive energy strictly above its order. -/
theorem graphPositiveEnergy_sign_of_unicyclic_triangle (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (he : p.length = 3) :
    Real.sign ((Fintype.card V : ℝ) - graphPositiveEnergy G) = -1 := by
  apply ordinary_sign_of_cycle_phase hc hm p hp
  rw [he]
  intro W fw dw H iso S hu t ht
  rw [S.phase_sign_of_three iso.toEquiv ht]
  have hentry (i j : Fin 3) (hij : i ≠ j) : S.base (iso.toEquiv i) (iso.toEquiv j) = 1 := by
    apply hu
    apply iso.map_adj_iff.mpr
    rwa [cycleGraph_three_eq_top, top_adj]
  rw [hentry 0 1 (by decide), hentry 1 2 (by decide), hentry 2 0 (by decide)]
  simp

/-- The ordinary sign in `cor:unicyclic`, with the long odd cycle sign as its sole analytic input. -/
theorem graphPositiveEnergy_sign_of_longOddCycleSign (h : LongOddCycleSign.{u})
    (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V)
    {x : V} (p : G.Walk x x) (hp : p.IsCycle) (ho : Odd p.length) :
    Real.sign ((Fintype.card V : ℝ) - graphPositiveEnergy G) =
      (-1 : ℝ) ^ ((p.length - 1) / 2) := by
  by_cases he : p.length = 3
  · rw [graphPositiveEnergy_sign_of_unicyclic_triangle hc hm p hp he, he]
    norm_num
  have hl := five_le_of_odd_of_ne_three hp.three_le_length ho he
  exact ordinary_sign_of_cycle_phase hc hm p hp _ fun W _ _ H => h W H p.length ho hl

end PositiveSquareEnergy
