module

public import PositiveSquareEnergy.GraphPhase
public import PositiveSquareEnergy.RankOne

@[expose] public section

/-!
# Phase comparison for a unicyclic graph

The ordinary weight on the reduced cycle has product one. Its phase
therefore has an exact sign and the pentagon bound needs no rescaling.
-/

namespace PositiveSquareEnergy

open SimpleGraph Real

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem graphPhase_unicyclic_odd (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (ho : Odd p.length) {t : ℝ} (ht : 0 < t) :
    |graphPhase G t| < π / 2 ∧
    Real.sign (graphPhase G t) = (-1 : ℝ) ^ ((p.length - 1) / 2) ∧
    (5 ≤ p.length → |graphPhase G t| ≤ pentagonPhase t) := by
  let R := Realization.trivial (G.adjMatrix ℂ) (G.isHermitian_adjMatrix ℂ)
    (G.isAdjMatrix_adjMatrix ℂ).apply_diag (hasSupport_adjMatrix G) (edgeBound_adjMatrix G)
    (triangleCondition_adjMatrix G)
  obtain ⟨W, fw, dw, H, da, iso, S, f, e, _, _, hmatrix, hroot, hphase, _, _⟩ :=
    R.exists_cycle_reduction hc hm p hp
  have hu : ∀ u v, H.Adj u v → S.base u v = 1 := by
    intro u v huv
    change S.matrix (S.root u) (S.root v) = 1
    rw [hmatrix, Matrix.submatrix_apply, hroot, hroot]
    change G.adjMatrix ℂ (f u) (f v) = 1
    exact (G.adjMatrix_apply _ _).trans (ite_eq_left (f.map_adj_iff.mpr huv))
  have hn := hp.three_le_length
  let : NeZero p.length := ⟨by omega⟩
  have he : graphPhase G t = phase S.matrix S.hermitian t := congrFun hphase.symm t
  rw [he]
  have hprod := S.cycleProduct_eq_one iso hn hu
  refine ⟨S.abs_phase_cycle_lt_pi_div_two iso hn ho ht, ?_, ?_⟩
  · rw [S.phase_sign_cycle iso hn ho ht, hprod, Complex.one_re, mul_one]
    rcases Nat.even_or_odd ((p.length - 1) / 2) with he | he
    · rw [he.neg_one_pow, Real.sign_of_pos zero_lt_one]
    · rw [he.neg_one_pow, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
  · intro h5
    have hs : cycleScale (S.cycleModuli iso) = 1 := by
      rw [cycleScale, ← S.norm_cycleProduct_base iso, hprod, norm_one, Real.one_rpow]
    simpa only [hs, div_one] using S.abs_phase_cycle_le iso h5 ho ht

theorem graphPhase_eq_zero_of_unicyclic_even (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (he : Even p.length) (t : ℝ) :
    graphPhase G t = 0 := by
  exact graphPhase_eq_zero_of_isBipartite G (isBipartite_of_unicyclic_even hc hm p hp he) t

theorem graphPhase_sign_of_unicyclic (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    {t : ℝ} (ht : 0 < t) :
    Real.sign (graphPhase G t) =
      if Even p.length then 0 else (-1 : ℝ) ^ ((p.length - 1) / 2) := by
  split
  · next he => rw [graphPhase_eq_zero_of_unicyclic_even hc hm p hp he, Real.sign_zero]
  · next he => exact (graphPhase_unicyclic_odd hc hm p hp (Nat.not_even_iff_odd.mp he) ht).2.1

theorem graphPhase_neg_of_unicyclic_triangle (hc : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V) {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (h3 : p.length = 3) {t : ℝ} (ht : 0 < t) :
    graphPhase G t < 0 := by
  have hs := graphPhase_sign_of_unicyclic hc hm p hp ht
  rw [h3, ite_eq_right (by decide : ¬ Even 3)] at hs
  norm_num at hs
  unfold Real.sign at hs
  split_ifs at hs <;> linarith

theorem graphPhase_one_sided (hc : G.Connected) (hm : G.edgeFinset.card = Fintype.card V)
    {t : ℝ} (ht : 0 < t) :
    -(π / 2) < graphPhase G t ∧ graphPhase G t ≤ pentagonPhase t ∧
      pentagonPhase t < π / 2 := by
  obtain ⟨x, p, hp⟩ := exists_cycle_of_unicyclic hc hm
  refine ⟨?_, ?_, Real.arctan_lt_pi_div_two _⟩
  · rcases Nat.even_or_odd p.length with he | ho
    · rw [graphPhase_eq_zero_of_unicyclic_even hc hm p hp he]
      exact neg_lt_zero.mpr (by positivity)
    · exact (abs_lt.mp (graphPhase_unicyclic_odd hc hm p hp ho ht).1).1
  · rcases Nat.even_or_odd p.length with he | ho
    · rw [graphPhase_eq_zero_of_unicyclic_even hc hm p hp he]
      exact (pentagonPhase_pos ht).le
    · by_cases h3 : p.length = 3
      · exact (graphPhase_neg_of_unicyclic_triangle hc hm p hp h3 ht).le.trans
          (pentagonPhase_pos ht).le
      · have h5 : 5 ≤ p.length := by
          have hn := hp.three_le_length
          obtain ⟨k, hk⟩ := ho
          omega
        exact (le_abs_self _).trans ((graphPhase_unicyclic_odd hc hm p hp ho ht).2.2 h5)

end PositiveSquareEnergy
