module

public import PositiveSquareEnergy.CycleSplit
public import PositiveSquareEnergy.StrictIntegral
public import PositiveSquareEnergy.BridgePhase
public import PositiveSquareEnergy.VertexPhase

@[expose] public section

/-!
# The strict lower bound for graphs with exactly two simple cycles

The two structural alternatives both give a strict pointwise phase
bound. Its weighted integral is strictly below twice the pentagon
deficit, which gives the lower-bound assertion of `prop:two`.
-/

namespace PositiveSquareEnergy.ExactlyTwoCycles

open SimpleGraph Real MeasureTheory Set

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem graphPhase_lt_two_mul_pentagon (h : ExactlyTwoCycles G) (hc : G.Connected)
    {t : ℝ} (ht : 0 < t) :
    graphPhase G t < 2 * pentagonPhase t := by
  rcases h.split hc with ⟨L, R, a, b, hb⟩ | ⟨u, U, hv⟩
  · exact hb.graphPhase_lt_two_mul_pentagon ht
  · exact hv.graphPhase_lt_two_mul_pentagon ht

theorem integral_lt_two_mul_deficit (h : ExactlyTwoCycles G) (hc : G.Connected) :
    2 / π * (∫ t in Ioi (0 : ℝ), t * graphPhase G t) < 2 * pentagonDeficit := by
  have hi := integral_Ioi_lt_of_forall_lt (integrableOn_mul_graphPhase G)
    (integrableOn_mul_pentagonPhase.const_mul (2 : ℝ)) fun t ht => by
      exact (mul_lt_mul_of_pos_left (h.graphPhase_lt_two_mul_pentagon hc ht) ht).trans_eq
        (mul_left_comm _ _ _)
  rw [integral_const_mul] at hi
  refine (mul_lt_mul_of_pos_left hi (by positivity : (0 : ℝ) < 2 / π)).trans_eq ?_
  rw [mul_left_comm, integral_mul_pentagonPhase]

theorem gap_gt_one_sub_two_mul_deficit (h : ExactlyTwoCycles G) (hc : G.Connected) :
    1 - 2 * pentagonDeficit < graphPositiveEnergy G - (Fintype.card V : ℝ) := by
  rw [graphPositiveEnergy_eq_edges_sub_integral, h.card_edges hc, Nat.cast_add, Nat.cast_one]
  linarith only [h.integral_lt_two_mul_deficit hc]

theorem gap_gt (h : ExactlyTwoCycles G) (hc : G.Connected) :
    5 - 2 * Real.sqrt 5 < graphPositiveEnergy G - (Fintype.card V : ℝ) := by
  have hg := h.gap_gt_one_sub_two_mul_deficit hc
  rw [pentagonDeficit] at hg
  linarith

end PositiveSquareEnergy.ExactlyTwoCycles
