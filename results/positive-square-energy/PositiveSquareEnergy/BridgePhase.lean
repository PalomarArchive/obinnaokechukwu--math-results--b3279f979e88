module

public import PositiveSquareEnergy.GraphBridge
public import PositiveSquareEnergy.OneSidedPhase
public import PositiveSquareEnergy.PhaseSector

@[expose] public section

/-!
# Strict phase comparison across a bridge

Only the full product can reach twice the pentagon phase. Its sum with
the erased product has strictly smaller argument on the normalized lift.
-/

namespace PositiveSquareEnergy.CycleBridgeSplit

open Finset SimpleGraph Real

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Finset V} {a b : V}

theorem phase_width (h : CycleBridgeSplit G L R a b) {t : ℝ} (ht : 0 < t) :
    let A := G.induce (L : Set V)
    let B := G.induce (R : Set V)
    let j : R := ⟨b, h.right⟩
    |graphPhase A t + graphPhase B t -
      graphPhase (B.induce (↑(univ.erase j) : Set R)) t| < π := by
  intro A B j
  obtain ⟨h₁, h₂, h₃⟩ := graphPhase_one_sided h.connected_left
    (h.card_left.trans (Fintype.card_coe L).symm) ht
  have hl : |graphPhase A t| < π / 2 := abs_lt.mpr ⟨h₁, h₂.trans_lt h₃⟩
  have hr := abs_graphPhase_sub_erase_lt_pi_div_two h.connected_right
    (h.card_right.trans (Fintype.card_coe R).symm) j ht
  rw [add_sub_assoc]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hl hr).trans_eq (add_halves π))

theorem graphPhase_lt_two_mul_pentagon (h : CycleBridgeSplit G L R a b)
    {t : ℝ} (ht : 0 < t) :
    graphPhase G t < 2 * pentagonPhase t := by
  let A := G.induce (L : Set V)
  let B := G.induce (R : Set V)
  let i : L := ⟨a, h.left⟩
  let j : R := ⟨b, h.right⟩
  let C := A.induce (↑(univ.erase i) : Set L)
  let D := B.induce (↑(univ.erase j) : Set R)
  have h₁ : graphPhase A t ≤ pentagonPhase t :=
    (graphPhase_one_sided h.connected_left (h.card_left.trans (Fintype.card_coe L).symm) ht).2.1
  have h₂ : graphPhase B t ≤ pentagonPhase t :=
    (graphPhase_one_sided h.connected_right (h.card_right.trans (Fintype.card_coe R).symm) ht).2.1
  have h₃ : graphPhase D t ≤ pentagonPhase t :=
    (graphPhase_erase_comparison h.connected_right (h.card_right.trans (Fintype.card_coe R).symm)
      j ht).2.2.2.1
  have h₀ := pentagonPhase_pos ht
  have hlim : Filter.Tendsto (fun x => graphPhase A x + graphPhase B x)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using (tendsto_graphPhase_atTop A).add (tendsto_graphPhase_atTop B)
  have hsector := phase_between_of_sector
    ((continuousOn_graphPhase A).add (continuousOn_graphPhase B)) (continuousOn_graphPhase D)
    (continuousOn_graphPhase G) hlim (tendsto_graphPhase_atTop D) (tendsto_graphPhase_atTop G)
    (fun _ hx => h.phase_width hx) (by
      intro x hx
      have ha : C.IsAcyclic := isAcyclic_induce_erase i h.acyclic_left
      obtain ⟨r, hr, hC⟩ := graphPhaseDet_pos_of_isAcyclic C ha hx
      refine ⟨‖graphPhaseDet A x‖ * ‖graphPhaseDet B x‖, r * ‖graphPhaseDet D x‖,
        ‖graphPhaseDet G x‖, mul_pos (norm_pos_iff.mpr (graphPhaseDet_ne_zero A hx))
          (norm_pos_iff.mpr (graphPhaseDet_ne_zero B hx)),
        mul_pos hr (norm_pos_iff.mpr (graphPhaseDet_ne_zero D hx)),
        norm_pos_iff.mpr (graphPhaseDet_ne_zero G hx), ?_⟩
      rw [← graphPhaseDet_eq_norm_mul_exp G hx, h.graphPhaseDet_eq hx]
      change graphPhaseDet A x * graphPhaseDet B x + graphPhaseDet C x * graphPhaseDet D x = _
      conv_lhs =>
        rw [hC, graphPhaseDet_eq_norm_mul_exp A hx, graphPhaseDet_eq_norm_mul_exp B hx,
          graphPhaseDet_eq_norm_mul_exp D hx]
      rw [Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_mul]
      ring) ht
  simp only [Pi.add_apply] at hsector
  rcases lt_trichotomy (graphPhase A t + graphPhase B t) (graphPhase D t) with hlt | heq | hgt
  · exact (hsector.1 hlt).2.trans (by linarith)
  · rw [hsector.2.2 heq]
    linarith
  · exact (hsector.2.1 hgt).2.trans_le (by linarith)

end PositiveSquareEnergy.CycleBridgeSplit
