module

public import PositiveSquareEnergy.CycleLoss
public import PositiveSquareEnergy.Copies
public import PositiveSquareEnergy.SeparatedPhase
public import PositiveSquareEnergy.GluingBounds
public import PositiveSquareEnergy.Cost

@[expose] public section

/-!
# Gluing a cycle at one root

Apply the exact cost subtraction for the fixed retained realization and the
all-length cycle loss estimate, then take the infimum over original realizations.
-/

namespace PositiveSquareEnergy

open MeasureTheory Real
open Set (Ioi)

universe u

private theorem exists_cut_loss {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (R : Realization G) {u : V} {U : Finset V} (h : CutSide G u U)
    (hb : (G.induce (U : Set V)).IsBipartite) :
    ∃ θ : ℝ → ℝ, IntegrableOn (fun t => t * θ t) (Ioi 0) ∧
      (∀ t, 0 < t → θ t ≤ max (tan (phase (R.cutSeparated h).matrix
        (R.cutSeparated h).hermitian t)) 0) ∧
      attachmentInf (G.induce (↑(Finset.univ \ U) : Set V)) +
        ((R.cutSeparated h).baseWeight - 2 / π * ∫ t in Ioi (0 : ℝ), t * θ t) ≤ R.cost := by
  obtain ⟨T, _, hp, hcost⟩ := R.copies h hb
  let θ (t : ℝ) := phase R.matrix R.hermitian t - phase T.matrix T.hermitian t
  have hi : IntegrableOn (fun t => t * θ t) (Ioi 0) := by
    simp only [θ, mul_sub, IntegrableOn]
    exact R.integrableOn_mul_phase.sub T.integrableOn_mul_phase
  have hθ (t : ℝ) (ht : 0 < t) :
      θ t ≤ max (tan (phase (R.cutSeparated h).matrix (R.cutSeparated h).hermitian t)) 0 := by
    have hphase := R.phase_cutSeparated h hb ht
    have hz := rootIncrement_re_nonneg _ (R.cutInteriorMatrix_hermitian U) (R.cutColumn u U) ht
    rw [hphase, ← max_im_div_eq_max_tan_arg _ (add_pos_of_pos_of_nonneg ht hz)]
    exact hp t ht
  refine ⟨θ, hi, hθ, ?_⟩
  unfold θ
  rw [← hcost]
  linarith only [T.attachmentInf_le]

/-- The weighted pointwise cost bound before dropping the geometric scale in `eq:glue`. -/
theorem Realization.cost_cycle_glue_ge {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (R : Realization G) {u : V} {U : Finset V} (h : CutSide G u U)
    (hb : (G.induce (U : Set V)).IsBipartite) {ℓ : ℕ} [NeZero ℓ] (hn : 5 ≤ ℓ) (ho : Odd ℓ)
    (e : SimpleGraph.cycleGraph ℓ ≃g G.induce (↑(insert u U : Finset V) : Set V)) :
    attachmentInf (G.induce (↑(Finset.univ \ U) : Set V)) +
      ((ℓ : ℝ) - 2 / 5) * cycleScale ((R.cutSeparated h).cycleModuli e) ^ 2 ≤ R.cost := by
  obtain ⟨θ, hi, hθ, hcost⟩ := exists_cut_loss R h hb
  have hloss := (R.cutSeparated h).integral_cycle_loss_le e hn ho θ hi hθ
  have hmass := (R.cutSeparated h).cycle_mass_lower e (by omega)
  linarith only [hcost, hloss, hmass]

/-- The cycle clause `eq:glue` of `lem:glue`, including both parities and the triangle. -/
theorem cycleGluing : CycleGluing.{u} := by
  intro V fv dv G dg u U h hb ℓ hn e
  let : NeZero ℓ := ⟨by omega⟩
  have : Nonempty (Realization G) := realization_nonempty G
  refine le_ciInf fun R : Realization G => ?_
  obtain ⟨θ, hi, hθ, hcost⟩ := exists_cut_loss R h hb
  have hnet := (R.cutSeparated h).cycle_mass_sub_integral_ge e hn θ hi hθ
  linarith only [hnet, hcost]

end PositiveSquareEnergy
