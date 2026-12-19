module

public import PositiveSquareEnergy.CyclePhase
public import PositiveSquareEnergy.MatchingBounds
public import PositiveSquareEnergy.Pentagon

@[expose] public section

/-! # Odd cycle comparison with the ordinary pentagon

The tangent and phase estimates use the geometric mean of the forward edge moduli.
Integration gives the loss of any realization, including arbitrary bipartite attachments.
-/

namespace PositiveSquareEnergy

open Real MeasureTheory Set SimpleGraph

universe u

theorem tan_pentagonPhase_le {x : ℝ} (hx : 0 < x) :
    tan (pentagonPhase x) ≤ 2 / (5 * x * (1 + x ^ 2)) := by
  rw [pentagonPhase, Real.tan_arctan]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by linarith [show 0 ≤ x ^ 5 by positivity])

namespace Realization

variable {V : Type u} {G : SimpleGraph V} (R : Realization G)
    {n : ℕ} [NeZero n] (e : cycleGraph n ≃g G)

theorem cycleScale_ge_one (hn : 3 ≤ n) : 1 ≤ cycleScale (R.cycleModuli e) := by
  exact one_le_cycleScale _ (R.one_le_cycleModuli e hn)

private theorem cycleScale_eq_prod (hn : 3 ≤ n) :
    cycleScale (R.cycleModuli e) ^ n = ∏ i, R.cycleModuli e i :=
  cycleScale_pow _ (fun i => zero_le_one.trans (R.one_le_cycleModuli e hn i))

theorem cycle_mass_lower [Fintype V] (hn : 3 ≤ n) :
    (n : ℝ) * cycleScale (R.cycleModuli e) ^ 2 ≤ R.baseWeight := by
  rw [R.baseWeight_eq_cycleModuli e hn]
  exact cycle_mass_ge _ (R.cycleScale_eq_prod e hn)

variable [Fintype V] [DecidableEq V]

theorem abs_tan_phase_cycle_le (hn : 5 ≤ n) (ho : Odd n) {t : ℝ} (ht : 0 < t) :
    |tan (phase R.matrix R.hermitian t)| ≤
      tan (pentagonPhase (t / cycleScale (R.cycleModuli e))) := by
  have hn' : 3 ≤ n := by omega
  let g := cycleScale (R.cycleModuli e)
  have hg : 0 < g := zero_lt_one.trans_le (R.cycleScale_ge_one e hn')
  have hprod : g ^ n = ∏ i, R.cycleModuli e i := R.cycleScale_eq_prod e hn'
  have hr : |(cycleProduct (R.cycleBase e)).re| ≤ g ^ n :=
    (Complex.abs_re_le_norm _).trans_eq ((R.norm_cycleProduct_base e).trans hprod.symm)
  let P := (t / g) ^ 5 + 5 * (t / g) ^ 3 + 5 * (t / g)
  have hP : 0 < P := by unfold P; positivity
  have hb : g ^ n * P ≤ R.cycleB e t :=
    cycleMatchingSum_ge_pentagon ho hn _ _ hg hprod ht (R.le_cycleDiagonal e ht)
  rw [R.tan_phase_cycle e hn' ho ht, pentagonPhase, Real.tan_arctan,
    abs_div, abs_of_pos (R.cycleB_pos e ht), abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change 2 * |(cycleProduct (R.cycleBase e)).re| / R.cycleB e t ≤ 2 / P
  rw [div_le_div_iff₀ (R.cycleB_pos e ht) hP]
  linarith only [mul_le_mul_of_nonneg_right hr hP.le, hb]

theorem abs_phase_cycle_le (hn : 5 ≤ n) (ho : Odd n) {t : ℝ} (ht : 0 < t) :
    |phase R.matrix R.hermitian t| ≤
      pentagonPhase (t / cycleScale (R.cycleModuli e)) := by
  have ht' := R.abs_tan_phase_cycle_le e hn ho ht
  have hn' : 3 ≤ n := by omega
  rw [R.tan_phase_cycle e hn' ho ht, pentagonPhase, Real.tan_arctan] at ht'
  rw [R.phase_eq_arctan_cycle e hn' ho ht, pentagonPhase]
  obtain ⟨hl, hu⟩ := abs_le.mp ht'
  exact abs_le.mpr ⟨by rw [← Real.arctan_neg]; exact Real.arctan_mono hl, Real.arctan_mono hu⟩

theorem cycle_loss_le (hn : 5 ≤ n) (ho : Odd n) :
    R.baseWeight - R.cost ≤ pentagonDeficit * cycleScale (R.cycleModuli e) ^ 2 := by
  have hg := zero_lt_one.trans_le (R.cycleScale_ge_one e (by omega))
  rw [R.cost_eq_baseWeight_sub_integral, sub_sub_cancel, ← integral_mul_pentagonPhase_div hg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine setIntegral_mono_on R.integrableOn_mul_phase
    (integrableOn_mul_pentagonPhase_div hg) measurableSet_Ioi ?_
  intro t ht
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (R.abs_phase_cycle_le e hn ho ht)) (le_of_lt ht)

theorem cost_cycle_ge (hn : 5 ≤ n) (ho : Odd n) :
    ((n : ℝ) - pentagonDeficit) * cycleScale (R.cycleModuli e) ^ 2 ≤ R.cost := by
  linarith only [R.cycle_mass_lower e (by omega), R.cycle_loss_le e hn ho]

end Realization

theorem longOddCycleCost : LongOddCycleCost.{u} := by
  intro V fv dv G n ho hn e R
  let : NeZero n := ⟨by omega⟩
  have hg := R.cycleScale_ge_one e (by omega)
  have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ (n : ℝ) - pentagonDeficit := by
    linarith [pentagonDeficit_lt_nineteen_div_eighty]
  exact (le_mul_of_one_le_right hpos (one_le_pow₀ hg)).trans (R.cost_cycle_ge e hn ho)

theorem unicyclicBounds : UnicyclicBounds.{u} := by
  exact unicyclicBounds_of_longOddCycleCost longOddCycleCost

end PositiveSquareEnergy
