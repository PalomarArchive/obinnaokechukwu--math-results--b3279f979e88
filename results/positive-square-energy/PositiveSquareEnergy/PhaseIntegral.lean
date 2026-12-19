module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# The arctangent integral in the proof of `lem:phase`

Each scalar term is integrable after subtracting its linear contribution. For a
finite family of real numbers summing to zero, those corrections cancel pointwise.
-/

namespace PositiveSquareEnergy

open MeasureTheory Set Real Filter Topology

-- Adding πa²/4 to the primitive in §3 gives a continuous expression at zero for a > 0.
private noncomputable def phasePrimitive (a t : ℝ) :=
  (t ^ 2 + a ^ 2) / 2 * (π / 2 - arctan (t / a)) - a * t / 2

private theorem div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x ^ 2) ≤ arctan x := by
  calc
    x / (1 + x ^ 2) = sin (arctan x) * cos (arctan x) := by
      rw [sin_arctan, cos_arctan, div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt (by positivity)]
    _ ≤ sin (arctan x) := mul_le_of_le_one_right (sin_arctan_nonneg.mpr hx) (cos_le_one _)
    _ ≤ arctan x := sin_le (arctan_nonneg.mpr hx)

private theorem phasePrimitive_bounds {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 ≤ phasePrimitive a t ∧ phasePrimitive a t ≤ (a ^ 3 / 2) / t := by
  rw [phasePrimitive, ← arctan_inv_of_pos (div_pos ht ha), inv_div]
  have hq : 0 ≤ t ^ 2 + a ^ 2 := by positivity
  have hlo := mul_le_mul_of_nonneg_left (div_one_add_sq_le_arctan (div_pos ha ht).le) hq
  have hhi := mul_le_mul_of_nonneg_left (arctan_le_self (div_pos ha ht).le) hq
  have h₁ : (t ^ 2 + a ^ 2) * (a / t / (1 + (a / t) ^ 2)) = a * t := by
    field_simp
  have h₂ : (t ^ 2 + a ^ 2) * (a / t) = a * t + a ^ 3 / t := by
    field_simp
  rw [h₁] at hlo
  rw [h₂] at hhi
  rw [div_right_comm (a ^ 3) 2 t]
  constructor <;> linarith

private theorem phasePrimitive_deriv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (phasePrimitive a) (t * arctan (a / t) - a) t := by
  have hx := hasDerivAt_id' t
  have hd := ((hx.pow 2).add_const (a ^ 2)).div_const 2
  have hg := (hx.div_const a).arctan.const_sub (π / 2)
  have hf := (hd.mul hg).sub ((hx.const_mul a).div_const 2)
  convert hf using 1
  · rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [← arctan_inv_of_pos (div_pos ht ha), inv_div]
  field_simp
  ring

private theorem arctan_remainder_pos {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t * arctan (a / t) - a) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t * arctan (a / t) - a) = -π / 4 * a * |a| := by
  have hcont : ContinuousWithinAt (phasePrimitive a) (Ici 0) 0 := by
    unfold phasePrimitive
    fun_prop
  have hlim : Tendsto (phasePrimitive a) atTop (𝓝 0) := by
    have upper : Tendsto (fun t : ℝ => (a ^ 3 / 2) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
    · exact (eventually_gt_atTop 0).mono fun _ ht => (phasePrimitive_bounds ha ht).1
    · exact (eventually_gt_atTop 0).mono fun _ ht => (phasePrimitive_bounds ha ht).2
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (phasePrimitive a) (t * arctan (a / t) - a) t :=
    fun _ ht => phasePrimitive_deriv ha ht
  have hsign : ∀ t ∈ Ioi (0 : ℝ), t * arctan (a / t) - a ≤ 0 := by
    intro t ht
    apply sub_nonpos.mpr
    rw [mul_comm, ← le_div_iff₀ ht]
    exact arctan_le_self (div_pos ha ht).le
  have hi := integrableOn_Ioi_deriv_of_nonpos
    (g' := fun t => t * arctan (a / t) - a) hcont hd hsign hlim
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hi hlim]
  simp [phasePrimitive, abs_of_pos ha]
  ring

private theorem arctan_remainder (a : ℝ) :
    IntegrableOn (fun t : ℝ => t * arctan (a / t) - a) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t * arctan (a / t) - a) = -π / 4 * a * |a| := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · obtain ⟨hi, he⟩ := arctan_remainder_pos (neg_pos.mpr ha)
    have hneg : (fun t : ℝ => t * arctan (a / t) - a) =
        (fun t => -(t * arctan (-a / t) - -a)) := by
      funext t
      rw [neg_div, arctan_neg]
      ring
    rw [hneg]
    refine ⟨hi.neg, ?_⟩
    rw [integral_neg, he, abs_neg]
    ring
  · subst a
    simp
  · exact arctan_remainder_pos ha

/-- The subtraction in the proof of `lem:phase` makes every summand integrable. -/
theorem integrableOn_arctan_remainder (a : ℝ) :
    IntegrableOn (fun t : ℝ => t * arctan (a / t) - a) (Ioi 0) :=
  (arctan_remainder a).1

/-- The scalar phase integral for an eigenvalue of either sign, including zero. -/
theorem integral_arctan_remainder (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), t * arctan (a / t) - a) = -π / 4 * a * |a| :=
  (arctan_remainder a).2

variable {ι : Type*} [Fintype ι]

private theorem phase_sum_eq (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    (fun t : ℝ => t * ∑ i, arctan (x i / t)) =
      (fun t => ∑ i, (t * arctan (x i / t) - x i)) := by
  funext t
  rw [Finset.sum_sub_distrib, hx, sub_zero, Finset.mul_sum]

/-- Zero total trace permits cancellation of the subtractions before integrating. -/
theorem integrableOn_phase_sum (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    IntegrableOn (fun t : ℝ => t * ∑ i, arctan (x i / t)) (Ioi 0) := by
  rw [phase_sum_eq x hx]
  exact integrable_finsetSum (f := fun i t => t * arctan (x i / t) - x i)
    Finset.univ fun i _ => integrableOn_arctan_remainder (x i)

/-- Summing the scalar integrals counts each member of the family with its multiplicity. -/
theorem integral_phase_sum (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    (∫ t in Ioi (0 : ℝ), t * ∑ i, arctan (x i / t)) = -π / 4 * ∑ i, x i * |x i| := by
  rw [phase_sum_eq x hx, integral_finsetSum (f := fun i t => t * arctan (x i / t) - x i)
    Finset.univ (fun i _ => integrableOn_arctan_remainder (x i)), Finset.mul_sum]
  simp only [integral_arctan_remainder, mul_assoc]

end PositiveSquareEnergy
