module

public import PositiveSquareEnergy.CycleComparison
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Integral loss on a cycle separated at a root

The rational upper bound for the weighted phase difference has normalized
integral (2/5)g². The remaining contribution of every separated cycle is
therefore at least its length minus 2/5, as used in `eq:glue`.
-/

namespace PositiveSquareEnergy

open MeasureTheory Real SimpleGraph
open Set (Ioi)

universe u

theorem integrableOn_cycleMajorant {g : ℝ} (hg : 0 < g) :
    IntegrableOn (fun t : ℝ => (2 * g / 5) * (1 + (t / g) ^ 2)⁻¹) (Ioi 0) := by
  have he := integrableOn_Ioi_comp_mul_left_iff
    (fun t => (2 * g / 5) * (1 + (t / g) ^ 2)⁻¹) 0 hg
  rw [mul_zero] at he
  apply he.mp
  have hi : IntegrableOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn
  simpa only [IntegrableOn, mul_div_cancel_left₀ _ hg.ne'] using hi.const_mul (2 * g / 5)

/-- The exact normalized rational majorant integral used in `eq:glue`. -/
theorem integral_cycleMajorant {g : ℝ} (hg : 0 < g) :
    2 / π * (∫ t in Ioi (0 : ℝ), (2 * g / 5) * (1 + (t / g) ^ 2)⁻¹) =
      2 / 5 * g ^ 2 := by
  have he := integral_comp_mul_left_Ioi'
    (fun t => (2 * g / 5) * (1 + (t / g) ^ 2)⁻¹) 0 hg
  rw [mul_zero] at he
  rw [← he, smul_eq_mul]
  simp only [mul_div_cancel_left₀ _ hg.ne']
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- Integrate a signed phase difference under the scaled pentagon tangent bound. -/
theorem integral_loss_le_two_fifths {g : ℝ} (hg : 0 < g) (θ : ℝ → ℝ)
    (hi : IntegrableOn (fun t => t * θ t) (Ioi 0))
    (hθ : ∀ t, 0 < t → θ t ≤ tan (pentagonPhase (t / g))) :
    2 / π * (∫ t in Ioi (0 : ℝ), t * θ t) ≤ 2 / 5 * g ^ 2 := by
  rw [← integral_cycleMajorant hg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine setIntegral_mono_on hi (integrableOn_cycleMajorant hg) measurableSet_Ioi ?_
  intro t ht
  have ht' : 0 < t := ht
  refine (mul_le_mul_of_nonneg_left
    ((hθ t ht).trans (tan_pentagonPhase_le (div_pos ht' hg))) ht'.le).trans_eq ?_
  field_simp

theorem abs_im_div_eq_abs_tan_arg {t : ℝ} (z : ℂ) (hp : 0 < t + z.re) :
    |z.im| / (t + z.re) = |tan ((t : ℂ) + z).arg| := by
  rw [Complex.tan_arg, Complex.add_re, Complex.add_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_add, abs_div, abs_of_pos hp]

theorem max_im_div_eq_max_tan_arg {t : ℝ} (z : ℂ) (hp : 0 < t + z.re) :
    max z.im 0 / (t + z.re) = max (tan ((t : ℂ) + z).arg) 0 := by
  rw [Complex.tan_arg, Complex.add_re, Complex.add_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_add, ← max_div_div_right hp.le, zero_div]

namespace Realization

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S : Realization G) {ℓ : ℕ} [NeZero ℓ] (e : cycleGraph ℓ ≃g G)

theorem abs_im_div_le_tan_pentagonPhase (hn : 5 ≤ ℓ) (ho : Odd ℓ)
    {t : ℝ} (ht : 0 < t) (z : ℂ) (hz : 0 ≤ z.re)
    (hθ : phase S.matrix S.hermitian t = ((t : ℂ) + z).arg) :
    |z.im| / (t + z.re) ≤ tan (pentagonPhase (t / cycleScale (S.cycleModuli e))) := by
  rw [abs_im_div_eq_abs_tan_arg z (add_pos_of_pos_of_nonneg ht hz), ← hθ]
  exact S.abs_tan_phase_cycle_le e hn ho ht

/-- The signed integral loss of a long odd cycle is at most (2/5)g². -/
theorem integral_cycle_loss_le (hn : 5 ≤ ℓ) (ho : Odd ℓ) (θ : ℝ → ℝ)
    (hi : IntegrableOn (fun t => t * θ t) (Ioi 0))
    (hθ : ∀ t, 0 < t → θ t ≤ max (tan (phase S.matrix S.hermitian t)) 0) :
    2 / π * (∫ t in Ioi (0 : ℝ), t * θ t) ≤
      2 / 5 * cycleScale (S.cycleModuli e) ^ 2 := by
  have hg := zero_lt_one.trans_le (S.cycleScale_ge_one e (by omega))
  apply integral_loss_le_two_fifths hg θ hi
  intro t ht
  refine (hθ t ht).trans ((max_le (le_abs_self _) (abs_nonneg _)).trans ?_)
  exact S.abs_tan_phase_cycle_le e hn ho ht

include e in
private theorem tan_phase_nonpos_of_even_or_three (he : Even ℓ ∨ ℓ = 3) {t : ℝ} (ht : 0 < t) :
    tan (phase S.matrix S.hermitian t) ≤ 0 := by
  rcases he with he | h
  · have hb : G.IsBipartite :=
      Colorable.of_hom e.symm.toHom (IsBipartite.cycleGraph_of_even he)
    obtain ⟨c, hc⟩ := S.exists_coloring_of_isBipartite hb
    rw [phase_eq_zero_of_bipartite S.matrix S.hermitian c hc, Real.tan_zero]
  · subst ℓ
    exact Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le (S.phase_cycle_three_nonpos e ht)
      (abs_lt.mp (S.abs_phase_cycle_lt_pi_div_two e (by decide) (by decide) ht)).1.le

include e in
/-- After subtracting the phase loss, every cycle contributes at least ℓ−2/5. -/
theorem cycle_mass_sub_integral_ge (hn : 3 ≤ ℓ) (θ : ℝ → ℝ)
    (hi : IntegrableOn (fun t => t * θ t) (Ioi 0))
    (hθ : ∀ t, 0 < t → θ t ≤ max (tan (phase S.matrix S.hermitian t)) 0) :
    (ℓ : ℝ) - 2 / 5 ≤ S.baseWeight - 2 / π * ∫ t in Ioi (0 : ℝ), t * θ t := by
  let g := cycleScale (S.cycleModuli e)
  have hg : 1 ≤ g := S.cycleScale_ge_one e hn
  have hloss : 2 / π * (∫ t in Ioi (0 : ℝ), t * θ t) ≤ 2 / 5 * g ^ 2 := by
    by_cases he : Even ℓ ∨ ℓ = 3
    · refine le_trans ?_ (show 0 ≤ 2 / 5 * g ^ 2 by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      refine setIntegral_nonpos measurableSet_Ioi ?_
      intro t ht
      have hn := S.tan_phase_nonpos_of_even_or_three e he ht
      have hnonpos : θ t ≤ 0 := (hθ t ht).trans (max_le hn le_rfl)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hnonpos
    · have ho := Nat.not_even_iff_odd.mp (fun h => he (.inl h))
      have h5 : 5 ≤ ℓ := by
        obtain ⟨k, hk⟩ := ho
        omega
      exact S.integral_cycle_loss_le e h5 ho θ hi hθ
  have hmass : (ℓ : ℝ) * g ^ 2 ≤ S.baseWeight := S.cycle_mass_lower e hn
  have hr : (3 : ℝ) ≤ ℓ := by exact_mod_cast hn
  have h0 : 0 ≤ (ℓ : ℝ) - 2 / 5 := by linarith
  refine (le_mul_of_one_le_right h0 (show 1 ≤ g ^ 2 from one_le_pow₀ hg)).trans ?_
  linarith only [hmass, hloss]

end Realization

end PositiveSquareEnergy
