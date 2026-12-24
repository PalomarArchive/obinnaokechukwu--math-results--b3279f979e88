module
public import Patience.ButsonAnalyticCircle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The exact finite Halász–Montgomery duality step in Harper §4,
specialized to the actual degree-one unweighted friable wave. -/

@[expose] public section
namespace Patience.Sharp
open Finset
open scoped ComplexConjugate
noncomputable section

private theorem wave_mul_conj (t u : ℝ) :
    smoothCircleChar t * conj (smoothCircleChar u) = smoothCircleChar (t-u) := by
  simp only [smoothCircleChar, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

private theorem phaseAlign_eq (z : ℂ) (hz : z≠0) :
    (conj z / (‖z‖ : ℂ))*z = (‖z‖ : ℂ) := by
  have hn : (‖z‖:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj', pow_two,
    mul_div_cancel_right₀ _ hn]

private theorem phaseAlign_norm (z : ℂ) (hz : z≠0) :
    ‖conj z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

/-- Harper Proposition 3 starts with an exact Cauchy–Schwarz inequality
for the norm square before any expansion or inner-interval relaxation. -/
theorem smoothCircleWave_large_values_cs {N R : ℕ} (hN : 0<N) (y γ : ℝ) (hγ : 0<γ)
    (θ : Fin R → ℝ) (hθ : ∀ r, γ * (friables N y).card ≤ ‖smoothCircleWave N y (θ r)‖) :
    ∃ c : Fin R → ℂ, (∀ r, ‖c r‖=1) ∧
      γ^2*(R:ℝ)^2*(friables N y).card ≤ ∑ n ∈ friables N y,
        ‖∑ r, c r * smoothCircleChar ((n:ℝ)*θ r)‖^2 := by
  classical
  let T := friables N y
  let P : ℝ := T.card
  let E := smoothCircleWave N y
  let c (r : Fin R) : ℂ := conj (E (θ r)) / (‖E (θ r)‖ : ℂ)
  let D (n : ℕ) : ℂ := ∑ r, c r * smoothCircleChar ((n:ℝ)*θ r)
  have hP : 0<P := by
    change (0:ℝ)<(friables N y).card
    exact_mod_cast friable_count_pos hN y
  have hz (r : Fin R) : E (θ r) ≠ 0 :=
    norm_ne_zero_iff.mp ((mul_pos hγ hP).trans_le (hθ r)).ne'
  have hc (r : Fin R) : ‖c r‖=1 := phaseAlign_norm _ (hz r)
  have he : (∑ n ∈ T, D n) = (↑(∑ r : Fin R, ‖E (θ r)‖) : ℂ) := by
    simp only [D, Finset.sum_comm (s:=T) (t:=(univ : Finset (Fin R))), ← Finset.mul_sum,
      Complex.ofReal_sum]
    apply sum_congr rfl
    intro r _
    exact phaseAlign_eq _ (hz r)
  have hl : γ * (R:ℝ) * P ≤ ∑ r : Fin R, ‖E (θ r)‖ := by
    calc
      _ = ∑ r : Fin R, γ * P := by simp; ring
      _ ≤ _ := sum_le_sum (fun r _ => hθ r)
  have hSum : γ * (R:ℝ) * P ≤ ∑ n ∈ T, ‖D n‖ := by
    refine hl.trans ?_
    have h := norm_sum_le T (fun n => D n)
    rw [he,Complex.norm_of_nonneg (show 0≤∑ r : Fin R, ‖E (θ r)‖ from
      sum_nonneg (fun _ _ => norm_nonneg _))] at h
    exact h
  have hsquare := pow_le_pow_left₀ (by positivity : 0≤γ*(R:ℝ)*P) hSum 2
  have hcs : (∑ n ∈ T, ‖D n‖)^2 ≤ P * ∑ n ∈ T, ‖D n‖^2 := by
    simpa [P, nsmul_eq_mul] using (sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun n => ‖D n‖))
  refine ⟨c,hc,?_⟩
  change γ^2*(R:ℝ)^2*P ≤ ∑ n ∈ T, ‖D n‖^2
  refine le_of_mul_le_mul_left ?_ hP
  calc
    _ = (γ*(R:ℝ)*P)^2 := by ring
    _ ≤ _ := hsquare.trans hcs

/-- The exact finite pair expansion, before any minor pointwise or
major-arc spacing estimates are used. -/
theorem smoothCircleWave_large_values_duality {N R : ℕ} (hN : 0<N) (y γ : ℝ) (hγ : 0<γ)
    (θ : Fin R → ℝ) (hθ : ∀ r, γ * (friables N y).card ≤ ‖smoothCircleWave N y (θ r)‖) :
    γ^2*(R:ℝ)^2*(friables N y).card ≤
      ∑ r : Fin R, ∑ s : Fin R, ‖smoothCircleWave N y (θ r-θ s)‖ := by
  classical
  obtain ⟨c,hc,hsquare⟩ := smoothCircleWave_large_values_cs hN y γ hγ θ hθ
  let T := friables N y
  let E := smoothCircleWave N y
  let D (n : ℕ) : ℂ := ∑ r, c r * smoothCircleChar ((n:ℝ)*θ r)
  have hG : (↑(∑ n ∈ T, ‖D n‖^2) : ℂ) =
      ∑ r : Fin R, ∑ s : Fin R, (c s*conj (c r)) * E (θ s-θ r) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', D,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm (s:=T) (t:=(univ : Finset (Fin R)))]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    simp only [E, smoothCircleWave, Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [show c s * smoothCircleChar ((n:ℝ)*θ s) * (conj (c r) * conj (smoothCircleChar ((n:ℝ)*θ r))) =
        (c s*conj (c r)) * (smoothCircleChar ((n:ℝ)*θ s) * conj (smoothCircleChar ((n:ℝ)*θ r))) by ring,
        wave_mul_conj]
    congr 2
    ring
  have hb : ∑ n ∈ T, ‖D n‖^2 ≤ ∑ r : Fin R, ∑ s : Fin R, ‖E (θ r-θ s)‖ := by
    have hh := norm_sum_le univ (fun r : Fin R => ∑ s : Fin R, (c s*conj (c r)) * E (θ s-θ r))
    rw [← hG,Complex.norm_of_nonneg (show 0≤∑ n ∈ T, ‖D n‖^2 from
      sum_nonneg (fun _ _ => sq_nonneg _))] at hh
    rw [Finset.sum_comm (s:=(univ : Finset (Fin R))) (t:=(univ : Finset (Fin R)))]
    refine hh.trans (sum_le_sum (fun r _ => ?_))
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl (fun s _ => by simp [hc]))
  exact hsquare.trans hb

end
end Patience.Sharp
