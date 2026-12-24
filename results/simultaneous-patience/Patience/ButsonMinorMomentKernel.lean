module
public import Patience.ButsonMinorPointGeometry

/-! The geometric-series bound for the expanded squared phase sum in
Harper's proof of Proposition 3, §4. -/

@[expose] public section
namespace Patience.Sharp
open Finset
open scoped ComplexConjugate
noncomputable section

/-- An interval geometric-sum bound, with the integral-phase case kept
separate so the formula never divides by zero. -/
def momentIntervalKernel (A B : ℕ) (x : ℝ) : ℝ :=
  if ‖(x:UnitAddCircle)‖=0 then ((B-A:ℕ):ℝ) else
    min ((B-A:ℕ):ℝ) (1/‖(x:UnitAddCircle)‖)

private theorem waveChar_pair (t u : ℝ) :
    smoothCircleChar t * conj (smoothCircleChar u) = smoothCircleChar (t-u) := by
  simp only [smoothCircleChar, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- Once the inner friability is dropped, the exact unweighted interval
has the source min(length, reciprocal circular distance) pair bound. -/
theorem weightedPhaseSquare_interval_le_kernel {R : ℕ} (A B m : ℕ) (θ : Fin R → ℝ)
    (c : Fin R → ℂ) (hc : ∀ r, ‖c r‖=1) :
    (∑ n ∈ Ico A B, ‖∑ r, c r*smoothCircleChar ((m:ℝ)*(n:ℝ)*θ r)‖^2) ≤
      ∑ r : Fin R, ∑ s : Fin R, momentIntervalKernel A B ((m:ℝ)*(θ r-θ s)) := by
  classical
  let T := Ico A B
  let D (n : ℕ) : ℂ := ∑ r, c r * smoothCircleChar ((m:ℝ)*(n:ℝ)*θ r)
  let G (r s : Fin R) : ℂ :=
    ∑ n ∈ T, smoothCircleChar ((n:ℝ)*((m:ℝ)*(θ s-θ r)))
  have he : (↑(∑ n ∈ T, ‖D n‖^2):ℂ) = ∑ r, ∑ s, (c s*conj (c r))*G r s := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', D,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_comm (s:=T) (t:=(univ : Finset (Fin R)))]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    simp only [G, Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    rw [show c s * smoothCircleChar ((m:ℝ)*(n:ℝ)*θ s) *
          (conj (c r) * conj (smoothCircleChar ((m:ℝ)*(n:ℝ)*θ r))) =
        (c s*conj (c r)) * (smoothCircleChar ((m:ℝ)*(n:ℝ)*θ s) *
          conj (smoothCircleChar ((m:ℝ)*(n:ℝ)*θ r))) by ring,
        waveChar_pair]
    congr 2
    ring
  have hG (r s : Fin R) : ‖G r s‖≤momentIntervalKernel A B ((m:ℝ)*(θ s-θ r)) :=
    smoothCircleChar_Ico_norm_le A B _
  have hh := norm_sum_le univ (fun r : Fin R => ∑ s, (c s*conj (c r))*G r s)
  rw [← he,Complex.norm_of_nonneg (show 0≤∑ n ∈ T, ‖D n‖^2 from
    sum_nonneg (fun _ _ => sq_nonneg _))] at hh
  change (∑ n ∈ T, ‖D n‖^2) ≤ _
  rw [Finset.sum_comm (s:=(univ : Finset (Fin R))) (t:=(univ : Finset (Fin R)))]
  refine hh.trans (sum_le_sum (fun r _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun s _ => ?_))
  simpa [hc] using hG r s

end
end Patience.Sharp
