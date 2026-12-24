module
public import Patience.ButsonMajorTZPrefixIntegrability
public import Patience.ButsonMinorMomentTZPrimeAbel

/-! # Exact identification of the TZ source Dirichlet polynomial -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set MeasureTheory

/-- The finite polynomial used in Ramaré's analytic lemma is exactly
the fixed actual prime prefix used by the TZ zero detector. -/
theorem smoothGallagherPrimeDirichlet_eq_sourceTZ {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t a x : ℝ) :
    smoothGallagherPrimeDirichlet (fun p => χ (p:ZMod q)) (Real.exp a) (Real.exp x) t =
      sourceTZPrimePrefix χ t a x := by
  unfold smoothGallagherPrimeDirichlet smoothGallagherDirichlet sourceTZPrimePrefix
  rw [smoothGallagher_prime_window_exp]
  apply sum_congr rfl
  intro p hp
  rw [source_tz_twist_prime_exp χ t (mem_filter.mp hp).2]
  push_cast
  simp only [neg_mul]

/-- The actual source inner integral meets the spacing theorem's
integrability premise, not merely an abstract substitute. -/
theorem sourceTZPrimePrefix_inner_intervalIntegrable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {a b T : ℝ} (hab : a≤b) (hT : 0≤T) :
    IntervalIntegrable (fun t => ∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖^2) volume (-T) T := by
  simpa only [smoothGallagherPrimeDirichlet_eq_sourceTZ] using
    smoothGallagher_prime_inner_intervalIntegrable (fun p => χ (p:ZMod q)) hab hT

end Patience.Sharp
end
