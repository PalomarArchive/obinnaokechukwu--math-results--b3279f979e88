module
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Tactic.NormNum

/-! The uniform nonzero center value in Montgomery–Vaughan Lemma 11.1.
The absolutely convergent Möbius inverse gives the same lower bound
as the reciprocal Euler product without choosing its branch. -/

@[expose] public section
namespace Patience.Sharp
open Complex
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- An absolute positive lower bound at the actual center
`3/2+it`, for every modulus and character. -/
theorem source_dirichletL_center_norm_lower :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      c≤‖χ.LFunction ((3/2:ℂ)+(t:ℂ)*I)‖ := by
  let a : ℂ := 3/2
  let A : ℝ := 1+∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) a n‖
  have ha : (1:ℝ)<a.re := by norm_num [a,Complex.div_re]
  have hOne := (LSeriesSummable_one_iff.mpr ha).norm
  have hA : 0<A :=
    add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (fun _ => norm_nonneg _))
  refine ⟨A⁻¹,inv_pos.mpr hA,?_⟩
  intro q _ χ t
  let s : ℂ := a+(t:ℂ)*I
  have hsRe : s.re=a.re := by simp [s]
  have hs : (1:ℝ)<s.re := by rwa [hsRe]
  let f : ℕ→ℂ := fun n => χ n * (μ n:ℂ)
  have hTerm (n : ℕ) : ‖LSeries.term f s n‖≤‖LSeries.term (1 : ℕ → ℂ) a n‖ := by
    rw [← show ‖LSeries.term (1 : ℕ → ℂ) s n‖=‖LSeries.term (1 : ℕ → ℂ) a n‖ by
      simp only [LSeries.norm_term_eq,hsRe]]
    apply LSeries.norm_term_le
    change ‖χ n*(μ n:ℂ)‖≤‖(1:ℂ)‖
    rw [norm_mul,norm_one,Complex.norm_intCast]
    have hm : (|(μ n:ℝ)|:ℝ)≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
    exact (mul_le_mul_of_nonneg_right (χ.norm_le_one n) (abs_nonneg _)).trans (by simpa using hm)
  have hSumm := hOne.of_nonneg_of_le (fun n => norm_nonneg (LSeries.term f s n)) hTerm
  have hInv : ‖LSeries f s‖≤A := by
    unfold A LSeries
    exact (norm_tsum_le_tsum_norm hSumm).trans
      ((hSumm.tsum_le_tsum hTerm hOne).trans (le_add_of_nonneg_left zero_le_one))
  have hEq : χ.LFunction s * LSeries f s=1 := by
    rw [χ.LFunction_eq_LSeries hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hNorm : ‖χ.LFunction s‖*‖LSeries f s‖=1 := by
    simpa only [norm_mul,norm_one] using congrArg norm hEq
  rw [inv_eq_one_div]
  exact (div_le_iff₀ hA).2 (hNorm.ge.trans (mul_le_mul_of_nonneg_left hInv (norm_nonneg _)))

end
end Patience.Sharp
end
