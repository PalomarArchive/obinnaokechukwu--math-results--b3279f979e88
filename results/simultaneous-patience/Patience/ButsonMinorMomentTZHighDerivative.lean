module
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.Ring

/-! Literal high derivatives of the Mangoldt Dirichlet series on
Re(s)>1, used in Thorner–Zaman Section 4.2. No zero detection
estimate is assumed or claimed here. -/

@[expose] public section
namespace Patience.Sharp
open Complex Filter LSeries
open scoped Topology
noncomputable section

private theorem source_tz_logMul_iterate (k : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    (logMul^[k] f) n = (Real.log (n:ℝ):ℂ)^k * f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',logMul,ih,pow_succ]
    push_cast
    ring

theorem source_tz_mangoldt_iteratedDeriv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (k : ℕ) {s : ℂ} (hs : 1<s.re) :
    iteratedDeriv k (fun z => -logDeriv χ.LFunction z) s =
      (-1:ℂ)^k * LSeries
        (fun n => (Real.log (n:ℝ):ℂ)^k * (χ n*(ArithmeticFunction.vonMangoldt n:ℂ))) s := by
  let f : ℕ→ℂ := fun n => χ n*(ArithmeticFunction.vonMangoldt n:ℂ)
  have hA : abscissaOfAbsConv f≤(1:ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun z hz => DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz)
  have hsA : abscissaOfAbsConv f<s.re := hA.trans_lt (by exact_mod_cast hs)
  have hE : (fun z => -logDeriv χ.LFunction z) =ᶠ[𝓝 s] LSeries f := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz
    rw [logDeriv_apply,χ.deriv_LFunction_eq_deriv_LSeries hz,χ.LFunction_eq_LSeries hz]
    change LSeries f z = _ at hL
    simpa only [neg_div] using hL.symm
  rw [Filter.EventuallyEq.iteratedDeriv_eq k hE,LSeries_iteratedDeriv k hsA]
  simp only [show logMul^[k] f = (fun n : ℕ => (Real.log (n:ℝ):ℂ)^k*f n) from
    funext (source_tz_logMul_iterate k f),f]

end
end Patience.Sharp
end
