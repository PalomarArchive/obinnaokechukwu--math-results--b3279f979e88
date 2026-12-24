module
public import Patience.ButsonMinorMomentTZHighDerivative
public import Patience.ButsonMinorMomentTZScaledDerivative
public import Patience.ButsonMinorMomentTZPoisson

/-! Exact Poisson-weighted Mangoldt series for the normalized
source high derivative, Thorner–Zaman (4.6). -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset LSeries
noncomputable section

def sourceTZMangoldtTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (r : ℕ) : ℂ :=
  LSeries.term (fun n => χ n*(ArithmeticFunction.vonMangoldt n:ℂ))
    ((1:ℂ)+(t:ℂ)*I) r

theorem source_tz_scaled_mangoldt_series {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t η : ℝ) (hη : 0<η) {k : ℕ} (hk : 1≤k) :
    sourceTZScaledDerivative χ t η k =
      -(η:ℂ)*∑' r : ℕ,
        (sourceTZPoissonWeight (k-1) (η*Real.log (r:ℝ)):ℂ)*sourceTZMangoldtTwist χ t r := by
  let j := k-1
  let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
  let s₀ := (1:ℂ)+(t:ℂ)*I
  let f : ℕ → ℂ := fun n => χ n*(ArithmeticFunction.vonMangoldt n:ℂ)
  let g : ℕ → ℂ := fun n => (Real.log (n:ℝ):ℂ)^j*f n
  have hs : 1<s.re := by simp [s,hη]
  have hs0 : s=s₀+(η:ℂ) := by dsimp [s,s₀]; push_cast; ring
  have hD := source_tz_mangoldt_iteratedDeriv χ j hs
  change iteratedDeriv j (-(logDeriv χ.LFunction)) s = (-1:ℂ)^j*LSeries g s at hD
  rw [iteratedDeriv_neg,neg_eq_iff_eq_neg] at hD
  have hJ : (j.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hJ' : ((-1:ℂ)^j)≠0 := pow_ne_zero _ (by norm_num)
  have hηk : (η:ℂ)^k=(η:ℂ)*(η:ℂ)^j := by rw [← pow_succ',Nat.sub_add_cancel hk]
  change (η:ℂ)^k*(((-1:ℂ)^j)*(j.factorial:ℂ))⁻¹*
    iteratedDeriv j (logDeriv χ.LFunction) s = _
  rw [hD]
  have hF : (η:ℂ)^k*(((-1:ℂ)^j)*(j.factorial:ℂ))⁻¹*(-((-1:ℂ)^j*LSeries g s)) =
      -(η:ℂ)*((η:ℂ)^j/(j.factorial:ℂ)*LSeries g s) := by
    rw [hηk]
    field_simp
  rw [hF,LSeries,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro r
  change (η:ℂ)^j/(j.factorial:ℂ)*LSeries.term g s r =
    (sourceTZPoissonWeight j (η*Real.log (r:ℝ)):ℂ)*LSeries.term f s₀ r
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [LSeries.term_zero,mul_zero]
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hrC : (r:ℂ)≠0 := Nat.cast_ne_zero.mpr hr
  have hR : (r:ℂ)^(η:ℂ) = (Real.exp (η*Real.log (r:ℝ)):ℂ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_cpow hr0.le,
      Real.rpow_def_of_pos hr0,mul_comm]
  simp only [LSeries.term_def,hr,↓reduceIte,g,sourceTZPoissonWeight,ofReal_div,ofReal_mul,
    ofReal_pow,ofReal_natCast]
  rw [hs0,Complex.cpow_add _ _ hrC,hR,Real.exp_neg,ofReal_inv,mul_pow]
  field_simp

end
end Patience.Sharp
end
