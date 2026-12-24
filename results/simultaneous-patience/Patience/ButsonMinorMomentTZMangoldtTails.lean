module
public import Patience.ButsonMinorMomentTZPoissonSeries
public import Patience.ButsonMinorPointCharacterMangoldtMass

/-! The positive right-line majorants and actual lower/upper Mangoldt
series tails in Thorner–Zaman (4.7), with conservative constants. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset LSeries
noncomputable section

def sourceTZWeightedTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t η : ℝ) (j n : ℕ) : ℂ :=
  (sourceTZPoissonWeight j (η*Real.log (n:ℝ)):ℂ)*sourceTZMangoldtTwist χ t n

theorem source_tz_mangoldt_positive_summable {a : ℝ} (ha : 1<a) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-a)) := by
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(a:ℂ))
    (by simpa only [Complex.ofReal_re] using ha)
  unfold LSeriesSummable at hs
  convert hs.norm using 1
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [LSeries.norm_term_eq]
    simp only [hn,↓reduceIte,Complex.ofReal_re,Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]

theorem source_tz_twist_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖sourceTZMangoldtTwist χ t n‖ ≤ ArithmeticFunction.vonMangoldt n/(n:ℝ) := by
  by_cases hn : n=0
  · simp [hn,sourceTZMangoldtTwist]
  · rw [sourceTZMangoldtTwist,LSeries.norm_term_eq]
    simp only [hn,↓reduceIte,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,Real.rpow_one,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)

theorem source_tz_weighted_exp_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t η : ℝ) (j n : ℕ) (hη : 0<η) (hn : n≠0)
    {a c : ℝ} (hc : 0≤c)
    (h : sourceTZPoissonWeight j (η*Real.log (n:ℝ)) ≤ Real.exp (-a*Real.log (n:ℝ))*c) :
    ‖sourceTZWeightedTerm χ t η j n‖ ≤ c*(ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1+a))) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog := Real.log_nonneg hn1
  unfold sourceTZWeightedTerm
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (source_tz_poisson_nonneg _ (mul_nonneg hη.le hlog))]
  calc
    _ ≤ (Real.exp (-a*Real.log (n:ℝ))*c)*(ArithmeticFunction.vonMangoldt n/(n:ℝ)) :=
      mul_le_mul h (source_tz_twist_norm_le χ t n) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show -(1+a)=(-a)+(-1) by ring,Real.rpow_add hn0,Real.rpow_neg_one,
        Real.rpow_def_of_pos hn0 (-a),mul_comm (Real.log (n:ℝ)),div_eq_mul_inv]
      ring

theorem source_tz_weighted_mangoldt_summable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t η : ℝ) (j : ℕ) (hη : 0<η) :
    Summable (sourceTZWeightedTerm χ t η j) := by
  apply Summable.of_norm_bounded
    ((source_tz_mangoldt_positive_summable (a := 1+η/2) (by linarith)).mul_left ((2:ℝ)^j))
  intro n
  by_cases hn : n=0
  · simp [hn,sourceTZWeightedTerm,sourceTZMangoldtTwist]
  · have hn1 : 1≤(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hp := source_tz_poisson_exp_tilt j (mul_nonneg hη.le (Real.log_nonneg hn1))
      (by norm_num : (0:ℝ)<1/2)
    simp only [show ((1/2:ℝ)-1)*(η*Real.log (n:ℝ))=-(η/2)*Real.log (n:ℝ) by ring,
      show (1/2:ℝ)⁻¹=2 by norm_num] at hp
    exact source_tz_weighted_exp_bound χ t η j n hη hn (by positivity) hp

/-- The two source cutoff tails are absolutely summable and smaller
than a uniform constant times 64 to the negative derivative order. -/
theorem source_tz_mangoldt_outside_window {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t η : ℝ) (hη : 0<η) (hη1 : η≤1)
    {m j : ℕ} (hj : m≤j) (hj' : j≤2*m) (V : Finset ℕ)
    (hV : ∀ n∉V, 256*(η*Real.log (n:ℝ))≤m ∨ 64*(m:ℝ)≤η*Real.log (n:ℝ)) :
    η*‖∑' n : ℕ, if n∈V then 0 else sourceTZWeightedTerm χ t η j n‖ ≤
      5*(Real.log 4+4)*(1/64:ℝ)^j := by
  classical
  let A (n : ℕ) := ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1+η))
  let B (n : ℕ) := ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1+η/2))
  let d : ℝ := (1/64:ℝ)^j
  let F (n : ℕ) := if n∈V then 0 else sourceTZWeightedTerm χ t η j n
  have hA : Summable A := source_tz_mangoldt_positive_summable (by linarith)
  have hB : Summable B := source_tz_mangoldt_positive_summable (by linarith)
  have hd : 0≤d := by dsimp [d]; positivity
  have hPoint (n : ℕ) : ‖F n‖≤d*(A n+B n) := by
    have hA0 : 0≤A n := by unfold A; positivity
    have hB0 : 0≤B n := by unfold B; positivity
    by_cases hm : n∈V
    · rw [show F n=0 by simp [F,hm],norm_zero]
      positivity
    rw [show F n=sourceTZWeightedTerm χ t η j n by simp [F,hm]]
    by_cases hn : n=0
    · subst n
      simpa [sourceTZWeightedTerm,sourceTZMangoldtTwist] using mul_nonneg hd (add_nonneg hA0 hB0)
    have hn1 : 1≤(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlog := mul_nonneg hη.le (Real.log_nonneg hn1)
    rcases hV n hm with hh | hh
    · have hp := source_tz_poisson_small j hlog (hh.trans (by exact_mod_cast hj))
      have hp' : sourceTZPoissonWeight j (η*Real.log (n:ℝ)) ≤ Real.exp (-η*Real.log (n:ℝ))*d := by
        simpa only [neg_mul] using hp
      exact (source_tz_weighted_exp_bound χ t η j n hη hn hd hp').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB0) hd)
    · have hs : (j:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hj'
      have hp := source_tz_poisson_large j hlog (by linarith)
      have hp' : sourceTZPoissonWeight j (η*Real.log (n:ℝ)) ≤
          Real.exp (-(η/2)*Real.log (n:ℝ))*d := by
        simpa only [show -(η*Real.log (n:ℝ)/2)=-(η/2)*Real.log (n:ℝ) by ring] using hp
      exact (source_tz_weighted_exp_bound χ t η j n hη hn hd hp').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA0) hd)
  have hSum : Summable F := Summable.of_norm_bounded ((hA.add hB).mul_left d) hPoint
  have hma := smoothMangoldtMass_le (show 1<1+η by linarith)
  have hmb := smoothMangoldtMass_le (show 1<1+η/2 by linarith)
  change (∑' n, A n) ≤ _ at hma
  change (∑' n, B n) ≤ _ at hmb
  rw [show 1+η-1=η by ring] at hma
  rw [show 1+η/2-1=η/2 by ring] at hmb
  change η*‖∑' n,F n‖ ≤ _
  calc
    _ ≤ η*(∑' n,d*(A n+B n)) := mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm hSum.norm).trans
        (hSum.norm.tsum_le_tsum hPoint ((hA.add hB).mul_left d))) hη.le
    _ = η*(d*((∑' n,A n)+(∑' n,B n))) := by rw [tsum_mul_left,hA.tsum_add hB]
    _ ≤ η*(d*((1+η)*(Real.log 4+4)/η + (1+η/2)*(Real.log 4+4)/(η/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hma hmb) hd) hη.le
    _ = d*((3+2*η)*(Real.log 4+4)) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_comm d]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hd

end
end Patience.Sharp
end
