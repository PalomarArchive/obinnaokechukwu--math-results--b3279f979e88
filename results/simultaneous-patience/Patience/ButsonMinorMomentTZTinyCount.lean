module
public import Patience.ButsonMinorMomentDirichletRemainder
public import Patience.ButsonMinorPointCharacterMangoldtMass
public import Mathlib.Tactic.Linarith

/-! The nonoptimized tiny-disk counting step of the published
log-free zero-density argument. Uses the actual right-line
Chebyshev bound and Montgomery–Vaughan's local partial fractions. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Real Metric
noncomputable section

theorem source_tz_logDeriv_right_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    ‖logDeriv χ.LFunction s‖ ≤ s.re*(Real.log 4+4)/(s.re-1) := by
  have he : -logDeriv χ.LFunction s=smoothCharacterMangoldtLogDerivative χ s := by
    rw [logDeriv_apply,smoothCharacterMangoldtLogDerivative,neg_div]
  rw [← norm_neg (logDeriv χ.LFunction s),he,smoothCharacterMangoldtLogDerivative_eq_LSeries χ hs]
  let f := smoothCharacterMangoldtCoeff χ
  have hTS : LSeriesSummable f s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hM := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s:=(s.re:ℂ)) (by simpa only [Complex.ofReal_re] using hs)
  have hEq (n : ℕ) :
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) (s.re:ℂ) n‖ =
        ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-s.re) := by
    by_cases hn : n=0
    · simp [hn]
    · rw [LSeries.norm_term_eq]
      simp only [hn,↓reduceIte,Complex.ofReal_re,Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
  have hLe (n : ℕ) : ‖LSeries.term f s n‖≤
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) (s.re:ℂ) n‖ := by
    rw [← show ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) s n‖ =
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) (s.re:ℂ) n‖ from
      by simp only [LSeries.norm_term_eq,Complex.ofReal_re]]
    apply LSeries.norm_term_le
    unfold f smoothCharacterMangoldtCoeff
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one n)
  refine (norm_tsum_le_tsum_norm hTS.norm).trans ?_
  refine (hTS.norm.tsum_le_tsum hLe hM.norm).trans ?_
  simp_rw [hEq]
  exact smoothMangoldtMass_le hs

/-- An absolute constant counts actual zeros, with their analytic
multiplicities, in `‖ρ−(1+it)‖ ≤ η`, uniformly for 0<η≤1/4. -/
theorem source_tz_tiny_disk_count :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η : ℝ, 0<η → η≤1/4 → ∀ V : Finset ℂ,
      (∀ ρ∈V, χ.LFunction ρ=0 ∧ ‖ρ-((1:ℂ)+(t:ℂ)*I)‖≤η) →
      ∑ ρ∈V, (analyticOrderNatAt χ.LFunction ρ:ℝ) ≤ C*(1+η*Real.log ((q:ℝ)*(|t|+4))) := by
  classical
  obtain ⟨A,hA,hL⟩ := source_nonprincipal_logDeriv_remainder
  let B := 5*(Real.log (4:ℝ)+4)+4*A
  have hlog4 := Real.log_pos (show (1:ℝ)<4 by norm_num)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro q _ χ hχ t η hη hη' V hV
  let a : ℝ := 1+η
  let s : ℂ := (a:ℂ)+(t:ℂ)*I
  let c : ℂ := (3/2:ℂ)+(t:ℂ)*I
  let e : ℂ := (1:ℂ)+(t:ℂ)*I
  let f (w : ℂ) := χ.LFunction (w+c)
  let d := MeromorphicOn.divisor f (closedBall (0:ℂ) (5/6))
  let hFin := d.finiteSupport (isCompact_closedBall (0:ℂ) (5/6))
  let S := hFin.toFinset
  let Λ := Real.log ((q:ℝ)*(|t|+4))
  have ha : 1<a := by dsimp [a]; linarith
  have hsRe : s.re=a := by simp [s]
  have hs : 1<s.re := hsRe ▸ ha
  have hs0 : χ.LFunction s≠0 := by
    rw [χ.LFunction_eq_LSeries hs]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  obtain ⟨hS,hMult,hEst⟩ := hL q χ hχ a t (by dsimp [a]; linarith) (by dsimp [a]; linarith) hs0
  change ∀ w, w∈S ↔ ‖w‖≤5/6 ∧ χ.LFunction (w+c)=0 at hS
  change ∀ w∈S, d w=(analyticOrderNatAt χ.LFunction (w+c):ℤ) at hMult
  let K (w : ℂ) := (d w:ℝ)*((s-(w+c))⁻¹).re
  have hReZeros (ρ : ℂ) (hρ : χ.LFunction ρ=0) : ρ.re≤1 := by
    by_contra! h
    rw [χ.LFunction_eq_LSeries h] at hρ
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ h hρ
  have hKn (w : ℂ) (hw : w∈S) : 0≤K w := by
    unfold K
    apply mul_nonneg
    · rw [hMult w hw,Int.cast_natCast]; positivity
    · rw [inv_re,sub_re,hsRe]
      exact div_nonneg (by linarith [hReZeros (w+c) ((hS w).mp hw).2])
        (Complex.normSq_nonneg _)
  have hDV : V.image (fun ρ => ρ-c) ⊆ S := by
    intro w hw
    obtain ⟨ρ,hρ,rfl⟩ := mem_image.mp hw
    have hEc : ‖e-c‖=1/2 := by
      have he : e-c=((-1/2:ℝ):ℂ) := by dsimp [e,c]; push_cast; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs]; norm_num
    apply (hS (ρ-c)).mpr
    refine ⟨?_,by simpa using (hV ρ hρ).1⟩
    have hEq : ρ-c=(ρ-e)+(e-c) := by ring
    rw [hEq]
    linarith [norm_add_le (ρ-e) (e-c),(hV ρ hρ).2,hEc]
  have hTerm (ρ : ℂ) (hρ : ρ∈V) :
      (analyticOrderNatAt χ.LFunction ρ:ℝ) ≤ 4*η*K (ρ-c) := by
    have hw : ρ-c∈S := hDV (mem_image.mpr ⟨ρ,hρ,rfl⟩)
    have hK : K (ρ-c) = (analyticOrderNatAt χ.LFunction ρ:ℝ)*((s-ρ)⁻¹).re := by
      unfold K
      rw [hMult _ hw,Int.cast_natCast,sub_add_cancel]
    have hηρ : η≤(s-ρ).re := by rw [sub_re,hsRe]; dsimp [a]; linarith [hReZeros ρ (hV ρ hρ).1]
    have hηR (w : ℂ) : ‖-w‖=‖w‖ := norm_neg _
    have hSe : ‖s-e‖=η := by
      have he : s-e=(η:ℂ) := by dsimp [s,a,e]; push_cast; ring
      rw [he,Complex.norm_real,Real.norm_of_nonneg hη.le]
    have hDist : ‖s-ρ‖≤2*η := by
      rw [show s-ρ=(s-e)+(-(ρ-e)) by ring]
      linarith [norm_add_le (s-e) (-(ρ-e)),hηR (ρ-e),(hV ρ hρ).2,hSe]
    have hNZ : s-ρ≠0 := by
      intro h
      have z0 : (s-ρ).re=0 := by simp [h]
      linarith
    have hSq : 0<Complex.normSq (s-ρ) := by
      rw [Complex.normSq_eq_norm_sq]; positivity
    have hInv : 1≤4*η*((s-ρ)⁻¹).re := by
      rw [inv_re,← mul_div_assoc]
      apply (le_div_iff₀ hSq).2
      rw [Complex.normSq_eq_norm_sq,one_mul]
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hηρ),
        mul_nonneg (norm_nonneg (s-ρ)) (sub_nonneg.mpr hDist)]
    rw [hK,show 4*η*((analyticOrderNatAt χ.LFunction ρ:ℝ)*((s-ρ)⁻¹).re)=
      (analyticOrderNatAt χ.LFunction ρ:ℝ)*(4*η*((s-ρ)⁻¹).re) by ring]
    exact le_mul_of_one_le_right (by positivity) hInv
  have hSum : ∑ w∈S, K w ≤ ‖logDeriv χ.LFunction s‖+A*Λ := by
    let W := ∑ w∈S, (d w:ℂ)*(s-(w+c))⁻¹
    change ‖logDeriv χ.LFunction s-W‖≤A*Λ at hEst
    have hRe : W.re=∑ w∈S, K w := by simp [W,K,Complex.re_sum,Complex.mul_re]
    rw [← hRe]
    calc
      W.re ≤ ‖W‖ := Complex.re_le_norm _
      _ ≤ ‖logDeriv χ.LFunction s‖+‖logDeriv χ.LFunction s-W‖ := by
        rw [add_comm,norm_sub_rev]
        exact norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add_right hEst _
  have hQ : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
  have hΛ : 0≤Λ := by
    apply log_nonneg
    nlinarith [abs_nonneg t,mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg t)]
  calc
    _ ≤ ∑ ρ∈V, 4*η*K (ρ-c) := sum_le_sum hTerm
    _ = 4*η*∑ w∈V.image (fun ρ => ρ-c), K w := by
      rw [mul_sum,Finset.sum_image (fun _ _ _ _ h => sub_left_injective h)]
    _ ≤ 4*η*(∑ w∈S, K w) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hDV
        (fun w hw _ => hKn w hw)) (by positivity)
    _ ≤ 4*η*(‖logDeriv χ.LFunction s‖+A*Λ) := by gcongr
    _ ≤ 4*η*(a*(Real.log 4+4)/η+A*Λ) := by
      have hn := source_tz_logDeriv_right_norm χ hs
      rw [hsRe,show a-1=η by dsimp [a]; ring] at hn
      gcongr
    _ ≤ B*(1+η*Λ) := by
      dsimp [B,a]
      field_simp
      nlinarith [mul_nonneg (show (0:ℝ)≤1/4-η by linarith) (show 0≤Real.log 4+4 by linarith),
        mul_nonneg (mul_nonneg hη.le hΛ) (show 0≤Real.log 4+4 by linarith)]

end
end Patience.Sharp
end
