module
public import Patience.ButsonMinorMomentTZActualPole
public import Patience.ButsonMinorMomentTZTinyCount

/-! Actual nearby/far zero decomposition for the scaled high derivative
in Thorner–Zaman §4.1. Universal constants here are not optimized. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Metric Real
noncomputable section

private theorem source_tz_scaled_distance_sq {η : ℝ} (hη : 0 < η) {z : ℂ}
    (hz : η ≤ z.re) : ‖(η:ℂ)*z⁻¹‖^2 ≤ η*(z⁻¹).re := by
  have hz0 : z≠0 := fun h => by simp [h] at hz; linarith
  have hSq : 0 < ‖z‖^2 := by positivity
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hη.le,mul_pow,inv_pow,
    Complex.inv_re,Complex.normSq_eq_norm_sq,← mul_div_assoc,← div_eq_mul_inv]
  exact (div_le_div_iff_of_pos_right hSq).mpr (by nlinarith)

private theorem source_tz_scaled_pole_tail_finite {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) (hT : T⊆S) (z : ι → ℂ) (ν : ι → ℝ)
    {η A : ℝ} (hη : 0<η) (hA : 0<A)
    (hRe : ∀ i∈S, η≤(z i).re) (hn : ∀ i∈S, 0≤ν i)
    (hfar : ∀ i∈T, A*η≤‖z i‖) {k : ℕ} (hk : 2≤k) :
    ‖∑ i∈T, (ν i:ℂ)*((η:ℂ)*(z i)⁻¹)^k‖ ≤
      (A⁻¹)^(k-2)*(η*∑ i∈S, ν i*((z i)⁻¹).re) := by
  have hA0 : 0≤A⁻¹ := inv_nonneg.mpr hA.le
  have hp (i : ι) (hi : i∈T) : ‖(η:ℂ)*(z i)⁻¹‖ ≤ A⁻¹ := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hη.le,
      ← div_eq_mul_inv,div_le_iff₀ ((mul_pos hA hη).trans_le (hfar i hi))]
    have := mul_le_mul_of_nonneg_left (hfar i hi) hA0
    rwa [← mul_assoc,inv_mul_cancel₀ hA.ne',one_mul] at this
  have hpos (i : ι) (hi : i∈S) : 0≤ν i*((z i)⁻¹).re := by
    rw [Complex.inv_re]
    exact mul_nonneg (hn i hi) (div_nonneg (hη.le.trans (hRe i hi)) (Complex.normSq_nonneg _))
  calc
    _ ≤ ∑ i∈T, ‖(ν i:ℂ)*((η:ℂ)*(z i)⁻¹)^k‖ := norm_sum_le _ _
    _ ≤ ∑ i∈T, (A⁻¹)^(k-2)*(η*(ν i*((z i)⁻¹).re)) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hn i (hT hi))]
      nth_rewrite 1 [← Nat.sub_add_cancel hk]
      rw [pow_add]
      have h := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hp i hi) (k-2))
        (source_tz_scaled_distance_sq hη (hRe i (hT hi))) (by positivity) (by positivity)
      have h' := mul_le_mul_of_nonneg_left h (hn i (hT hi))
      exact h'.trans_eq (by ring)
    _ = (A⁻¹)^(k-2)*(η*∑ i∈T, ν i*((z i)⁻¹).re) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hT (fun i hi _ => hpos i hi)) hη.le) (by positivity)

/-- Actual local divisor at the detector height, centred at 3/2+it.
Its support really comprises the zeros with norm at most 5/6. -/
def sourceTZLocalDivisor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Function.locallyFinsuppWithin (closedBall (0:ℂ) (5/6)) ℤ :=
  MeromorphicOn.divisor (fun w => χ.LFunction (w+((3/2:ℂ)+(t:ℂ)*I)))
    (closedBall (0:ℂ) (5/6))

def sourceTZLocalSupport {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Finset ℂ :=
  ((sourceTZLocalDivisor χ t).finiteSupport (isCompact_closedBall (0:ℂ) (5/6))).toFinset

/-- Uniform first-moment control of all exact local zero poles. -/
theorem source_tz_actual_local_pole_mass :
    ∃ B : ℝ, 0<B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η : ℝ, 0<η → η≤1/4 →
      let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
      let c := (3/2:ℂ)+(t:ℂ)*I
      let S := sourceTZLocalSupport χ t
      let d := sourceTZLocalDivisor χ t
      (∀ w, w∈S ↔ ‖w‖≤5/6 ∧ χ.LFunction (w+c)=0) ∧
      (∀ w∈S, d w=(analyticOrderNatAt χ.LFunction (w+c):ℤ)) ∧
      (∀ w∈S, η≤(s-(w+c)).re) ∧
      η*(∑ w∈S, (d w:ℝ)*((s-(w+c))⁻¹).re) ≤
        B*(1+η*Real.log ((q:ℝ)*(|t|+4))) := by
  classical
  obtain ⟨C,hC,hL⟩ := source_nonprincipal_logDeriv_remainder
  let B := (5/4:ℝ)*(Real.log 4+4)+C
  have hlog4 : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro q _ χ hχ t η hη hη'
  let a : ℝ := 1+η
  let s : ℂ := (a:ℂ)+(t:ℂ)*I
  let c : ℂ := (3/2:ℂ)+(t:ℂ)*I
  let d := sourceTZLocalDivisor χ t
  let S := sourceTZLocalSupport χ t
  let Λ := Real.log ((q:ℝ)*(|t|+4))
  have hsRe : s.re=a := by simp [s]
  have hs : 1<s.re := by rw [hsRe]; dsimp [a]; linarith
  have hs0 : χ.LFunction s≠0 := by
    rw [χ.LFunction_eq_LSeries hs]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  obtain ⟨hS,hMult,hEst⟩ := hL q χ hχ a t (by dsimp [a]; linarith) (by dsimp [a]; linarith) hs0
  change ∀ w, w∈S ↔ ‖w‖≤5/6 ∧ χ.LFunction (w+c)=0 at hS
  change ∀ w∈S, d w=(analyticOrderNatAt χ.LFunction (w+c):ℤ) at hMult
  have hReZeros (ρ : ℂ) (hρ : χ.LFunction ρ=0) : ρ.re≤1 := by
    by_contra! h
    rw [χ.LFunction_eq_LSeries h] at hρ
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ h hρ
  refine ⟨hS,hMult,?_ ,?_⟩
  · intro w hw
    change η≤(s-(w+c)).re
    rw [sub_re,hsRe]
    have hh := hReZeros (w+c) ((hS w).mp hw).2
    dsimp only [a]
    linarith [hh]
  · let W := ∑ w∈S, (d w:ℂ)*(s-(w+c))⁻¹
    change ‖logDeriv χ.LFunction s-W‖ ≤ C*Λ at hEst
    have hEq : W.re=∑ w∈S, (d w:ℝ)*((s-(w+c))⁻¹).re := by
      simp [W,Complex.re_sum,Complex.mul_re]
    change η*(∑ w∈S, (d w:ℝ)*((s-(w+c))⁻¹).re) ≤ B*(1+η*Λ)
    rw [← hEq]
    have hw : W.re ≤ ‖logDeriv χ.LFunction s‖ + C*Λ := by
      refine (re_le_norm _).trans ?_
      calc
        _ ≤ ‖logDeriv χ.LFunction s‖+‖logDeriv χ.LFunction s-W‖ := by
          rw [add_comm,norm_sub_rev]
          exact norm_le_norm_sub_add _ _
        _ ≤ _ := add_le_add_right hEst _
    have hQ : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
    have hΛ : 0≤Λ := by
      apply log_nonneg
      nlinarith [abs_nonneg t,mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg t)]
    have hz := source_tz_logDeriv_right_norm χ hs
    rw [hsRe,show a-1=η by dsimp [a]; ring] at hz
    calc
      _ ≤ η*(a*(Real.log 4+4)/η+C*Λ) :=
        mul_le_mul_of_nonneg_left (hw.trans (add_le_add_left hz _)) hη.le
      _ = a*(Real.log 4+4)+C*(η*Λ) := by field_simp
      _ ≤ _ := by
        dsimp [B,a]
        nlinarith [mul_nonneg (show 0≤1/4-η by linarith) (show 0≤Real.log 4+4 by linarith),
          mul_nonneg (mul_nonneg hη.le hΛ) (show 0≤Real.log 4+4 by linarith)]


/-- The actual smaller disc used for the power-sum argument. -/
def sourceTZNearSupport {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t η : ℝ) : Finset ℂ := by
  classical
  exact (sourceTZLocalSupport χ t).filter (fun w => ‖w+(1/2:ℂ)‖≤16*η)

/-- Shifting the evaluation point from 1+it to 1+η+it
can only increase its distance to zeros in the left half-plane. -/
private theorem source_tz_shift_dist_le {z : ℂ} (hz : z.re≤0)
    {η : ℝ} (hη : 0≤η) : ‖z‖≤‖(η:ℂ)-z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,zero_sub]
  nlinarith [mul_nonneg hη (neg_nonneg.mpr hz)]

/-- Actual weighted exterior-pole estimate in Thorner–Zaman (4.1). -/
theorem source_tz_actual_far_pole_tail :
    ∃ B : ℝ, 0<B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η : ℝ, 0<η → η≤1/4 → ∀ k : ℕ, 2≤k →
      let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
      let c := (3/2:ℂ)+(t:ℂ)*I
      let S := sourceTZLocalSupport χ t
      let d := sourceTZLocalDivisor χ t
      let V := sourceTZNearSupport χ t η
      ‖∑ w∈S\V, (d w:ℂ)*((η:ℂ)*(s-(w+c))⁻¹)^k‖ ≤
        B*(1+η*Real.log ((q:ℝ)*(|t|+4)))*(1/16:ℝ)^(k-2) := by
  classical
  obtain ⟨B,hB,h⟩ := source_tz_actual_local_pole_mass
  refine ⟨B,hB,?_⟩
  intro q _ χ hχ t η hη hη' k hk
  let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
  let c := (3/2:ℂ)+(t:ℂ)*I
  let S := sourceTZLocalSupport χ t
  let d := sourceTZLocalDivisor χ t
  let V := sourceTZNearSupport χ t η
  obtain ⟨hS,hD,hRe,hMass⟩ := h q χ hχ t η hη hη'
  change ∀ w∈S, d w=(analyticOrderNatAt χ.LFunction (w+c):ℤ) at hD
  have hsub : S\V⊆S := sdiff_subset
  have hfar (w : ℂ) (hw : w∈S\V) : (16:ℝ)*η≤‖s-(w+c)‖ := by
    have hw' : w∈S := (mem_sdiff.mp hw).1
    have hV : ¬(‖w+(1/2:ℂ)‖≤16*η) := fun hh =>
      (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hw',hh⟩)
    have hEq : s-(w+c)=(η:ℂ)-(w+(1/2:ℂ)) := by dsimp [s,c]; push_cast; ring
    have hRe' := hRe w hw'
    change η≤(s-(w+c)).re at hRe'
    rw [hEq,sub_re,ofReal_re] at hRe'
    rw [hEq]
    exact (lt_of_not_ge hV).le.trans (source_tz_shift_dist_le (by linarith) hη.le)
  have hnon (w : ℂ) (hw : w∈S) : 0≤(d w:ℝ) := by
    rw [hD w hw,Int.cast_natCast]; positivity
  have hT := source_tz_scaled_pole_tail_finite S (S\V) hsub
    (fun w => s-(w+c)) (fun w => (d w:ℝ)) hη (by norm_num : (0:ℝ)<16) hRe hnon hfar hk
  simp only [ofReal_intCast] at hT
  refine hT.trans ?_
  simp only [one_div]
  rw [mul_comm (B*(1+η*Real.log ((q:ℝ)*(|t|+4))))]
  exact mul_le_mul_of_nonneg_left hMass (by positivity)

end
end Patience.Sharp
end
