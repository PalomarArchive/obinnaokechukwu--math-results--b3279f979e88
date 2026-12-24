module
public import Patience.ButsonMinorMomentTZPoleTail

/-! The actual normalized high derivative with its exact local-pole
remainder, Thorner–Zaman §4.1 before scalar parameter minimization. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Metric Real
noncomputable section

/-- The normalization makes the pole coefficient in the kth powers
exactly the multiplicity, including the derivative sign. -/
def sourceTZScaledDerivative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t η : ℝ) (k : ℕ) : ℂ :=
  let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
  let F := (-1:ℂ)^(k-1)*((k-1).factorial:ℂ)
  (η:ℂ)^k*F⁻¹ * iteratedDeriv (k-1) (logDeriv χ.LFunction) s

theorem source_tz_scaled_derivative_local_poles :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η : ℝ, 0<η → η≤1/4 → ∀ k : ℕ, 1≤k →
      let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
      let c := (3/2:ℂ)+(t:ℂ)*I
      let S := sourceTZLocalSupport χ t
      let d := sourceTZLocalDivisor χ t
      ‖sourceTZScaledDerivative χ t η k -
        ∑ w∈S, (d w:ℂ)*((η:ℂ)*(s-(w+c))⁻¹)^k‖ ≤
        C * η*Real.log ((q:ℝ)*(|t|+4))*(12*η)^(k-1) := by
  classical
  obtain ⟨C,hC,h⟩ := source_tz_actual_iterated_pole_remainder
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ t η hη hη' k hk
  let n := k-1
  let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
  let c := (3/2:ℂ)+(t:ℂ)*I
  let S := sourceTZLocalSupport χ t
  let d := sourceTZLocalDivisor χ t
  let F : ℂ := (-1:ℂ)^n*(n.factorial:ℂ)
  let a : ℂ := (η:ℂ)^k*F⁻¹
  let D := iteratedDeriv n (logDeriv χ.LFunction) s
  let T := ∑ w∈S, (d w:ℂ)*(F*(s-(w+c))^(-1-(n:ℤ)))
  let L := Real.log ((q:ℝ)*(|t|+4))
  have hE := h q χ hχ t η hη hη' n
  change ‖D-T‖ ≤ C*(n.factorial:ℝ)*L/(1/12:ℝ)^n at hE
  have hF0 : F≠0 := by
    dsimp [F]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have ha : ‖a‖ = η^k/(n.factorial:ℝ) := by
    simp only [a,F,norm_mul,norm_pow,norm_inv,norm_neg,norm_one,one_pow,one_mul,
      Complex.norm_real,Real.norm_of_nonneg hη.le,Complex.norm_natCast,div_eq_mul_inv]
  have hT : a*T = ∑ w∈S, (d w:ℂ)*((η:ℂ)*(s-(w+c))⁻¹)^k := by
    unfold T
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    have he : (-1:ℤ)-(n:ℤ)=-(k:ℤ) := by dsimp [n]; omega
    rw [he,zpow_neg,zpow_natCast,mul_pow,inv_pow]
    calc
      _ = (d w:ℂ)*((η:ℂ)^k*(F⁻¹*F)*((s-(w+c))^k)⁻¹) := by dsimp [a]; ring
      _ = _ := by rw [inv_mul_cancel₀ hF0,mul_one]
  change ‖a*D-∑ w∈S, (d w:ℂ)*((η:ℂ)*(s-(w+c))⁻¹)^k‖ ≤ C*η*L*(12*η)^n
  rw [← hT,← mul_sub,norm_mul,ha]
  refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_
  have hFact : 0<(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have hηk : η^k=η*η^n := by
    rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [hηk]
  have h12 : (1/12:ℝ)⁻¹=12 := by norm_num
  rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow,h12,mul_pow]
  field_simp

/-- The exact approximate pole expression discards only the proven
far aggregate and the actual analytic derivative remainder. -/
theorem source_tz_scaled_derivative_near_poles :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η : ℝ, 0<η → η≤1/256 → ∀ k : ℕ, 2≤k →
      let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
      let c := (3/2:ℂ)+(t:ℂ)*I
      let d := sourceTZLocalDivisor χ t
      let V := sourceTZNearSupport χ t η
      ‖sourceTZScaledDerivative χ t η k -
        ∑ w∈V, (d w:ℂ)*((η:ℂ)*(s-(w+c))⁻¹)^k‖ ≤
        C*(1+η*Real.log ((q:ℝ)*(|t|+4)))*(1/16:ℝ)^(k-2) := by
  classical
  obtain ⟨C,hC,hLoc⟩ := source_tz_scaled_derivative_local_poles
  obtain ⟨B,hB,hFar⟩ := source_tz_actual_far_pole_tail
  refine ⟨C+B,by positivity,?_⟩
  intro q _ χ hχ t η hη hη' k hk
  let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
  let c := (3/2:ℂ)+(t:ℂ)*I
  let d := sourceTZLocalDivisor χ t
  let S := sourceTZLocalSupport χ t
  let V := sourceTZNearSupport χ t η
  let L := Real.log ((q:ℝ)*(|t|+4))
  let P (w : ℂ) := (d w:ℂ)*((η:ℂ)*(s-(w+c))⁻¹)^k
  let D := sourceTZScaledDerivative χ t η k
  have hη'' : η≤1/4 := by linarith
  have h1 := hLoc q χ hχ t η hη hη'' k (by omega)
  have h2 := hFar q χ hχ t η hη hη'' k hk
  change ‖D-∑ w∈S,P w‖ ≤ C*η*L*(12*η)^(k-1) at h1
  change ‖∑ w∈S\V,P w‖ ≤ B*(1+η*L)*(1/16:ℝ)^(k-2) at h2
  have hVS : V⊆S := filter_subset _ _
  have hEq : (D-∑ w∈V,P w) = (D-∑ w∈S,P w)+(∑ w∈S\V,P w) := by
    rw [← sum_sdiff (f:=P) hVS]
    ring
  have hQ : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
  have hL : 0≤L := by
    apply log_nonneg
    nlinarith [abs_nonneg t,mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg t)]
  have hp : (12*η)^(k-1) ≤ (1/16:ℝ)^(k-2) :=
    (pow_le_pow_left₀ (by positivity) (show 12*η≤(1/16:ℝ) by linarith) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  change ‖D-∑ w∈V,P w‖ ≤ (C+B)*(1+η*L)*(1/16:ℝ)^(k-2)
  rw [hEq]
  calc
    _ ≤ ‖D-∑ w∈S,P w‖ + ‖∑ w∈S\V,P w‖ := norm_add_le _ _
    _ ≤ C*η*L*(12*η)^(k-1)+B*(1+η*L)*(1/16:ℝ)^(k-2) := add_le_add h1 h2
    _ ≤ C*(1+η*L)*(1/16:ℝ)^(k-2)+B*(1+η*L)*(1/16:ℝ)^(k-2) :=
      add_le_add_left (mul_le_mul (show C*η*L≤C*(1+η*L) by nlinarith) hp (by positivity) (by positivity)) _
    _ = _ := by ring

end
end Patience.Sharp
end
