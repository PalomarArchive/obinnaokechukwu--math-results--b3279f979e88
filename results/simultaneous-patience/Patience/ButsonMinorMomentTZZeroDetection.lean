module
public import Patience.ButsonMinorMomentTZNearPower
public import Patience.ButsonMinorMomentTZScaledDerivative

/-! Actual high-derivative detection of a nearby Dirichlet L-zero,
with generic constants instead of the optimized numerical bound in TZ §4.1. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Real
noncomputable section

private theorem source_tz_near_absorb_exponents {m n k : ℕ}
    (hn : 32*n≤m) (hk : k≤m+n) :
    (1/2:ℝ)^(3*m) ≤ (1/2:ℝ)^m*(1/64:ℝ)^n*(1/2:ℝ)^k := by
  rw [show (1/64:ℝ)=(1/2:ℝ)^6 by norm_num,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private theorem source_tz_far_absorb_exponents {m k : ℕ} {W : ℝ}
    (hm : 1≤m) (hk : m+1≤k) (_hW : 0≤W) (hWm : 32*W≤m) :
    W*(1/16:ℝ)^(k-2) ≤ (1/2:ℝ)^(3*m+1) := by
  have hm2 : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast m.lt_two_pow_self.le
  have hW' : W ≤ (m:ℝ)/32 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
  have hp : (1/16:ℝ)^(k-2)≤(1/16:ℝ)^(m-1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ ((m:ℝ)/32)*(1/16:ℝ)^(m-1) :=
      mul_le_mul hW' hp (by positivity) (by positivity)
    _ = ((m:ℝ)/2)*(1/16:ℝ)^m := by
      have hh := pow_succ (1/16:ℝ) (m-1)
      rw [Nat.sub_add_cancel hm] at hh
      rw [hh]
      ring
    _ ≤ ((2:ℝ)^m/2)*(1/16:ℝ)^m :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm2 (by norm_num)) (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div,← mul_pow,show (2:ℝ)*(1/16:ℝ)=(1/2:ℝ)^3 by norm_num,
        ← pow_mul,pow_succ]
      ring

/-- Actual source-style derivative detector. L may be a common height
logarithm over a whole interval and the order multiplier may be increased
arbitrarily, as needed for the later pre-sifted mean-value range. -/
theorem source_tz_nearby_zero_detected :
    ∃ B : ℝ, 1≤B ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ t η L : ℝ, 0<η → η≤1/256 → Real.log ((q:ℝ)*(|t|+4))≤L →
      (∃ ρ : ℂ, χ.LFunction ρ=0 ∧ ‖ρ-((1:ℂ)+(t:ℂ)*I)‖≤η) →
      ∀ m : ℕ, 32*(B*(1+η*L)+1)≤m →
      ∃ k : ℕ, m+1≤k ∧ k≤m+m/32 ∧
        (1/2:ℝ)^(3*m+1) ≤ ‖sourceTZScaledDerivative χ t η k‖ := by
  classical
  obtain ⟨B₁,hB₁,hNear⟩ := source_tz_actual_near_pole_power
  obtain ⟨B₂,hB₂,hErr⟩ := source_tz_scaled_derivative_near_poles
  let B := max 1 (max B₁ B₂)
  have hB : 1≤B := le_max_left _ _
  have hB1 : B₁≤B := (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : B₂≤B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro q _ χ hχ t η L hη hη' hL hzero m hm
  let L₀ := Real.log ((q:ℝ)*(|t|+4))
  have hQ : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
  have hL₀ : 0≤L₀ := by
    apply log_nonneg
    nlinarith [abs_nonneg t,mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg t)]
  have h1 : B₁*(1+η*L₀)≤B*(1+η*L) :=
    mul_le_mul hB1 (by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hL)]) (by positivity)
      (le_trans zero_le_one hB)
  have h2 : B₂*(1+η*L₀)≤B*(1+η*L) :=
    mul_le_mul hB2 (by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hL)]) (by positivity)
      (le_trans zero_le_one hB)
  let s := ((1+η:ℝ):ℂ)+(t:ℂ)*I
  let c := (3/2:ℂ)+(t:ℂ)*I
  let d := sourceTZLocalDivisor χ t
  let V := sourceTZNearSupport χ t η
  let N := ∑ w∈V, (d w).toNat
  let P (k : ℕ) := ∑ w∈V, (d w:ℂ)*((η:ℂ)*(s-(w+c))⁻¹)^k
  obtain ⟨hN0,hN,hPow⟩ := hNear q χ hχ t η hη (by linarith) hzero
  change (N:ℝ)≤B₁*(1+η*L₀) at hN
  have hmN : 32*N≤m := by exact_mod_cast
    (show (32:ℝ)*(N:ℝ) ≤ (m:ℝ) from by linarith [hN.trans h1])
  have hm0 : 1≤m := hN0.trans_le (le_trans (by omega : N≤32*N) hmN)
  obtain ⟨k,hk,hk',hkB⟩ := hPow m
  change k≤m+N at hk'
  change (1/2:ℝ)^m*(1/64:ℝ)^N*(1/2:ℝ)^k ≤ ‖P k‖ at hkB
  have hD := hErr q χ hχ t η hη hη' k (by omega)
  change ‖sourceTZScaledDerivative χ t η k-P k‖≤B₂*(1+η*L₀)*(1/16:ℝ)^(k-2) at hD
  have hW : (32:ℝ)*(B₂*(1+η*L₀))≤m := by linarith
  have hE := hD.trans (source_tz_far_absorb_exponents hm0 hk
    (by positivity : 0≤B₂*(1+η*L₀)) hW)
  have hM := (source_tz_near_absorb_exponents hmN hk').trans hkB
  have ht : ‖P k‖ ≤ ‖sourceTZScaledDerivative χ t η k‖+
      ‖sourceTZScaledDerivative χ t η k-P k‖ := by
    rw [add_comm,norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  have hNdiv : N≤m/32 := (Nat.le_div_iff_mul_le (by norm_num : 0<32)).mpr (by omega)
  refine ⟨k,hk,hk'.trans (Nat.add_le_add_left hNdiv m),?_⟩
  rw [pow_succ] at hE ⊢
  linarith [hM.trans ht]

end
end Patience.Sharp
end
