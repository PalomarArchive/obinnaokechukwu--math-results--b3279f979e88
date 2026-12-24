module
public import Patience.ButsonMinorPointCenteredTransfer
public import Patience.ButsonMinorPointSourceScale

/-! # Harper Proposition 1 far-distance coefficient

With the actual first distance V=X/(U L) on the far branch, the
reciprocal width is bounded by 4U/p. The dyadic close-pair tail
is finite and the fixed-cutoff saddle bounds keep its exponent
below one. Geometric accounting is independent of any Ψ comparison. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The literal far width satisfies 1/(V|pδ|)≤4U/p once |δX|≥1. -/
theorem minorHarper_far_width_le {X U δ : ℝ} {p : ℕ}
    (hX : 0<X) (hU : 0<U) (hp : 0<p) (hf : 1≤|δ*X|) :
    let L := 2*(1+|δ*X|)
    let V := X/(U*L)
    1/(V*|(p:ℝ)*δ|)≤4*U/(p:ℝ) := by
  dsimp only
  let L := 2*(1+|δ*X|)
  let V := X/(U*L)
  change 1/(V*|(p:ℝ)*δ|)≤4*U/(p:ℝ)
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have hL : 0<L := by dsimp [L]; positivity
  have hδ : 0 < |δ| := by
    rw [abs_mul,abs_of_pos hX] at hf
    by_contra! h
    have hz : |δ|=0 := le_antisymm h (abs_nonneg _)
    rw [hz,zero_mul] at hf
    norm_num at hf
  have hL' : L≤4 * |δ| * X := by
    dsimp [L]
    rw [abs_mul,abs_of_pos hX] at hf ⊢
    linarith
  have hV : 0<V := by dsimp [V]; positivity
  rw [abs_mul,abs_of_pos hp0]
  apply (div_le_div_iff₀ (by positivity) hp0).2
  have he : 4*U*(V*((p:ℝ)*|δ|))=(4 * |δ| * X)*(p:ℝ)/L := by
    dsimp [V]
    field_simp
  rw [he]
  apply (le_div_iff₀ hL).2
  nlinarith only [mul_le_mul_of_nonneg_right hL' hp0.le]

/-- A finite close-pair cap with pointwise scale growth z^α is
summed exactly by the dyadic geometric factor. -/
theorem minorHarper_far_close_tail_le {V d α b M : ℝ} {J : ℕ}
    (hV : 0<V) (hd : 0<d) (hM : 0≤M) (hab : α≤b) (hb : b<1)
    (F : ℝ → ℝ)
    (hF : ∀ k ∈ range J, F ((2:ℝ)^(k+1)*V) ≤ M*((2:ℝ)^(k+1))^α) :
    (∑ k ∈ range J, F ((2:ℝ)^(k+1)*V)/((2:ℝ)^k*V*d)) ≤
      (2/((1-(2:ℝ)^(b-1))*V*d))*M := by
  let K := (2:ℝ)^α*M/(V*d)
  have hK : 0≤K := by dsimp [K]; positivity
  have h₂ : (2:ℝ)^α≤2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (hab.trans hb.le)).trans_eq (rpow_one _)
  have hr : 0<1-(2:ℝ)^(b-1) := sub_pos.mpr
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hb))
  calc
    _ ≤ ∑ k ∈ range J, K*((2:ℝ)^k)^(α-1) := by
      apply Finset.sum_le_sum
      intro k hk
      refine (div_le_div_of_nonneg_right (hF k hk) (by positivity)).trans_eq ?_
      dsimp [K]
      rw [pow_succ, mul_rpow (by positivity) (by norm_num),rpow_sub (by positivity),rpow_one]
      have hk' : (2:ℝ)^k≠0 := by positivity
      field_simp
    _ ≤ K*(1-(2:ℝ)^(b-1))⁻¹ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (minorAPGeom_le hab hb J) hK
    _ ≤ _ := by
      have he : K*((1-(2:ℝ)^(b-1))⁻¹) =
          (2:ℝ)^α*M/((1-(2:ℝ)^(b-1))*V*d) := by dsimp [K]; field_simp
      rw [he,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hM) (by positivity)

end
end Patience.Sharp
