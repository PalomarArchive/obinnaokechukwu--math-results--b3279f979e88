module
public import Patience.ButsonMinorMomentSpacingTranslateSmooth

/-! Harper's Harmonic Analysis Result 2, at the integer scale used
in the degree-one friable restriction proof. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real MeasureTheory
noncomputable section

private theorem spacing_enlarged_log_le {N : ℕ} (hN : 0<N) {Δ : ℝ}
    (hΔ : 1/(N:ℝ)≤Δ) :
    Real.log (1+(N:ℝ)*min (1/2) (Δ+1/(6*(N:ℝ)))) ≤
      2*Real.log (1+(N:ℝ)*Δ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hΔ0 : 0≤Δ := (by positivity : 0≤1/(N:ℝ)).trans hΔ
  have hprod : 1≤(N:ℝ)*Δ := by
    have hh := (div_le_iff₀ hn).1 hΔ
    linarith [mul_comm (N:ℝ) Δ]
  have he : (N:ℝ)*(1/(6*(N:ℝ)))=1/6 := by field_simp
  have h0 : 0<1+(N:ℝ)*min (1/2) (Δ+1/(6*(N:ℝ))) := by
    have hmin : 0≤min (1/2) (Δ+1/(6*(N:ℝ))) := le_min (by norm_num) (by positivity)
    positivity
  have hh : 1+(N:ℝ)*min (1/2) (Δ+1/(6*(N:ℝ))) ≤ (1+(N:ℝ)*Δ)^2 := by
    have hh' := mul_le_mul_of_nonneg_left (min_le_right (1/2:ℝ) (Δ+1/(6*(N:ℝ)))) hn.le
    rw [mul_add,he] at hh'
    nlinarith [sq_nonneg ((N:ℝ)*Δ)]
  refine (Real.log_le_log h0 hh).trans_eq ?_
  rw [Real.log_pow]
  norm_num

/-- The actual (unsmoothed) Harper/Bourgain rational kernel satisfies
the published three-term separated-pair bound at every positive
integer scale N. -/
theorem momentSpacing_pair_bound {σ A : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N Q : ℕ}, 0<N → 0<Q →
      ∀ {Δ : ℝ}, 1/(N:ℝ)≤Δ → Δ≤1/2 →
      ∀ {T : Finset UnitAddCircle},
        (∀ ⦃a b : UnitAddCircle⦄, a∈T → b∈T → a≠b → 1/(N:ℝ)≤‖a-b‖) →
      (∑ x∈T, ∑ y∈T, (momentSpacingKernel Q N Δ (x-y)).re) ≤
        C * Real.log (1+(N:ℝ)*Δ) *
          ((T.card:ℝ)*(Q:ℝ)^σ
            + (T.card:ℝ)^2*Q/N + (T.card:ℝ)^2*(Q:ℝ)^(-A)) := by
  obtain ⟨K,hK,hbound⟩ := momentSpacing_smoothed_pair_bound (A:=A) hσ
  let W := max (24:ℝ) K
  have h24 : 24≤W := le_max_left _ _
  have hKW : K≤W := le_max_right _ _
  refine ⟨96*W,by linarith,?_⟩
  intro N Q hN hQ Δ hΔ hhalf T hsep
  let E := min (1/2) (Δ+1/(6*(N:ℝ)))
  let V := (T.card:ℝ)^2
  let R := (T.card:ℝ)
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hΔ0 : 0≤Δ := (by positivity : 0≤1/(N:ℝ)).trans hΔ
  have hE0 : 0≤E := le_min (by norm_num) (by positivity)
  have hEhalf : E≤1/2 := min_le_left _ _
  let g (x y : UnitAddCircle) :=
    ∫ t : UnitAddCircle, momentFejer N (x-y-t) * momentSpacingKernel Q N E t
      ∂AddCircle.haarAddCircle
  have hsum : (∑ x∈T, ∑ y∈T, (momentSpacingKernel Q N Δ (x-y)).re) ≤
      24 * (∑ x∈T, ∑ y∈T, g x y).re := by
    simp only [Complex.re_sum,Finset.mul_sum]
    exact sum_le_sum (fun x _ => sum_le_sum (fun y _ =>
      momentSpacingKernel_smooth_le hN Q hN'.le le_rfl (x-y)))
  have hb := hbound hN hQ hE0 hEhalf hsep
  change ‖∑ x∈T, ∑ y∈T, g x y‖ ≤ _ at hb
  let B := (Q:ℝ)*V + 24*(Q:ℝ)^σ*N*R + K*N*V*(Q:ℝ)^(-A)
  have hB : 0≤B := by dsimp [B,V,R]; positivity
  have hL : 0≤Real.log (1+(N:ℝ)*Δ) := Real.log_nonneg (by nlinarith [mul_nonneg hN'.le hΔ0])
  have hLog := spacing_enlarged_log_le hN hΔ
  have hB' : B ≤ W * ((N:ℝ)*R*(Q:ℝ)^σ + V*Q + (N:ℝ)*V*(Q:ℝ)^(-A)) := by
    have hr : 0≤(N:ℝ)*R*(Q:ℝ)^σ := by dsimp [R]; positivity
    have hq : 0≤V*Q := by dsimp [V]; positivity
    have ha : 0≤(N:ℝ)*V*(Q:ℝ)^(-A) := by dsimp [V]; positivity
    have hw1 : 1≤W := by linarith
    have h1 := mul_le_mul_of_nonneg_right h24 hr
    have h2 := mul_le_mul_of_nonneg_right hw1 hq
    have h3 := mul_le_mul_of_nonneg_right hKW ha
    dsimp [B]
    nlinarith
  calc
    _ ≤ 24 * (∑ x∈T, ∑ y∈T, g x y).re := hsum
    _ ≤ 24 * ‖∑ x∈T, ∑ y∈T, g x y‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)
    _ ≤ 24*((2*Real.log (1+(N:ℝ)*E)/N)*B) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ 24*((4*Real.log (1+(N:ℝ)*Δ)/N)*B) := by
      have hLog' : Real.log (1+(N:ℝ)*E) ≤ 2*Real.log (1+(N:ℝ)*Δ) := hLog
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB) (by norm_num)
      exact div_le_div_of_nonneg_right (by linarith [hLog']) hN'.le
    _ ≤ 24*((4*Real.log (1+(N:ℝ)*Δ)/N) *
        (W * ((N:ℝ)*R*(Q:ℝ)^σ + V*Q + (N:ℝ)*V*(Q:ℝ)^(-A)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB' (by positivity)) (by norm_num)
    _ = _ := by
      dsimp [R,V]
      field_simp
      ring

end
end Patience.Sharp
