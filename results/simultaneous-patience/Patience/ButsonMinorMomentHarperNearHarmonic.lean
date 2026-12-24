module
public import Patience.ButsonMinorMomentHarperLocalRatio
public import Patience.ButsonMinorPointAPHarmonic
public import Patience.ButsonMinorPointSeparatedPrimeSum

/-! The source reciprocal smooth-number weight in the principal
residue of the retained near pair. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- Harper §4's actual dyadic harmonic estimate for the interval
[X/(qyK), X/(qK)], at the true fixed cutoff and global saddle. -/
theorem harperNear_harmonic_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (q : ℕ) (K : ℝ), 0<q → 2≤K →
        let T := (X:ℝ)/((q:ℝ)*y*K)
        (∑ m∈(friables ⌊T*y⌋₊ y).filter (fun m : ℕ => T<(m:ℝ)), 1/(m:ℝ)) ≤
          C*((friables X y).card:ℝ)/(X:ℝ)*log (X:ℝ)*((q:ℝ)*K)^(1-α) := by
  obtain ⟨A,hA,hRatio⟩ := minorTrueRatio_original_polylog_actual (show 8≤κ by omega)
  obtain ⟨E,hE,hScalar⟩ := minorAPScalar_polylog (show 2≤κ by omega)
  refine ⟨2*A*E,by positivity,?_⟩
  have hκp : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκp
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hb0 : 0<b := by
    have hh : 1/(2*(κ:ℝ))<1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    dsimp [b]; linarith
  have hb1 : b<1 := by
    dsimp [b]
    linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : (0:ℝ)<2*(κ:ℝ))]
  have hb : 1-1/(κ:ℝ)<b := by
    have hh := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (by positivity : (0:ℝ)<2*(κ:ℝ)) hk0).2 (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]; linarith
  filter_upwards [hRatio,hScalar,saddleCutoff_admissible hκp,
    smoothSaddle_eventually_upper_test hκp hb0 hb1 hb,eventually_ge_atTop (1:ℕ)]
    with X hRatio hScalar hy hα hX
  dsimp only
  intro q K hq hK
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let T := (X:ℝ)/((q:ℝ)*y*K)
  let Q := (q:ℝ)*K
  let Ψ : ℝ := (friables X y).card
  let J := ⌊log y/log 2⌋₊+1
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hK0 : 0<K := by linarith
  have hy1 : 1≤y := by dsimp [y]; linarith [hy.1]
  have hy0 : 0<y := zero_lt_one.trans_le hy1
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hQ2 : 2≤Q := by dsimp [Q]; nlinarith only [hK,mul_le_mul_of_nonneg_right hq1 hK0.le]
  have hT : 0<T := by dsimp [T]; positivity
  have hscale : ∀ j∈range J, ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ)
      ≤ A*((friables ⌊(X:ℝ)⌋₊ y).card:ℝ)*(((2:ℝ)^(j+1)*T)/(X:ℝ))^α := by
    intro j hj
    rw [Nat.floor_natCast]
    have hd := minorHarper_source_shell_pow_le hy1 hj
    have hW : (2:ℝ)^(j+1)*T≤X := by
      rw [pow_succ]
      calc
        _ ≤ y*2*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by norm_num)) hT.le
        _ = 2*((X:ℝ)/Q) := by dsimp [T,Q]; field_simp
        _ ≤ X := by
          have hh : (2:ℝ)/Q≤1 := (div_le_one hQ).2 hQ2
          rw [show (2:ℝ)*((X:ℝ)/Q)=(2/Q)*(X:ℝ) by ring]; exact (mul_le_mul_of_nonneg_right hh hX0.le).trans_eq (one_mul _)
    exact hRatio _ (by positivity) (by simpa using hW)
  have hdy := minorHarmonic_dyadic_scale hy1 hT hX0 hscale
  let S := ∑ j∈range J, ((2:ℝ)^j)^(α-1)
  have hSum : y^(1-α)*S≤E*log (X:ℝ) := hScalar J
  have he : ((2*T/(X:ℝ))^α/T)=((2:ℝ)^α/(X:ℝ))*Q^(1-α)*y^(1-α) := by
    have hTq : T=(X:ℝ)/(Q*y) := by dsimp [T,Q]; ring
    have h2 : 2*T/(X:ℝ)=2/(Q*y) := by rw [hTq]; field_simp
    rw [h2,div_rpow (by norm_num) (by positivity),mul_rpow hQ.le hy0.le,hTq]
    rw [rpow_sub hQ,rpow_sub hy0,rpow_one,rpow_one]
    field_simp [hX0.ne',hQ.ne',hy0.ne',(rpow_pos_of_pos hQ α).ne',(rpow_pos_of_pos hy0 α).ne']
  have h2 : (2:ℝ)^α≤2 := (rpow_le_rpow_of_exponent_le (by norm_num)
    (show α≤1 from by dsimp [α,y]; linarith)).trans_eq (rpow_one _)
  rw [Nat.floor_natCast,he] at hdy
  change _ ≤ (A*Ψ*(((2:ℝ)^α/(X:ℝ))*Q^(1-α)*y^(1-α)))*S at hdy
  refine hdy.trans ?_
  have hCoeff : A*Ψ/(X:ℝ)*Q^(1-α)≥0 := by dsimp [Ψ]; positivity
  have hS0 : 0≤y^(1-α)*S := by
    have hS' : 0≤S := by dsimp [S]; exact sum_nonneg (fun _ _ => by positivity)
    positivity
  calc
    _ = (A*Ψ/(X:ℝ)*Q^(1-α))*((2:ℝ)^α*(y^(1-α)*S)) := by ring
    _ ≤ (A*Ψ/(X:ℝ)*Q^(1-α))*(2*(E*log (X:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h2 hSum hS0 (by norm_num)) hCoeff
    _ = _ := by ring

end
end Patience.Sharp
