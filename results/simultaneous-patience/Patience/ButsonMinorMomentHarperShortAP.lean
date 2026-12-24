module
public import Patience.ButsonMinorMomentHarperNearPrefix
public import Patience.ButsonMinorPointAPGcd

/-! Actual short progression counts for the shifted intervals
of Harper Proposition 4, directly from the checked first crossing
and the true global Ψ comparison. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- An actual real short interval [B,B+Z] at the frozen global
cutoff, in any residue class (including non-reduced classes). -/
theorem harperShortAP_polylog_actual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (a q : ℕ) (B Z : ℝ), 0<q → (q:ℝ)*y≤Z → Z≤B → 2*Z≤X →
        ((minorSmoothProgression X y B Z a q).card:ℝ) ≤
          C*((friables X y).card:ℝ)*(Z/((q:ℝ)*(X:ℝ)))^α*log (X:ℝ) := by
  classical
  obtain ⟨A,hA,hRatio⟩ := minorTrueRatio_original_polylog_actual (show 8≤κ by omega)
  obtain ⟨E,hE,hScalar⟩ := minorAPScalar_polylog (show 2≤κ by omega)
  refine ⟨4*A*E,by positivity,?_⟩
  have hκp : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hκp
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hb0 : 0<b := by
    have hh : 1/(2*(κ:ℝ))<1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    dsimp [b]; linarith
  have hb1 : b<1 := by
    have hh : 0<1/(2*(κ:ℝ)) := by positivity
    dsimp [b]
    linarith [hh]
  have hb : 1-1/(κ:ℝ)<b := by
    have hh := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (by positivity : (0:ℝ)<2*(κ:ℝ)) hk0).2 (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]; linarith
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hRatio,hScalar,saddleCutoff_admissible hκp,
    smoothSaddle_eventually_upper_test hκp hb0 hb1 hb,eventually_ge_atTop (1:ℕ),
    ht.eventually_ge_atTop 1] with X hRatio hScalar hy hα hX hlog
  dsimp only
  intro a q B Z hq hZ hB hZX
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let Ψ : ℝ := (friables X y).card
  let T := Z/((q:ℝ)*y)
  let J := ⌊log y/log 2⌋₊+1
  let S := ∑ j∈range J, ((2:ℝ)^j)^(α-1)
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hy2 : 2≤y := hy.1
  have hy1 : 1≤y := by linarith
  have hy0 : 0<y := by linarith
  have hZ0 : 0<Z := (mul_pos hq0 hy0).trans_le hZ
  have hT : 0<T := by dsimp [T]; positivity
  have hTy : T*y=Z/(q:ℝ) := by dsimp [T]; field_simp
  have hL : 0<log (X:ℝ) := zero_lt_one.trans_le hlog
  by_cases hds : ∀ p : ℕ, p.Prime → p∣a.gcd q → (p:ℝ)≤y
  · let d := a.gcd q
    let q' := q/d
    have hdq : d∣q := Nat.gcd_dvd_right a q
    have hd : 0<d := Nat.pos_of_dvd_of_pos hdq hq
    have hd0 : (0:ℝ)<d := by exact_mod_cast hd
    have hdLe : (d:ℝ)≤q := by exact_mod_cast Nat.le_of_dvd hq hdq
    have hq' : 0<q' := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
    have hq'R : (0:ℝ)<q' := by exact_mod_cast hq'
    have hqEq : (q':ℝ)*(d:ℝ)=q := by exact_mod_cast Nat.div_mul_cancel hdq
    obtain ⟨hcop,hEq⟩ := minorSmoothProgression_card_gcd X hq hds
    have hZ' : (q':ℝ)*y≤Z/(d:ℝ) := by
      apply (le_div_iff₀ hd0).2
      calc
        _ = ((q':ℝ)*(d:ℝ))*y := by ring
        _ = (q:ℝ)*y := by rw [hqEq]
        _ ≤ Z := hZ
    have heT : (Z/(d:ℝ))/((q':ℝ)*y)=T := by
      dsimp [T]
      rw [←hqEq]
      field_simp
    have heZ : (Z/(d:ℝ))/(q':ℝ)=Z/(q:ℝ) := by rw [div_div,mul_comm (d:ℝ),hqEq]
    have hB' : (Z/(d:ℝ))/((q':ℝ)*y)<B/(d:ℝ) := by
      rw [heT]
      apply (lt_div_iff₀ hd0).2
      calc
        _ ≤ T*(q:ℝ) := mul_le_mul_of_nonneg_left hdLe hT.le
        _ = Z/y := by dsimp [T]; field_simp
        _ < Z := (div_lt_self hZ0 (by linarith))
        _ ≤ B := hB
    have hAP := minorSmoothProgression_card_le_harper (X/d) hq' hcop hy0 hZ' hB'
    rw [heT,heZ] at hAP
    have hscale : ∀ j∈range J, ((friables ⌊(2:ℝ)^(j+1)*T⌋₊ y).card:ℝ)
        ≤ A*((friables ⌊(X:ℝ)⌋₊ y).card:ℝ)*(((2:ℝ)^(j+1)*T)/(X:ℝ))^α := by
      intro j hj
      rw [Nat.floor_natCast]
      have hp := minorHarper_source_shell_pow_le hy1 hj
      have hup : (2:ℝ)^(j+1)*T≤X := by
        rw [pow_succ]
        calc
          _ ≤ y*2*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by norm_num)) hT.le
          _ = 2*(Z/(q:ℝ)) := by rw [←hTy]; ring
          _ ≤ 2*Z := mul_le_mul_of_nonneg_left (div_le_self hZ0.le hq1) (by norm_num)
          _ ≤ X := hZX
      exact hRatio _ (by positivity) (by simpa using hup)
    have hH := minorHarmonic_dyadic_scale hy1 hT hX0 hscale
    rw [hTy,Nat.floor_natCast] at hH
    change _≤A*Ψ*((2*T/(X:ℝ))^α/T)*S at hH
    have hS : y^(1-α)*S≤E*log (X:ℝ) := hScalar J
    have hLen : 2*(Z/(d:ℝ))/(q':ℝ)=2*(Z/(q:ℝ)) := by rw [mul_div_assoc,heZ]
    rw [hLen] at hAP
    rw [hEq]
    refine hAP.trans ((mul_le_mul_of_nonneg_left hH (by positivity)).trans ?_)
    let Q := Z/((q:ℝ)*(X:ℝ))
    have hQ : 0<Q := by dsimp [Q]; positivity
    have hh : 2*(Z/(q:ℝ))*(A*Ψ*((2*T/(X:ℝ))^α/T)*S) =
        (2*A*Ψ*Q^α)*((2:ℝ)^α*(y^(1-α)*S)) := by
      have he : 2*T/(X:ℝ)=2*Q/y := by dsimp [Q,T]; ring
      rw [he,div_rpow (by positivity) hy0.le,mul_rpow (by norm_num) hQ.le,
        rpow_sub hy0,rpow_one,←hTy]
      field_simp [hT.ne',(rpow_pos_of_pos hy0 α).ne']
    rw [hh]
    have hTwo : (2:ℝ)^α≤2 := (rpow_le_rpow_of_exponent_le (by norm_num)
      (show α≤1 from by dsimp [α,y]; linarith)).trans_eq (rpow_one _)
    have hs0 : 0≤y^(1-α)*S := by
      have hS0 : 0≤S := by dsimp [S]; exact sum_nonneg (fun _ _ => by positivity)
      positivity
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hTwo hS hs0 (by norm_num))
      (show 0≤2*A*Ψ*Q^α by dsimp [Ψ]; positivity)).trans_eq (by ring)
  · push Not at hds
    obtain ⟨p,hp,hpd,hpy⟩ := hds
    rw [minorSmoothProgression_eq_empty_of_prime (Nat.gcd_dvd_left a q)
      (Nat.gcd_dvd_right a q) hp hpd hpy,card_empty,Nat.cast_zero]
    positivity

end
end Patience.Sharp
