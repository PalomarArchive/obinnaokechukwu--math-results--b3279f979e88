module
public import Patience.ButsonMinorMomentHarperLocalRow
public import Patience.ButsonMinorMomentHarperLocalWeight
public import Patience.ButsonMinorMomentDivisorSigned

/-! The actual lower-denominator part of the Harper §4 harmonic
sum, including full gcd reindex and divisor-cost absorption. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- All low-denominator harmonics satisfy the source denominator
at the original unscaled phase. At a fixed sufficiently large
polylog cutoff, the divisor cost leaves the source power −2/5. -/
theorem harperLowerHarmonics_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ M q a J : ℕ,
        (X:ℝ)^((97:ℝ)/100)≤M → 2*M≤X →
        0<q → a.Coprime q → (J:ℝ)≤(X:ℝ)^((1:ℝ)/20) →
        ∀ η : ℝ, |η|≤1/((q:ℝ)*(X:ℝ)^((3:ℝ)/5)) →
        (∑ j∈(Icc 1 J).filter (fun j : ℕ => ((q/(j.gcd q):ℕ):ℝ)<(X:ℝ)^((9:ℝ)/20)),
          ‖∑ m∈momentFriableRow M y, smoothCircleChar (((j*m:ℕ):ℝ)*((a:ℝ)/q+η))‖/(π*(j:ℝ)))
          ≤ C*((friables (2*M) y).card:ℝ)*(log (X:ℝ))^((9:ℝ)/2)*
            ((q:ℝ)*(1+|(M:ℝ)*η|))^(-(2:ℝ)/5) := by
  classical
  obtain ⟨C,hC,hrow⟩ := harperLowerDenomRow_eventually (by omega : 8≤κ)
  obtain ⟨E,hE,hdiv⟩ := natural_divisor_count_rpow_bound (by norm_num : (0:ℝ)<1/40)
  refine ⟨C*(2/π)*E,by positivity,?_⟩
  have hp : 0<κ := by omega
  have hk : (256:ℝ)≤κ := by exact_mod_cast hκ
  have haTest : (19:ℝ)/20<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ (show (0:ℝ)<κ by linarith)).mpr (show (1:ℝ)<(1/20)*κ by linarith)
    linarith
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk0 : (0:ℝ)<κ := by linarith
  have htκ0 : (0:ℝ)<2*κ := by positivity
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hb0 : 0<b := by
    have h1 : 1/(2*(κ:ℝ))<1 := (div_lt_iff₀ htκ0).2 (by linarith)
    dsimp [b]
    linarith
  have hb1 : b<1 := by
    dsimp [b]
    linarith [div_pos (by norm_num : (0:ℝ)<1) htκ0]
  have hb : 1-1/(κ:ℝ)<b := by
    have h := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) htκ0 hk0).2
      (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]
    linarith
  filter_upwards [hrow,smoothSaddle_eventually_lower_test hp (by norm_num) haTest,
    smoothSaddle_eventually_upper_test hp hb0 hb1 hb,ht.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with X hrow hα hα1 hlog hX
  dsimp only
  intro M q a J hM hMX hq ha hJ η hη
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let e := 1-3*α/2
  let B := (q:ℝ)*(1+|(M:ℝ)*η|)
  let A := C*((friables (2*M) y).card:ℝ)*(log (X:ℝ))^((7:ℝ)/2)
  let P (j : ℕ) := ((q/(j.gcd q):ℕ):ℝ)<(X:ℝ)^((9:ℝ)/20)
  let F (j : ℕ) : ℝ :=
    ‖∑ m∈momentFriableRow M y, smoothCircleChar (((j*m:ℕ):ℝ)*((a:ℝ)/q+η))‖/(π*(j:ℝ))
  let f (j : ℕ) : ℝ := if P j then F j else 0
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hJX : J≤X := by
    exact_mod_cast hJ.trans ((rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (rpow_one _))
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hBq : (q:ℝ)≤B := by dsimp [B]; nlinarith [abs_nonneg ((M:ℝ)*η)]
  have hB : 0<B := lt_of_lt_of_le (by linarith : (0:ℝ)<q) hBq
  have he : -1≤e := by dsimp [e,α,y]; linarith [hb1]
  have he0 : e≤0 := by dsimp [e,α,y]; linarith
  have hA : 0≤A := by dsimp [A]; positivity
  have hterm (d : ℕ) (hd : d∈q.divisors) (k : ℕ)
      (hk : k∈(Icc 1 (J/d)).filter (fun k => k.Coprime (q/d))) :
      f (k*d) ≤ (A*B^e)*(1/(π*(k:ℝ))) := by
    obtain ⟨hkd,hkCop⟩ := mem_filter.mp hk
    obtain ⟨hk1,hkJ⟩ := mem_Icc.mp hkd
    have hdq := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdq hq
    have hqd : 0<q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    have hj : k*d≤J := (Nat.le_div_iff_mul_le hd0).mp hkJ
    have hg : (k*d).gcd q=d := by
      conv_lhs => rw [←Nat.div_mul_cancel hdq]
      rw [Nat.gcd_mul_right,hkCop.gcd_eq_one,one_mul]
    by_cases hsmall : P (k*d)
    · have hQ : ((q/d:ℕ):ℝ)≤(X:ℝ)^((9:ℝ)/20) := by
        dsimp [P] at hsmall
        rw [hg] at hsmall
        exact hsmall.le
      obtain ⟨hCop,hPhase,_⟩ := momentHarmonic_reduced_phase hq hdq ha hkCop hkJ η
      have hRow := hrow M q (q/d) (a*k) J (k*d) η hM hMX hqd
        (Nat.div_le_self _ _) hCop hQ hJ hj hη
      change _≤A*(((q/d:ℕ):ℝ)*(1+|(((k*d:ℕ):ℝ)*η)*(M:ℝ)|))^e at hRow
      have hphase (m : ℕ) :
          ((((k*d)*m:ℕ):ℝ)*((a:ℝ)/q+η)) =
            (m:ℝ)*(((a*k:ℕ):ℝ)/(q/d:ℕ)+((k*d:ℕ):ℝ)*η) := by
        rw [←hPhase]
        push_cast
        ring
      have hAbs : |(((k*d:ℕ):ℝ)*η)*(M:ℝ)| = ((k*d:ℕ):ℝ)*|(M:ℝ)*η| := by
        rw [mul_assoc,mul_comm η,abs_mul,abs_of_nonneg (Nat.cast_nonneg (k*d) : (0:ℝ)≤(k*d:ℕ))]
      rw [hAbs] at hRow
      dsimp only [f,F]
      rw [ite_eq_left hsmall]
      simp_rw [hphase]
      refine (div_le_div_of_nonneg_right hRow (by positivity)).trans ?_
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left
        (harperLocalHarmonic_weight_le hq hdq hk1 (abs_nonneg ((M:ℝ)*η)) he he0) hA).trans_eq (by ring)
    · rw [show f (k*d)=0 from ite_eq_right hsmall]
      positivity
  have hsum : (∑ j∈(Icc 1 J).filter P,F j) ≤
      ((q.divisors.card:ℝ)*(A*B^e))*((2/π)*log (X:ℝ)) := by
    have hF : (∑ j∈(Icc 1 J).filter P,F j)=∑ j∈Icc 1 J,f j := by
      rw [Finset.sum_filter]
    rw [hF,momentHarmonics_gcd_sum J q hq]
    calc
      _ ≤ ∑ d∈q.divisors, (A*B^e)*((2/π)*log (X:ℝ)) := by
        apply sum_le_sum
        intro d hd
        have hsub : (Icc 1 (J/d)).filter (fun k => k.Coprime (q/d)) ⊆ Icc 1 J :=
          fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,
            (mem_Icc.mp (mem_filter.mp hk).1).2.trans (Nat.div_le_self _ _)⟩
        refine (sum_le_sum (hterm d hd)).trans ?_
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (harperLocalHarmonic_log_le hJX hlog)) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hdiv' : (q.divisors.card:ℝ)*B^e≤E*B^(-(2:ℝ)/5) := by
    have he' : (1:ℝ)/40+e≤ -(2:ℝ)/5 := by dsimp [e,α,y]; linarith
    calc
      _ ≤ (E*(q:ℝ)^((1:ℝ)/40))*B^e := mul_le_mul_of_nonneg_right (hdiv q hq) (by positivity)
      _ ≤ (E*B^((1:ℝ)/40))*B^e := by
        gcongr
      _ = E*B^((1:ℝ)/40+e) := by rw [mul_assoc,←rpow_add hB]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (hq1.trans hBq) he') (by linarith)
  refine hsum.trans ?_
  have hlog' : (log (X:ℝ))^((7:ℝ)/2)*log (X:ℝ)=(log (X:ℝ))^((9:ℝ)/2) := by
    nth_rw 2 [←rpow_one (log (X:ℝ))]
    rw [←rpow_add (by linarith : 0<log (X:ℝ))]
    norm_num
  calc
    _ = (C*(2/π))*((friables (2*M) y).card:ℝ)*(log (X:ℝ))^((9:ℝ)/2) *
        ((q.divisors.card:ℝ)*B^e) := by dsimp [A]; rw [←hlog']; ring
    _ ≤ (C*(2/π))*((friables (2*M) y).card:ℝ)*(log (X:ℝ))^((9:ℝ)/2) *
        (E*B^(-(2:ℝ)/5)) := mul_le_mul_of_nonneg_left hdiv' (by positivity)
    _ = _ := by ring

end
end Patience.Sharp
