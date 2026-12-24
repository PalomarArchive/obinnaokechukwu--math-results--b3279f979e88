module
public import Patience.ButsonMajorTZSelbergPrimeMean
public import Patience.ButsonMajorTZFineCountNumerics
public import Patience.ButsonMajorTZSourcePrimeBridge
public import Patience.ButsonMinorMomentTZDetectorCount
public import Patience.ButsonMinorMomentTZDensityClose

/-! # Actual fixed-character log-free zero density in the fine strip

The finite detector, logarithmic pre-sifted count, and prime mean
square are consumed at one common order and the actual source
cutoffs. No source large-sieve or density estimate is assumed. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set MeasureTheory
noncomputable section

/-- The fine-strip, ordinary actual (L)-zero count with absolute
positive constants and no logarithmic loss. -/
theorem smoothTZ_fine_density : ∃ D E : ℝ, 0<D ∧ 0<E ∧ sourceTZFineDensity D E := by
  obtain ⟨B,C,hB,hC,hCount⟩ := source_tz_zero_count_of_prime_mean_square
  let K := 1794+32*(B+1)
  let A := (512*Real.pi*Real.log 4)*64^3
  let c := 6*Real.log 2
  let C' := 1024*C
  let D := (C'*A/(1/2))*Real.exp ((5+c)*K)
  let E := 2*((5+c)*K)
  have hK : 0<K := by unfold K; linarith
  have hc : 0<c := by have := Real.log_pos (by norm_num : (1:ℝ)<2); unfold c; positivity
  have hA : 0<A := by have := Real.log_pos (by norm_num : (1:ℝ)<4); unfold A; positivity
  have hC' : 0<C' := by unfold C'; positivity
  refine ⟨D,E,by unfold D; positivity,by unfold E; positivity,?_⟩
  intro q _ χ _hPrim hχ Y δ hY hδ hδU
  dsimp only
  intro hQlog hηQ Z hZ
  let Q := (q:ℝ)*(Y+5)
  let η := 2*δ
  let T := Y+1
  let R := (⌊Q⌋₊:ℝ)
  have hq : (1:ℝ)≤q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hYQ : Y+5≤Q := le_mul_of_one_le_left (by linarith) hq
  have hQ : 4≤Q := by linarith
  have hQ₀ : 0<Q := by linarith
  have hT₀ : 0≤T := by unfold T; linarith
  have hTQ : T≤Q := by unfold T; linarith
  have hη : 0<η := by unfold η; positivity
  have hηU : η≤1 := by unfold η; linarith
  obtain ⟨m,hm,hDet,hCut,hmOrder,hmU⟩ :=
    smoothTZ_fixed_count_order hB (show 1≤Q by linarith) hη
  have hm₀ : (0:ℝ)<m := by exact_mod_cast hm
  have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
  let a := sourceTZDetectorLo m η
  let b := sourceTZDetectorHi m η
  have ha : a=(m:ℝ)/(256*η) := rfl
  have hb : b=64*(m:ℝ)/η := rfl
  have hab : a≤b := by
    rw [ha,hb,← div_div]
    apply div_le_div_of_nonneg_right _ hη.le
    linarith
  have hLoga : Real.log 2≤(m:ℝ)/(256*η) := by
    have hLg := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤Q by linarith)
    have hL₀ := Real.log_nonneg (by linarith : (1:ℝ)≤Q)
    have hu : 7*Real.log Q≤(m:ℝ)/(256*η) := by
      apply (le_div_iff₀ (by positivity : 0<256*η)).mpr
      nlinarith only [hCut]
    exact hLg.trans (by linarith)
  let I := ∫ t in (-T)..T, ∫ x in a..b, ‖sourceTZPrimePrefix χ t a x‖^2
  have hI₀ : 0≤I := by
    unfold I
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ =>
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _))
  have hIeq :
      (∫ t in Icc (-T) T, ∫ x in Icc a b,
        ‖smoothGallagherPrimeDirichlet (fun p => χ (p:ZMod q)) (Real.exp a) (Real.exp x) t‖^2)=I := by
    unfold I
    simp_rw [smoothGallagherPrimeDirichlet_eq_sourceTZ,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le (by linarith : -T≤T)]
  have hImean := smoothTZ_selberg_integrated_prime_mean_detector_cutoffs χ
    hQ hT₀ hTQ hη hηU hCut hm₁ hLoga
  change Real.log R*(∫ t in Icc (-T) T, ∫ x in Icc a b,
    ‖smoothGallagherPrimeDirichlet (fun p => χ (p:ZMod q)) (Real.exp a) (Real.exp x) t‖^2)≤_ at hImean
  rw [hIeq] at hImean
  have hMean : Real.log R*I≤A*((m:ℝ)/η)^3 := hImean.trans_eq (by unfold A; ring)
  have hIntegrable := sourceTZPrimePrefix_inner_intervalIntegrable χ hab hT₀
  have hZbound := hCount q χ hχ Y δ (Real.log Q) hY hδ hδU le_rfl m hDet Z hZ hIntegrable
  let N := ∑ ρ∈Z, (analyticOrderNatAt χ.LFunction ρ:ℝ)
  change η*(1/2:ℝ)^(6*m+4)*N≤C*(1+η*Real.log Q)*η^4*(b-a)*I at hZbound
  have hSpacing : N≤C'*η^2*(m:ℝ)^2*Real.exp (c*(m:ℝ))*I := by
    rw [ha,hb] at hZbound
    exact smoothTZ_fixed_count_from_spacing hC.le hη hI₀ hmOrder hZbound
  have hRlog := (smoothTZ_fixed_sieve_cutoff_sizing hQ hTQ hη hCut).2.1
  have hηR : (1/2:ℝ)≤η*Real.log R := by
    have hh := mul_le_mul_of_nonneg_left hRlog hη.le
    change 1≤η*Real.log Q at hηQ
    linarith
  change N≤D*Q^(E*δ)
  refine (smoothTZ_fixed_density_normalization (γ:=1/2) (by linarith : 1≤Q)
    hη (by norm_num) hηR hK hc.le hA.le hC'.le hm hmU hMean hSpacing).trans_eq ?_
  have hExponent : (5+c)*K*η=E*δ := by unfold E η; ring
  rw [hExponent]

end
end Patience.Sharp
end
