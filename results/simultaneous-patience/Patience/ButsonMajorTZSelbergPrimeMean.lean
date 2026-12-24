module
public import Patience.ButsonMajorTZIntegratedPrimeMean
public import Patience.ButsonMajorTZCutoffNormalization
public import Patience.ButsonMinorPointTZSieveCharacter

/-! # The actual fixed-character pre-sifted prime mean square -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Finset Set MeasureTheory

/-- The exact finite Selberg bound discharges the logarithmic-gain
premise of the Ramaré/TZ mean-square integration. -/
theorem smoothTZ_selberg_integrated_prime_mean {q R : ℕ} (χ : DirichletCharacter ℂ q)
    (hR : 2≤R) {a b T : ℝ} (hT : 0≤T) (ha : Real.log 2≤a) (hab : a≤b)
    (hOffset : (1+(R:ℝ)^5)*max T 3≤Real.exp a) :
    Real.log (R:ℝ)*(∫ t in Icc (-T) T, ∫ x in Icc a b,
      ‖smoothGallagherPrimeDirichlet (fun p => χ (p:ZMod q)) (Real.exp a) (Real.exp x) t‖^2)≤
      (b-a)*(((256*Real.pi)*Real.log 4)*b*(1+b)) := by
  have hR₁ : (1:ℝ)≤R := by exact_mod_cast (show 1≤R by omega)
  have hR₀ : 0≤(R:ℝ) := by positivity
  have hRpow : (R:ℝ)≤(R:ℝ)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hR₁ (show 1≤5 by decide)
  have hM : (1:ℝ)≤max T 3 := (by norm_num : (1:ℝ)≤3).trans (le_max_right _ _)
  have hRP : (R:ℝ)≤Real.exp a := (hRpow.trans (by linarith)).trans
    ((le_mul_of_one_le_right (by positivity : 0≤1+(R:ℝ)^5) hM).trans hOffset)
  have h := smoothGallagher_prime_integral_of_window
    (L:=Real.log (R:ℝ)) (B:=1+(R:ℝ)^5) (A:=2)
    (Real.log_nonneg hR₁) (by norm_num) (by positivity) hT ha hab hOffset
      (fun p => χ (p:ZMod q)) ?_
  · convert h using 1
    ring
  · intro x hx U V hU hV c
    let S := ((Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp x⌋₊).filter Nat.Prime).filter
      (fun (p : ℕ) => U<(p:ℝ) ∧ (p:ℝ)≤V)
    apply tzSiftCharacter_window χ hR U V hU hV S c
    intro n hn
    obtain ⟨hn',hnWin⟩ := mem_filter.mp hn
    obtain ⟨hnI,hnP⟩ := mem_filter.mp hn'
    refine ⟨hnWin.1,hnWin.2,?_⟩
    intro p hp hpn
    rcases (Nat.dvd_prime hnP).mp hpn with hp1 | hpEq
    · exact (hp.ne_one hp1).elim
    · have hna := (Nat.floor_lt (Real.exp_pos a).le).mp (Finset.mem_Ioc.mp hnI).1
      rw [hpEq]
      exact_mod_cast hRP.trans_lt hna

/-- Literal padded-height source parameters: choose R=floor(Q),
preserve the log gain, and absorb the coarser sieve offset by the
true lower detector cutoff. -/
theorem smoothTZ_selberg_integrated_prime_mean_detector_cutoffs {q : ℕ}
    (χ : DirichletCharacter ℂ q) {Q T m η : ℝ}
    (hQ : 4≤Q) (hT₀ : 0≤T) (hT : T≤Q) (hη : 0<η) (hηU : η≤1)
    (hm : 1792*η*Real.log Q≤m) (hm₁ : 1≤m)
    (ha : Real.log 2≤m/(256*η)) :
    let a := m/(256*η)
    let b := 64*m/η
    Real.log (⌊Q⌋₊:ℝ)*(∫ t in Icc (-T) T, ∫ x in Icc a b,
      ‖smoothGallagherPrimeDirichlet (fun p => χ (p:ZMod q)) (Real.exp a) (Real.exp x) t‖^2)≤
      (512*Real.pi*Real.log 4)*(64*m/η)^3 := by
  obtain ⟨hR,_,hOff⟩ := smoothTZ_fixed_sieve_cutoff_sizing hQ hT hη hm
  have hab : m/(256*η)≤64*m/η := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hη.le
    have hm₀ : 0≤m := by linarith
    linarith
  have hMain := smoothTZ_selberg_integrated_prime_mean χ
    (show 2≤⌊Q⌋₊ by exact_mod_cast hR) hT₀ ha hab hOff
  have hC : 0≤(256*Real.pi)*Real.log 4 := by
    have hlog : 0≤Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hCub := smoothTZ_integrated_coefficient_cubic hm₁ hη hηU hC
  exact hMain.trans (hCub.trans_eq (by ring))

end Patience.Sharp
end
