module
public import Patience.ButsonMinorMomentTZTinyCount
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Actual multiplicity counting from local detector windows,
the finite weighted version of Thorner–Zaman §4.4. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset MeasureTheory Set
open scoped MeasureTheory
noncomputable section

theorem source_tz_detector_zero_in_disk {ρ : ℂ} {t δ : ℝ}
    (hδ : 0<δ) (hβ : 1-δ≤ρ.re) (hβ' : ρ.re≤1)
    (hγ : t∈Set.Icc (ρ.im-δ) (ρ.im+δ)) :
    ‖ρ-((1:ℂ)+(t:ℂ)*I)‖≤2*δ := by
  have hh := Complex.norm_le_abs_re_add_abs_im (ρ-((1:ℂ)+(t:ℂ)*I))
  simp only [sub_re,sub_im,add_re,add_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,zero_add,
    sub_zero,add_zero] at hh
  have hre : |ρ.re-1|≤δ := abs_le.mpr ⟨by linarith,by linarith⟩
  have him : |ρ.im-t|≤δ := abs_le.mpr ⟨by linarith [hγ.2],by linarith [hγ.1]⟩
  linarith

private theorem source_tz_integral_window_const {a b c d : ℝ} (hac : a<c)
    (hcd : c≤d) (hdb : d≤b) (W : ℝ) :
    (∫ x in a..b, Set.indicator (Set.Icc c d) (fun _ => W) x) = (d-c)*W := by
  rw [intervalIntegral.integral_of_le (hac.le.trans (hcd.trans hdb)),
    MeasureTheory.integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have hI : Set.Icc c d ∩ Set.Ioc a b=Set.Icc c d := by
    ext x
    simp only [mem_inter_iff,Set.mem_Icc,Set.mem_Ioc]
    exact ⟨fun h => h.1,fun h => ⟨h,hac.trans_le h.1,h.2.trans hdb⟩⟩
  rw [hI,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_const,smul_eq_mul]

/-- A uniform detector lower bound on each expanded window counts
actual Dirichlet L-zeros with multiplicity, without any separated-zero
hypothesis. Integrating over the padded height range retains boundary
zeros exactly; the overlap bound is the proved local Jensen bound. -/
theorem source_tz_window_overlap_count :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      ∀ Y δ L A : ℝ, 1≤Y → 0<δ → δ≤1/8 → 0≤A →
      Real.log ((q:ℝ)*(Y+5))≤L →
      ∀ Z : Finset ℂ, (∀ ρ∈Z, 1-δ≤ρ.re ∧ |ρ.im|≤Y ∧ χ.LFunction ρ=0) →
      ∀ g : ℝ → ℝ,
      IntervalIntegrable g volume (-(Y+1)) (Y+1) →
      (∀ t∈Set.Icc (-(Y+1)) (Y+1), 0≤g t) →
      (∀ ρ∈Z, ∀ t∈Set.Icc (ρ.im-δ) (ρ.im+δ), A≤g t) →
      (2*δ)*A*(∑ ρ∈Z, (analyticOrderNatAt χ.LFunction ρ:ℝ)) ≤
        C*(1+(2*δ)*L)*(∫ t in (-(Y+1))..(Y+1), g t) := by
  classical
  obtain ⟨C,hC,hCount⟩ := source_tz_tiny_disk_count
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ Y δ L A hY hδ hδ' hA hL Z hZ g hg hgn hDet
  let a : ℝ := -(Y+1)
  let b : ℝ := Y+1
  let N (ρ : ℂ) : ℝ := analyticOrderNatAt χ.LFunction ρ
  let Win (ρ : ℂ) := Set.Icc (ρ.im-δ) (ρ.im+δ)
  let W (ρ : ℂ) (t : ℝ) := Set.indicator (Win ρ) (fun _ => N ρ) t
  let P (t : ℝ) := ∑ ρ∈Z, W ρ t
  let K := C*(1+(2*δ)*L)
  have hab : a≤b := by dsimp [a,b]; linarith
  have hQ : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
  have hY5 : (1:ℝ)≤Y+5 := by linarith
  have hqY : (1:ℝ)≤q*(Y+5) := one_le_mul_of_one_le_of_one_le hQ hY5
  have hL0 := (Real.log_nonneg hqY).trans hL
  have hK : 0≤K := by dsimp [K]; positivity
  have hW (ρ : ℂ) : IntervalIntegrable (W ρ) volume a b := by
    rw [intervalIntegrable_iff]
    exact continuous_const.integrableOn_uIoc.indicator measurableSet_Icc
  have hP : IntervalIntegrable P volume a b := by
    rw [show P = ∑ ρ∈Z,W ρ from funext (fun t => (Finset.sum_apply t Z W).symm)]
    exact IntervalIntegrable.sum Z (fun ρ _ => hW ρ)
  have hLog (t : ℝ) (ht : t∈Set.Icc a b) : Real.log ((q:ℝ)*(|t|+4))≤L := by
    have ht' : |t|≤Y+1 := abs_le.mpr ht
    refine le_trans ?_ hL
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hRe (ρ : ℂ) (hρ : ρ∈Z) : ρ.re≤1 := by
    by_contra! hh
    have h0 := (hZ ρ hρ).2.2
    rw [χ.LFunction_eq_LSeries hh] at h0
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hh h0
  have hPoint (t : ℝ) (ht : t∈Set.Icc a b) : A*P t≤K*g t := by
    let U := Z.filter (fun ρ => t∈Win ρ)
    have heq : P t=∑ ρ∈U,N ρ := by
      simpa only [P,W,U,Set.indicator_apply] using
        (sum_filter (s := Z) (fun ρ => t∈Win ρ) N).symm
    have hDisc (ρ : ℂ) (hρ : ρ∈U) :
        χ.LFunction ρ=0 ∧ ‖ρ-((1:ℂ)+(t:ℂ)*I)‖≤2*δ := by
      obtain ⟨hz,htρ⟩ := mem_filter.mp hρ
      exact ⟨(hZ ρ hz).2.2,source_tz_detector_zero_in_disk hδ (hZ ρ hz).1 (hRe ρ hz) htρ⟩
    have hUp := hCount q χ hχ t (2*δ) (by positivity) (by linarith) U hDisc
    have hPK : P t≤K := by
      rw [heq]
      exact hUp.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (hLog t ht) (by positivity)) _) hC.le)
    by_cases hn : U.Nonempty
    · obtain ⟨ρ,hρ⟩ := hn
      obtain ⟨hz,htρ⟩ := mem_filter.mp hρ
      have hAP := hDet ρ hz t htρ
      exact mul_le_mul hAP hPK (by rw [heq]; positivity) (hgn t ht)
        |>.trans_eq (mul_comm _ _)
    · rw [heq,Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty,mul_zero]
      exact mul_nonneg hK (hgn t ht)
  have hInt := intervalIntegral.integral_mono_on hab (hP.const_mul A) (hg.const_mul K) hPoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hInt
  have hIP : (∫ t in a..b,P t) = ∑ ρ∈Z,(2*δ)*N ρ := by
    change (∫ t in a..b, ∑ ρ∈Z,W ρ t) = _
    rw [intervalIntegral.integral_finsetSum (fun ρ _ => hW ρ)]
    apply sum_congr rfl
    intro ρ hρ
    have hAbs := abs_le.mp (hZ ρ hρ).2.1
    have haρ : a<ρ.im-δ := by dsimp [a]; linarith
    have hbρ : ρ.im+δ≤b := by dsimp [b]; linarith
    have hρ' : (ρ.im-δ)≤ρ.im+δ := by linarith
    have hh := source_tz_integral_window_const haρ hρ' hbρ (N ρ)
    simpa only [W,Win,show (ρ.im+δ)-(ρ.im-δ)=2*δ by ring] using hh
  rw [hIP,← mul_sum] at hInt
  exact (le_of_eq (by ring)).trans hInt

end
end Patience.Sharp
end
