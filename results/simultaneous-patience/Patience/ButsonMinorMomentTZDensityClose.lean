module
public import Patience.ButsonMinorMomentTZCoarseCount
public import Patience.ButsonMajorHarperPrimitivePrefix

/-! Extending the source fine wedge to the exact all-range density
interface required by Harper's primitive nonprincipal contour. -/

@[expose] public section
namespace Patience.Sharp
open Complex Finset Real
noncomputable section

/-- Only the genuine pre-sifted contribution is needed in this fine
wedge. The coarse, closed-edge, and tiny-margin regimes are separate. -/
def sourceTZFineDensity (D E : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ≠1 →
    ∀ Y δ : ℝ, 1≤Y → 0<δ → δ≤1/512 →
      let Q := (q:ℝ)*(Y+5)
      512≤Real.log Q → 1≤(2*δ)*Real.log Q →
      ∀ Z : Finset ℂ, (∀ ρ∈Z, 1-δ≤ρ.re ∧ |ρ.im|≤Y ∧ χ.LFunction ρ=0) →
      ∑ ρ∈Z, (analyticOrderNatAt χ.LFunction ρ:ℝ) ≤ D*Q^(E*δ)

/-- A log-free bound in the genuine source wedge implies precisely
the density statement used by the two H=2001 Patience consumers.
Large fixed constants are retained honestly after weakening the
published power-sum constant. -/
theorem source_tz_full_density_of_fine {D E : ℝ} (hD : 0<D) (hE : 0<E)
    (hFine : sourceTZFineDensity D E) :
    ∃ D' E' : ℝ, 0<D' ∧ 0<E' ∧ smoothHarperPrimitiveLogFreeDensity D' E' := by
  obtain ⟨C,hC,hCoarse⟩ := source_tz_right_half_coarse_count
  let F := D*Real.exp (E*(1/2+(Real.log 6)/2))
  let G := C*(Real.exp 512)^2
  let D' := max (max C G) F
  let E' := max 1024 E
  have hD0 : C≤D' := (le_max_left _ _).trans (le_max_left _ _)
  have hD1 : G≤D' := (le_max_right _ _).trans (le_max_left _ _)
  have hD2 : F≤D' := le_max_right _ _
  have hE0 : 1024≤E' := le_max_left _ _
  have hE1 : E≤E' := le_max_right _ _
  have hE' : 0<E' := hE.trans_le hE1
  refine ⟨D',E',hC.trans_le hD0,hE',?_⟩
  intro q _ χ hPrim hχ Y σ hY hσ Z hZ
  let δ := 1-σ
  let Q := (q:ℝ)*(Y+5)
  let W := (q:ℝ)*Y
  let N : ℝ := ∑ ρ∈Z, (analyticOrderNatAt χ.LFunction ρ:ℝ)
  have hδ : 0≤δ := sub_nonneg.mpr hσ.2
  have hδ2 : δ≤1/2 := by dsimp [δ]; linarith [hσ.1]
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show (1:ℕ)≤q from Nat.pos_of_ne_zero (NeZero.ne q))
  have hW : 1≤W := one_le_mul_of_one_le_of_one_le hq1 hY
  have hW0 : 0<W := zero_lt_one.trans_le hW
  have hWQ : W≤Q := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hQ0 : 0<Q := hW0.trans_le hWQ
  have hQW : Q≤6*W := by
    dsimp [Q,W]
    nlinarith [mul_nonneg (show (0:ℝ)≤q by positivity) (show 0≤Y-1 by linarith)]
  have hA : 0≤(W^(E'*δ)) := Real.rpow_nonneg hW0.le _
  have hA1 : 1≤W^(E'*δ) := Real.one_le_rpow hW (by positivity)
  have hBasic : N≤C*W^2 := hCoarse q χ hχ Y hY Z
    (fun ρ hρ => ⟨hσ.1.trans (hZ ρ hρ).1,(hZ ρ hρ).2⟩)
  change N≤D'*W^(E'*δ)
  by_cases hwide : (1/512:ℝ)≤δ
  · have help := mul_nonneg (sub_nonneg.mpr hE0) hδ
    have hEd : (2:ℝ)≤E'*δ := by nlinarith [help]
    refine hBasic.trans (mul_le_mul hD0 ?_ (by positivity) (hC.le.trans hD0))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hW (by exact_mod_cast hEd)
  by_cases hQlarge : 512≤Real.log Q
  · let L := Real.log Q
    have hL : 512≤L := hQlarge
    have hL0 : 0<L := by linarith
    let θ := max δ (1/(2*L))
    have hθη : δ≤θ := le_max_left _ _
    have hθ' : 1/(2*L)≤θ := le_max_right _ _
    have hθ : 0<θ := (div_pos one_pos (by positivity)).trans_le hθ'
    have hθ2 : θ≤1/512 := max_le (not_le.mp hwide).le (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith)
    have hθL : 1≤(2*θ)*L := by
      have hh := (div_le_iff₀ (show 0<2*L by positivity)).mp hθ'
      linarith
    have hN := hFine q χ hPrim hχ Y θ hY hθ hθ2 hQlarge hθL Z
      (fun ρ hρ => ⟨(by dsimp [δ] at hθη; linarith [(hZ ρ hρ).1]),(hZ ρ hρ).2⟩)
    change N≤D*Q^(E*θ) at hN
    have hθL' : θ*L≤δ*L+1/2 := by
      change max δ (1/(2*L))*L≤_
      rcases le_total (1/(2*L)) δ with hh | hh
      · rw [max_eq_left hh]
        linarith
      · rw [max_eq_right hh]
        have he : 1/(2*L)*L=1/2 := by field_simp
        rw [he]
        linarith [mul_nonneg hδ hL0.le]
    have hlog : L≤Real.log 6+Real.log W := by
      refine (Real.log_le_log hQ0 hQW).trans_eq ?_
      exact Real.log_mul (by norm_num) hW0.ne'
    have hlog6 : 0≤Real.log 6 := Real.log_nonneg (by norm_num)
    have hθM : θ*L ≤ δ*Real.log W+(1/2+(Real.log 6)/2) := by
      have hh := mul_le_mul_of_nonneg_left hlog hδ
      nlinarith [hh,
        mul_nonneg hlog6 (sub_nonneg.mpr hδ2)]
    have hExp : D*Q^(E*θ)≤F*W^(E*δ) := by
      rw [Real.rpow_def_of_pos hQ0,Real.rpow_def_of_pos hW0]
      dsimp [F]
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hD.le
      apply Real.exp_le_exp.mpr
      change L*(E*θ) ≤ E*(1/2+Real.log 6/2)+Real.log W*(E*δ)
      nlinarith [mul_le_mul_of_nonneg_left hθM hE.le]
    refine hN.trans (hExp.trans ?_)
    exact mul_le_mul hD2 (Real.rpow_le_rpow_of_exponent_le hW
      (mul_le_mul_of_nonneg_right hE1 hδ)) (Real.rpow_nonneg hW0.le _) (hC.le.trans hD0)
  · have hqSmall : Q≤Real.exp 512 := (Real.log_le_iff_le_exp hQ0).mp (not_le.mp hQlarge).le
    have hG : N≤G := hBasic.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0.le (hWQ.trans hqSmall) _) hC.le)
    exact hG.trans (hD1.trans (le_mul_of_one_le_right (hC.le.trans hD0) hA1))

end
end Patience.Sharp
end
