module
public import Patience.ButsonMajorHarperActualPrefix
public import Patience.ButsonMajorHarperCaseTwo
public import Patience.ButsonMajorHarperSecondCaseRange
public import Patience.ButsonMajorHarperExplicitEnvelope
public import Patience.ButsonMinorMomentDS29Contour

/-! # Actual H=2001 nonprincipal contour from the two source inputs

The normal/exceptional distinction is discharged by the actual
complex wedge and a primitive real gap. The only arithmetic source
estimates that remain as parameters are the primitive real gap and
the primitive log-free zero-density count. -/

@[expose] public section
namespace Patience.Sharp
open Real Complex Set Filter
open scoped Topology
noncomputable section

/-- The common major and moment contour bound for every sufficiently
large cutoff exponent, conditional only on the explicit published
primitive zero-density and real-gap statements. -/
theorem smoothHarper_cutoff2001_contour_of_density_and_gap {D E g : ℝ}
    (hD : 0<D) (hE : 0<E) (hg : 0<g) (hDensity : smoothHarperPrimitiveLogFreeDensity D E)
    (hGap : ∀ (r : ℕ) [NeZero r], 3≤r → ∀ ψ : DirichletCharacter ℂ r,
      ψ.IsPrimitive → ψ≠1 → (∀ z : ZMod r, (ψ z).im=0) →
      ∀ β : ℝ, 0<β → β<1 → ψ.LFunction (β:ℂ)=0 → g≤(1-β)*Real.log (r:ℝ)) :
    ∀ᶠ κ : ℕ in atTop, 120000000≤κ ∧ 36028000*E≤(κ:ℝ) ∧ ∃ C : ℝ, 0<C ∧ SmoothMomentNonprincipalContour κ C := by
  obtain ⟨B,hB,hPrefix⟩ := smoothHarper_cutoff2001_prefix_of_density hD hE hDensity
  let B' := Real.log 4+4+11*B
  have hB' : 0<B' := by unfold B'; have := log_pos (show (1:ℝ)<4 by norm_num); positivity
  have h2 : 0<Real.log (2:ℝ) := log_pos (by norm_num)
  let K := 1+32*B'/Real.log 2
  have hK : 1≤K := le_add_of_nonneg_right (by positivity)
  have hK₀ := zero_lt_one.trans_le hK
  have hKB : 32*B'/Real.log 2≤K := le_add_of_nonneg_left zero_le_one
  have hW := smoothHarper_cutoff2001_width_parameter hK₀
    (Classical.choose_spec smoothCharacterWedge_nonreal_exclusion).1 hg 120000000
  filter_upwards [hW,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (36028000*E)]
    with κ hκW hκE
  let c := 80+8*Real.log (K*((κ:ℝ)+1))
  obtain ⟨hκ,hc,hCplx,hReal⟩ := hκW
  have hκ₀ : 0<κ := by omega
  have hc₈₀ : 80≤c := by
    have h := one_le_mul_of_one_le_of_one_le hK (le_add_of_nonneg_left
      (Nat.cast_nonneg κ) : (1:ℝ)≤(κ:ℝ)+1)
    unfold c
    linarith [log_nonneg h]
  have hc₀ : 0<c := hc
  obtain ⟨C,hC,hCont⟩ := smoothCharacterContour_normal_polylog_of_mangoldt
    (H:=2001) (by omega : 9≤κ) hc₀
  have hRect := smoothHarperZeroFree_cutoff2001_of_real_gap hc₀ hGap hκ₀ hCplx hReal
  have hSize := smoothHarperLemmaOneEnvelope_polylog_explicit (W:=2001) (by omega : 8≤κ) hB' hK hKB
  have hP := hPrefix κ hκ hκE c hc₈₀
  have hCase := smoothHarperSaddle_eventually_second_case (by omega : 8≤κ) c
  obtain ⟨αU,hαU,hWin⟩ := smoothSaddle_polylog_window (by omega : 8≤κ)
    (show (0:ℝ)<1/2 by norm_num)
  have hL₀ : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY₀ : Tendsto (fun N => Real.log (saddleCutoff κ N)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop hκ₀.ne').comp hL₀)
  refine ⟨hκ,hκE,C,hC,?_⟩
  unfold SmoothMomentNonprincipalContour
  filter_upwards [hCont,hRect,hSize,hP,hCase,hWin,hY₀.eventually_ge_atTop (4*c)]
    with N hCont hRect hSize hP hCase hWin hyLog
  dsimp only
  let L := Real.log (N:ℝ)
  let y := saddleCutoff κ N
  let T := L^16012
  let H := 2*T
  let ε := 5*c/(4*Real.log y)
  intro x hxL hxU m hm hmL χ hχ
  let : NeZero m := ⟨hm.ne'⟩
  have hZ := hRect m hm hmL χ hχ
  obtain ⟨hH,hy,hε,hP'⟩ := hP
  have hr : 0<χ.conductor :=
    Nat.pos_of_ne_zero fun h => hm.ne' ((DirichletCharacter.conductor_eq_zero_iff_level_eq_zero).mp h)
  have hrm := Nat.le_of_dvd hm χ.conductor_dvd_level
  apply hCont x hxL hxU m χ
  intro σ hσ τ hτ
  have hyLog₀ : 0<Real.log y := by change 4*c≤Real.log y at hyLog; linarith
  have hd : c/Real.log y≤1/4 := (div_le_iff₀ hyLog₀).mpr
    (by change 4*c≤Real.log y at hyLog; linarith)
  have hσ₀ : 0≤σ := by linarith [hσ.1,(hWin x hxL hxU).1]
  have hσU : σ≤smoothSaddle x y := hσ.2.le
  have hT : |τ|≤H/2 := by
    rw [show H/2=T by unfold H; ring]
    exact abs_le.mpr hτ
  have hPr := hP' m χ hχ hmL τ hT hZ
  have hM := smoothHarperSecondCase_of_prefix χ hy hε hσ₀ (hCase x hxL hxU σ hσU)
    hH hm hr hB.le τ hPr
  exact hM.trans (hSize x hxL hxU m χ.conductor hm hr hrm hmL σ ⟨hσ.1,hσU⟩)

end
end Patience.Sharp
