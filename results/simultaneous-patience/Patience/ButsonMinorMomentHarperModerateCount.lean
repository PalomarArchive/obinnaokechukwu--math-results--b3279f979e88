module
public import Patience.ButsonMinorMomentHarperModerateKernel
public import Patience.ButsonMinorMomentHarperModerateCost
public import Patience.ButsonMinorMomentHarperSpacingCard
public import Patience.ButsonMinorMomentFromPacking

/-! Harper (4.1) separated large values at moderate amplitude,
on the actual degree-one friable wave. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The actual separated-value count over the source moderate
range, with 49/20 exponent and no major-arc premise. -/
theorem harperModerate_spaced_count_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ (v : ℝ), (X:ℝ)^(-(1:ℝ)/10000)≤v → v≤(log (X:ℝ))^(-(16:ℝ)) →
        ∀ T : Finset ℝ, (T : Set ℝ)⊆smoothMomentHigh X y v →
          (∀ ⦃a b : ℝ⦄, a∈T → b∈T → a≠b → (1:ℝ)/X≤‖(((a-b):ℝ):UnitAddCircle)‖) →
          (T.card:ℝ)≤C*v^(-(49:ℝ)/20) := by
  obtain ⟨C,hC,hSpace⟩ := harperSpacing_card_from_localized_kernel (A:=1)
    (show (0:ℝ)<1/200 by norm_num)
  obtain ⟨D,v₀,hD,hv₀,hv₁,hKernel⟩ := harperModerate_kernel_eventual hκ
  refine ⟨8*C*D,by positivity,?_⟩
  have hk : 0<κ := by omega
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun X : ℕ => (log (X:ℝ))^(-(16:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<16)).comp ht
  have hvsmall := hup.eventually (eventually_lt_nhds hv₀)
  filter_upwards [hKernel,harperModerate_cost_eventual hκ (C*D) (by positivity),
    harperModerate_params_eventual hk D hD.le,hvsmall,ht.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with X hKernel hCost hParam hVsmall hL hX
  dsimp only
  intro v hv hV T hT hsep
  classical
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let K := ⌊((1/v)*log (X:ℝ))^10⌋₊
  let Q := ⌊(K:ℝ)*(log (X:ℝ))^12⌋₊
  let L := log (X:ℝ)
  let F := (((K:ℝ)^2)*L^12)^(1-α)
  let R := T.card
  have hR : Fintype.card {t // t∈T} = R := by simp [R]
  let e : Fin R ≃ {t // t∈T} := (Fintype.equivFinOfCardEq hR).symm
  let θ (r : Fin R) : ℝ := (e r).1
  have hX0 : 0<X := by omega
  have hXR : (2:ℝ)≤X := by exact_mod_cast hX
  have hv0 : 0<v := (rpow_pos_of_pos (by linarith : (0:ℝ)<X) _).trans_le hv
  have hv1 : v≤1 := hV.trans (rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
  have hθ (r : Fin R) : v*((friables X y).card:ℝ)≤‖smoothCircleWave X y (θ r)‖ := by
    have hh := hT (e r).2
    exact hh.2
  have hSep (r s : Fin R) (h : r≠s) : (1:ℝ)/X≤‖(((θ r-θ s):ℝ):UnitAddCircle)‖ := by
    have hneq : θ r≠θ s := fun heq => h (e.injective (Subtype.ext heq))
    exact hsep (e r).2 (e s).2 hneq
  obtain ⟨hK,hQ,_,_,_⟩ := hParam v hv hv1
  have hQ' : 0<Q := by change K≤Q at hQ; change 16≤K at hK; omega
  have hDelta : (1:ℝ)/X≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hXR
  have hvV : v≤v₀ := hV.trans hVsmall.le
  have hB := hKernel R v θ hv hvV hθ
  change (v^2/4)*(R:ℝ)^2≤
    (D*L*F)*(∑ r : Fin R,∑ s : Fin R,
      (momentSpacingKernel Q X (1/2) (((θ r-θ s):ℝ):UnitAddCircle)).re) at hB
  obtain ⟨hC₁,hC₂⟩ := hCost v hv hV
  change C*D*L*F*log (1+(X:ℝ)/2)*((Q:ℝ)/X+(Q:ℝ)^(-(1:ℝ)))≤v^2/8 at hC₁
  change L*F*log (1+(X:ℝ)/2)*(Q:ℝ)^((1:ℝ)/200)/v^2≤v^(-(49:ℝ)/20) at hC₂
  have hCoefficient : 0≤D*L*F := by dsimp [F,L]; positivity
  have hbudget : C*(D*L*F)*log (1+(X:ℝ)*(1/2))*((Q:ℝ)/X+(Q:ℝ)^(-(1:ℝ)))≤v^2/8 := by
    simpa only [mul_assoc,show (X:ℝ)*(1/2)=(X:ℝ)/2 by ring] using hC₁
  refine (hSpace hX0 hQ' hDelta le_rfl hv0 hCoefficient θ hSep hB hbudget).trans ?_
  exact (le_of_eq (by rw [show (X:ℝ)*(1/2)=(X:ℝ)/2 by ring]; ring)).trans
    (mul_le_mul_of_nonneg_left hC₂ (by positivity))

end
end Patience.Sharp
