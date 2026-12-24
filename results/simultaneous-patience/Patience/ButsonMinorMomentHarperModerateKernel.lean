module
public import Patience.ButsonMinorMomentHarperLocalization
public import Patience.ButsonMinorMomentHarperPropFour
public import Patience.ButsonMinorMomentHarperModerateParams
public import Patience.ButsonMinorMomentSpacingDominance

/-! The actual Harper (4.1) moderate amplitudes at the
positive rational spacing kernel, without major-arc input. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- Combine the real Proposition 3 localization and Proposition 4
kernel estimate, cancel the relative count, and absorb the
actual error. -/
theorem harperModerate_kernel_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C v₀ : ℝ, 0<C ∧ 0<v₀ ∧ v₀≤1 ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (R : ℕ) (v : ℝ) (θ : Fin R→ℝ),
        (X:ℝ)^(-(1:ℝ)/10000)≤v → v≤v₀ →
        (∀ r, v*((friables X y).card:ℝ)≤‖smoothCircleWave X y (θ r)‖) →
        let K := ⌊((1/v)*log (X:ℝ))^10⌋₊
        let Q := ⌊(K:ℝ)*(log (X:ℝ))^12⌋₊
        (v^2/4)*(R:ℝ)^2 ≤
          (C*log (X:ℝ)*(((K:ℝ)^2)*(log (X:ℝ))^12)^(1-α))*
            (∑ r : Fin R,∑ s : Fin R,
              (momentSpacingKernel Q X (1/2) (((θ r-θ s):ℝ):UnitAddCircle)).re) := by
  classical
  obtain ⟨v₀,hv₀,hv₁,hLoc⟩ := harperMoment_localized_pairs_eventual hκ
  obtain ⟨C,hC,hProp⟩ := harperPropFour_eventual hκ
  refine ⟨C,v₀,hC,hv₀,hv₁,?_⟩
  have hk : 0<κ := by omega
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLoc,hProp,harperModerate_params_eventual hk C hC.le,
    harperLocalization_parameters_eventual hk C hC.le,
    saddleCutoff_admissible hk,ht.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with X hLoc hProp hParam hParam' hy hlog hX
  dsimp only
  intro R v θ hv hvSmall hLarge
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let K := ⌊((1/v)*log (X:ℝ))^10⌋₊
  let Q := ⌊(K:ℝ)*(log (X:ℝ))^12⌋₊
  let W : ℝ := (X:ℝ)/(y*(K:ℝ))
  let B := v^3*(X:ℝ)
  let Ψ : ℝ := (friables X y).card
  let L := log (X:ℝ)
  let S := (minorOrderedPairs X y B W).image Prod.fst
  let P (x : ℝ) : Prop := harperMomentNear X y (K:ℝ) x
  let g (x : ℝ) : ℝ := ∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*x)
  let U (x : ℝ) : ℝ := (momentSpacingKernel Q X (1/2) (x:UnitAddCircle)).re
  let E := L^5*(K:ℝ)^(-(3:ℝ)/4)
  let F := L*(((K:ℝ)^2)*L^12)^(1-α)
  have hX0 : (0:ℝ)<X := by exact_mod_cast hX
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hΨ : 0<Ψ := by dsimp [Ψ]; exact_mod_cast friable_count_pos hX y
  have hK16' := hParam v hv (hvSmall.trans hv₁)
  obtain ⟨hK16,hKQ,hQ,hηBound,hErr⟩ := hK16'
  obtain ⟨hK,hKX,hW,_,_,_,_⟩ := hParam' v hv (hvSmall.trans hv₁)
  have hQX : Q≤X := by
    exact_mod_cast hQ.trans ((rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (rpow_one _))
  have hL : 0<L := zero_lt_one.trans_le hlog
  have hF : 0≤F := by dsimp [F]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hS (m : ℕ) (hm : m∈S) : m∈friables X y ∧ W<(m:ℝ) ∧ (m:ℝ)≤(X:ℝ)/K := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have hF' := mem_filter.mp hp
    obtain ⟨hFst,_⟩ := mem_product.mp hF'.1
    have hMW : W<(p.1:ℝ) := hF'.2.2.2.2.1
    have hLy : (p.1:ℝ)≤W*y := minorOrderedPairs_left_le hW hp
    have he : W*y=(X:ℝ)/K := by
      have hy0 : 0<y := by dsimp [y]; linarith [hy.1]
      dsimp [W]
      field_simp
    exact ⟨hFst,hMW,hLy.trans_eq he⟩
  have hUpper (x : ℝ) : (if P x then g x else 0)≤C*Ψ*(E+F*U x) := by
    have hUx : 0≤U x := momentSpacingKernel_real_nonneg Q hX0.le (1/2) (x:UnitAddCircle)
    split_ifs with hx
    · let u := Int.fract x
      obtain ⟨a,q,hq,haq,ha,hqK,hη⟩ := hx
      let η := u-(a:ℝ)/q
      have hu : u=(a:ℝ)/q+η := by dsimp [η]; ring
      have hx' : x=u+((⌊x⌋:ℤ):ℝ) := (Int.fract_add_floor x).symm
      have hqQ : q≤Q := Nat.le_floor hqK
      have hqX := hqQ.trans hQX
      have hηhalf : |η|≤1/2 := hη.trans hηBound
      have hUC : (x:UnitAddCircle)=(u:UnitAddCircle) := by
        rw [hx',AddCircle.coe_add,show (((⌊x⌋:ℤ):ℝ):UnitAddCircle)=0 by simp,add_zero]
      have hKern := momentSpacingKernel_dominates_arc hq hqQ a hX0.le hηhalf (by norm_num)
      rw [←hu,←hUC] at hKern
      have hg : g x = ∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η)) := by
        apply sum_congr rfl
        intro m _
        conv_lhs => rw [hx',harperKernel_natMul_add_int,hu]
      rw [hg]
      refine (hProp q a K η S hq hqX haq ha hK16 hKX hqK hη hS).trans ?_
      change C*Ψ*(E+F/((q:ℝ)*(1+(X:ℝ)*|η|)))≤C*Ψ*(E+F*U x)
      rw [div_eq_mul_inv F,←one_div]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hKern hF) E) (by positivity)
    · positivity
  have hSum : (∑ r : Fin R,∑ s : Fin R,if P (θ r-θ s) then g (θ r-θ s) else 0) ≤
      (C*Ψ)*((R:ℝ)^2*E+F*(∑ r : Fin R,∑ s : Fin R,U (θ r-θ s))) := by
    refine (sum_le_sum (fun r _ => sum_le_sum (fun s _ => hUpper (θ r-θ s)))).trans_eq ?_
    simp only [mul_add,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←mul_sum]
    ring
  have hsrc := hLoc R v θ hv hvSmall hLarge
  change (v^2/2)*(R:ℝ)^2*Ψ≤(∑ r : Fin R,∑ s : Fin R,if P (θ r-θ s) then g (θ r-θ s) else 0) at hsrc
  have hMain := hsrc.trans hSum
  have hMain' : (v^2/2)*(R:ℝ)^2≤C*((R:ℝ)^2*E+F*(∑ r : Fin R,∑ s : Fin R,U (θ r-θ s))) := by
    apply le_of_mul_le_mul_left _ hΨ
    exact (le_of_eq (by ring)).trans (hMain.trans_eq (by ring))
  have hErr' : C*E≤v^2/4 := by simpa only [E,L,K,mul_assoc] using hErr
  have hR := mul_le_mul_of_nonneg_right hErr' (sq_nonneg (R:ℝ))
  have hh : (v^2/4)*(R:ℝ)^2≤C*F*(∑ r : Fin R,∑ s : Fin R,U (θ r-θ s)) := by
    nlinarith only [hMain',hR]
  simpa only [F,U,L,y,α,K,Q,mul_assoc] using hh

end
end Patience.Sharp
