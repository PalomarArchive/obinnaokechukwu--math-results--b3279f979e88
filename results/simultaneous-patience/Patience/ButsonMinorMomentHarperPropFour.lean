module
public import Patience.ButsonMinorMomentHarperFarNearActual
public import Patience.ButsonMinorMomentHarperNearNonzero

/-! Harper Proposition 4: actual full retained near-pair weighted
geometric kernel, with the source principal main and small error. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
noncomputable section

/-- The full near-arc geometric bound in Harper Proposition 4
at the actual polylogarithmic cutoff. The three disjoint pieces
are the shifted far cells, the nonzero near residue, and the
principal near residue. -/
theorem harperPropFour_eventual {κ : ℕ} (hκ : 256≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (q a K : ℕ) (η : ℝ) (S : Finset ℕ), 0<q → q≤X → a≤q → a.Coprime q →
        16≤K → (K:ℝ)≤(X:ℝ)^((1:ℝ)/100) → (q:ℝ)≤(K:ℝ)*(log (X:ℝ))^12 →
        |η|≤(K:ℝ)^2*y*(log (X:ℝ))^12/(X:ℝ) →
        (∀ m∈S, m∈friables X y ∧ (X:ℝ)/(y*(K:ℝ))<(m:ℝ) ∧ (m:ℝ)≤(X:ℝ)/K) →
        (∑ m∈S,momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))) ≤
          C*((friables X y).card:ℝ)*
            ((log (X:ℝ))^5*(K:ℝ)^(-(3:ℝ)/4)+
              log (X:ℝ)*(((K:ℝ)^2)*(log (X:ℝ))^12)^(1-α)/((q:ℝ)*(1+(X:ℝ)*|η|))) := by
  classical
  obtain ⟨D,hD,hFar⟩ := harperFarNear_actual_eventual hκ
  obtain ⟨E,hE,hNon⟩ := harperNear_nonzero_weight_eventual hκ
  obtain ⟨A,hA,hZero⟩ := harperNear_zero_weight_eventual hκ
  let C := D+E+A
  refine ⟨C,by dsimp [C]; positivity,?_⟩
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
  have ht : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hFar,hNon,hZero,smoothSaddle_eventually_upper_test hκp hb0 hb1 hb,
    ht.eventually_ge_atTop 1] with X hFar hNon hZero hα hlog
  dsimp only
  intro q a K η S hq hqX haq ha hK hKX hqK hη hS
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let L := log (X:ℝ)
  let Ψ : ℝ := (friables X y).card
  let P (m : ℕ) : Prop := |(m:ℝ)*η|≤1/(2*(q:ℝ))
  let U := S.filter P
  let V := S.filter (fun m => ¬P m)
  let U0 := U.filter (fun m => q∣m)
  let U1 := U.filter (fun m => ¬q∣m)
  let G (m : ℕ) := momentIntervalKernel 1 (X/m+1) ((m:ℝ)*((a:ℝ)/q+η))
  let B := L^5*(K:ℝ)^(-(3:ℝ)/4)
  let T := L*(((K:ℝ)^2)*L^12)^(1-α)/((q:ℝ)*(1+(X:ℝ)*|η|))
  have hL : 1≤L := hlog
  have hK16 : (16:ℝ)≤K := by exact_mod_cast hK
  have hK1 : (1:ℝ)≤K := by linarith
  have hK0 := zero_lt_one.trans_le hK1
  have hα' : α≤1 := by dsimp [α,y]; linarith
  have hΨ : 0≤Ψ := by dsimp [Ψ]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hT : 0≤T := by dsimp [T]; positivity
  have hV : (∑ m∈V,G m)≤D*Ψ*B := by
    have hh := hFar q a K η V hq haq ha hK hKX hqK hη (fun m hm => by
      obtain ⟨hs,hp⟩ := mem_filter.mp hm
      exact ⟨(hS m hs).1,lt_of_not_ge hp,(hS m hs).2.2⟩)
    simpa only [G,Ψ,B,L,y,mul_assoc] using hh
  have hU1 : (∑ m∈U1,G m)≤E*Ψ*B := by
    have hh := hNon q a K η U1 hq ha hK16 hKX hqK hqX (fun m hm => by
      obtain ⟨hu,hn⟩ := mem_filter.mp hm
      obtain ⟨hs,hp⟩ := mem_filter.mp hu
      exact ⟨(hS m hs).1,hn,(hS m hs).2.2,hp⟩)
    have hh' : (∑ m∈U1,G m)≤(E*Ψ)*(L^3*(K:ℝ)^(-(9:ℝ)/10)) := by
      simpa only [G,Ψ,L,y,mul_assoc] using hh
    refine hh'.trans (mul_le_mul_of_nonneg_left ?_ (show 0≤E*Ψ by positivity))
    exact mul_le_mul (pow_le_pow_right₀ hL (by norm_num : 3≤5))
      (rpow_le_rpow_of_exponent_le hK1 (by norm_num)) (by positivity) (by positivity)
  have hU0 : (∑ m∈U0,G m)≤A*Ψ*T := by
    have hh := hZero q a K η U0 hq (by linarith) (fun m hm => by
      obtain ⟨hu,hd⟩ := mem_filter.mp hm
      obtain ⟨hs,hp⟩ := mem_filter.mp hu
      obtain ⟨hf,hlo,hhi⟩ := hS m hs
      exact ⟨hf,hd,hlo,hhi,hp⟩)
    refine hh.trans ?_
    have hprod : (q:ℝ)*(K:ℝ)≤((K:ℝ)^2)*L^12 := by
      have hv := mul_le_mul_of_nonneg_right hqK hK0.le
      nlinarith only [hv]
    have hpow := rpow_le_rpow (show 0≤(q:ℝ)*(K:ℝ) by positivity) hprod (sub_nonneg.mpr hα')
    change _≤A*Ψ*T
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (show 0≤A*Ψ*L by positivity))
      (show 0≤(q:ℝ)*(1+(X:ℝ)*|η|) by positivity)).trans_eq (by dsimp [T]; ring)
  change (∑ m∈S,G m)≤C*Ψ*(B+T)
  rw [←Finset.sum_filter_add_sum_filter_not S P G]
  change (∑ m∈U,G m)+(∑ m∈V,G m)≤_
  rw [←Finset.sum_filter_add_sum_filter_not U (fun m => q∣m) G]
  refine (add_le_add (add_le_add hU0 hU1) hV).trans ?_
  dsimp [C]
  nlinarith only [mul_nonneg (show 0≤D*Ψ by positivity) hT,
    mul_nonneg (show 0≤E*Ψ by positivity) hT,
    mul_nonneg (show 0≤A*Ψ by positivity) hB]

end
end Patience.Sharp
