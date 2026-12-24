module
public import Patience.ButsonMinorPointZeroPrefix
public import Patience.ButsonMinorPointFarCost

/-! # Harper §3 source shell cost from one true local ratio
The near and far arithmetic AP costs have a common bound with
printed powers r^(1−α) and (rL)^(-α), at exact local Ψ(Y,y)^2.
Only the actual local Ψ ratio remains a hypothesis. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The exact q or q/p reduction converts the inverse prime factor
to Harper's reciprocal-prime weight. -/
theorem minorHarper_prime_weight_scale {q p : ℕ} {L U α : ℝ}
    (hq : 0<q) (hp : p.Prime) (hL : 0<L) (hU : 0≤U) (hα : α≤1) :
    (U/(p:ℝ))*(1/((minorPhaseDen q p:ℝ)*L))^α ≤
      U*(1/((q:ℝ)*L))^α*(if p∣q then (1:ℝ) else 1/(p:ℝ)) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  by_cases hpq : p∣q
  · rw [ite_eq_left hpq,minorPhaseDen,ite_eq_left hpq]
    have he : ((q/p:ℕ):ℝ)*(p:ℝ)=q := by exact_mod_cast Nat.div_mul_cancel hpq
    have hr : (0:ℝ)<((q/p:ℕ):ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq hpq) hp.pos
    have hx : 1/(((q/p:ℕ):ℝ)*L)=(p:ℝ)/((q:ℝ)*L) := by
      rw [← he]
      field_simp
    rw [hx,div_rpow hp0.le (by positivity),div_rpow (by norm_num) (by positivity),one_rpow,mul_one]
    have hp1 : (1:ℝ)≤p := by exact_mod_cast hp.pos
    have hpow := (rpow_le_rpow_of_exponent_le hp1 hα).trans_eq (rpow_one _)
    have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow
      (rpow_nonneg (mul_nonneg hq0.le hL.le) α)) (div_nonneg hU hp0.le)
    exact hm.trans_eq (by field_simp)
  · rw [ite_eq_right hpq,minorPhaseDen,ite_eq_right hpq]
    exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
/-- A single actual shell cost in the near or far case, conditional
only on the actual local ratio at the true floor cutoff Y. -/
theorem minorHarper_pairCost_of_true_local_ratio {κ : ℕ} (hκ : 8≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ (a q p j : ℕ) (δ A : ℝ) (hq : 0<q) (hp : p.Prime) (ha : a.Coprime q),
        (p:ℝ)≤y → j∈range (⌊log y/log 2⌋₊+1) → 0≤A →
        (let L := 2*(1+|δ*(X:ℝ)|); (q:ℝ)^2*L^2*y^3≤X) →
        (let L := 2*(1+|δ*(X:ℝ)|)
         let U := (2:ℝ)^j*(q:ℝ)*L*y
         let Y := ⌊(X:ℝ)/U⌋₊
         minorTrueRatioAt Y y α A 16) →
        let L := 2*(1+|δ*(X:ℝ)|)
        let U := (2:ℝ)^j*(q:ℝ)*L*y
        let Y := ⌊(X:ℝ)/U⌋₊
        let r := minorPhaseDen q p
        (if |δ*(X:ℝ)|≤1 then minorHarperNearPairCost X j y δ a q p hq hp ha
         else minorHarperFarPairCost X j y δ a q p hq hp ha) ≤
          (C*A)*((friables Y y).card:ℝ)^2*log (X:ℝ)*
            ((r:ℝ)^(1-α)*(1+log (r:ℝ)) + U*(1/((q:ℝ)*L))^α*
              (if p∣q then (1:ℝ) else 1/(p:ℝ))) := by
  obtain ⟨D,hD,hoff⟩ := minorAPResidueEnvelope_of_true_local_ratio (by omega : 3≤κ)
  obtain ⟨E,hE,hclose⟩ := minorAPCloseEnvelope_of_true_local_ratio (by omega : 3≤κ)
  obtain ⟨F,hF,hzero⟩ := minorAPZeroPrefixEnvelope_of_true_local_ratio (by omega : 3≤κ)
  have hk : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hk
  have hk8 : (8:ℝ)≤κ := by exact_mod_cast hκ
  let b := 1-1/(2*(κ:ℝ))
  have hb0 : 0<b := by
    dsimp [b]
    have hh := (div_lt_one (by positivity : (0:ℝ)<2*(κ:ℝ))).2 (show (1:ℝ)<2*κ by linarith)
    linarith
  have hb1 : b<1 := by
    dsimp [b]; linarith [div_pos (by norm_num : (0:ℝ)<1) (by positivity : 0<2*(κ:ℝ))]
  have hb : 1-1/(κ:ℝ)<b := by
    have h := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (by positivity) hk0).2 (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]; linarith
  let K := 2+8/(1-(2:ℝ)^(b-1))
  have hK : 0<K := by
    dsimp [K]
    have h := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (sub_neg.mpr hb1))
    positivity
  let C := 4*D+2*K*E+8*F
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hoff,hclose,hzero,saddleCutoff_admissible hk,eventually_ge_atTop (2:ℕ),
    smoothSaddle_eventually_upper_test hk hb0 hb1 hb] with X hoff hclose hzero hy hX hαb
  dsimp only
  intro a q p j δ A hq hp ha hpy hj hA hsize hR
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let L := 2*(1+|δ*(X:ℝ)|)
  let U := (2:ℝ)^j*(q:ℝ)*L*y
  let Y := ⌊(X:ℝ)/U⌋₊
  let S := minorShellRight X y U p
  let r := minorPhaseDen q p
  let _ : NeZero r := ⟨(minorPhase_reduce hq hp ha 0).1.ne'⟩
  have hr : 0<r := (minorPhase_reduce hq hp ha 0).1
  have hr0 : (0:ℝ)<r := by exact_mod_cast hr
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hrq : r≤q := (minorPhase_reduce hq hp ha 0).2.1
  have hy1 : (1:ℝ)≤y := (by norm_num : (1:ℝ)≤2).trans hy.1
  have hy0 := zero_lt_one.trans_le hy1
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hX1 : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hX0 := zero_lt_one.trans hX1
  have hlog := log_nonneg hX1.le
  have hL : (2:ℝ)≤L := by dsimp [L]; linarith [abs_nonneg (δ*(X:ℝ))]
  have hL1 : (1:ℝ)≤L := (by norm_num : (1:ℝ)≤2).trans hL
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  have hU : 0<U := by dsimp [U]; positivity
  have hdy := minorHarper_source_shell_pow_le hy1 hj
  have hYR : y≤(Y:ℝ)/(r:ℝ) := minorHarper_true_right_cutoff_ge_ry hL hy1 hr hrq hdy hsize
  have hY0 : (0:ℝ)<Y := (div_pos_iff_of_pos_right hr0).1 (hy0.trans_le hYR)
  have hYn : 0<Y := by exact_mod_cast hY0
  have hY1 : (1:ℝ)≤Y := by exact_mod_cast hYn
  have hYU : (Y:ℝ)≤(X:ℝ)/U := Nat.floor_le (by positivity)
  have hXU : 1≤(X:ℝ)/U := hY1.trans hYU
  have hα := (smoothSaddle_spec hX1 hy.1).1
  have hα1 := hαb.trans hb1.le
  have hS : S⊆friables Y y := minorShellRight_subset_true_cutoff X y U p
  let P := A*((friables Y y).card:ℝ)^2*log (X:ℝ)
  have hP : 0≤P := by dsimp [P]; positivity
  let R := (1/(r:ℝ))^α
  let W := (1/((r:ℝ)*L))^α
  let Z := (r:ℝ)^(1-α)*(1+log (r:ℝ))
  let G := U*(1/((q:ℝ)*L))^α*(if p∣q then (1:ℝ) else 1/(p:ℝ))
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have hG : 0≤G := (show 0≤(U/(p:ℝ))*W by dsimp [W]; positivity).trans
      (minorHarper_prime_weight_scale hq hp hL0 hU.le hα1)
  have hO : (minorAPResidueEnvelope S Y r y:ℝ)≤D*P*R := by
    have h := hoff S Y r A hA hS hYR hR
    simpa only [P,R,mul_comm,mul_left_comm,mul_assoc] using h
  have hRE : R*(r:ℝ)=(r:ℝ)^(1-α) := by
    dsimp [R]
    have he : (1/(r:ℝ))^α=(r:ℝ)^(-α) := by
      rw [one_div,inv_rpow hr0.le,rpow_neg hr0.le]
    rw [he]
    calc
      _ = (r:ℝ)^(-α)*(r:ℝ)^(1:ℝ) := by rw [rpow_one]
      _ = (r:ℝ)^(-α+1) := (rpow_add hr0 _ _).symm
      _ = _ := by congr 1; ring
  have hOW : (U/(p:ℝ))*W≤G :=
    minorHarper_prime_weight_scale hq hp hL0 hU.le hα1
  change (if |δ*(X:ℝ)|≤1 then minorHarperNearPairCost X j y δ a q p hq hp ha
    else minorHarperFarPairCost X j y δ a q p hq hp ha) ≤ _
  have hgoal (M : ℝ) (hM' : M≤C)
      (hcost : (if |δ*(X:ℝ)|≤1 then minorHarperNearPairCost X j y δ a q p hq hp ha
    else minorHarperFarPairCost X j y δ a q p hq hp ha) ≤ (4*D)*P*Z + M*P*G) :
      (if |δ*(X:ℝ)|≤1 then minorHarperNearPairCost X j y δ a q p hq hp ha
    else minorHarperFarPairCost X j y δ a q p hq hp ha) ≤ C*P*(Z+G) := by
    refine hcost.trans ?_
    have hcD : 4*D≤C := by dsimp [C]; nlinarith only [mul_pos hK hE,hF]
    calc
      _ ≤ (C*P)*Z+(C*P)*G := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcD hP) hZ)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM' hP) hG)
      _ = _ := by ring
  change _ ≤ (C*A)*((friables Y y).card:ℝ)^2*log (X:ℝ)*(Z+G)
  have hcP : (C*A)*((friables Y y).card:ℝ)^2*log (X:ℝ)=C*P := by dsimp [P]; ring
  rw [hcP]
  by_cases hnear : |δ*(X:ℝ)|≤1
  · have hL4 : L≤4 := by dsimp [L]; linarith
    have hR4 : R≤4*W := by
      have he : 1/(r:ℝ)=L*(1/((r:ℝ)*L)) := by field_simp
      have hpow : L^α≤4 := (rpow_le_rpow (by positivity) hL4 hα.le).trans
        ((rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (rpow_one _))
      dsimp [R,W]
      rw [he,mul_rpow hL0.le (by positivity)]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have hzero' : (∑ m ∈ S, ((minorSmoothProgression Y y 0 Y (m%r) r).card:ℝ))≤F*P*R := by
      have h := hzero S Y r A hr hA hS hYR hR
      simpa only [P,R,mul_comm,mul_left_comm,mul_assoc] using h
    have hcost := minorHarperNearPairCost_le_of_counts X j hq hp ha hpy hO hzero'
    apply hgoal (8*F) (by dsimp [C]; nlinarith only [hD,mul_pos hK hE])
    rw [ite_eq_left hnear]
    refine hcost.trans ?_
    change (D*P*R)*(4*(r:ℝ)*(1+log (r:ℝ)))+(2*U/(p:ℝ))*(F*P*R) ≤ _
    have h₁ : (D*P*R)*(4*(r:ℝ)*(1+log (r:ℝ)))=(4*D)*P*Z := by
      dsimp [Z]
      rw [← hRE]
      ring
    rw [h₁]
    apply add_le_add_right
    calc
      _ = ((2*U/(p:ℝ))*(F*P))*R := by ring
      _ ≤ ((2*U/(p:ℝ))*(F*P))*(4*W) := mul_le_mul_of_nonneg_left hR4 (by positivity)
      _ = (8*F*P)*((U/(p:ℝ))*W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hOW (by positivity)
  · have hf : (1:ℝ)≤|δ*(X:ℝ)| := (not_le.mp hnear).le
    let V := (X:ℝ)/(U*L)
    let Jc := ⌊log L/log 2⌋₊+1
    let M := E*P*(V/((r:ℝ)*(Y:ℝ)))^α
    have hV : 0<V := by dsimp [V]; positivity
    have hM : 0≤M := by dsimp [M]; positivity
    have hVs : (r:ℝ)*y≤V := by
      have he : U*L=(2:ℝ)^j*(q:ℝ)*L^2*y := by dsimp [U]; ring
      dsimp [V]
      rw [he]
      exact minorCloseAP_source_initial_size hL0 hy0 hq hrq hdy hsize
    have hV4 : V≤4*(Y:ℝ) := by
      have hh : (0:ℕ)∈range Jc := Finset.mem_range.mpr (Nat.zero_lt_succ _)
      have h := minorHarper_far_radius_le_four_cutoff hX0 hU hL1 hXU hh
      change (2:ℝ)^(0+1)*V≤4*(Y:ℝ) at h
      norm_num at h
      linarith
    have hzero' : (minorAPCloseEnvelope S Y r y V:ℝ)≤M := by
      have h := hclose S Y r V A hYn hr hA hS hVs hV4 hR
      simpa only [M,P,mul_comm,mul_left_comm,mul_assoc] using h
    have hg (k : ℕ) (hk : k∈range Jc) :
        (minorAPCloseEnvelope S Y r y ((2:ℝ)^(k+1)*V):ℝ)≤M*((2:ℝ)^(k+1))^α := by
      have hh : (1:ℝ)≤(2:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
      have hs := hVs.trans (le_mul_of_one_le_left hV.le hh)
      have h4 := minorHarper_far_radius_le_four_cutoff hX0 hU hL1 hXU hk
      have h := hclose S Y r ((2:ℝ)^(k+1)*V) A hYn hr hA hS hs h4 hR
      have he : ((2:ℝ)^(k+1)*V/((r:ℝ)*(Y:ℝ)))^α =
        ((2:ℝ)^(k+1))^α*(V/((r:ℝ)*(Y:ℝ)))^α := by
        rw [mul_div_assoc,mul_rpow (by positivity) (by positivity)]
      rw [he] at h
      simpa only [M,P,mul_comm,mul_left_comm,mul_assoc] using h
    have hcost := minorHarperFarPairCost_le_of_counts X j hq hp ha hpy
      (show 0<X by omega) hf hαb hb1 hM hO hzero' hg
    have h2 : (V/((r:ℝ)*(Y:ℝ)))^α≤2*W := by
      have hfl := Nat.lt_floor_add_one ((X:ℝ)/U)
      have hVL : V≤2*(Y:ℝ)/L := by
        have hh : (X:ℝ)/U≤2*(Y:ℝ) := by linarith only [hfl,hY1]
        dsimp [V]
        rw [← div_div]
        exact div_le_div_of_nonneg_right hh hL0.le
      have hl : V/((r:ℝ)*(Y:ℝ))≤2*(1/((r:ℝ)*L)) := by
        have hh := div_le_div_of_nonneg_right hVL (by positivity : 0≤(r:ℝ)*(Y:ℝ))
        have he : (2*(Y:ℝ)/L)/((r:ℝ)*(Y:ℝ))=2*(1/((r:ℝ)*L)) := by field_simp
        exact hh.trans_eq he
      refine (rpow_le_rpow (by positivity) hl hα.le).trans ?_
      rw [mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (rpow_one _)) (by positivity)
    apply hgoal (2*K*E) (by dsimp [C]; linarith only [hD,hF])
    rw [ite_eq_right hnear]
    refine hcost.trans ?_
    change (D*P*R)*(4*(r:ℝ)*(1+log (r:ℝ)))+K*(U/(p:ℝ))*M ≤ _
    have h₁ : (D*P*R)*(4*(r:ℝ)*(1+log (r:ℝ)))=(4*D)*P*Z := by
      dsimp [Z]
      rw [← hRE]
      ring
    rw [h₁]
    apply add_le_add_right
    calc
      _ = (K*(U/(p:ℝ))*(E*P))*(V/((r:ℝ)*(Y:ℝ)))^α := by dsimp [M]; ring
      _ ≤ (K*(U/(p:ℝ))*(E*P))*(2*W) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2*K*E*P)*((U/(p:ℝ))*W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hOW (by positivity)

end
end Patience.Sharp
