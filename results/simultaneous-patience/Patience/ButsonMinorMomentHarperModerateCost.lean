module
public import Patience.ButsonMinorMomentHarperModerateParams
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit source moderate-amplitude spacing costs with choices
σ=1/200, A=1 and fixed α≥99/100. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
noncomputable section

/-- The nine-halves-scale scalar calculation for the source
moderate amplitude branch, including actual floor Q. -/
theorem harperModerate_cost_eventual {κ : ℕ} (hκ : 256≤κ)
    (D : ℝ) (hD : 0≤D) :
    ∀ᶠ X : ℕ in atTop, let α := smoothSaddle X (saddleCutoff κ X)
      ∀ v : ℝ, (X:ℝ)^(-(1:ℝ)/10000)≤v → v≤(log (X:ℝ))^(-(16:ℝ)) →
        let K := ⌊((1/v)*log (X:ℝ))^10⌋₊
        let Q := ⌊(K:ℝ)*(log (X:ℝ))^12⌋₊
        let T := (((K:ℝ)^2)*(log (X:ℝ))^12)^(1-α)
        D*log (X:ℝ)*T*log (1+(X:ℝ)/2)*((Q:ℝ)/X+(Q:ℝ)^(-(1:ℝ)))≤v^2/8 ∧
        log (X:ℝ)*T*log (1+(X:ℝ)/2)*(Q:ℝ)^((1:ℝ)/200)/v^2 ≤ v^(-(49:ℝ)/20) := by
  have hk : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hk
  have hkR : (256:ℝ)≤κ := by exact_mod_cast hκ
  let b : ℝ := 1-1/(2*(κ:ℝ))
  have hb0 : 0<b := by
    have h1 : 1/(2*(κ:ℝ))<1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    dsimp [b]; linarith
  have hb1 : b<1 := by
    have h1 : 0<1/(2*(κ:ℝ)) := by positivity
    dsimp [b]; linarith
  have hb : 1-1/(κ:ℝ)<b := by
    have h := (div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1)
      (by positivity : (0:ℝ)<2*(κ:ℝ)) hk0).2 (show (κ:ℝ)<2*κ by linarith)
    dsimp [b]; linarith
  have haL : (99:ℝ)/100<1-1/(κ:ℝ) := by
    have h := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1/100)*κ by linarith)
    linarith
  have hX := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hL := tendsto_log_atTop.comp hX
  have hX49 : Tendsto (fun X : ℕ => (X:ℝ)^((49:ℝ)/100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<49/100)).comp hX
  have hLogSmall := (isLittleO_log_rpow_rpow_atTop (3:ℝ)
    (by norm_num : (0:ℝ)<1/100)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [harperModerate_params_eventual hk D hD,
    harperLocalization_parameters_eventual hk (4*D) (by positivity),
    smoothSaddle_eventually_lower_test hk (by norm_num) haL,
    smoothSaddle_eventually_upper_test hk hb0 hb1 hb,
    hL.eventually_ge_atTop 2,hX49.eventually_ge_atTop (16*D),
    hX.eventually hLogSmall,eventually_ge_atTop (2:ℕ)]
    with X hParam hKParam hαLo hαHi hL2 hDX hSmall hX2
  dsimp only
  intro v hv hvHigh
  let L := log (X:ℝ)
  let α := smoothSaddle X (saddleCutoff κ X)
  let K := ⌊((1/v)*L)^10⌋₊
  let Q := ⌊(K:ℝ)*L^12⌋₊
  let T := (((K:ℝ)^2)*L^12)^(1-α)
  let W := log (1+(X:ℝ)/2)
  have hXR : (2:ℝ)≤X := by exact_mod_cast hX2
  have hX1 : (1:ℝ)≤X := by linarith
  have hX0 : (0:ℝ)<X := by linarith
  have hL : 2≤L := hL2
  have hL1 : 1≤L := by linarith
  have hL0 := zero_lt_one.trans_le hL1
  have hv0 : 0<v := (rpow_pos_of_pos hX0 _).trans_le hv
  have hv1 : v≤1 := hvHigh.trans (rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
  obtain ⟨hK16,hKQ,hQX,_,_⟩ := hParam v hv hv1
  obtain ⟨_,hKX,_,_,_,_,hErr⟩ := hKParam v hv hv1
  change (K:ℝ)≤(X:ℝ)^((1:ℝ)/100) at hKX
  change (Q:ℝ)≤(X:ℝ)^((2:ℝ)/100) at hQX
  change 4*D*L^2*(K:ℝ)^(-(7:ℝ)/20)≤v^2/4 at hErr
  change 16≤K at hK16
  have hK1 : (1:ℝ)≤K := by exact_mod_cast (show 1≤K by omega)
  have hK0 := zero_lt_one.trans_le hK1
  have hQK : (K:ℝ)≤Q := by exact_mod_cast hKQ
  have hQ0 := hK0.trans_le hQK
  have hW : W≤L := log_le_log (by positivity) (by linarith)
  have hw0 : 0≤W := log_nonneg (by linarith)
  have hTh : 1-α≤(1:ℝ)/100 := by dsimp [α]; linarith
  have hTlo : 0≤1-α := by dsimp [α]; linarith
  have hKL : L^8≤(K:ℝ) := harperK_log_eight_le hL hv0 hv1
  have hTbound : T≤(K:ℝ)^((1:ℝ)/50)*L^((3:ℝ)/25) := by
    have hge : 1≤((K:ℝ)^2)*L^12 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ hL1)
    refine (rpow_le_rpow_of_exponent_le hge hTh).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity),←rpow_natCast ((K:ℝ)) 2,
      ←rpow_natCast L 12,←rpow_mul hK0.le,←rpow_mul hL0.le]
    norm_num
  have hT' : T≤(K:ℝ)^((1:ℝ)/50)*L :=
    hTbound.trans (mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le hL1 (by norm_num : (3:ℝ)/25≤1)).trans_eq (rpow_one _))
      (by positivity))
  have hT0 : 0≤T := by dsimp [T]; positivity
  have hMain : D*L*T*W≤D*(K:ℝ)^((1:ℝ)/50)*L^3 := by
    calc
      _ ≤ D*L*((K:ℝ)^((1:ℝ)/50)*L)*L :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT' (by positivity)) hW hw0 (by positivity)
      _ = _ := by ring
  have hInv : (Q:ℝ)^(-(1:ℝ))≤(K:ℝ)^(-(1:ℝ)) :=
    rpow_le_rpow_of_nonpos hK0 hQK (by norm_num)
  have hCL : L≤(K:ℝ)^((1:ℝ)/8) := by
    have hh := rpow_le_rpow (pow_nonneg hL0.le 8) hKL (by norm_num : (0:ℝ)≤1/8)
    rw [←rpow_natCast L 8,←rpow_mul hL0.le,show ((8:ℕ):ℝ)*(1/8)=1 by norm_num,rpow_one] at hh
    exact hh
  have hInvTerm : (D*L*T*W)*(Q:ℝ)^(-(1:ℝ))≤v^2/16 := by
    have hh := mul_le_mul hMain hInv (by positivity) (by positivity)
    refine hh.trans ?_
    have he : (D*(K:ℝ)^((1:ℝ)/50)*L^3)*(K:ℝ)^(-(1:ℝ)) =
        D*L^2*(L*(K:ℝ)^(-(49:ℝ)/50)) := by
      rw [show (-(49:ℝ)/50)=(1:ℝ)/50+-1 by norm_num,rpow_add hK0]
      ring
    rw [he]
    have hLC : L*(K:ℝ)^(-(49:ℝ)/50)≤(K:ℝ)^(-(7:ℝ)/20) := by
      refine (mul_le_mul_of_nonneg_right hCL (by positivity)).trans ?_
      rw [←rpow_add hK0]
      exact rpow_le_rpow_of_exponent_le hK1 (by norm_num)
    have h := mul_le_mul_of_nonneg_left hLC (by positivity : 0≤D*L^2)
    exact h.trans (by linarith only [hErr])
  have hXT : (D*L*T*W)*((Q:ℝ)/X)≤v^2/16 := by
    have hXsmall : L^3≤(X:ℝ)^((1:ℝ)/100) := by
      change ‖L^(3:ℝ)‖≤1*‖(X:ℝ)^((1:ℝ)/100)‖ at hSmall
      rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast,norm_of_nonneg (pow_nonneg hL0.le 3),
        norm_of_nonneg (rpow_nonneg hX0.le _),one_mul] at hSmall
      exact hSmall
    have hKpow : (K:ℝ)^((1:ℝ)/50)≤(X:ℝ)^((1:ℝ)/5000) := by
      refine (rpow_le_rpow hK0.le hKX (by norm_num)).trans_eq ?_
      rw [←rpow_mul hX0.le]; norm_num
    have hQdiv : (Q:ℝ)/(X:ℝ)≤(X:ℝ)^(-(98:ℝ)/100) := by
      refine (div_le_div_of_nonneg_right hQX hX0.le).trans_eq ?_
      rw [←rpow_sub_one hX0.ne']; norm_num
    have hh : (D*L*T*W)*((Q:ℝ)/X)≤D*(X:ℝ)^(-(1:ℝ)/2) := by
      calc
        _ ≤ (D*(K:ℝ)^((1:ℝ)/50)*L^3)*((Q:ℝ)/X) :=
          mul_le_mul_of_nonneg_right hMain (by positivity)
        _ ≤ (D*(X:ℝ)^((1:ℝ)/5000)*(X:ℝ)^((1:ℝ)/100))*(X:ℝ)^(-(98:ℝ)/100) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKpow hD) hXsmall (by positivity) (by positivity))
            hQdiv (by positivity) (by positivity)
        _ = D*((X:ℝ)^((1:ℝ)/5000)*(X:ℝ)^((1:ℝ)/100)*(X:ℝ)^(-(98:ℝ)/100)) := by ring
        _ ≤ _ := by
          rw [←rpow_add hX0,←rpow_add hX0]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX1 (by norm_num)) hD
    refine hh.trans ?_
    have h := mul_le_mul_of_nonneg_right hDX (rpow_nonneg hX0.le (-(1:ℝ)/2))
    rw [←rpow_add hX0] at h
    have h' : (X:ℝ)^((49:ℝ)/100+(-(1:ℝ)/2))≤v^2 := by
      refine (rpow_le_rpow_of_exponent_le hX1
        (show (49:ℝ)/100+(-(1:ℝ)/2)≤ (-(1:ℝ)/10000)*2 by norm_num)).trans ?_
      rw [rpow_mul hX0.le,rpow_two]
      exact pow_le_pow_left₀ (rpow_nonneg hX0.le _) hv 2
    linarith only [h,h']
  refine ⟨?_,?_⟩
  · change D*L*T*W*((Q:ℝ)/X+(Q:ℝ)^(-(1:ℝ)))≤v^2/8
    nlinarith only [hInvTerm,hXT]
  · let z := (1/v)*L
    have hz : 0<z := by dsimp [z]; positivity
    have hKz : (K:ℝ)≤z^10 := Nat.floor_le (by positivity)
    have hQz : (Q:ℝ)≤(K:ℝ)*L^12 := Nat.floor_le (by positivity)
    have hQpower : (Q:ℝ)^((1:ℝ)/200)≤(K:ℝ)^((1:ℝ)/200)*L^((3:ℝ)/50) := by
      refine (rpow_le_rpow hQ0.le hQz (by norm_num)).trans_eq ?_
      rw [mul_rpow hK0.le (by positivity),←rpow_natCast L 12,←rpow_mul hL0.le]
      norm_num
    have hKT : (K:ℝ)^((1:ℝ)/40)≤v^(-(1:ℝ)/4)*L^((1:ℝ)/4) := by
      refine (rpow_le_rpow hK0.le hKz (by norm_num)).trans_eq ?_
      rw [←rpow_natCast z 10,←rpow_mul hz.le,show ((10:ℕ):ℝ)*(1/40)=1/4 by norm_num]
      dsimp [z]
      rw [mul_rpow (by positivity) hL0.le,one_div,inv_rpow hv0.le,←rpow_neg hv0.le]
      norm_num
    have hLV : L^((243:ℝ)/100)≤v^(-(1:ℝ)/5) := by
      refine (rpow_le_rpow_of_exponent_le hL1
        (show (243:ℝ)/100≤(-(16:ℝ))*(-(1:ℝ)/5) by norm_num)).trans ?_
      rw [rpow_mul hL0.le]
      exact rpow_le_rpow_of_nonpos hv0 hvHigh (by norm_num)
    change L*T*W*(Q:ℝ)^((1:ℝ)/200)/v^2≤_
    calc
      _ ≤ L*((K:ℝ)^((1:ℝ)/50)*L^((3:ℝ)/25))*L*
          ((K:ℝ)^((1:ℝ)/200)*L^((3:ℝ)/50))/v^2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hTbound hL0.le) hW hw0 (by positivity))
          hQpower (by positivity) (by positivity)) (by positivity)
      _ = (K:ℝ)^((1:ℝ)/40)*L^((218:ℝ)/100)/v^2 := by
        have heK : (K:ℝ)^((1:ℝ)/50)*(K:ℝ)^((1:ℝ)/200)=(K:ℝ)^((1:ℝ)/40) := by
          rw [←rpow_add hK0]; norm_num
        have heL : L*L^((3:ℝ)/25)*L*L^((3:ℝ)/50)=L^((218:ℝ)/100) := by
          nth_rw 1 3 [←rpow_one L]
          rw [←rpow_add hL0,←rpow_add hL0,←rpow_add hL0]
          norm_num
        rw [←heK,←heL]
        ring
      _ ≤ (v^(-(1:ℝ)/4)*L^((1:ℝ)/4))*L^((218:ℝ)/100)/v^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKT (by positivity)) (by positivity)
      _ = v^(-(1:ℝ)/4)*L^((243:ℝ)/100)/v^2 := by rw [mul_assoc,←rpow_add hL0]; norm_num
      _ ≤ v^(-(1:ℝ)/4)*v^(-(1:ℝ)/5)/v^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLV (by positivity)) (by positivity)
      _ = _ := by
        rw [←rpow_add hv0,←rpow_natCast v 2,←rpow_sub hv0]
        norm_num

end
end Patience.Sharp
