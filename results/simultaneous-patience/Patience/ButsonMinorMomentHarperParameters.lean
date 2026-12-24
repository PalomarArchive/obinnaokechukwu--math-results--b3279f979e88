module
public import Patience.ButsonMinorMomentHarperArcRow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Actual Harper §4 parameters, including integer floor losses
and uniform smallness at the true large-value lower threshold. -/

@[expose] public section
namespace Patience.Sharp
open Real Filter
noncomputable section

/-- Harper's integer parameter K, with an independently checked
dyadic lower anchor and uniform scalar error budget. -/
theorem harperLocalization_parameters_eventual {κ : ℕ} (hκ : 0<κ)
    (C : ℝ) (hC : 0≤C) :
    ∀ᶠ X : ℕ in atTop, let y := saddleCutoff κ X
      ∀ v : ℝ, (X:ℝ)^(-(1:ℝ)/10000)≤v → v≤1 →
        let K : ℝ := (⌊((1/v)*log (X:ℝ))^10⌋₊:ℝ)
        let W : ℝ := (X:ℝ)/(y*K)
        let T := ⌊W⌋₊
        2≤K ∧ K≤(X:ℝ)^((1:ℝ)/100) ∧ 1≤W ∧ W<v^3*(X:ℝ) ∧
        (X:ℝ)^((97:ℝ)/100)≤T ∧ W/2≤T ∧
        C*(log (X:ℝ))^2*K^(-(7:ℝ)/20)≤v^2/4 := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := tendsto_log_atTop.comp ht
  have hlogsmall := (isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (by norm_num : (0:ℝ)<9/10000)).bound (by norm_num : (0:ℝ)<1)
  have hXp : Tendsto (fun X : ℕ => (X:ℝ)^((1:ℝ)/100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp ht
  have hLp : Tendsto (fun X : ℕ => (log (X:ℝ))^((3:ℝ)/2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/2)).comp hl
  filter_upwards [ht.eventually hlogsmall,hXp.eventually_ge_atTop 2,
    hLp.eventually_ge_atTop (8*C),hl.eventually_ge_atTop 2,
    harperCutoff_eventually hκ,eventually_ge_atTop (1:ℕ)] with
    X hlogsmall hXp hLp hL hy hX
  dsimp only
  intro v hv hv1
  let y := saddleCutoff κ X
  let L := log (X:ℝ)
  let z := 1/v*L
  let K : ℝ := (⌊z^10⌋₊:ℝ)
  let W := (X:ℝ)/(y*K)
  let T := ⌊W⌋₊
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 : (0:ℝ)<X := zero_lt_one.trans_le hX1
  change 2≤L at hL
  have hL0 : 0<L := by linarith
  have hL1 : 1≤L := by linarith
  have hv0 : 0<v := (rpow_pos_of_pos hX0 _).trans_le hv
  have hvInv : 1≤1/v := (le_div_iff₀ hv0).2 (by simpa using hv1)
  have hz2 : 2≤z := by dsimp [z]; nlinarith only [hL,mul_le_mul_of_nonneg_right hvInv hL0.le]
  have hz0 : 0<z := by linarith
  have hz10 : (2:ℝ)^10≤z^10 := pow_le_pow_left₀ (by norm_num) hz2 10
  have hKfloor : z^10<K+1 := Nat.lt_floor_add_one _
  have hK : 2≤K := by norm_num at hz10; linarith
  have hK0 : 0<K := by linarith
  have hKlow : z^10/2≤K := by norm_num at hz10; linarith
  have hKreal : K≤z^10 := Nat.floor_le (by positivity)
  have hLs : L≤(X:ℝ)^((9:ℝ)/10000) := by
    change ‖L^(1:ℝ)‖ ≤ 1*‖(X:ℝ)^((9:ℝ)/10000)‖ at hlogsmall
    rwa [rpow_one,Real.norm_of_nonneg hL0.le,one_mul,
      Real.norm_of_nonneg (rpow_nonneg hX0.le _)] at hlogsmall
  have hvI : 1/v≤(X:ℝ)^((1:ℝ)/10000) := by
    have hh := one_div_le_one_div_of_le (rpow_pos_of_pos hX0 (-(1:ℝ)/10000)) hv
    refine hh.trans_eq ?_
    rw [one_div,←rpow_neg hX0.le]
    congr 1
    ring
  have hzX : z≤(X:ℝ)^((1:ℝ)/1000) := by
    dsimp [z]
    refine (mul_le_mul hvI hLs hL0.le (rpow_nonneg hX0.le _)).trans_eq ?_
    rw [←rpow_add hX0]
    norm_num
  have hKX : K≤(X:ℝ)^((1:ℝ)/100) := by
    refine hKreal.trans ((pow_le_pow_left₀ hz0.le hzX 10).trans_eq ?_)
    rw [←rpow_natCast,←rpow_mul hX0.le]
    norm_num
  have hy0 : 0<y := by dsimp [y]; linarith [hy.1]
  have hbase : (X:ℝ)^((49:ℝ)/50)≤W := by
    apply (le_div_iff₀ (show 0<y*K by positivity)).2
    have hh := mul_le_mul hy.2 hKX hK0.le (rpow_nonneg hX0.le ((1:ℝ)/100))
    have hh' := mul_le_mul_of_nonneg_left hh
      (rpow_nonneg hX0.le ((49:ℝ)/50))
    rw [←rpow_add hX0,←rpow_add hX0] at hh'
    norm_num at hh'
    simpa only [W,y,show (49:ℝ)/50+1/50=1 by norm_num,rpow_one] using hh'
  have hXP : (X:ℝ)^((97:ℝ)/100)*(X:ℝ)^((1:ℝ)/100)=(X:ℝ)^((49:ℝ)/50) := by
    rw [←rpow_add hX0]
    norm_num
  have hXX := mul_le_mul_of_nonneg_left hXp (rpow_nonneg hX0.le ((97:ℝ)/100))
  rw [hXP] at hXX
  have hXX1 : 1≤(X:ℝ)^((97:ℝ)/100) := one_le_rpow hX1 (by norm_num)
  have hW2 : 2≤W := by linarith
  have hTfloor : W<(T:ℝ)+1 := Nat.lt_floor_add_one _
  have hTw : W/2≤T := by linarith only [hTfloor,hW2]
  have hTX : (X:ℝ)^((97:ℝ)/100)≤T := by linarith only [hTw,hbase,hXX]
  have hWv : W<v^3*(X:ℝ) := by
    have hz' : z*v=L := by dsimp [z]; field_simp
    have hz3 : 0<z^7 := pow_pos hz0 _
    have hh : (2:ℝ)≤z^7 := (by norm_num : (2:ℝ)≤2^7).trans
      (pow_le_pow_left₀ (by norm_num) hz2 7)
    have hL3 : (1:ℝ)≤L^3 := one_le_pow₀ hL1
    have hF : y*K*v^3>1 := by
      have he : (z^10/2)*v^3 = z^7*L^3/2 := by
        rw [←hz']
        ring
      have h' := mul_le_mul_of_nonneg_right hKlow (pow_nonneg hv0.le 3)
      rw [he] at h'
      have hg := mul_le_mul hh hL3 (by norm_num : (0:ℝ)≤1) hz3.le
      dsimp [y] at *
      nlinarith only [h',hg,mul_le_mul_of_nonneg_right hy.1
        (show 0≤K*v^3 by positivity)]
    apply (div_lt_iff₀ (show 0<y*K by positivity)).2
    nlinarith only [mul_lt_mul_of_pos_right hF hX0]
  refine ⟨hK,hKX,by linarith,hWv,hTX,hTw,?_⟩
  have hP := rpow_le_rpow_of_nonpos (show 0<z^10/2 by positivity) hKlow
    (by norm_num : -(7:ℝ)/20≤0)
  have hTwo : (2:ℝ)^((7:ℝ)/20)≤2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (7:ℝ)/20≤1)).trans_eq (rpow_one _)
  have hZ : (z^10/2)^(-(7:ℝ)/20)=(2:ℝ)^((7:ℝ)/20)*v^((7:ℝ)/2)*L^(-(7:ℝ)/2) := by
    rw [div_rpow (by positivity) (by norm_num),←rpow_natCast,←rpow_mul hz0.le]
    norm_num only [Nat.cast_ofNat]
    dsimp [z]
    rw [mul_rpow (by positivity) hL0.le,one_div,inv_rpow hv0.le,←rpow_neg hv0.le]
    have hden : ((2:ℝ)^(-((7:ℝ)/20)))⁻¹=(2:ℝ)^((7:ℝ)/20) := by
      rw [←rpow_neg (by norm_num : (0:ℝ)≤2)]
      congr 1
      ring
    simp only [neg_neg]
    rw [div_eq_mul_inv (v^((7:ℝ)/2)*L^(-((7:ℝ)/2))) ((2:ℝ)^(-((7:ℝ)/20))),hden]
    ring
  have hvPow : v^((7:ℝ)/2)≤v^2 :=
    (rpow_le_rpow_of_exponent_ge hv0 hv1 (by norm_num : (2:ℝ)≤7/2)).trans_eq (rpow_two _)
  have hLpow : L^2*L^(-(7:ℝ)/2) = 1/L^((3:ℝ)/2) := by
    rw [←rpow_natCast,←rpow_add hL0,one_div,←rpow_neg hL0.le]
    congr 1
    norm_num
  calc
    _ ≤ C*L^2*(z^10/2)^(-(7:ℝ)/20) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = C*((2:ℝ)^((7:ℝ)/20))*v^((7:ℝ)/2)*(1/L^((3:ℝ)/2)) := by
      rw [hZ,←hLpow]; ring
    _ ≤ C*2*v^2*(1/L^((3:ℝ)/2)) := by gcongr
    _ ≤ _ := by
      have hLpow0 := rpow_pos_of_pos hL0 ((3:ℝ)/2)
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr ?_
      rw [show C*2*v^2*(1/L^((3:ℝ)/2))*4=(8*C*v^2)/L^((3:ℝ)/2) by ring]
      exact (div_le_iff₀ hLpow0).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hLp (sq_nonneg v)])

end
end Patience.Sharp
