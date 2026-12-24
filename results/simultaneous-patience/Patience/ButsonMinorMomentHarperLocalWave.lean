module
public import Patience.ButsonMinorPointSeparatedPrimeSum
public import Patience.ButsonMinorMomentHarperLocalPair
public import Patience.ButsonMinorMomentHarperLocalRatio
public import Patience.ButsonMinorMomentHarperLocalScalar
public import Patience.ButsonMinorMomentHarperLocalWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Harper Theorem 1 at the dyadic row scales needed in §4.
The wave scale W is local, but the cutoff and saddle remain those
of the original global X. -/

@[expose] public section
namespace Patience.Sharp
open Finset Real Filter
open scoped Topology
noncomputable section

private theorem smoothCountReal_le_arg {U y : ℝ} (hU : 0≤U) :
    friableCountReal U y≤U := by
  have h : (friables ⌊U⌋₊ y).card≤⌊U⌋₊ := by
    calc
      _ ≤ (Icc 1 ⌊U⌋₊).card := Finset.card_le_card (fun n hn => Finset.mem_Icc.mpr
        ⟨(mem_friables_iff.mp hn).2.1,(mem_friables_iff.mp hn).1⟩)
      _ = _ := by simp [Nat.card_Icc]
  unfold friableCountReal
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hU)

set_option maxHeartbeats 1000000 in
/-- Actual Harper local wave bound in the source square condition,
with the original height exponent and exact relative friable count. -/
theorem smoothCircleWave_harperLocalHeight_logSevenHalves {κ : ℕ} (hκ : 8≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      let α := smoothSaddle X y
      ∀ W : ℕ, (X:ℝ)^((97:ℝ)/100)≤W → W≤X →
      ∀ (a q : ℕ) (δ : ℝ), 0<q → a.Coprime q →
        let H := (q:ℝ)*(1+|δ*(W:ℝ)|)
        H≤2*(X:ℝ)^((9:ℝ)/20) → 4*H^2*y^3≤W →
        ‖smoothCircleWave W y ((a:ℝ)/(q:ℝ)+δ)‖ ≤
          C*((friables W y).card:ℝ)*(log (X:ℝ))^((7:ℝ)/2)*H^(1-3*α/2) := by
  obtain ⟨A,hA,hlocal⟩ := minorTrueRatioAt_polylog_actual hκ
  obtain ⟨B,hB,hglobal⟩ := minorTrueRatio_local_original_polylog_actual hκ
  obtain ⟨D,hD,hcost⟩ := minorHarper_local_pairCost_of_true_local_ratio hκ
  obtain ⟨E,hE,hEraw⟩ := minorAPScalar_polylog (by omega : 2≤κ)
  let K₁ := 4*(D*A)
  let K₂ := 18*(D*A)/log 2
  let C₁ := √(2*K₁)*B*E
  let C₂ := 2*√(2*K₂)*B*E^2
  let C₀ := C₁+C₂
  let C := B+(1/log 2+1)*C₀
  have hℓ : 0<log (2:ℝ) := log_pos (by norm_num)
  have hK₁ : 0<K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0<K₂ := by dsimp [K₂]; positivity
  have hC₁ : 0<C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0<C₂ := by dsimp [C₂]; positivity
  have hC₀ : 0<C₀ := add_pos hC₁ hC₂
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hk : 0<κ := by omega
  have hk0 : (0:ℝ)<κ := by exact_mod_cast hk
  have hk8 : (8:ℝ)≤κ := by exact_mod_cast hκ
  have haL : (5:ℝ)/6<1-1/(κ:ℝ) := by
    have hh := (div_lt_iff₀ hk0).2 (show (1:ℝ)<(1:ℝ)/6*κ by linarith)
    linarith
  have hlN : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hκinv : 0<1/(κ:ℝ) := by positivity
  have hJbound := (isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (by norm_num : (0:ℝ)<1/2)).bound hκinv
  filter_upwards [hlocal,hglobal,hcost,hEraw,minorHarper_true_local_anchor_window hk,
    smoothSaddle_eventually_lower_test hk (by norm_num : (0:ℝ)<5/6) haL,
    saddleCutoff_admissible hk,hlN.eventually hJbound,hlN.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ),
    minorLocalSaddle_range_polylog hk (show (0:ℝ)<1/2 by norm_num)
      (show (0:ℝ)<5/6 by norm_num) haL] with
    X hlocal hglobal hcost hEraw hwindow hα0 hy hJlog hlog hX hαRange
  dsimp only
  intro W hW hWX a q δ hq ha hHup hHsize
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let H := (q:ℝ)*(1+|δ*(W:ℝ)|)
  let L := 2*(1+|δ*(W:ℝ)|)
  let T := (q:ℝ)*L*y
  let J := ⌊log y/log 2⌋₊+1
  let B₀ := (W:ℝ)/((q:ℝ)*L)
  let Ψ := ((friables W y).card:ℝ)
  have hX2 : (2:ℝ)≤X := by exact_mod_cast hX
  have hX1 : (1:ℝ)<X := by linarith
  have hWXr : (W:ℝ)≤X := by exact_mod_cast hWX
  have hWsqrt : (X:ℝ)^((1:ℝ)/2)≤(W:ℝ) :=
    (rpow_le_rpow_of_exponent_le hX1.le (by norm_num)).trans hW
  have hW2 : 2≤W := by
    have hsmall : (1:ℝ)<(X:ℝ)^((1:ℝ)/2) := one_lt_rpow hX1 (by norm_num)
    have hh : (1:ℝ)<W := hsmall.trans_le hWsqrt
    exact Nat.succ_le_of_lt (by exact_mod_cast hh)
  have hW0 : (0:ℝ)<W := by exact_mod_cast (show 0<W by omega)
  have hWglobal := hglobal W hWsqrt hWX
  have hy1 : (1:ℝ)≤y := by linarith [hy.1]
  have hy0 := zero_lt_one.trans_le hy1
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hL : (2:ℝ)≤L := by dsimp [L]; linarith [abs_nonneg (δ*(W:ℝ))]
  have hL1 : (1:ℝ)≤L := (by norm_num : (1:ℝ)≤2).trans hL
  have hL0 : 0<L := (by norm_num : (0:ℝ)<2).trans_le hL
  have hHQ : (q:ℝ)*L=2*H := by dsimp [L,H]; ring
  have hH1 : (1:ℝ)≤H := by
    dsimp [H]
    exact le_mul_of_one_le_left (by positivity) hq1
      |>.trans' (by linarith [abs_nonneg (δ*(W:ℝ))])
  have hH0 := zero_lt_one.trans_le hH1
  have hsize : (q:ℝ)^2*L^2*y^3≤W := by
    have he : (q:ℝ)^2*L^2*y^3=4*(H^2*y^3) := by rw [← mul_pow,hHQ]; ring
    rw [he]
    linarith only [hHsize]
  have hqL1 : (1:ℝ)≤(q:ℝ)*L := by rw [hHQ]; linarith
  have hT : (1:ℝ)≤T := (le_mul_of_one_le_right (show (0:ℝ)≤(q:ℝ)*L by positivity) hy1).trans' hqL1
  have hTB : T<B₀ := by
    apply (lt_div_iff₀ (mul_pos hq0 hL0)).2
    have hh : y<y^3 := by
      have h := mul_pos (mul_pos hy0 (show 0<y-1 by linarith [hy.1])) (show 0<y+1 by linarith)
      nlinarith only [h]
    dsimp [T]
    calc
      _ = (q:ℝ)^2*L^2*y := by ring
      _ < (q:ℝ)^2*L^2*y^3 := mul_lt_mul_of_pos_left hh (by positivity)
      _ ≤ W := hsize
  have hH' : 2*H≤X := by
    have h1 : (1:ℝ)≤y^3 := one_le_pow₀ hy1
    have h2 : 2*H≤(q:ℝ)^2*L^2*y^3 := by
      rw [← mul_pow,hHQ]
      nlinarith only [hH1,mul_le_mul_of_nonneg_left h1 (by positivity : 0≤(2*H)^2)]
    exact (h2.trans hsize).trans hWXr
  have hα : (5:ℝ)/6≤α := hα0
  have hyα : y^(1-α)≤E*log (X:ℝ) := by
    simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,one_rpow,
      zero_add,mul_one] using hEraw 1
  have hα1 : α≤1 :=
    (hαRange X ((rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (1:ℝ)/2≤1)).trans_eq
      (rpow_one _)) le_rfl).2
  -- The attached proof of prime membership is encoded directly in
  -- the inner finset sum, so unsupported primes stay at zero.
  let Q (j : ℕ) : ℝ := ∑ p ∈ (saddlePrimes y).attach,
    if (2:ℝ)^j<(p.1:ℝ) then
      if |δ*(W:ℝ)|≤1 then minorHarperNearPairCost W j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha
      else minorHarperFarPairCost W j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha
    else 0
  have hwave : ‖smoothCircleWave W y ((a:ℝ)/(q:ℝ)+δ)‖ ≤
      ((friables W y).filter (fun z : ℕ => (z:ℝ)<B₀)).card +
        ∑ j ∈ range J, √(friableCountReal (2*((2:ℝ)^j*T)) y*Q j) := by
    by_cases hn : |δ*(W:ℝ)|≤1
    · simpa only [Q,ite_eq_left hn] using smoothCircleWave_le_harper_near_ap_prime_mask W hq ha hy1 hT hTB
    · have hd : δ≠0 := by intro he; norm_num [he] at hn
      simpa only [Q,ite_eq_right hn] using smoothCircleWave_le_harper_far_ap_prime_mask W hq ha hy1 hd
        (show 0<W by omega) hT hTB
  have hlow : (((friables W y).filter (fun z : ℕ => (z:ℝ)<B₀)).card:ℝ)≤B*Ψ*H^(1-3*α/2) := by
    have hB₀ : 0<B₀ := by dsimp [B₀]; positivity
    have hB₀X : B₀≤(W:ℝ) := div_le_self hW0.le hqL1
    have hinit := hWglobal B₀ hB₀ (by simpa using hB₀X)
    refine (minorHarper_discarded_le_of_scale W q hq hL0 (by omega) hinit).trans ?_
    have he : 1/((q:ℝ)*L)≤1/H := one_div_le_one_div_of_le hH0 (by rw [hHQ]; linarith)
    have h := rpow_le_rpow (show 0≤1/((q:ℝ)*L) by positivity) he
      (show 0≤α by linarith)
    have he : (1/H)^α=H^(-α) := by rw [one_div,inv_rpow hH0.le,← rpow_neg hH0.le]
    rw [he] at h
    exact mul_le_mul_of_nonneg_left (h.trans
      (rpow_le_rpow_of_exponent_le hH1 (by linarith))) (by positivity)
  have hshell (j : ℕ) (hj : j∈range J) : √(friableCountReal (2*((2:ℝ)^j*T)) y*Q j)≤
      C₀*Ψ*(log (X:ℝ))^3*H^(1-3*α/2) := by
    let U := (2:ℝ)^j*(q:ℝ)*L*y
    let Y := ⌊(W:ℝ)/U⌋₊
    let P := ((friables Y y).card:ℝ)
    have hUeq : (2:ℝ)^j*T=U := by dsimp [T,U]; ring
    have hU0 : 0<U := by dsimp [U]; positivity
    have hU1 : 1≤U := by
      rw [← hUeq]
      exact hT.trans (le_mul_of_one_le_left (zero_le_one.trans hT)
        (one_le_pow₀ (by norm_num)))
    have hUsource : U=(2:ℝ)^j*(2*H)*y := by
      unfold U
      rw [mul_assoc ((2:ℝ)^j) (q:ℝ) L,hHQ]
    have hUH : H≤U := by
      have h2 : (1:ℝ)≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
      have h := mul_le_mul h2 hy1 (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤2^j)
      rw [hUsource]
      nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0≤2*H),hH1]
    have hU' : U≤2*H*y^2 := by
      have hd := minorHarper_source_shell_pow_le hy1 hj
      rw [hUsource]
      nlinarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0≤2*H*y)]
    have hwin : (X:ℝ)^((1:ℝ)/2)≤(Y:ℝ) ∧ 16*(Y:ℝ)≤(X:ℝ) := by
      unfold Y
      rw [hUsource]
      exact hwindow W hW hWX H j hH1 hHup hj
    obtain ⟨hY,hY16⟩ := hwin
    have hR := hlocal Y hY hY16
    have hY0 : (0:ℝ)<Y := (rpow_pos_of_pos (zero_lt_one.trans hX1) _).trans_le hY
    have hYY : (Y:ℝ)≤(W:ℝ)/U := Nat.floor_le (by positivity)
    have hYX : (Y:ℝ)≤W := hYY.trans (div_le_self hW0.le hU1)
    have hP : 0≤P := by dsimp [P]; positivity
    have hcount : P≤B*Ψ*(1/U)^α := by
      have h := hWglobal (Y:ℝ) hY0 (by simpa using hYX)
      rw [Nat.floor_natCast] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply rpow_le_rpow (by positivity) _ (by linarith)
      exact (div_le_div_of_nonneg_right hYY hW0.le).trans_eq (by field_simp)
    have hQ : 0≤Q j := by
      dsimp [Q]
      apply Finset.sum_nonneg
      intro p _
      split_ifs
      · unfold minorHarperNearPairCost
        dsimp only
        positivity
      · unfold minorHarperFarPairCost
        dsimp only
        positivity
      · exact le_rfl
    let M₁ := K₁*y*P^2*H^(1-α)*(log (X:ℝ))^2
    let M₂ := K₂*U*P^2*H^(-α)*(log (X:ℝ))^2
    have hM₁ : 0≤M₁ := by dsimp [M₁]; positivity
    have hM₂ : 0≤M₂ := by dsimp [M₂]; positivity
    have hQup : Q j≤M₁+M₂ := by
      let F (p : ℕ) (hp : p∈saddlePrimes y) :=
        if |δ*(W:ℝ)|≤1 then minorHarperNearPairCost W j y δ a q p hq (mem_saddlePrimes.mp hp).1 ha
        else minorHarperFarPairCost W j y δ a q p hq (mem_saddlePrimes.mp hp).1 ha
      have hqH : (q:ℝ)≤2*H := by rw [← hHQ]; exact le_mul_of_one_le_right hq0.le hL1
      change (∑ p ∈ (saddlePrimes y).attach, if (2:ℝ)^j<(p.1:ℝ) then F p.1 p.2 else 0) ≤ _
      have h := minorHarper_separated_prime_sum_le (j:=j) hq hX2 hH1 hH' hqH hy.1 hy.2
        hU0.le (show 0≤α by linarith) hα1 (show 0≤D*A by positivity) hP hlog F
        (by
          intro p hp _
          obtain ⟨hp',hpy⟩ := mem_saddlePrimes.mp hp
          have h := hcost W hW2 a q p j δ A hq hp' ha hpy hj hA.le hsize hR
          change F p hp ≤ D*A*P^2*log (X:ℝ)*
            (((minorPhaseDen q p:ℝ)^(1-α))*(1+log (minorPhaseDen q p:ℝ))+
             U*(1/((q:ℝ)*L))^α*(if p∣q then (1:ℝ) else 1/(p:ℝ))) at h
          rwa [hHQ] at h)
      simpa only [M₁,M₂,K₁,K₂,mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using h
    rw [hUeq]
    refine (sqrt_le_sqrt (mul_le_mul (smoothCountReal_le_arg (by positivity)) hQup hQ (by positivity))).trans ?_
    have hS₁ := minorHarper_local_off_shell_sqrt_le hX1.le hP hy1 hH1
      (show H*y≤U from by
        rw [hUsource]
        nlinarith only [mul_le_mul_of_nonneg_right (show (1:ℝ)≤2^j by
          exact one_le_pow₀ (by norm_num)) (by positivity : 0≤2*H*y),
          mul_nonneg hH0.le hy0.le])
      (by positivity : 0≤Ψ) hB.le hK₁.le hE.le hα hα1 hcount hyα (le_rfl : M₁≤M₁)
    have hS₂ := minorHarper_local_zero_shell_sqrt_le hX1.le hP hy1 hU1 hH1
      (by positivity : 0≤Ψ) hB.le hK₂.le hE.le hα hα1 hU' hcount hyα (le_rfl : M₂≤M₂)
    have hsplit : √(2*U*(M₁+M₂))≤√(2*U*M₁)+√(2*U*M₂) := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity,?_⟩
      have h₁ := sq_sqrt (show 0≤2*U*M₁ by positivity)
      have h₂ := sq_sqrt (show 0≤2*U*M₂ by positivity)
      have hp := mul_nonneg (sqrt_nonneg (2*U*M₁)) (sqrt_nonneg (2*U*M₂))
      nlinarith only [h₁,h₂,hp]
    refine (hsplit.trans (add_le_add hS₁ hS₂)).trans ?_
    change C₁*Ψ*(log (X:ℝ))^2*H^(1-3*α/2)+C₂*Ψ*(log (X:ℝ))^3*H^(1-3*α/2) ≤ _
    have hℓ := pow_le_pow_right₀ hlog (by norm_num : 2≤3)
    calc
      _ ≤ C₁*Ψ*(log (X:ℝ))^3*H^(1-3*α/2)+C₂*Ψ*(log (X:ℝ))^3*H^(1-3*α/2) :=
        add_le_add_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hℓ (by positivity)) (by positivity)) _
      _ = _ := by dsimp [C₀]; ring
  have hlogy : log y≤(log (X:ℝ))^((1:ℝ)/2) := by
    change ‖(log (log (X:ℝ)))^(1:ℝ)‖ ≤
      (1/(κ:ℝ))*‖(log (X:ℝ))^((1:ℝ)/2)‖ at hJlog
    rw [rpow_one,Real.norm_of_nonneg (log_nonneg hlog),
      Real.norm_of_nonneg (rpow_nonneg (by linarith) _)] at hJlog
    have hh := mul_le_mul_of_nonneg_left hJlog hk0.le
    rw [←mul_assoc,mul_one_div,div_self hk0.ne',one_mul] at hh
    unfold y saddleCutoff
    rwa [Real.log_pow]
  have hloghalf : 1≤(log (X:ℝ))^((1:ℝ)/2) := one_le_rpow hlog (by norm_num)
  have hJy : (J:ℝ)≤(1/log 2+1)*(log (X:ℝ))^((1:ℝ)/2) := by
    have hℓy := hlogy
    have hf := Nat.floor_le (div_nonneg (log_nonneg hy1) hℓ.le)
    have hJ' : (J:ℝ)≤log y/log 2+1 := by
      dsimp [J]
      exact_mod_cast add_le_add_left hf (1:ℝ)
    have h := div_le_div_of_nonneg_right hℓy hℓ.le
    exact (hJ'.trans (add_le_add h hloghalf)).trans_eq (by ring)
  have hTtot : (∑ j ∈ range J, √(friableCountReal (2*((2:ℝ)^j*T)) y*Q j)) ≤
      ((1/log 2+1)*C₀)*Ψ*(log (X:ℝ))^((7:ℝ)/2)*H^(1-3*α/2) := by
    calc
      _ ≤ ∑ _j ∈ range J, C₀*Ψ*(log (X:ℝ))^3*H^(1-3*α/2) := Finset.sum_le_sum hshell
      _ ≤ ((1/log 2+1)*(log (X:ℝ))^((1:ℝ)/2))*(C₀*Ψ*(log (X:ℝ))^3*H^(1-3*α/2)) := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
        exact mul_le_mul_of_nonneg_right hJy (by positivity)
      _ = _ := by
        have he : (log (X:ℝ))^((1:ℝ)/2)*(log (X:ℝ))^3=(log (X:ℝ))^((7:ℝ)/2) := by
          rw [←rpow_natCast,←rpow_add (by linarith : 0<log (X:ℝ))]
          norm_num
        rw [←he]
        ring
  refine hwave.trans ?_
  change _ ≤ C*Ψ*(log (X:ℝ))^((7:ℝ)/2)*H^(1-3*α/2)
  have hh : B*Ψ*H^(1-3*α/2) ≤ B*Ψ*(log (X:ℝ))^((7:ℝ)/2)*H^(1-3*α/2) := by
    have hg := one_le_rpow hlog (by norm_num : (0:ℝ)≤7/2)
    nlinarith only [mul_le_mul_of_nonneg_left hg
      (by positivity : 0≤B*Ψ*H^(1-3*α/2))]
  exact (add_le_add (hlow.trans hh) hTtot).trans_eq (by dsimp [C]; ring)

end
end Patience.Sharp
