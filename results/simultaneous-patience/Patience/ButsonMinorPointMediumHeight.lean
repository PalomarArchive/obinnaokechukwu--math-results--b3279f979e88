module
public import Patience.ButsonMinorPointShellScalar
public import Patience.ButsonMinorPointBranches

/-! # Degree-one Harper medium-height saving at fixed cutoff
All true Ψ scale comparisons are supplied by the proved restricted
HT estimate, including smaller local queries through the dBT
transfer. This is a medium-height estimate, not the broad or
log-small branches of Drappeau–Shao Proposition 5.1. -/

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
/-- Actual medium-height wave estimate with an explicit harmless
polylog factor and height saving H^(−1/4). -/
theorem smoothCircleWave_mediumHeight_polylog {κ : ℕ} (hκ : 8≤κ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      let y := saddleCutoff κ X
      ∀ (a q : ℕ) (δ : ℝ), 0<q → a.Coprime q →
        let H := (q:ℝ)*(1+|δ*(X:ℝ)|)
        H≤2*(X:ℝ)^((1:ℝ)/10) →
        ‖smoothCircleWave X y ((a:ℝ)/(q:ℝ)+δ)‖ ≤
          C*((friables X y).card:ℝ)*y^3*(log (X:ℝ))^2*H^(-(1:ℝ)/4) := by
  obtain ⟨A,hA,hlocal⟩ := minorTrueRatioAt_polylog_actual hκ
  obtain ⟨B,hB,hglobal⟩ := minorTrueRatio_original_polylog_actual hκ
  obtain ⟨D,hD,hcost⟩ := minorHarper_pairCost_of_true_local_ratio hκ
  let K := D*A*(3/log 2+2)
  let C₀ := 2*√(2*K)*B
  let C := B+(1/log 2+1)*C₀
  have hℓ : 0<log (2:ℝ) := log_pos (by norm_num)
  have hK : 0<K := by dsimp [K]; positivity
  have hC₀ : 0<C₀ := by dsimp [C₀]; positivity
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
  filter_upwards [hlocal,hglobal,hcost,minorHarper_true_anchor_window hk,
    minorHarperHeight_size_eventually (by omega : 3≤κ),
    smoothSaddle_eventually_lower_test hk (by norm_num : (0:ℝ)<5/6) haL,
    saddleCutoff_admissible hk,hlN.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ),
    minorLocalSaddle_range_polylog hk (show (0:ℝ)<1/2 by norm_num)
      (show (0:ℝ)<5/6 by norm_num) haL] with
    X hlocal hglobal hcost hwindow hheight hα0 hy hlog hX hαRange
  dsimp only
  intro a q δ hq ha hHup
  let y := saddleCutoff κ X
  let α := smoothSaddle X y
  let H := (q:ℝ)*(1+|δ*(X:ℝ)|)
  let L := 2*(1+|δ*(X:ℝ)|)
  let T := (q:ℝ)*L*y
  let J := ⌊log y/log 2⌋₊+1
  let B₀ := (X:ℝ)/((q:ℝ)*L)
  let Ψ := ((friables X y).card:ℝ)
  have hX2 : (2:ℝ)≤X := by exact_mod_cast hX
  have hX0 : (0:ℝ)<X := by linarith
  have hX1 : (1:ℝ)<X := by linarith
  have hy1 : (1:ℝ)≤y := by linarith [hy.1]
  have hy0 := zero_lt_one.trans_le hy1
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hL : (2:ℝ)≤L := by dsimp [L]; linarith [abs_nonneg (δ*(X:ℝ))]
  have hL1 : (1:ℝ)≤L := (by norm_num : (1:ℝ)≤2).trans hL
  have hL0 : 0<L := (by norm_num : (0:ℝ)<2).trans_le hL
  have hHQ : (q:ℝ)*L=2*H := by dsimp [L,H]; ring
  have hH1 : (1:ℝ)≤H := by
    dsimp [H]
    exact le_mul_of_one_le_left (by positivity) hq1
      |>.trans' (by linarith [abs_nonneg (δ*(X:ℝ))])
  have hH0 := zero_lt_one.trans_le hH1
  have hHsize := hheight.2.2 H hH0.le hHup
  have hsize : (q:ℝ)^2*L^2*y^3≤X := by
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
      _ ≤ X := hsize
  have hH' : 2*H≤X := by
    have h1 : (1:ℝ)≤y^3 := one_le_pow₀ hy1
    have h2 : 2*H≤(q:ℝ)^2*L^2*y^3 := by
      rw [← mul_pow,hHQ]
      nlinarith only [hH1,mul_le_mul_of_nonneg_left h1 (by positivity : 0≤(2*H)^2)]
    exact h2.trans hsize
  have hα : (5:ℝ)/6≤α := hα0
  have hα1 : α≤1 :=
    (hαRange X ((rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (1:ℝ)/2≤1)).trans_eq
      (rpow_one _)) le_rfl).2
  -- The attached proof of prime membership is encoded directly in
  -- the inner finset sum, so unsupported primes stay at zero.
  let Q (j : ℕ) : ℝ := ∑ p ∈ (saddlePrimes y).attach,
    if (2:ℝ)^j<(p.1:ℝ) then
      if |δ*(X:ℝ)|≤1 then minorHarperNearPairCost X j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha
      else minorHarperFarPairCost X j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha
    else 0
  have hwave : ‖smoothCircleWave X y ((a:ℝ)/(q:ℝ)+δ)‖ ≤
      ((friables X y).filter (fun z : ℕ => (z:ℝ)<B₀)).card +
        ∑ j ∈ range J, √(friableCountReal (2*((2:ℝ)^j*T)) y*Q j) := by
    by_cases hn : |δ*(X:ℝ)|≤1
    · simpa only [Q,ite_eq_left hn] using smoothCircleWave_le_harper_near_ap_prime_mask X hq ha hy1 hT hTB
    · have hd : δ≠0 := by intro he; norm_num [he] at hn
      simpa only [Q,ite_eq_right hn] using smoothCircleWave_le_harper_far_ap_prime_mask X hq ha hy1 hd
        (show 0<X by omega) hT hTB
  have hlow : (((friables X y).filter (fun z : ℕ => (z:ℝ)<B₀)).card:ℝ)≤B*Ψ*H^(-(1:ℝ)/4) := by
    have hB₀ : 0<B₀ := by dsimp [B₀]; positivity
    have hB₀X : B₀≤(X:ℝ) := div_le_self hX0.le hqL1
    have hinit := hglobal B₀ hB₀ (by simpa using hB₀X)
    refine (minorHarper_discarded_le_of_scale X q hq hL0 (by omega) hinit).trans ?_
    have he : 1/((q:ℝ)*L)≤1/H := one_div_le_one_div_of_le hH0 (by rw [hHQ]; linarith)
    have h := rpow_le_rpow (show 0≤1/((q:ℝ)*L) by positivity) he
      (show 0≤α by linarith)
    have he : (1/H)^α=H^(-α) := by rw [one_div,inv_rpow hH0.le,← rpow_neg hH0.le]
    rw [he] at h
    exact mul_le_mul_of_nonneg_left (h.trans
      (rpow_le_rpow_of_exponent_le hH1 (by linarith))) (by positivity)
  have hshell (j : ℕ) (hj : j∈range J) : √(friableCountReal (2*((2:ℝ)^j*T)) y*Q j)≤
      C₀*Ψ*y^3*log (X:ℝ)*H^(-(1:ℝ)/4) := by
    let U := (2:ℝ)^j*(q:ℝ)*L*y
    let Y := ⌊(X:ℝ)/U⌋₊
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
      exact hwindow H j hH1 hHup hj
    obtain ⟨hY,hY16⟩ := hwin
    have hR := hlocal Y hY hY16
    have hY0 : (0:ℝ)<Y := (rpow_pos_of_pos hX0 _).trans_le hY
    have hYX : (Y:ℝ)≤X := by linarith
    have hYY : (Y:ℝ)≤(X:ℝ)/U := Nat.floor_le (by positivity)
    have hP : 0≤P := by dsimp [P]; positivity
    have hcount : P≤B*Ψ*(1/U)^α := by
      have h := hglobal (Y:ℝ) hY0 (by simpa using hYX)
      rw [Nat.floor_natCast] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply rpow_le_rpow (by positivity) _ (by linarith)
      exact (div_le_div_of_nonneg_right hYY hX0.le).trans_eq (by field_simp)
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
    have hQup : Q j≤K*y*U*P^2*H^(-α)*(log (X:ℝ))^2 := by
      have hpc (p : { p // p∈saddlePrimes y }) :
          (if (2:ℝ)^j<(p.1:ℝ) then
            if |δ*(X:ℝ)|≤1 then minorHarperNearPairCost X j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha
            else minorHarperFarPairCost X j y δ a q p.1 hq (mem_saddlePrimes.mp p.2).1 ha
           else 0) ≤ K*U*P^2*H^(-α)*(log (X:ℝ))^2 := by
        by_cases hc : (2:ℝ)^j<(p.1:ℝ)
        · rw [ite_eq_left hc]
          obtain ⟨hp,hpy⟩ := mem_saddlePrimes.mp p.2
          have h := hcost a q p j δ A hq hp ha hpy hj hA.le hsize hR
          let r := minorPhaseDen q p
          have hr := (minorPhase_reduce hq hp ha 0).1
          have hrq := (minorPhase_reduce hq hp ha 0).2.1
          let w : ℝ := if (p:ℕ)∣q then 1 else 1/(p:ℝ)
          have hw0 : 0≤w := by dsimp [w]; split_ifs <;> positivity
          have hw : w≤1 := by
            dsimp [w]
            split_ifs
            · exact le_rfl
            · exact (div_le_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hp.pos)
          have hcoeff := minorHarper_pair_coeff_le hq hr hrq hL1 hH1 hHQ hUH
            (show 0≤α by linarith) hα1 hw0 hw
          have hqH : (q:ℝ)≤2*H := by rw [← hHQ]; exact le_mul_of_one_le_right hq0.le hL1
          have hlg := minorHarper_height_log_le hX2 hq hH' hqH
          change _ ≤ D*A*P^2*log (X:ℝ)*
            ((r:ℝ)^(1-α)*(1+log (r:ℝ)) + U*(1/((q:ℝ)*L))^α*w) at h
          calc
            _ ≤ _ := h
            _ ≤ (D*A*P^2*log (X:ℝ))*((U*H^(-α))*(3+2*log (q:ℝ))) :=
              mul_le_mul_of_nonneg_left hcoeff (by positivity)
            _ ≤ (D*A*P^2*log (X:ℝ))*((U*H^(-α))*((3/log 2+2)*log (X:ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlg (by positivity)) (by positivity)
            _ = _ := by dsimp [K]; ring
        · rw [ite_eq_right hc]
          positivity
      have hcard : ((saddlePrimes y).card:ℝ)≤y := by
        refine (Nat.cast_le.mpr (show (saddlePrimes y).card≤⌊y⌋₊ by
          rw [← show (Icc 1 ⌊y⌋₊).card=⌊y⌋₊ by simp [Nat.card_Icc]]
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hq,hpy⟩ := mem_saddlePrimes.mp hp
          exact Finset.mem_Icc.mpr ⟨hq.pos,Nat.le_floor hpy⟩)).trans (Nat.floor_le hy0.le)
      calc
        _ ≤ ∑ _p ∈ (saddlePrimes y).attach, K*U*P^2*H^(-α)*(log (X:ℝ))^2 :=
          Finset.sum_le_sum (fun p _ => hpc p)
        _ = ((saddlePrimes y).card:ℝ)*(K*U*P^2*H^(-α)*(log (X:ℝ))^2) := by simp
        _ ≤ y*(K*U*P^2*H^(-α)*(log (X:ℝ))^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    rw [hUeq]
    refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_right (smoothCountReal_le_arg (by positivity)) hQ)).trans ?_
    exact minorHarper_shell_sqrt_le hX1.le hP hy1 hU1 hH1 (by positivity)
      hB.le hK.le hQ hα hU' hcount hQup
  have hJy : (J:ℝ)≤(1/log 2+1)*log (X:ℝ) := by
    have hℓy := log_le_log hy0 hy.2
    have hf := Nat.floor_le (div_nonneg (log_nonneg hy1) hℓ.le)
    have hJ' : (J:ℝ)≤log y/log 2+1 := by
      dsimp [J]
      exact_mod_cast add_le_add_left hf (1:ℝ)
    have h := div_le_div_of_nonneg_right hℓy hℓ.le
    exact (hJ'.trans (add_le_add h hlog)).trans_eq (by ring)
  have hTtot : (∑ j ∈ range J, √(friableCountReal (2*((2:ℝ)^j*T)) y*Q j)) ≤
      ((1/log 2+1)*C₀)*Ψ*y^3*(log (X:ℝ))^2*H^(-(1:ℝ)/4) := by
    calc
      _ ≤ ∑ _j ∈ range J, C₀*Ψ*y^3*log (X:ℝ)*H^(-(1:ℝ)/4) := Finset.sum_le_sum hshell
      _ ≤ ((1/log 2+1)*log (X:ℝ))*(C₀*Ψ*y^3*log (X:ℝ)*H^(-(1:ℝ)/4)) := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
        exact mul_le_mul_of_nonneg_right hJy (by positivity)
      _ = _ := by ring
  refine hwave.trans ?_
  change _ ≤ C*Ψ*y^3*(log (X:ℝ))^2*H^(-(1:ℝ)/4)
  have hh : B*Ψ*H^(-(1:ℝ)/4) ≤ B*Ψ*y^3*(log (X:ℝ))^2*H^(-(1:ℝ)/4) := by
    have hy3 := one_le_pow₀ hy1 (n:=3)
    have hg := one_le_pow₀ hlog (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_left
      (show (1:ℝ)≤y^3*(log (X:ℝ))^2 from (le_mul_of_one_le_right
        (show 0≤y^3 by positivity) hg).trans' hy3)
      (by positivity : 0≤B*Ψ*H^(-(1:ℝ)/4))]
  exact (add_le_add (hlow.trans hh) hTtot).trans_eq (by dsimp [C]; ring)

end
end Patience.Sharp
