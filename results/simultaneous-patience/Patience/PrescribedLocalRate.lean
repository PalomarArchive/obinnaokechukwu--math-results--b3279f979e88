module
public import Patience.LocalRateOrder

/-! # Uniform prescribed-rank estimate from the explicit tour construction -/
open Filter Real
open scoped Topology
namespace Patience
noncomputable section

/-- For every logarithmic saving exponent and fixed polynomial payoff growth
bound, a single constant and onset work for all ranks and rectangle shapes.
The inequalities are for the actual finite matrix-game extrema. -/
public theorem prescribed_rank_local_rate (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q k m n : ℕ, min m n=N → 0<q →
      (q:ℝ)≤(N:ℝ)^C → 0<k → k≤N →
      |Real.log (P q k m n)-Upper.phi q (N-k)| ≤ K*N/(Real.log (2*N))^A ∧
      |Real.log (U q k N)-Upper.phi q (N-k)| ≤ K*N/(Real.log (2*N))^A := by
  obtain ⟨D,hD,d₀,hord⟩ := TourLimit.candidate_local A
  let K := (32+3*D)*(C+2)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  have hNinf := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hLinf := Real.tendsto_log_atTop.comp hNinf
  filter_upwards [eventually_ge_atTop (max 16 (d₀^2)),TourLimit.eventually_logpow_le (A+1),
      hLinf.eventually_ge_atTop 1] with N hN hlogN hL q k m n heq hq hpoly hk hkN
  have hN16 : 16 ≤ N := (le_max_left ..).trans hN
  have hd₀ : d₀^2 ≤ N := (le_max_right ..).trans hN
  have hNm : N≤m := heq ▸ min_le_left m n
  have hNn : N≤n := heq ▸ min_le_right m n
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero N := ⟨by omega⟩
  let d := N-k
  let L := Real.log (2*(N:ℝ))
  let W := (N:ℝ)/L^A
  let M := (C+2)*L
  let Z := min (P q k m n) (U q k N)
  have hL1 : 1≤L := hL
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  have hW : 0≤W := by dsimp [W]; positivity
  have hM : 1≤M := by dsimp [M]; nlinarith [mul_pos hC hL0]
  have hpZ : (N:ℝ) ≤ Z := le_min (heq ▸ min_order_le_P_rect hq hk (heq ▸ hkN)) (order_le_U hq hk hkN)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<(N:ℝ) := zero_lt_one.trans_le hN1
  have hZ1 : 1≤Z := hN1.trans hpZ
  have hZpos : 0<Z := zero_lt_one.trans_le hZ1
  have hLogZ := Real.log_nonneg hZ1
  have hbase : Real.log ((q:ℝ)*√(d:ℝ)/2) ≤ M :=
    (TourLimit.log_base_le (by omega : 2≤N) (Nat.sub_le _ _) hq hC.le hpoly).trans
     (by dsimp [M,L]; nlinarith)
  have hS1 : 1≤√(N:ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hSL : √(N:ℝ)*L ≤ 2*W := by
    change _ ≤ 2*((N:ℝ)/L^A)
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos hL0 _)]
    change L^(A+1) ≤ 2*√(N:ℝ) at hlogN
    calc _ = √(N:ℝ)*L^(A+1) := by ring
         _ ≤ √(N:ℝ)*(2*√(N:ℝ)) := mul_le_mul_of_nonneg_left hlogN (Real.sqrt_nonneg _)
         _ = 2*N := by nlinarith only [Real.sq_sqrt hn0.le]
  have hLo : Upper.phi q d - Real.log Z ≤ K*W := by
    by_cases hd : √(N:ℝ) ≤ (d:ℝ)
    · have hNd : N ≤ d^2 := by
        exact_mod_cast (Real.sqrt_le_iff.mp hd).2
      have hd' : d₀ ≤ d := by nlinarith [hd₀.trans hNd]
      obtain ⟨r,ha,h4,hfit,hr,hgap⟩ := hord d hd' N (Nat.sub_le _ _) hNd
      cases k with
      | zero => omega
      | succ t =>
        have hroom : r^2+r+t+3 ≤ N := by dsimp [d] at hfit; omega
        obtain ⟨hu,hp⟩ := tour_lower_U_P h4 ha hq hroom hNm hNn
        have hloss := TourLimit.finite_log_loss h4 hq hr hM hbase (le_min hp hu)
        change Upper.phi q d - Real.log Z ≤ _ at hloss
        change √(d:ℝ)*(√(d:ℝ)-r+1) ≤ 4*√(N:ℝ)+D*N/L^(A+1) at hgap
        apply hloss.trans
        calc _ = 3*(√(d:ℝ)*(√(d:ℝ)-r+1))*M := by ring
             _ ≤ 3*(4*√(N:ℝ)+D*N/L^(A+1))*M := by gcongr
             _ = 12*(C+2)*(√(N:ℝ)*L) + 3*D*(C+2)*W := by dsimp [M,W]; rw [pow_succ]; field_simp; ring
             _ ≤ 12*(C+2)*(2*W) + 3*D*(C+2)*W := by gcongr
             _ ≤ K*W := by dsimp [K]; nlinarith [mul_nonneg hC.le hW]
    · have hsm : (d:ℝ) ≤ √(N:ℝ) := (lt_of_not_ge hd).le
      calc Upper.phi q d - Real.log Z ≤ (d:ℝ)*M := by unfold Upper.phi; linarith [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) d)]
           _ ≤ √(N:ℝ)*M := mul_le_mul_of_nonneg_right hsm (zero_le_one.trans hM)
           _ = (C+2)*(√(N:ℝ)*L) := by dsimp [M]; ring
           _ ≤ (C+2)*(2*W) := mul_le_mul_of_nonneg_left hSL (by linarith)
           _ = ((C+2)*2)*W := by ring
           _ ≤ K*W := mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [mul_nonneg hD.le hC.le]) hW
  have hMax : 4*L ≤ K*W := by
    have h1 := mul_le_mul_of_nonneg_right hS1 hL0.le
    have hK8 : 8≤K := by dsimp [K]; nlinarith [mul_nonneg hD.le hC.le]
    linarith [mul_le_mul_of_nonneg_right hK8 hW]
  have gP : Real.log Z ≤ Real.log (P q k m n) := Real.log_le_log hZpos (min_le_left _ _)
  have gU : Real.log Z ≤ Real.log (U q k N) := Real.log_le_log hZpos (min_le_right _ _)
  cases k with
  | zero => omega
  | succ t =>
    have hp := Upper.log_P_le_phi q t m n hq (heq ▸ hkN)
    rw [heq] at hp
    have hu := Upper.log_U_le_phi q t N hq hkN
    change Real.log _ ≤ Upper.phi q d+4*L at hp hu
    change |Real.log (P _ _ _ _)-Upper.phi q d| ≤ _ ∧ |Real.log (U _ _ _)-Upper.phi q d| ≤ _
    have he : K*N/(Real.log (2*N))^A = K*W := by dsimp [W,L]; ring
    rw [he,abs_le,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end
end Patience
