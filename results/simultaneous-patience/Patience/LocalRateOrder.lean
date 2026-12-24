module
public import Patience.LocalRateBounds
public import Patience.OrdersGreedyDensity

/-! # Choosing a dense order throughout the range of effective dimensions -/
open Filter Real
open scoped Topology
namespace Patience.TourLimit
noncomputable section

/-- Choose the actual sign table near sqrt(d) and measure the lost dimensions
at log(2N) throughout sqrt(N) ≤ d ≤ N. -/
public theorem candidate_local (A : ℕ) : ∃ K : ℝ, 0<K ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ N : ℕ,
    d≤N → N≤d^2 → ∃ r : ℕ, Orders.Available r ∧ 4≤r ∧ r^2+r+3≤d ∧ (r:ℝ)≤√(d:ℝ) ∧
      √(d:ℝ)*(√(d:ℝ)-r+1) ≤ 4*√(N:ℝ)+K*N/(Real.log (2*N))^(A+1) := by
  obtain ⟨C,hC,hav⟩ := Orders.eventually_available A
  let B := A+1
  refine ⟨C*9^B,by positivity,?_⟩
  have hR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_room
  have hlog := Real.tendsto_log_atTop.comp hR
  have hD : ∀ᶠ d : ℕ in atTop, 256≤d ∧ 8≤room d ∧ 1 ≤ Real.log (room d) ∧
      2*C ≤ Real.log (room d) ∧ ∃ r, Orders.Available r ∧ r≤room d ∧
        ((room d:ℕ):ℝ)-r ≤ C*room d/(Real.log (room d))^B := by
    filter_upwards [eventually_ge_atTop 256,tendsto_room.eventually_ge_atTop 8,hlog.eventually_ge_atTop 1,
      hlog.eventually_ge_atTop (2*C),tendsto_room.eventually hav] with d hd hr hL hLC hh
    exact ⟨hd,hr,hL,hLC,hh⟩
  obtain ⟨d₀,hAll⟩ := eventually_atTop.mp hD
  refine ⟨d₀,?_⟩
  intro d hd N hdN hNd
  obtain ⟨hd256,hr8,hL,hLC,r,ha,hr,hgap⟩ := hAll d hd
  let R : ℝ := room d
  let x := √(d:ℝ)
  have hR8 : 8 ≤ R := by dsimp [R]; exact_mod_cast hr8
  have hR0 : 0<R := by linarith
  have hL0 : 0<Real.log R := zero_lt_one.trans_le hL
  have hpL : 2*C ≤ (Real.log R)^B := hLC.trans (le_self_pow₀ hL (Nat.succ_ne_zero _))
  have hpL0 : 0 < (Real.log R)^B := pow_pos hL0 _
  have hgap2 : C*R/(Real.log R)^B ≤ R/2 := (div_le_iff₀ hpL0).2 (by nlinarith [mul_le_mul_of_nonneg_left hpL hR0.le])
  have h4 : 4≤r := by change R-(r:ℝ) ≤ C*R/(Real.log R)^B at hgap; exact_mod_cast (by linarith [hgap.trans hgap2] : 4 ≤ (r:ℝ))
  obtain ⟨_,hroom,hRx,hxR⟩ := room_bounds (n := d) (by omega)
  change R≤x at hRx
  change x≤R+3 at hxR
  have hx0 : 0<x := hR0.trans_le hRx
  have hdx : x^2=(d:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hrR : (r:ℝ) ≤ R := by dsimp [R]; exact_mod_cast hr
  have hx2 : x ≤ R^2 := by nlinarith
  have hdR : (d:ℝ) ≤ R^4 := by nlinarith only [pow_le_pow_left₀ hx0.le hx2 2,hdx]
  have hNR : (N:ℝ) ≤ R^8 := by
    have hh : (N:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hNd
    nlinarith only [hh,pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) d) hdR 2]
  have h2R : 2*(N:ℝ) ≤ R^9 := by
    rw [pow_succ]; exact mul_le_mul (by linarith : (2:ℝ)≤R) hNR (Nat.cast_nonneg _) hR0.le |>.trans_eq (mul_comm ..)
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hLN : Real.log (2*N) ≤ 9*Real.log R := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (mul_pos (by norm_num) hNp) h2R
  have hh256 : 256≤(N:ℝ) := by exact_mod_cast (hd256.trans hdN)
  have hLN0 := Real.log_pos (show 1<2*(N:ℝ) by linarith)
  have hbudget : C*(d:ℝ)/(Real.log R)^B ≤ C*9^B*N/(Real.log (2*N))^B := by
    rw [div_le_div_iff₀ hpL0 (pow_pos hLN0 _)]
    have hm := pow_le_pow_left₀ hLN0.le hLN B
    rw [mul_pow] at hm
    have hdN' : (d:ℝ)≤N := by exact_mod_cast hdN
    calc _ ≤ (C*N)*(9^B*(Real.log R)^B) := mul_le_mul (mul_le_mul_of_nonneg_left hdN' hC.le)
                      hm (pow_nonneg hLN0.le _) (mul_nonneg hC.le hNp.le)
         _ = _ := by ring
  have hxN : x ≤ √(N:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hdN)
  have hxgap : x-(r:ℝ)+1 ≤ 4 + C*R/(Real.log R)^B := by change R-(r:ℝ) ≤ _ at hgap; linarith
  refine ⟨r,ha,h4,(Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left hr _) hr) 3).trans hroom,
      hrR.trans hRx,?_⟩
  change x*(x-r+1) ≤ 4*√(N:ℝ)+_
  calc _ ≤ x*(4+C*R/(Real.log R)^B) := mul_le_mul_of_nonneg_left hxgap hx0.le
       _ ≤ 4*x + C*(d:ℝ)/(Real.log R)^B := by
         rw [←hdx,mul_add];
         have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRx hx0.le) hC.le) hpL0.le
         linarith only [show x*(C*R/(Real.log R)^B) ≤ C*x^2/(Real.log R)^B from by convert hh using 1 <;> ring]
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hxN (by norm_num)) hbudget

end
end Patience.TourLimit
