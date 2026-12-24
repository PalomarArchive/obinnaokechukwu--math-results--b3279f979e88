module
public import Patience.EqualizerApplicationLog
public import Patience.SharpRate
public import Patience.PrescribedLocalRate
/-! # The two binary bimatrix extrema, with explicit existence scope -/
open Real Filter
open scoped Topology
namespace Patience.Bimatrix

/-- General finite binary Nash existence is a separate theorem. The upper
and lower estimates here do not use an empty-infimum convention. -/
@[expose] public def BinaryNashExistence : Prop := ∀ n : ℕ, 0<n →
  ∀ A B : Grid 1 n n, ∃ x y,Nash (gridPayoff A) (gridPayoff B) x y

public theorem unrestricted_family (existence : BinaryNashExistence) (n : ℕ) (hn : 0<n) :
    family false n=Finset.univ := by
  classical
  ext p; simp only [family,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  exact ⟨existence n hn p.1 p.2,by simp⟩

public theorem full_family (n : ℕ) (A B : Grid 1 n n) :
    (A,B)∈family true n ↔ special (gridPayoff A) (gridPayoff B) := by
  classical
  simp only [family,Finset.mem_filter,Finset.mem_univ,true_and,eligible,true_implies]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,y,hxy,_,_⟩ := h.1
  exact ⟨x,y,(hxy x y).mpr ⟨rfl,rfl⟩⟩

/-- Squared-logarithmic precision for the genuine unique-full nonconstant
class and for all binary games with a Nash equilibrium. -/
public theorem sharp_logarithmic_law (orders : Sharp.ShortOrders) (primitive : Sharp.PrimitiveInput) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ u : Bool,
      |log (extremum u N)-Upper.phi 1 N|≤K*(log (2*(N:ℝ)))^2 := by
  obtain ⟨K,hK,H⟩ := prescribed_rank_sharp_of_inputs orders primitive (C:=1) zero_lt_one
  refine ⟨K+11,by linarith,?_⟩
  have hL := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    (by norm_num : (0:ℝ)<2))).eventually_ge_atTop 1
  filter_upwards [(tendsto_sub_atTop_nat 2).eventually H,eventually_ge_atTop (4:ℕ),hL] with N h hn hL u
  let n := N-2
  have hn2 : 2≤n := by dsimp [n]; omega
  have hN : n+2=N := by dsimp [n]; omega
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hh := (h 1 1 n n (min_self _) (by decide) (by simpa using hn1) (by decide) (by omega)).2
  have hl : log (2*(n:ℝ))≤log (2*(N:ℝ)) := log_le_log (by linarith)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show n≤N by omega) : (n:ℝ)≤N) (by norm_num))
  have hln : 0≤log (2*(n:ℝ)) := log_nonneg (by linarith)
  simp only [Nat.cast_one] at hh
  have hh' := (abs_le.mp hh).1
  have hh'' : Upper.phi 1 (n-1)-log (U 1 1 n) ≤ K*log (2*(n:ℝ))^2 := by
    change -(K*log (2*(n:ℝ))^2) ≤ log (U 1 1 n)-Upper.phi 1 (n-1) at hh'; linarith
  have hs := transfer_log hn2 u _ (by positivity) hh''
  dsimp only at hs; rw [hN] at hs
  change 1≤log (2*(N:ℝ)) at hL
  have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hln hl 2) hK.le
  nlinarith only [hs,hs',mul_nonneg (by linarith : 0≤log (2*(N:ℝ))-1) (by linarith : 0≤log (2*(N:ℝ))+1),
    mul_nonneg (by linarith : 0≤log (2*(N:ℝ))-1) (by linarith : 0≤log (2*(N:ℝ)))]

/-- The explicit-order lower construction already gives savings by every
fixed power of log independently of either sharp-rate premise. -/
public theorem local_logarithmic_law (a : ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ u : Bool,
      |log (extremum u N)-Upper.phi 1 N|≤K*N/(log (2*(N:ℝ)))^a := by
  obtain ⟨K,hK,H⟩ := prescribed_rank_local_rate a (C:=1) zero_lt_one
  refine ⟨K*2^a+22,by positivity,?_⟩
  have hL := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    (by norm_num : (0:ℝ)<2))).eventually_ge_atTop 1
  filter_upwards [(tendsto_sub_atTop_nat 2).eventually H,eventually_ge_atTop (4:ℕ),hL,
    TourLimit.eventually_logpow_le (a+1)] with N h hn hL hpow u
  let n := N-2
  have hn2 : 2≤n := by dsimp [n]; omega
  have hN : n+2=N := by dsimp [n]; omega
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hN' : (n:ℝ)+2=N := by exact_mod_cast hN
  let L := log (2*(N:ℝ))
  let l := log (2*(n:ℝ))
  have hl : 0<l := log_pos (by linarith)
  have hL1 : 1≤L := hL
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  have hn2r : 2≤(n:ℝ) := by exact_mod_cast hn2
  have hcomp : L≤2*l := by
    have hh := log_le_log (by linarith : 0<2*(N:ℝ)) (by nlinarith [sq_nonneg ((n:ℝ)-1)] : 2*(N:ℝ)≤(2*(n:ℝ))^2)
    simpa [L,l,log_pow] using hh
  have hfrac : K*(n:ℝ)/l^a≤K*2^a*N/L^a := by
    rw [div_le_div_iff₀ (pow_pos hl a) (pow_pos hL0 a)]
    have hp := pow_le_pow_left₀ hL0.le hcomp a
    rw [mul_pow] at hp
    calc _ ≤ K*(N:ℝ)*(2^a*l^a) := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK.le)
                                              hp (pow_nonneg hL0.le _) (by positivity)
         _ = _ := by ring
  have hh := (h 1 1 n n (min_self _) (by decide) (by simpa using hn1) (by decide) (by omega)).2
  simp only [Nat.cast_one] at hh
  have hh' := (abs_le.mp hh).1
  have hh'' : Upper.phi 1 (n-1)-log (U 1 1 n) ≤ K*n/l^a := by
    change -(K*n/l^a) ≤ log (U 1 1 n)-Upper.phi 1 (n-1) at hh'; linarith
  have hs := transfer_log hn2 u _ (by positivity) hh''
  dsimp only at hs; rw [hN] at hs
  change _ ≤ K*n/l^a+8*L+3 at hs
  have hloss : L≤2*N/L^a := by
    rw [le_div_iff₀ (pow_pos hL0 _),←pow_succ']
    exact hpow.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [sq_nonneg ((N:ℝ)-1)]⟩) (by norm_num))
  calc _ ≤ K*n/l^a+8*L+3 := hs
       _ ≤ K*2^a*N/L^a+11*(2*N/L^a) := by linarith
       _ = _ := by ring
end Patience.Bimatrix
