module
public import Patience.SharpDyadicOrder
public import Patience.PrimitiveExistence
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The unconditional squared-logarithmic law on the source's dyadic sequence -/

@[expose] public section
namespace Patience.Sharp
open Filter Real
open scoped Topology
noncomputable section

private theorem eventual_linear_le_two_pow (c : ℕ) :
    ∀ᶠ a : ℕ in atTop, c*(a+1) ≤ 2^a := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ)<2 by norm_num)
  have htc : Tendsto (fun a : ℕ => (a:ℝ)/(2:ℝ)^a * (2*(c:ℝ))) atTop (𝓝 0) := by
    simpa using ht.mul_const (2*(c:ℝ))
  filter_upwards [htc.eventually_lt_const (show (0:ℝ)<1 by norm_num),
    eventually_ge_atTop (1:ℕ)] with a ha ha1
  have hp : 0 < (2:ℝ)^a := by positivity
  have hb : (a:ℝ)*(2*(c:ℝ)) ≤ (2:ℝ)^a := by
    rw [← one_mul ((2:ℝ)^a), ← div_le_iff₀ hp, mul_div_right_comm]
    exact ha.le
  have hca : c*(a+1) ≤ a*(2*c) := by have := Nat.mul_le_mul_left c (show a+1 ≤ 2*a by omega); nlinarith
  exact hca.trans (by exact_mod_cast hb)

private theorem phi_mono_from_four {q b d : ℕ} (hq : 0 < q) (hb : 4 ≤ b) (hd : b ≤ d) :
    Upper.phi q b ≤ Upper.phi q d := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hb' : (4:ℝ) ≤ b := by exact_mod_cast hb
  have hs : 2 ≤ √(b:ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs' : √(b:ℝ) ≤ √(d:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hbase : 1 ≤ (q:ℝ)*√(b:ℝ)/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hq' (Real.sqrt_nonneg (b:ℝ))]
  unfold Upper.phi
  apply mul_le_mul (by exact_mod_cast hd)
  · exact Real.log_le_log (zero_lt_one.trans_le hbase) (by gcongr)
  · exact Real.log_nonneg hbase
  · positivity

/-- §6.1's exact size sequence, for every fixed polynomial alphabet bound.
It requires no short-Hadamard-order or ternary-friability hypothesis. -/
theorem dyadic_sharp_rank_one {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ a : ℕ in atTop,
      let N := dyadicSize ⌈C⌉₊ a
      ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
        |log (P q 1 N N)-Upper.phi q N| ≤ K*(log (2*(N:ℝ)))^2 ∧
        |log (U q 1 N)-Upper.phi q N| ≤ K*(log (2*(N:ℝ)))^2 := by
  obtain ⟨E,hE,H,hprim⟩ := Primitive.primitive_input
  let z := ⌈C⌉₊
  let T := 20000+1000*z
  let K : ℝ := 2*(T:ℝ)*(C+2)+E*(C+1)+25
  have hz : C ≤ (z:ℝ) := Nat.le_ceil _
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 128 H),eventual_linear_le_two_pow T,
    eventual_linear_le_two_pow z] with a ha haT haz
  dsimp only
  intro q hq hpoly
  let h : ℕ := 2^a
  let N := dyadicSize z a
  let L := log (2*(N:ℝ))
  have ha128 : 128 ≤ a := (le_max_left ..).trans ha
  have hh : 0 < h := by dsimp [h]; positivity
  have he : N = h+T*a := rfl
  have hNfour : 2^128 ≤ N := (Nat.pow_le_pow_right (by decide) ha128).trans (by omega)
  have hhH : H ≤ h := ((le_max_right ..).trans ha).trans (Nat.lt_two_pow_self).le
  have hhN : h ≤ N := by omega
  have htop : N ≤ 2^(a+1) := by
    rw [pow_succ]
    have hta := (Nat.mul_le_mul_left T (Nat.le_succ a)).trans haT
    omega
  have hn2 : 2 ≤ N := (by decide : 2≤2^128).trans hNfour
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hnRp := zero_lt_one.trans_le hnR
  let _ : NeZero N := ⟨by omega⟩
  have hqNat : q ≤ N^z := by
    have hq' := hpoly.trans (Real.rpow_le_rpow_of_exponent_le hnR hz)
    rw [Real.rpow_natCast] at hq'
    exact_mod_cast hq'
  have hfit := dyadicSize_fit (by omega : 2≤a) htop hqNat
  change h+1+66*(1+4*Primitive.encodingBits h q)+Profile.allowance N ≤ N-1 at hfit
  have htlog := log_le_log hnRp (show (N:ℝ)≤(2:ℝ)^(a+1) by exact_mod_cast htop)
  rw [Real.log_pow] at htlog
  have hlog2U : log (2:ℝ) ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlogq : log (q:ℝ) ≤ h := by
    have h1 := log_le_log (by exact_mod_cast hq : (0:ℝ)<q) hpoly
    rw [log_rpow hnRp] at h1
    have h2 : log (N:ℝ) ≤ (a:ℝ)+1 := by
      push_cast at htlog
      nlinarith [mul_le_mul_of_nonneg_left hlog2U (by positivity : (0:ℝ) ≤ (a:ℝ)+1)]
    have hz' : (z:ℝ)*((a:ℝ)+1) ≤ h := by exact_mod_cast haz
    exact h1.trans ((mul_le_mul hz h2 (log_nonneg hnR) (Nat.cast_nonneg _)).trans hz')
  have hav : Orders.Available h := Orders.available_pow Orders.available_two a
  obtain ⟨B,s,hs,hB,hb,hg,_,hv⟩ := hprim h q hhH hh hav hq hlogq
  obtain ⟨hL,_,hl0,hl,hlq0,hlq⟩ := log_controls hNfour hq hh hhN hC.le hpoly
  change 1 ≤ L at hL
  change log (2*(h:ℝ)) ≤ L at hl
  change log (2*(h:ℝ)*q) ≤ (C+1)*L at hlq
  have hlow := finite_from_minor_exact_order hNfour hh hq (le_refl N) (le_refl N)
    hfit (by omega : 0+1≤N) B s hs hB hb hg hv
  have hden := denominator_loss (Nat.sub_le N (Profile.allowance N)) hn2
  have hphi := phi_increment hn2 hC.le hh hhN (le_refl N) hq hpoly
  have haL : (a:ℝ) ≤ 2*L := by
    have hw := log_le_log (show (0:ℝ)<h by exact_mod_cast hh) (show (h:ℝ)≤2*N by
      have : (h:ℝ)≤N := by exact_mod_cast hhN
      linarith)
    change log ((h:ℕ):ℝ) ≤ L at hw
    dsimp [h] at hw
    rw [Nat.cast_pow, show ((2:ℕ):ℝ) = 2 by norm_num, Real.log_pow] at hw
    have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) a)]
  have hdiff : ((N-h:ℕ):ℝ) ≤ 2*(T:ℝ)*L := by
    rw [show N-h=T*a by omega,Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left haL (Nat.cast_nonneg (α:=ℝ) T)]
  have hphi' : Upper.phi q N-Upper.phi q h ≤ 2*(T:ℝ)*(C+2)*L^2 := by
    have hb : (C+1)*L+1 ≤ (C+2)*L := by linarith
    have ht := mul_le_mul hdiff hb (by positivity : 0≤(C+1)*L+1)
      (by positivity : 0≤2*(T:ℝ)*L)
    change Upper.phi q N-Upper.phi q h ≤ ((N-h:ℕ):ℝ)*((C+1)*L+1) at hphi
    nlinarith only [hphi,ht]
  let Z := min (P q 1 N N) (U q 1 N)
  change Upper.phi q h-E*log (2*(h:ℝ))*log (2*(h:ℝ)*q)-
    log (16*(Profile.room N:ℝ)^2+1) ≤ log Z at hlow
  change log (16*(Profile.room N:ℝ)^2+1) ≤ 20*L at hden
  have hL2 : L≤L^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (show 0≤L by linarith)]
  have hlow' : Upper.phi q N-log Z ≤ K*L^2 := by
    have ht := mul_le_mul hl hlq hlq0 (by positivity : 0≤L)
    dsimp [K]
    nlinarith only [hphi',hlow,hden,hL2,mul_le_mul_of_nonneg_left ht hE,sq_nonneg L]
  have hZ : 0<Z := by
    have hp := min_order_le_P_rect (m:=N) (n:=N) (k:=1) hq (by decide) (by simpa using (show 1≤N by omega))
    have hu := order_le_U hq (show 0<1 by decide) (show 1≤N by omega)
    exact hnRp.trans_le (le_min (by simpa using hp) hu)
  have hP := log_le_log hZ (show Z≤P q 1 N N from min_le_left ..)
  have hU := log_le_log hZ (show Z≤U q 1 N from min_le_right ..)
  have hp := Upper.log_P_le_phi q 0 N N hq (by simpa using (show 1≤N by omega))
  have hu := Upper.log_U_le_phi q 0 N hq (by omega)
  simp only [Nat.zero_add,min_self] at hp hu
  have hshift := phi_mono_from_four hq (show 4≤N-1 by omega) (Nat.sub_le N 1)
  change log (P q 1 N N)≤Upper.phi q (N-1)+4*L at hp
  change log (U q 1 N)≤Upper.phi q (N-1)+4*L at hu
  have h45 : 4*L≤K*L^2 := by
    have h4 : 4≤K := by dsimp [K]; nlinarith [mul_nonneg hE hC.le]
    linarith only [hL2,mul_le_mul_of_nonneg_right h4 (sq_nonneg L)]
  change |log (P q 1 N N)-Upper.phi q N|≤K*L^2 ∧
    |log (U q 1 N)-Upper.phi q N|≤K*L^2
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith only [hlow',hP],by linarith only [hp,hshift,h45]⟩,
    ⟨by linarith only [hlow',hU],by linarith only [hu,hshift,h45]⟩⟩

end
end Patience.Sharp
