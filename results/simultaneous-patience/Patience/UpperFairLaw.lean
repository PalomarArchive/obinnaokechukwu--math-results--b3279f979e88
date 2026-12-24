module
public import Patience.UpperFairLoss

/-! # Uniform fair logarithmic law for polynomially bounded transition grids -/
open Filter Real Patience.TourLimit
open scoped Topology ENNReal
namespace Patience.Fair

/-- A uniform onset and implied constant work simultaneously for patience
and roundedness, and for every integer q up to a fixed power of N. -/
public theorem fair_logarithmic_law (A : ℕ) {C : ℝ} (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → (q:ℝ)≤(N:ℝ)^C →
      |Real.log (F q N).toReal-fairMain q N| ≤ K*N/(Real.log (2*N))^A ∧
      |Real.log (R q N).toReal-fairMain q N| ≤ K*N/(Real.log (2*N))^A := by
  obtain ⟨D,hD,d₀,hord⟩ := candidate_local A
  let K := (32+3*D)*(C+2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hinf := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2)
  filter_upwards [eventually_ge_atTop (max 16 d₀),eventually_logpow_le (A+1),
      (Real.tendsto_log_atTop.comp hinf).eventually_ge_atTop 1] with N hN hp hL q hq hpoly
  have hn : 16≤N := (le_max_left ..).trans hN
  have hd : d₀≤N := (le_max_right ..).trans hN
  let _ : NeZero N := ⟨by omega⟩
  let L := Real.log (2*(N:ℝ))
  let W := (N:ℝ)/L^A
  let M := (C+2)*L
  have hL1 : 1≤L := hL
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hnn : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have hW : 0≤W := by dsimp [W]; positivity
  have hM : 1≤M := by dsimp [M]; nlinarith [mul_pos hC hL0]
  have hlogN : Real.log N≤L := Real.log_le_log hn0 (by linarith)
  have hbase : Real.log ((q:ℝ)*√(N:ℝ))≤M := by
    have hlq := Real.log_le_log (by exact_mod_cast hq : (0:ℝ)<q) hpoly
    rw [Real.log_rpow hn0] at hlq
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hn0).ne', Real.log_sqrt hn0.le]
    dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left hlogN hC.le]
  have hS1 : (1:ℝ)≤√(N:ℝ) := Real.one_le_sqrt.mpr hnn
  have hSL : √(N:ℝ)*L≤2*W := by
    change _≤2*((N:ℝ)/L^A)
    rw [←mul_div_assoc,le_div_iff₀ (pow_pos hL0 _)]
    change L^(A+1)≤2*√(N:ℝ) at hp
    calc _ = √(N:ℝ)*L^(A+1) := by ring
         _ ≤ √(N:ℝ)*(2*√(N:ℝ)) := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
         _ = 2*N := by nlinarith only [Real.sq_sqrt hn0.le]
  obtain ⟨r,ha,h4,hfit,hr,hgap⟩ := hord N hd N le_rfl (by nlinarith)
  change √(N:ℝ)*(√(N:ℝ)-r+1)≤4*√(N:ℝ)+D*N/L^(A+1) at hgap
  have hfit' : r^2+3≤N := by omega
  obtain ⟨hf,hr'⟩ := fair_split_lower h4 ha hq hfit'
  obtain ⟨hF,hR⟩ := fair_squared_lower h4 ha hq hfit'
  obtain ⟨uF,uR⟩ := fair_root_envelope hq (by omega : 0<N)
  have hpos : 0<((q:ℝ)*r)^(r*(r-1)/2-1) := by positivity
  have bound (Z : ℝ) (hZ : 0<Z) (hz : ((q:ℝ)*r)^(r*(r-1)-3)≤Z^2)
      (hu : Z^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ)) ≤ (N:ℝ)^(3/(2*(N:ℝ)))*Real.sqrt q) :
      |Real.log Z-fairMain q N|≤K*N/(Real.log (2*N))^A := by
    have loss := split_log_loss h4 hq hr hM hbase hZ hz
    have upper := upper_log_loss (by omega : 0<N) hq hZ hu
    have ub : 3/2*Real.log N≤K*W := by
      have hKL : (3:ℝ)≤K := by dsimp [K]; nlinarith [mul_nonneg hD.le hC.le]
      have hL' : L≤2*W := (le_mul_of_one_le_left hL0.le hS1).trans hSL
      linarith [mul_le_mul_of_nonneg_right hKL hW]
    have lb : fairMain q N-Real.log Z≤K*W := by
      calc _ ≤ 2*√(N:ℝ)*(√(N:ℝ)-r+1)*M := loss
           _ = 2*(√(N:ℝ)*(√(N:ℝ)-r+1))*M := by ring
           _ ≤ 2*(4*√(N:ℝ)+D*N/L^(A+1))*M := by gcongr
           _ = 8*(C+2)*(√(N:ℝ)*L)+2*D*(C+2)*W := by dsimp [M,W]; rw [pow_succ]; field_simp; ring
           _ ≤ 8*(C+2)*(2*W)+2*D*(C+2)*W := by gcongr
           _ ≤ K*W := by dsimp [K]; nlinarith [mul_nonneg (mul_nonneg hD.le (by linarith : 0≤C+2)) hW,mul_nonneg (by linarith : 0≤C+2) hW]
    rw [show K*N/(Real.log (2*N))^A=K*W by dsimp [W,L]; ring,abs_le]
    exact ⟨by linarith,upper.trans ub⟩
  exact ⟨bound _ (hpos.trans_le hf) hF uF,bound _ (hpos.trans_le hr') hR uR⟩
end Patience.Fair
