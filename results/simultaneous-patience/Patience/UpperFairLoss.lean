module
public import Patience.UpperFairFinite
public import Patience.UpperFairLimit
public import Patience.LocalRateOrder

/-! # Finite logarithmic error for one balanced cut -/
open Real Filter Patience.TourLimit
open scoped ENNReal Topology
namespace Patience.Fair

@[expose] public noncomputable def fairMain (q N : ℕ) : ℝ := (N:ℝ)/2 * Real.log ((q:ℝ)*√(N:ℝ))

public theorem split_log_loss {q N r : ℕ} {Z M : ℝ} (hr : 4≤r) (hq : 0<q)
    (hrx : (r:ℝ)≤√(N:ℝ)) (hM : 1≤M) (hlog : Real.log ((q:ℝ)*√(N:ℝ))≤M)
    (hZ : 0<Z) (hz : ((q:ℝ)*r)^(r*(r-1)-3)≤Z^2) :
    fairMain q N-Real.log Z ≤ 2*√(N:ℝ)*(√(N:ℝ)-r+1)*M := by
  let b := (q:ℝ)*r
  let x := √(N:ℝ)
  let s := r*(r-1)
  have hs : 3≤s := (by omega : 3≤r-1).trans (Nat.le_mul_of_pos_left _ (by omega : 0<r))
  have hb : 0<b := by dsimp [b]; positivity
  have hb' : b≤(q:ℝ)*x := mul_le_mul_of_nonneg_left hrx (by positivity)
  have hbb : Real.log b≤M := (Real.log_le_log hb hb').trans hlog
  have hq' : ((2*q:ℕ):ℝ)=2*q := by push_cast; rfl
  have e1 : ((2*q:ℕ):ℝ)*r/2 = b := by rw [hq']; dsimp [b]; ring
  have e2 : ((2*q:ℕ):ℝ)*x/2 = q*x := by rw [hq']; ring
  have hpow : b^(s-1) ≤ Z^2*b^2 := by
    rw [show s-1=s-3+2 by omega,pow_add]; exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  have hh := finite_log_loss (Z:=Z^2*b^2) hr (show 0<2*q by omega) hrx hM
    (by change Real.log (((2*q:ℕ):ℝ)*x/2)≤M; rwa [e2])
    (by rw [e1]; exact hpow)
  change (N:ℝ)*Real.log (((2*q:ℕ):ℝ)*x/2)-Real.log (Z^2*b^2)≤ 3*x*(x-r+1)*M at hh
  rw [e2,Real.log_mul (pow_ne_zero _ hZ.ne') (pow_ne_zero _ hb.ne'),Real.log_pow,Real.log_pow] at hh
  have hr2 : (2:ℝ)≤x := (by exact_mod_cast (by omega : 2≤r) : (2:ℝ)≤r).trans hrx
  have hgap : 1≤x-r+1 := by change (r:ℝ)≤x at hrx; linarith
  have hbig : 2*M ≤ x*(x-r+1)*M := by
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hM)
    exact hr2.trans (le_mul_of_one_le_right (by linarith) hgap)
  change (N:ℝ)/2*Real.log ((q:ℝ)*x)-Real.log Z≤2*x*(x-r+1)*M
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,hbb,hbig]

public theorem upper_log_loss {q N : ℕ} {Z : ℝ} (hn : 0<N) (hq : 0<q) (hZ : 0<Z)
    (h : Z^(1/(N:ℝ))/(N:ℝ)^(1/(4:ℝ)) ≤ (N:ℝ)^(3/(2*(N:ℝ)))*Real.sqrt q) :
    Real.log Z - fairMain q N ≤ 3/2*Real.log N := by
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hh := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hn' _)) h
  rw [Real.log_div (Real.rpow_pos_of_pos hZ _).ne' (Real.rpow_pos_of_pos hn' _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hn' _).ne' (Real.sqrt_pos.mpr hq').ne',
    Real.log_rpow hZ,Real.log_rpow hn',Real.log_rpow hn',Real.log_sqrt hq'.le] at hh
  unfold fairMain
  rw [Real.log_mul hq'.ne' (Real.sqrt_pos.mpr hn').ne',Real.log_sqrt hn'.le]
  field_simp [hn'.ne'] at hh
  nlinarith only [hh]

end Patience.Fair
