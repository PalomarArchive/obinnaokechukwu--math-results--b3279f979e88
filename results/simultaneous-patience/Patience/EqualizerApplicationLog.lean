module
public import Patience.EqualizerBimatrixLower
public import Patience.UpperUniform
public import Patience.SharpLoss
/-! # Scalar loss for a binary grid and two extra actions -/
open Filter Real
open scoped Topology
namespace Patience

/-- H₁(n) loses at most two plus half a logarithm compared with the target
logarithmic main term. This estimate applies to both application bounds. -/
public theorem binary_height_log {n : ℕ} (hn : 0<n) :
    Real.log (Upper.heightBound 1 n) ≤ Upper.phi 1 n + Real.log n/2+2 := by
  have h0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hp : 0<1+4/(n:ℝ) := by positivity
  have hb : 0<(n:ℝ)/4 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hp
  have h := mul_le_mul_of_nonneg_left hlog h0.le
  have eq : (n:ℝ)*(1+4/n-1)=4 := by field_simp; ring
  rw [eq] at h
  rw [Upper.heightBound_eq_rpow,Real.log_mul (Real.sqrt_pos.mpr h0).ne' (by positivity),
      Real.log_rpow (by positivity),Upper.phi,one_mul,Real.log_div (Real.sqrt_pos.mpr h0).ne' (by norm_num),
      Real.log_sqrt h0.le,show 1+(n:ℝ)*1^2/4=(n/4)*(1+4/n) by field_simp; ring,
      Real.log_mul hb.ne' hp.ne',Real.log_div h0.ne' (by norm_num)]
  have h4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [h4]; nlinarith only [h]

/-- Given any lower estimate for the smaller core, transferring it to either
bimatrix class costs only O(log N), including the two new actions. -/
public theorem Bimatrix.transfer_log {n : ℕ} (hn : 2≤n) (u : Bool) (E : ℝ) (hE : 0≤E)
    (hlo : Upper.phi 1 (n-1)-Real.log (U 1 1 n)≤E) :
    let N := n+2
    |Real.log (Bimatrix.extremum u N)-Upper.phi 1 N|≤E+8*Real.log (2*N)+3 := by
  intro N
  have : NeZero n := ⟨by omega⟩
  have hpos : 0<(U 1 1 n) := (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n).trans_le
    (order_le_U (by decide) (by decide) (by omega))
  have hlo' := Real.log_le_log hpos (U_le_extremum hn u)
  change Real.log (U 1 1 n) ≤ Real.log (extremum u N) at hlo'
  have hNp : 0<(N:ℝ) := by dsimp [N]; positivity
  have hb := (Real.log_le_log (hpos.trans_le (U_le_extremum hn u)) (extremum_upper u N)).trans (binary_height_log (by dsimp [N]; omega))
  have hgap := Sharp.phi_increment (q:=1) (h:=n-1) (d:=N) (C:=0) (by dsimp [N]; omega : 2≤N)
    (by norm_num) (by omega) (by dsimp [N]; omega) le_rfl (by decide) (by simp)
  have he : N-(n-1)=3 := by dsimp [N]; omega
  rw [he] at hgap; norm_num at hgap
  have hLN := Real.log_le_log hNp (show (N:ℝ)≤2*N by linarith)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (by dsimp [N]; omega : 1≤N)
  have hL0 := Real.log_nonneg (show (1:ℝ)≤2*N by linarith)
  change Real.log (extremum u N) ≤ Upper.phi 1 N + Real.log N/2+2 at hb
  rw [abs_le]; constructor <;> linarith
end Patience
