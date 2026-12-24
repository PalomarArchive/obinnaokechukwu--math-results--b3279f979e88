module
public import Patience.UpperUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic upper estimate at effective dimension N-k -/
namespace Patience.Upper

/-- The source comparison function, with value zero at dimension zero. -/
@[expose] public noncomputable def phi (q : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) * Real.log (q * Real.sqrt d / 2)

public theorem log_minorBound_le_phi {q : ℝ} (hq : 0 < q) {d : ℕ} (hd : 0 < d) :
    Real.log (minorBound q d) ≤ phi q d + (Real.log ((d:ℝ)+1)+1)/2 := by
  have hx : 0 < (d:ℝ) := by exact_mod_cast hd
  have hx' : 0 < (d:ℝ)+1 := by positivity
  have hs := Real.log_le_sub_one_of_pos (div_pos hx' hx)
  rw [Real.log_div hx'.ne' hx.ne'] at hs
  have ht := mul_le_mul_of_nonneg_left hs hx.le
  have hf : (d:ℝ) * (((d:ℝ)+1)/(d:ℝ)-1) = 1 := by field_simp; ring
  rw [hf] at ht
  rw [minorBound_eq_rpow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_rpow hx',phi,show q*Real.sqrt d/2 = (q/2)*Real.sqrt d by ring,
    Real.log_mul (by positivity) (Real.sqrt_pos.mpr hx).ne',Real.log_sqrt hx.le]
  linarith only [ht]

/-- An explicit O(log(2N)) constant uniform in q, N and the rank.
The input bound is the exact finite comparison; no asymptotic premise. -/
public theorem log_le_phi_of_rankBound {q Z : ℝ} {N k : ℕ} (hq : 1 ≤ q) (hk : 0 < k)
    (hN : k ≤ N) (hZ : 0 ≤ Z)
    (hz : Z ≤ (k:ℝ)*(1+((N-k:ℕ):ℝ)*minorBound q (N-k))) :
    Real.log Z ≤ phi q (N-k) + 4*Real.log (2*(N:ℝ)) := by
  let d := N-k
  have hd1 : d+1 ≤ N := by dsimp [d]; omega
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hN)
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hN)
  have hD : 1 ≤ minorBound q d := (minorBound_zero q) ▸ minorBound_mono hq (Nat.zero_le d)
  have hDpos : 0 < minorBound q d := lt_of_lt_of_le zero_lt_one hD
  have hZbig : Z ≤ (N:ℝ)*(N:ℝ)*minorBound q d := by
    have hk' : (k:ℝ) ≤ N := by exact_mod_cast hN
    have hd' : (d:ℝ)+1 ≤ N := by exact_mod_cast hd1
    calc
      Z ≤ (k:ℝ)*(1+(d:ℝ)*minorBound q d) := hz
      _ ≤ (N:ℝ)*(((d:ℝ)+1)*minorBound q d) := by
        apply mul_le_mul hk' _ (by positivity) (by positivity)
        rw [add_mul,one_mul]; linarith
      _ ≤ (N:ℝ)*(N:ℝ)*minorBound q d := by rw [mul_assoc]; gcongr
  have hLN : Real.log (N:ℝ) ≤ Real.log (2*(N:ℝ)) := Real.log_le_log hNpos (by linarith)
  have hL2 : (1/2:ℝ) ≤ Real.log (2*(N:ℝ)) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) (by linarith))
  have hZlog : Real.log Z ≤ 2*Real.log (N:ℝ) + Real.log (minorBound q d) := by
    rcases eq_or_lt_of_le hZ with he|hzpos
    · rw [← he,Real.log_zero]
      linarith only [Real.log_nonneg hN1,Real.log_nonneg hD]
    · have h := Real.log_le_log hzpos hZbig
      rw [Real.log_mul (by positivity) hDpos.ne',Real.log_mul hNpos.ne' hNpos.ne'] at h
      linarith only [h]
  change Real.log Z ≤ phi q d + 4*Real.log (2*(N:ℝ))
  rcases Nat.eq_zero_or_pos d with he|hd
  · rw [he,minorBound_zero,Real.log_one] at hZlog
    simp only [he,phi,Nat.cast_zero,zero_mul,zero_add]
    linarith only [hZlog,hLN,hL2]
  · have hl := log_minorBound_le_phi (lt_of_lt_of_le zero_lt_one hq) hd
    have hratio := Real.log_le_log (by positivity : 0 < (d:ℝ)+1)
      (show (d:ℝ)+1 ≤ N by exact_mod_cast hd1)
    linarith only [hZlog,hl,hratio,hLN,hL2]

public theorem log_P_le_phi (q k m n : ℕ) [NeZero m] [NeZero n] (hq : 0 < q)
    (hk : k+1 ≤ min m n) :
    Real.log (P q (k+1) m n) ≤ phi q (min m n-(k+1))+4*Real.log (2*((min m n:ℕ):ℝ)) := by
  apply log_le_phi_of_rankBound (by exact_mod_cast hq) (Nat.succ_pos k) hk _ (P_le_rankBound q k m n hq)
  obtain ⟨A,ha⟩ := P_attained q (k+1) m n
  rw [ha,le_gameRankCost_iff]
  exact ⟨fun _ _ => rankCost_nonneg _ _,fun _ _ => rankCost_nonneg _ _⟩

public theorem log_U_le_phi (q k n : ℕ) [NeZero n] (hq : 0 < q) (hk : k+1 ≤ n) :
    Real.log (U q (k+1) n) ≤ phi q (n-(k+1))+4*Real.log (2*(n:ℝ)) := by
  exact log_le_phi_of_rankBound (by exact_mod_cast hq) (Nat.succ_pos k) hk
    ((Nat.cast_nonneg (α := ℝ) n).trans (order_le_U hq (Nat.succ_pos _) hk)) (U_le_rankBound q k n hq)

end Patience.Upper
