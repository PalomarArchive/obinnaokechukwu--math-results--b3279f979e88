module
public import Patience.UpperLimit

/-! # A common pointwise envelope for both normalized root quantities -/
namespace Patience.Upper

public theorem simultaneous_root_envelope {q n : ℕ} (hq : 0<q) (hn : 4≤n) :
    (U q 1 n)^(1/(n:ℝ))/Real.sqrt n ≤ (n:ℝ)^(2/(n:ℝ))*((q:ℝ)/2) ∧
    (P q 1 n n)^(1/(n:ℝ))/Real.sqrt n ≤ (n:ℝ)^(2/(n:ℝ))*((q:ℝ)/2) := by
  have : NeZero n := ⟨by omega⟩
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hU : 0 ≤ U q 1 n := (Nat.cast_nonneg (α := ℝ) n).trans (order_le_U hq (by decide) (by omega))
  exact ⟨finite_root_le hq' hn hU (by simpa using U_le_rankBound q 0 n hq),
    finite_root_le hq' hn (hU.trans (U_le_P hq _)) (by simpa using P_le_rankBound q 0 n n hq)⟩

end Patience.Upper
