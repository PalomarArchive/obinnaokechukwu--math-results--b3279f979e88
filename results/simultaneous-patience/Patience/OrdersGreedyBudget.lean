module
public import Patience.OrdersGreedyAlgorithm

/-! # Bit widths and enumeration bounds in the integer selector
The field cardinalities, operation operands, number of levels, candidates
and exponents are bounded in terms of the *binary input length*, not R.
These bounds can be used with schoolbook algorithms or a Turing cost model. -/
@[expose] public section
namespace Patience.Orders
open Finset

def inputLength (R : ℕ) := Nat.log 2 R+1

theorem inputLength_bits {R : ℕ} (hR : 0 < R) :
    2^(inputLength R-1) ≤ R ∧ R < 2^(inputLength R) := by
  exact ⟨by simpa [inputLength] using Nat.pow_log_le_self 2 hR.ne',
    Nat.lt_pow_succ_log_self (by decide : 1<2) R⟩

theorem level_power_bound (A R : ℕ) {j : ℕ} (hj : j ≤ lastLevel A R) :
    9^j ≤ (inputLength R)^(A+1) :=
  (Nat.pow_le_pow_right (by decide) hj).trans (Nat.pow_log_le_self 9 (by positivity))

theorem fields_poly_bits (A R : ℕ) {j : ℕ} (hj : j ≤ lastLevel A R) :
    3^(2*(j+1)+1) ≤ 27*(inputLength R)^(A+1) := by
  calc _ = 27*9^j := by rw [pow_succ,pow_mul,pow_succ]; norm_num; ring
       _ ≤ _ := Nat.mul_le_mul_left _ (level_power_bound A R hj)

theorem levels_poly_bits (A R : ℕ) : lastLevel A R+1 ≤ (inputLength R)^(A+1) := by
  let M := (inputLength R)^(A+1)
  have hm : M ≠ 0 := by unfold M inputLength; positivity
  exact Nat.succ_le_of_lt (Nat.log_lt_self 9 hm)

theorem entry_numerator_le_double (j) : raisedFactor j ≤ 2*baseFactor j := by
  unfold raisedFactor baseFactor
  have h (i : ℕ) : 3^(2*i+1)=9^i*3 := by rw [pow_succ,pow_mul]; norm_num
  simp only [h,pow_succ (9:ℕ) j]
  nlinarith [show 0 < 9^j by positivity]

theorem exchange_le (j m : ℕ) (hm : m ≤ 12) :
    exchange j m ≤ 4096*baseFactor j^12 := by
  calc
    _ ≤ baseFactor j^(12-m) * (2*baseFactor j)^m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (entry_numerator_le_double j) _)
    _ = 2^m * baseFactor j^12 := by
      rw [mul_pow,show baseFactor j^12 = baseFactor j^(12-m)*baseFactor j^m by rw [←pow_add,Nat.sub_add_cancel hm]]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hm)

/-- Even an unsuccessful trial of the largest digit uses only 12 extra
bits over the cap. The surrounding prefix and suffix are actual factors. -/
theorem candidate_width {R c j z : ℕ} (hfit : c*baseFactor j^12*z≤R) (m : ℕ) (hm : m≤12) :
    c*exchange j m*z < 2^(inputLength R+12) := by
  calc
    _ ≤ c*(4096*baseFactor j^12)*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (exchange_le j m hm))
    _ = 4096*(c*baseFactor j^12*z) := by ring
    _ ≤ 4096*R := Nat.mul_le_mul_left _ hfit
    _ < 4096*2^(inputLength R) := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<2) R) (by decide)
    _ = 2^(inputLength R+12) := by rw [pow_add]; omega

/-- The exact number of digit-comparison sites in this unrolled level scan:
there are at most thirteen choices per level. -/
def comparisonSites (n : ℕ) := 13*n

theorem comparisonSites_poly (A R : ℕ) : comparisonSites (lastLevel A R+1) ≤
    13*(inputLength R)^(A+1) := Nat.mul_le_mul_left _ (levels_poly_bits A R)

/-- The reverse suffix products may be recomputed at every level. Even this
implementation uses at most a quadratic number of such factor evaluations
in the number of levels. -/
theorem suffix_factor_sites (n : ℕ) : (∑ j ∈ range n,j) ≤ n^2 := by
  calc
    _ ≤ ∑ _j ∈ range n,n := sum_le_sum fun _ h => (mem_range.mp h).le
    _ = _ := by simp [sq]

end Patience.Orders
