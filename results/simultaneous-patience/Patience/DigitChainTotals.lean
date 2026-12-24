module
public import Patience.DigitChainError
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Totals for the four-lane chain, with exact constants -/
@[expose] public section
namespace Patience.DigitChain
open Matrix Finset
open scoped Matrix BigOperators

def target (L : ℕ) : ℤ := 4 * digitWeight L
def gamma (L : ℕ) : ℤ := ∑ i : Idx (2*L+1), (-2:ℤ)^i.1.val

theorem sum_levels (n : ℕ) (f : ℕ → ℤ) :
    (∑ i : Idx n, f i.1.val) = 4 * ∑ k ∈ Finset.range n, f k := by
  rw [Fintype.sum_prod_type]
  simp [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]

theorem digitWeight_exact (L : ℕ) : 3*(digitWeight L:ℤ) = (4:ℤ)^(L+1)-1 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [digitWeight,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    rw [pow_succ (4:ℤ) (L+1)]
    linarith

theorem target_pos (L : ℕ) : 4 ≤ target L := by
  have := digitWeight_pos L
  dsimp [target]; omega

theorem gamma_exact (L : ℕ) : 2*gamma L = target L + 4 := by
  rw [gamma,sum_levels,target]
  have h := geom_sum_mul (-2:ℤ) (2*L+1)
  have hpow : (-2:ℤ)^(2*L+1) = (-2)*4^L := by rw [pow_succ,pow_mul]; ring
  rw [hpow] at h
  have hh := digitWeight_exact L
  rw [pow_succ] at hh
  linarith

theorem gamma_range (L : ℕ) : target L ≤ 2*gamma L ∧ gamma L ≤ target L := by
  have h := gamma_exact L; have := target_pos L; constructor <;> omega

theorem sum_scale_bound (L : ℕ) : (∑ i : Idx (2*L+1), (2:ℤ)^i.1.val) ≤ 2*target L := by
  rw [sum_levels,target]
  have h := geom_sum_mul (2:ℤ) (2*L+1)
  have hpow : (2:ℤ)^(2*L+1)=2*4^L := by rw [pow_succ,pow_mul]; ring
  rw [hpow] at h
  have hh := digitWeight_exact L
  rw [pow_succ] at hh
  have hp : 1 ≤ (4:ℤ)^L := one_le_pow₀ (by decide)
  linarith

theorem R_total_abs (L : ℕ) :
    (∑ i : Idx (2*L+1), ∑ j, |R _ i j|) ≤ 4*target L := by
  calc
    _ ≤ ∑ i : Idx (2*L+1), (2:ℤ)^(i.1.val+1) := Finset.sum_le_sum fun i _ => (R_row_abs_lt i).le
    _ = (∑ i : Idx (2*L+1), (2:ℤ)^i.1.val)*2 := by simp only [pow_succ,Finset.sum_mul]
    _ ≤ _ := by linarith [sum_scale_bound L]

theorem back_abs_one (d : ℕ) : 1 ≤ |back d| := by
  have hd := digitWeight_pos (d/2)
  by_cases he : d%2=0
  · rw [show d=2*(d/2) by omega,back_even, abs_of_nonneg (by positivity)]
    exact_mod_cast hd
  · rw [show d=2*(d/2)+1 by omega,back_odd,abs_mul]
    rw [show |(-2:ℤ)|=2 by decide,abs_of_nonneg (by positivity : (0:ℤ) ≤ (digitWeight (d/2):ℤ))]
    omega

theorem realized_tail_min (n : ℕ) (i : Idx n) : 1 ≤ |((R n)ᵀ *ᵥ eta n) i| := by
  rw [transpose_R_eta]; exact back_abs_one _

theorem even_mask_scale (L : ℕ) (i : Idx (2*L+1)) :
    (2*eta _ i-1)*(-2:ℤ)^i.1.val = (2:ℤ)^i.1.val := by
  rw [eta_even_level]
  generalize i.1.val = k
  by_cases he : k%2=0
  · rw [ite_eq_left he,show k=2*(k/2) by omega,pow_mul,pow_mul]
    norm_num
  · rw [ite_eq_right he,show k=2*(k/2)+1 by omega,pow_succ,pow_succ,pow_mul,pow_mul]
    norm_num
end Patience.DigitChain
