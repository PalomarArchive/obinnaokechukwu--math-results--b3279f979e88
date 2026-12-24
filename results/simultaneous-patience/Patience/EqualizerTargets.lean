module
public import Patience.EqualizerBang
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer targets for both inverse signs
The first step of §5 normalizes each integer row by its largest absolute entry
and rounds one simultaneous sign-avoiding vector. Nonsingularity gives the unit
lower bound on each row norm. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- For an invertible integral matrix, a single integer offset from an
arbitrary integer center keeps all its row pairings strictly away from zero
even after any binary subtraction. The chosen sign for each row is fixed
before the binary vector is chosen. -/
public theorem exists_robust_integer_target (B : Matrix ι ι ℤ) (hB : IsUnit B) (c : ι → ℤ) :
    ∃ v : ι → ℤ, (∀ j, c j ≤ v j ∧ v j ≤ c j + 16 * (Fintype.card ι : ℤ)^2) ∧
      ∃ s : ι → Bool, ∀ i (b : ι → Bool),
        1 < choiceSign (s i) * ((fun j => (B i j : ℝ)) ⬝ᵥ
          (fun j => (v j : ℝ) - (if b j then 1 else 0))) := by
  classical
  have hmax (i : ι) : ∃ k : ι, ∀ j, |B i j| ≤ |B i k| := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => |B i j|) Finset.univ_nonempty
    exact ⟨k, fun j => hk j (Finset.mem_univ _)⟩
  choose ix hix using hmax
  let r : ι → ℝ := fun i => |(B i (ix i) : ℝ)|
  have hr (i : ι) : 1 ≤ r i := by
    obtain ⟨j,hj⟩ : ∃ j, B i j ≠ 0 := by
      by_contra! h
      exact ((isUnit_iff_isUnit_det _).mp hB).ne_zero (det_eq_zero_of_row_eq_zero i h)
    have hh := (Int.one_le_abs hj).trans (hix i j)
    dsimp [r]; exact_mod_cast hh
  let U : Matrix ι ι ℝ := fun i j => (B i j : ℝ) / r i
  have hrp (i : ι) : 0 < r i := zero_lt_one.trans_le (hr i)
  have hu (i j : ι) : |U i j| ≤ 1 := by
    change |(B i j : ℝ) / r i| ≤ 1
    rw [abs_div, abs_of_pos (hrp i), div_le_iff₀ (hrp i), one_mul]
    dsimp [r]; exact_mod_cast hix i j
  have hU (i : ι) : 1 ≤ ∑ j, U i j ^ 2 := by
    have he : |U i (ix i)| = 1 := by
      change |(B i (ix i) : ℝ) / r i| = 1
      rw [abs_div, abs_of_pos (hrp i)]
      exact div_self (hrp i).ne'
    have hi := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => sq_nonneg (U i j))
      (Finset.mem_univ (ix i))
    exact ((one_le_sq_iff_one_le_abs _).mpr he.ge).trans hi
  obtain ⟨v,hv,s,hs⟩ := exists_rounded_robust U c hu hU
  refine ⟨v,hv,s,fun i b => ?_⟩
  let w : ι → ℝ := fun j => (v j : ℝ) - (if b j then 1 else 0)
  have hrw : (fun j => (B i j : ℝ)) ⬝ᵥ w = r i * (U i ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = r i * ((B i j : ℝ) / r i * w j)
    field_simp [ne_of_gt (hrp i)]
  change 1 < choiceSign (s i) * ((fun j => (B i j : ℝ)) ⬝ᵥ w)
  rw [hrw, mul_left_comm]
  have hm : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hh : 1 < choiceSign (s i) * (U i ⬝ᵥ w) := by
    have h := hs i b
    change 13 * (Fintype.card ι : ℝ) / 2 ≤ choiceSign (s i) * (U i ⬝ᵥ w) at h
    linarith
  exact lt_of_lt_of_le hh (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hr i) (zero_lt_one.trans hh).le)

/-- Row and column targets can be chosen independently with the same box
and strict margins. The input may be the integral inverse of a unimodular
matrix and the two centers may be the chosen coordinate targets. -/
public theorem two_robust_integer_targets (B : Matrix ι ι ℤ) (hB : IsUnit B) (c d : ι → ℤ) :
    ∃ v w : ι → ℤ,
    (∀ j, c j ≤ v j ∧ v j ≤ c j + 16 * (Fintype.card ι : ℤ)^2) ∧
    (∀ j, d j ≤ w j ∧ w j ≤ d j + 16 * (Fintype.card ι : ℤ)^2) ∧
    ∃ s t : ι → Bool, ∀ i (b : ι → Bool),
      1 < choiceSign (s i) * ((fun j => (B i j : ℝ)) ⬝ᵥ
        (fun j => (v j : ℝ) - (if b j then 1 else 0))) ∧
      1 < choiceSign (t i) * ((fun j => (B j i : ℝ)) ⬝ᵥ
        (fun j => (w j : ℝ) - (if b j then 1 else 0))) := by
  obtain ⟨v,hv,s,hs⟩ := exists_robust_integer_target B hB c
  obtain ⟨w,hw,t,ht⟩ := exists_robust_integer_target Bᵀ (B.isUnit_transpose.mpr hB) d
  exact ⟨v,w,hv,hw,s,t,fun i b => ⟨hs i b, ht i b⟩⟩

end Patience
