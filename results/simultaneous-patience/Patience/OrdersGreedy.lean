module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A finite multiplicative greedy refinement with twelve tokens per level
The order ratios are exact rational numbers; Bernoulli proves the scale
comparison without introducing logarithms into the discrete selection. -/

@[expose] public section
namespace Patience.Orders
open Finset
noncomputable section

def increment (j : ℕ) : ℝ := 8/(27*9^j+1)
def ratio (j : ℕ) : ℝ := 1 + increment j

theorem ratio_gt_one (j : ℕ) : 1 < ratio j := by rw [ratio,lt_add_iff_pos_right]; unfold increment; positivity

theorem ratio_zero : 2 ≤ ratio 0^12 := by norm_num [ratio,increment]

theorem ratio_shrinks (j : ℕ) : ratio j ≤ ratio (j+1)^12 := by
  have h : 0 < (9:ℝ)^j := by positivity
  have hu : 0 < increment (j+1) := by unfold increment; positivity
  have hstep : increment j ≤ 12*increment (j+1) := by
    unfold increment
    rw [pow_succ]
    field_simp
    linarith
  have hb := one_add_mul_le_pow (a:=increment (j+1)) (by linarith) 12
  norm_num at hb
  change 1 + increment j ≤ (1 + increment (j+1))^12
  linarith only [hstep,hb]

theorem find_power {r x : ℝ} {N : ℕ} (hx : 1 ≤ x) (hr : x < r^N) :
    ∃ m < N, r^m ≤ x ∧ x < r^(m+1) := by
  induction N with
  | zero => simp at hr; linarith
  | succ N ih =>
    by_cases h : x < r^N
    · obtain ⟨m,hm,hlo,hhi⟩ := ih h
      exact ⟨m, by omega,hlo,hhi⟩
    · exact ⟨N,by omega,le_of_not_gt h,hr⟩

def gains (f : ℕ → ℕ) (n : ℕ) := ∏ j ∈ range n, ratio j^(f j)

theorem gains_pos (f : ℕ → ℕ) (n : ℕ) : 0 < gains f n :=
  prod_pos fun i _ => pow_pos (zero_lt_one.trans (ratio_gt_one i)) _

theorem gains_ext {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : gains f n = gains g n := by
  unfold gains
  apply prod_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

/-- Successive decisions depend only on the current residual. In particular
there are enough physical factors (at most twelve) for every choice. -/
theorem greedy_expansion (x : ℝ) (hx₀ : 1 ≤ x) (hx₁ : x < 2) (n : ℕ) :
    ∃ f : ℕ → ℕ, (∀ j, f j < 12) ∧ gains f (n+1) ≤ x ∧ x < gains f (n+1)*ratio n := by
  induction n with
  | zero =>
    obtain ⟨m,hm,hlo,hhi⟩ := find_power (r:=ratio 0) hx₀ (hx₁.trans_le ratio_zero)
    refine ⟨fun _ => m,fun _ => hm,?_,?_⟩
    · simpa [gains] using hlo
    · simpa [gains,pow_succ] using hhi
  | succ n ih =>
    obtain ⟨f,hf,hlo,hhi⟩ := ih
    let y := gains f (n+1)
    have hy : 0 < y := gains_pos _ _
    have h1 : 1 ≤ x/y := (le_div_iff₀ hy).mpr (by simpa [y] using hlo)
    have h2 : x/y < ratio (n+1)^12 :=
      ((div_lt_iff₀ hy).mpr (by simpa [mul_comm,y] using hhi)).trans_le (ratio_shrinks n)
    obtain ⟨m,hm,hlo',hhi'⟩ := find_power h1 h2
    let g := Function.update f (n+1) m
    have hg : gains g (n+1) = y := gains_ext fun i hi => Function.update_of_ne (by omega) _ _
    have hh : gains g ((n+1)+1) = y*ratio (n+1)^m := by
      unfold gains at hg ⊢
      rw [prod_range_succ,hg]; simp [g]
    refine ⟨g,?_,?_,?_⟩
    · intro j
      by_cases he : j=n+1
      · simpa [g,he] using hm
      · simpa [g,he] using hf j
    · rw [hh,mul_comm]; exact (le_div_iff₀ hy).mp hlo'
    · rw [hh,mul_assoc,←pow_succ,mul_comm]; exact (div_lt_iff₀ hy).mp hhi'

end
end Patience.Orders
