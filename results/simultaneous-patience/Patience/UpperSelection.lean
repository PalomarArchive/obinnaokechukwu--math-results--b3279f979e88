module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Selecting independent rows from the retained columns -/
open Matrix Module Set Submodule
open scoped Matrix BigOperators

namespace Patience.Upper

/-- An injective finite rectangular matrix has a square nonsingular row minor.
Rows are selected from the original matrix, not from their linear combinations. -/
public theorem exists_nonsingular_row_minor {α : Type*} [Fintype α] {n : ℕ}
    (B : Matrix α (Fin n) ℝ) (hB : Function.Injective B.mulVec) :
    ∃ e : Fin n ↪ α, (B.submatrix e id).det ≠ 0 := by
  classical
  have hr : B.rank = n := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hB]
    simp
  have hdim : finrank ℝ (span ℝ (range B.row)) = n := B.finrank_span_range_row.trans hr
  have choose_rows := exists_fun_fin_finrank_span_eq ℝ (range B.row)
  rw [hdim] at choose_rows
  obtain ⟨f, hrange, _, hi⟩ := choose_rows
  choose e he using hrange
  have hinj : Function.Injective e := by
    intro i j hij
    apply hi.injective
    rw [← he i, ← he j, hij]
  let E : Fin n ↪ α := ⟨e, hinj⟩
  refine ⟨E, nonsingular_iff_det_ne_zero.mp (Nonsingular.of_linearIndependent_row ?_)⟩
  convert hi using 1
  funext i
  exact he i

/-- When every kernel vector is a scalar multiple of a vector nonzero on
one omitted coordinate, the matrix restricted to the retained columns is
injective, including when there are no retained columns. -/
public theorem retained_injective_of_kernel_line {α ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (R : Matrix α (ι ⊕ κ) ℝ) (p : ι ⊕ κ → ℝ)
    (hker : ∀ w, R *ᵥ w = 0 → ∃ a : ℝ, w = a • p)
    (hnz : ∃ j, p (Sum.inr j) ≠ 0) :
    Function.Injective (R.submatrix id Sum.inl).mulVec := by
  classical
  intro u v huv
  let w : ι ⊕ κ → ℝ := Sum.elim (u-v) 0
  have hw : R *ᵥ w = 0 := by
    ext i
    have h := congrFun huv i
    change ∑ j, R i j * w j = 0
    change ∑ j, R i (Sum.inl j) * u j = ∑ j, R i (Sum.inl j) * v j at h
    simp [w, Fintype.sum_sum_type, mul_sub, Finset.sum_sub_distrib, h]
  obtain ⟨a, ha⟩ := hker w hw
  obtain ⟨j, hj⟩ := hnz
  have haz : a = 0 := by
    have h := congrFun ha (Sum.inr j)
    change 0 = a * p (Sum.inr j) at h
    exact (mul_eq_zero.mp h.symm).resolve_right hj
  ext i
  have h := congrFun ha (Sum.inl i)
  simpa [w, haz, sub_eq_zero] using h

end Patience.Upper
