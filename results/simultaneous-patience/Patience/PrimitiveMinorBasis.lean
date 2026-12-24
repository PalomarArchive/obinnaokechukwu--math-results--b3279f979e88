module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Pivot minors with maximal determinant (§4) -/

namespace Patience.Primitive

open Matrix

/-- Choose d independent columns from a full-row-rank d×h matrix over any field. -/
public theorem exists_nonsingular_minor {k j : Type} [Field k] [Fintype j] {d : ℕ}
    (U : Matrix (Fin d) j k) (hU : U.rank = d) :
    ∃ f : Fin d ↪ j, (U.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ,g,hg,hsp,hli⟩ := exists_linearIndependent' k U.col
  let : Finite κ := Finite.of_injective g hg
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = d := by
    rw [← finrank_span_eq_card hli,hsp,U.finrank_span_range_col,hU]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let f := e.toEmbedding.trans (⟨g,hg⟩ : κ ↪ j)
  refine ⟨f,Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col ?_)⟩
  exact hli.comp e e.injective

/-- Among full-sized real column minors there is a pivot minor V for which every
coordinate of V⁻¹U has magnitude at most one. No bound on the input entries is needed. -/
public theorem exists_maximal_pivot {d h : ℕ} (U : Matrix (Fin d) (Fin h) ℝ) (hU : U.rank = d) :
    ∃ f : Fin d ↪ Fin h, let V := U.submatrix id f
      V.det ≠ 0 ∧ ∀ i j, |(V⁻¹*U) i j| ≤ 1 := by
  classical
  obtain ⟨f0,h0⟩ := exists_nonsingular_minor U hU
  let : Nonempty (Fin d → Fin h) := ⟨f0⟩
  obtain ⟨f,_,hf⟩ := Finset.exists_max_image Finset.univ
    (fun f : Fin d → Fin h => |(U.submatrix id f).det|) Finset.univ_nonempty
  let V := U.submatrix id f
  have hV : V.det ≠ 0 := abs_pos.mp
    ((abs_pos.mpr h0).trans_le (hf f0 (Finset.mem_univ _)))
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hV
  have hinj : Function.Injective f := by
    intro i j he
    apply hli.injective
    exact funext fun k => congrArg (U k) he
  refine ⟨⟨f,hinj⟩,hV,?_⟩
  intro i j
  have hneg : IsUnit V.det := isUnit_iff_ne_zero.mpr hV
  have hr := congrFun (V.det_smul_inv_mulVec_eq_cramer (U.col j) hneg) i
  have hrep : V.updateCol i (U.col j) = U.submatrix id (Function.update f i j) := by
    ext x y
    by_cases e : y = i <;> simp [V, Matrix.submatrix_apply, Function.update, e]
  change V.det * ((V⁻¹*U) i j) = V.cramer (U.col j) i at hr
  rw [Matrix.cramer_apply, hrep] at hr
  have hb := hf (Function.update f i j) (Finset.mem_univ _)
  rw [← hr, abs_mul] at hb
  have htt : |V.det| * |(V⁻¹*U) i j| ≤ |V.det| * 1 := by simpa using hb
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr hV)).mp htt

end Patience.Primitive
