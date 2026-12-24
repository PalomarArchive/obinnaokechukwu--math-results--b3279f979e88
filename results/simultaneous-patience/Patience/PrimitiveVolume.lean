module
public import Patience.UpperDet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Volume of a small perturbation of the identity (§4)

The Frobenius/trace estimate is proved without an eigenvalue expansion: apply
Hadamard's inequality to the inverse, then bound its excess squared length. -/

namespace Patience.Primitive

open Matrix

/-- Sum of squared column lengths, i.e. squared Frobenius norm in standard coordinates. -/
@[expose] public def energy {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ j, ∑ i, (A i j)^2

private theorem log_det_le_energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0) :
    Real.log |A.det| ≤ (energy A - n)/2 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr ha)).2
  have hh := Patience.Upper.abs_det_le_col_lengths A
  refine hh.trans ?_
  calc
    _ ≤ ∏ j, Real.exp (((∑ i, A i j^2)-1)/2) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
      intro j _
      let S := ∑ i, A i j^2
      have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have he := Real.add_one_le_exp ((S-1)/2)
      have hr := Real.sq_sqrt hS
      change Real.sqrt S ≤ _
      nlinarith [sq_nonneg (Real.sqrt S-1)]
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      unfold energy
      rw [← Finset.sum_div, Finset.sum_sub_distrib]; simp

private theorem energy_one_add {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    energy (1+G) = n + 2*G.trace + energy G := by
  have h (j : Fin n) : (∑ i, ((1+G : Matrix (Fin n) (Fin n) ℝ) i j)^2) =
      1+2*G j j + ∑ i, (G i j)^2 := by
    calc
      _ = ∑ i : Fin n, (((if i=j then 1 else 0) + (if i=j then 2*G i j else 0)) + (G i j)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases he : i=j <;> simp [he]; ring
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold energy
  simp_rw [h]
  simp [Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private theorem trace_mul_lower {n : ℕ} (F G : Matrix (Fin n) (Fin n) ℝ) :
    -(energy F + energy G) ≤ 2 * (F*G).trace := by
  have hf : energy F = ∑ i, ∑ j, (F i j)^2 := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, -((F i j)^2 + (G j i)^2) := by
      rw [hf]; simp [energy, Finset.sum_add_distrib]
    _ ≤ ∑ i, ∑ j, 2 * (F i j * G j i) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      nlinarith [sq_nonneg (F i j + G j i)]
    _ = _ := by simp [Matrix.trace, Matrix.mul_apply, Finset.mul_sum]

/-- A dimension-free log-volume bound from a small operator norm. This proves the
matrix-analytic step used for the projected first group of random columns, without a
diagonalizability assumption or a presumed determinant bound. -/
public theorem log_det_perturbed {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (hop : ∀ v : Fin n → ℝ, ∑ i, (F.mulVec v i)^2 ≤ (∑ i, (v i)^2)/4) :
    (1+F).det ≠ 0 ∧ F.trace - (9/2)*energy F ≤ Real.log |(1+F).det| := by
  let A := 1+F
  have hlo (v : Fin n → ℝ) : (∑ i, (v i)^2) ≤ 4*(∑ i, (A.mulVec v i)^2) := by
    have h : (∑ i, (v i)^2) ≤ ∑ i, (2*(A.mulVec v i)^2 + 2*(F.mulVec v i)^2) := by
      apply Finset.sum_le_sum; intro i _
      simp only [A,Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
      nlinarith [sq_nonneg (v i + 2*(F.mulVec v i))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    linarith [hop v]
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : A *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hs := hlo (x-y)
    simp [h0] at hs
    have hn : ∀ i : Fin n, 0 ≤ ((x-y) i)^2 := fun i => sq_nonneg _
    have hz : ∑ i, ((x-y) i)^2 = 0 := le_antisymm hs (Finset.sum_nonneg (fun i _ => hn i))
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).1 hz i (Finset.mem_univ _)
    simp [sub_eq_zero] at hi
    exact hi
  have ha : A.det ≠ 0 := Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col (Matrix.mulVec_injective_iff.mp hinj))
  let G := A⁻¹-1
  have hAG : A*G = -F := by
    rw [show G = A⁻¹-1 from rfl, Matrix.mul_sub, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), Matrix.mul_one]
    dsimp [A]; abel
  have hinv : 1+G = A⁻¹ := by dsimp [G]; abel
  have henergy : energy G ≤ 4*energy F := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hcol : A.mulVec (fun i => G i j) = fun i => -F i j := by
      funext i
      exact congrFun (congrFun hAG i) j
    simpa only [hcol, neg_sq] using hlo (fun i => G i j)
  have htrace : G.trace + (F*G).trace = -F.trace := by
    have he := congrArg Matrix.trace hAG
    simpa only [A,Matrix.add_mul,Matrix.one_mul,Matrix.trace_add,Matrix.trace_neg] using he
  have hdinv : A⁻¹.det = A.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hl := log_det_le_energy A⁻¹ (by rw [hdinv]; exact inv_ne_zero ha)
  rw [hdinv, abs_inv, Real.log_inv, ← hinv, energy_one_add] at hl
  exact ⟨ha, by linarith [trace_mul_lower F G]⟩

end Patience.Primitive
