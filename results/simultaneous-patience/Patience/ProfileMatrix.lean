module
public import Patience.TourShift
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-! # Joining identical copies by adjacent rank-one blocks

Block indices below count from the end of the physical chain. Thus the mass
bounds for the first block indices give the source's last physical block rows.
-/
@[expose] public section
namespace Patience.Profile
open Matrix Finset
open scoped Matrix BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unit connector from the selected coordinate in one copy to that in the next. -/
def link (a b : ι) : Matrix ι ι ℤ := single b a 1

/-- Diagonal copies plus adjacent connectors, with no inverse in the payoff data. -/
def chainBlocks (t : ℕ) (A : Matrix ι ι ℤ) (a b : ι) :=
  diagonal (fun _ : Fin t => A) + Tour.band t (link a b) 1

/-- Candidate inverse computed from the finite shift over the ring of matrices. -/
def inverseBlocks (t : ℕ) (B : Matrix ι ι ℤ) (a b : ι) :=
  Tour.resolvent t (-(B * link a b)) * diagonal (fun _ : Fin t => B)

theorem chain_factor (t : ℕ) (A B : Matrix ι ι ℤ) (a b : ι) (h : A*B=1) :
    chainBlocks t A a b =
      diagonal (fun _ : Fin t => A) * (1-Tour.band t (-(B * link a b)) 1) := by
  rw [Matrix.mul_sub,Matrix.mul_one]
  apply Matrix.ext; intro i j
  simp only [chainBlocks,Matrix.add_apply,Matrix.sub_apply,Matrix.diagonal_mul,
    Tour.band_apply,pow_one]
  split <;> simp [← Matrix.mul_assoc,h]

theorem blocks_inv (t : ℕ) (A B : Matrix ι ι ℤ) (a b : ι) (h : A*B=1) :
    chainBlocks t A a b * inverseBlocks t B a b = 1 := by
  rw [chain_factor t A B a b h,inverseBlocks,Matrix.mul_assoc,←Matrix.mul_assoc
    (1 - Tour.band t (-(B * link a b)) 1), (Tour.shift_resolvent_twoSided _ _).1,
    Matrix.one_mul,Matrix.diagonal_mul_diagonal]
  simp [h]

/-- Flattening the blocks preserves the original entries and matrix multiplication. -/
def chain (t : ℕ) (A : Matrix ι ι ℤ) (a b : ι) : Matrix (Fin t × ι) (Fin t × ι) ℤ :=
  Matrix.compRingEquiv (Fin t) ι ℤ (chainBlocks t A a b)

theorem chain_inverse (t : ℕ) (A B : Matrix ι ι ℤ) (a b : ι) (h : A*B=1) :
    (chain t A a b)⁻¹ = Matrix.compRingEquiv (Fin t) ι ℤ (inverseBlocks t B a b) := by
  apply Matrix.inv_eq_right_inv
  rw [chain,← map_mul,blocks_inv t A B a b h,map_one]

theorem chain_unit (t : ℕ) (A B : Matrix ι ι ℤ) (a b : ι) (h : A*B=1) :
    IsUnit (chain t A a b) := by
  apply IsUnit.of_mul_eq_one (Matrix.compRingEquiv (Fin t) ι ℤ (inverseBlocks t B a b))
  rw [chain,← map_mul,blocks_inv t A B a b h,map_one]

/-- Literal block formula. At physical column j and row i with j≥i,
the source exponent j−i is i'−j' in our reversed order. -/
theorem inverse_block_entry (t : ℕ) (A B : Matrix ι ι ℤ) (a b : ι) (h : A*B=1)
    (i j : Fin t) (x y : ι) :
    (chain t A a b)⁻¹ (i,x) (j,y) =
      if j.val ≤ i.val then ((-(B * link a b))^(i.val-j.val)*B) x y else 0 := by
  rw [chain_inverse t A B a b h]
  change (inverseBlocks t B a b i j) x y = _
  rw [inverseBlocks,Matrix.mul_diagonal,Tour.resolvent_apply]
  split <;> simp

end
end Patience.Profile
