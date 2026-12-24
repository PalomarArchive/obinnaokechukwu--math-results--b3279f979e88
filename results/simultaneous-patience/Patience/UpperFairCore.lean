module
public import Patience.UpperFairWitness
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The data before the singular one-coordinate border -/
open Matrix
open scoped Matrix
namespace Patience.Fair

/-- An actual signed split core. Ternary cut targets and zero scalar coupling
are the properties needed by the border, not an assumption about fair games. -/
public structure SplitCore (α : Type*) [Fintype α] [DecidableEq α] (q : ℕ) where
  A : Matrix α α ℝ
  unit : IsUnit A
  grid : ∀ i j, ∃ z : ℤ, A i j=z ∧ |z|≤q
  x : α → ℝ
  y : α → ℝ
  xnz : ∀ i,x i ≠ 0
  ynz : ∀ i,y i ≠ 0
  cgrid : ∀ i,(A *ᵥ y) i=0 ∨ (A *ᵥ y) i=1 ∨ (A *ᵥ y) i= -1
  dgrid : ∀ i,(x ᵥ* A) i=0 ∨ (x ᵥ* A) i=1 ∨ (x ᵥ* A) i= -1
  cut : (x ᵥ* A) ⬝ᵥ y=0

end Patience.Fair
