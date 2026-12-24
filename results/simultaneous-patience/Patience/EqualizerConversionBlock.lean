module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Abel

/-! # Block system in the inverse-to-game construction
Section 5 chooses binary encoders U,V around an invertible grid core A.
The two ordered lists of three right-hand sides give explicit solutions
for both C and its transpose. Everything works integrally. -/

open Matrix
open scoped Matrix BigOperators
namespace Patience
variable {ι κ K : Type*} [CommRing K]

/-- Concatenate the first, middle and last coordinate groups. -/
@[expose] public def joinThree (x : κ → K) (y : ι → K) (z : κ → K) : κ ⊕ (ι ⊕ κ) → K :=
  Sum.elim x (Sum.elim y z)

/-- Upper triangular matrix of the binary encoding step. S denotes R⁻¹. -/
@[expose] public def conversionCore (S : Matrix κ κ K) (U V : Matrix κ ι K) (A : Matrix ι ι K) :
    Matrix (κ ⊕ (ι ⊕ κ)) (κ ⊕ (ι ⊕ κ)) K :=
  fromBlocks S (fromCols U 0) 0 (fromBlocks A Vᵀ 0 Sᵀ)

variable [Fintype κ] [Fintype ι]

public theorem conversionCore_action (S : Matrix κ κ K) (U V : Matrix κ ι K) (A : Matrix ι ι K)
    (x : κ → K) (y : ι → K) (z : κ → K) :
    conversionCore S U V A *ᵥ joinThree x y z =
      joinThree (S *ᵥ x + U *ᵥ y) (A *ᵥ y + Vᵀ *ᵥ z) (Sᵀ *ᵥ z) := by
  simp [conversionCore, joinThree, fromBlocks_mulVec]

public theorem conversionCore_action_transpose (S : Matrix κ κ K) (U V : Matrix κ ι K)
    (A : Matrix ι ι K) (x : κ → K) (y : ι → K) (z : κ → K) :
    (conversionCore S U V A)ᵀ *ᵥ joinThree x y z =
      joinThree (Sᵀ *ᵥ x) (Uᵀ *ᵥ x + Aᵀ *ᵥ y) (V *ᵥ y + S *ᵥ z) := by
  funext i
  rcases i with i | (i | i) <;>
    simp [conversionCore, joinThree, mulVec, dotProduct, Fintype.sum_sum_type, fromCols]

variable [DecidableEq κ] [DecidableEq ι]

/-- Since the three diagonal matrices are units, the whole block matrix is
a unit over the same coefficient ring (not just over the fraction field). -/
public theorem conversionCore_isUnit (S : Matrix κ κ K) (U V : Matrix κ ι K) (A : Matrix ι ι K)
    (hS : IsUnit S) (hA : IsUnit A) : IsUnit (conversionCore S U V A) := by
  rw [conversionCore, isUnit_fromBlocks_zero₂₁, isUnit_fromBlocks_zero₂₁, isUnit_transpose]
  exact ⟨hS,hA,hS⟩

/-- The column-side formula in the source, where v = (RV)ᵀη, B=A⁻¹
and R=S⁻¹. It holds for arbitrary right-hand sides, in particular the
three binary selector vectors. -/
public theorem conversionCore_solve (S R : Matrix κ κ K) (U V : Matrix κ ι K)
    (A B : Matrix ι ι K) (hSR : S * R = 1) (hRS : R * S = 1) (hAB : A * B = 1)
    (θ η : κ → K) (j : ι → K) :
    let v := (R * V)ᵀ *ᵥ η
    let t := B *ᵥ (v - j)
    conversionCore S U V A *ᵥ joinThree ((R * U) *ᵥ t + R *ᵥ θ) (-t) (Rᵀ *ᵥ η) =
      joinThree θ j η := by
  intro v t
  rw [conversionCore_action]
  have ht : A *ᵥ t = v - j := by simp [t,mulVec_mulVec,hAB]
  have h₁ : S *ᵥ ((R * U) *ᵥ t + R *ᵥ θ) + U *ᵥ (-t) = θ := by
    simp [mulVec_add, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hSR]
  have h₂ : A *ᵥ (-t) + Vᵀ *ᵥ (Rᵀ *ᵥ η) = j := by
    rw [mulVec_neg, ht, mulVec_mulVec, ← transpose_mul]
    change -(v - j) + v = j
    abel
  have h₃ : Sᵀ *ᵥ (Rᵀ *ᵥ η) = η := by simp [mulVec_mulVec, ← transpose_mul, hRS]
  rw [h₁,h₂,h₃]

/-- Row-side formula, with first and last groups interchanged. -/
public theorem conversionCore_solve_transpose (S R : Matrix κ κ K) (U V : Matrix κ ι K)
    (A B : Matrix ι ι K) (hSR : S * R = 1) (hRS : R * S = 1) (hBA : B * A = 1)
    (η θ : κ → K) (i : ι → K) :
    let w := (R * U)ᵀ *ᵥ η
    let t := Bᵀ *ᵥ (w - i)
    (conversionCore S U V A)ᵀ *ᵥ joinThree (Rᵀ *ᵥ η) (-t) ((R * V) *ᵥ t + R *ᵥ θ) =
      joinThree η i θ := by
  intro w t
  rw [conversionCore_action_transpose]
  have ht : Aᵀ *ᵥ t = w - i := by simp [t,mulVec_mulVec, ← transpose_mul, hBA]
  have h₁ : Sᵀ *ᵥ (Rᵀ *ᵥ η) = η := by simp [mulVec_mulVec, ← transpose_mul, hRS]
  have h₂ : Uᵀ *ᵥ (Rᵀ *ᵥ η) + Aᵀ *ᵥ (-t) = i := by
    rw [mulVec_neg, ht, mulVec_mulVec, ← transpose_mul]
    change w + -(w - i) = i
    abel
  have h₃ : V *ᵥ (-t) + S *ᵥ ((R * V) *ᵥ t + R *ᵥ θ) = θ := by
    simp [mulVec_add, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hSR]
  rw [h₁,h₂,h₃]

end Patience
