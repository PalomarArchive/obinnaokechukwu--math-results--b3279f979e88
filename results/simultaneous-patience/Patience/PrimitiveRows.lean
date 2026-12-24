module
public import Patience.PrimitiveEncoding

/-! # Replacing a row by binary equations (§4) -/

namespace Patience.Primitive

open Matrix

/-- Replacing one row costs exactly one plus four times its signed-magnitude bit bound.
All new coefficients are binary. No hypothesis about the other rows is needed. -/
public theorem compress_row {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (i : n) (b : ℕ) (hi : ∀ j, (A i j).natAbs < 2^b) (hA : A.det = 1) :
    ∃ G : Matrix (n ⊕ Wires b) (n ⊕ Wires b) ℤ,
      G.det = 1 ∧ G⁻¹.submatrix Sum.inl Sum.inl = A⁻¹ ∧
      (∀ x y, G (Sum.inl x) (Sum.inl y) = if x = i then 0 else A x y) ∧
      (∀ x y, G (Sum.inl x) (Sum.inr y) = 0 ∨ G (Sum.inl x) (Sum.inr y) = 1) ∧
      ∀ (x : Wires b) y, G (Sum.inr x) y = 0 ∨ G (Sum.inr x) y = 1 := by
  obtain ⟨e⟩ := signed_row_encoding (A i) b hi
  let E : Matrix n n ℤ := of fun x y => if x = i then 0 else A x y
  let U : Matrix n (Wires b) ℤ := of fun x y => if x = i ∧ y = e.output then 1 else 0
  have hrep : E + U * e.W = A := by
    ext x y
    by_cases hx : x = i <;> simp [E,U,hx, Matrix.mul_apply, ite_mul, e.result]
  obtain ⟨hd, hinv⟩ := auxiliary_elimination A E U e.C e.W e.D e.detD e.equations hrep hA
  refine ⟨fromBlocks E U e.C e.D, hd, hinv, fun _ _ => rfl, ?_, ?_⟩
  · intro x y
    by_cases he : x = i ∧ y = e.output <;> simp [U, he]
  · rintro x (y|y)
    · exact e.binaryC _ _
    · exact e.binaryD _ _

end Patience.Primitive
