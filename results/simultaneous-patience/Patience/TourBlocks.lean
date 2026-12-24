module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Ring

/-! # Hadamard transfer blocks
This computes the action of the Euler module's off-diagonal transfer block on
arbitrary vectors before specializing to the sign columns. -/

@[expose] public section
namespace Patience.Tour
open Finset Matrix
variable {R : Type*} [CommRing R] {r : ℕ}

/-- The off-diagonal block, with `c=q/2` in real payoffs. -/
def transfer (c : R) (u v : Fin r → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => c * (1 - u i * v j)

/-- Each coordinate splits into the constant sum and selected direction. -/
theorem transfer_mulVec (c : R) (u v w : Fin r → R) (i : Fin r) :
    (transfer c u v *ᵥ w) i = c * (∑ j, w j) - (c * u i) * (∑ j, v j * w j) := by
  simp only [Matrix.mulVec, dotProduct, transfer, Matrix.of_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Orthogonality to the all-ones column gives zero column sum. -/
theorem zeroSum_of_orthogonal_to_one (v : Fin r → R)
    (h : (fun _ : Fin r => (1 : R)) ⬝ᵥ v = 0) : ∑ j, v j = 0 := by
  simpa [dotProduct] using h

/-- For a sign column the squared norm is exactly its order. -/
theorem sign_normSq (v : Fin r → R) (hv : ∀ j, v j = 1 ∨ v j = -1) :
    ∑ j, v j * v j = r := by
  calc
    ∑ j, v j * v j = ∑ _j : Fin r, (1 : R) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hv j with h|h <;> simp [h]
    _ = _ := by simp

/-- The intended zero-sum sign direction is sent to the next with factor `-cr`. -/
theorem transfer_selected (c : R) (u v : Fin r → R)
    (h0 : ∑ j, v j = 0) (hsign : ∀ j, v j = 1 ∨ v j = -1) (i : Fin r) :
    (transfer c u v *ᵥ v) i = -(c * (r : R)) * u i := by
  rw [transfer_mulVec, h0, sign_normSq v hsign]
  ring

/-- Every other zero-sum column orthogonal to the selected column is killed. -/
theorem transfer_other (c : R) (u v w : Fin r → R)
    (h0 : ∑ j, w j = 0) (hort : v ⬝ᵥ w = 0) (i : Fin r) :
    (transfer c u v *ᵥ w) i = 0 := by
  rw [transfer_mulVec, h0, ← show v ⬝ᵥ w = ∑ j, v j * w j from rfl, hort]
  simp

/-- The entries of a sign transfer block are either zero or the top grid value. -/
theorem transfer_entry (c : R) (u v : Fin r → R)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ j, v j = 1 ∨ v j = -1) (i j : Fin r) :
    transfer c u v i j = 0 ∨ transfer c u v i j = 2*c := by
  rcases hu i with hi|hi <;> rcases hv j with hj|hj <;>
    simp [transfer, hi, hj] <;> right <;> ring

/-- On group constants the block acts by the same scalar without the minus sign. -/
theorem transfer_constant (c : R) (u v : Fin r → R)
    (hv : ∑ j, v j = 0) (i : Fin r) :
    (transfer c u v *ᵥ (fun _ => (1 : R))) i = c * (r : R) := by
  simp [transfer_mulVec, hv]

omit [CommRing R] in
/-- Copy group constants, then read one chosen coordinate in each group. -/
theorem read_copy {G I : Type*} (pick : G → I) (f : G → R) :
    (fun g => (fun p : G × I => f p.1) (g, pick g)) = f := rfl

end Patience.Tour
